#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-or-later
"""xskim — chronological plain-text terminal reader and Markdown note triager for X.

Two-file architecture:
  - xskim.py : Config, auth storage, SQLite WAL state DB,
               sync locking, OCR orchestration, Unicode layout & Markdown
               triager, curses TUI, CLI.
  - x_api.py : Isolated X GraphQL wire client, entity/thread/quote parsers,
               pbs.twimg.com + tesseract OCR helpers, and DevTools
               'Copy as cURL (bash)' parser.
"""

from __future__ import annotations

import os
import sys

if sys.version_info < (3, 11):
    sys.stderr.write("error: xskim requires Python 3.11 or newer.\n")
    raise SystemExit(1)

sys.dont_write_bytecode = True

_ROOT = os.path.dirname(os.path.realpath(__file__))
if _ROOT not in sys.path:
    sys.path.insert(0, _ROOT)

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import contextlib
from contextlib import contextmanager
import curses
from dataclasses import dataclass
from datetime import date, datetime, timezone
import fcntl
import getpass
import json
import locale
import math
from pathlib import Path
import queue
import re
import secrets
import select
import shlex
import shutil
import signal
import sqlite3
import stat
import subprocess
import textwrap
import threading
import time
import tomllib
from typing import Any, Callable, Iterable, Iterator, Protocol
import unicodedata
import urllib.parse

from x_api import (
    AdapterError,
    AuthRejectedError,
    CurlCapture,
    DEFAULT_BEARER_TOKEN,
    DEFAULT_USER_AGENT,
    FEEDS,
    FEED_LABELS,
    MediaItem,
    NetworkTransientError,
    OCRPermanentError,
    Post,
    QuotePost,
    ThreadContext,
    ThreadStep,
    VALID_OPERATIONS,
    XAuth,
    XClient,
    apply_ocr_map_to_post,
    clean_cookie_value,
    is_valid_query_id,
    merge_post_data,
    ocr_image_url,
    parse_curl_command,
    sanitize_text,
    validate_header_value,
)

__version__ = "0.1.0"

LATER_TAB = "later"
READ_TAB = "read"
TABS: tuple[str, ...] = ("for_you", "following", LATER_TAB, READ_TAB)
TAB_LABELS: dict[str, str] = {
    **FEED_LABELS,
    LATER_TAB: "Later",
    READ_TAB: "Read",
}

MAX_READ_HISTORY = 500
MAX_SEEN_IDS = 20_000
MAX_UNREAD_PER_FEED = 2_000
ERROR_BACKOFF_SECONDS = 3600.0
DEFAULT_IF_STALE_HOURS = 12.0

VALID_SAVE_POSITIONS = ("top", "bottom")
KNOWN_CONFIG_KEYS = frozenset(
    {
        "notes_dir",
        "save_position",
        "default_feed",
        "wrap_width",
        "max_fetch",
    }
)

DEFAULT_CONFIG_TEMPLATE = """# xskim configuration (~/.config/xskim/config.toml)
# All keys are optional.

# notes_dir = "~/Documents/notes"
# save_position = "top"      # "top" (below YAML frontmatter & leading # H1) or "bottom"
# default_feed = "for_you"   # "for_you" or "following"
# wrap_width = 74            # 40..120
# max_fetch = 200            # 1..800 (Following); For You caps at 80 per sync
"""


class FeedFetcher(Protocol):
    """Minimal contract between XClient and StateDB / TUI."""

    def fetch(self, feed: str, seen_ids: set[str], limit: int = 200) -> list[Post]: ...
    def fetch_thread(self, post: Post) -> ThreadContext: ...


# ---------------------------------------------------------------------------
# Atomic filesystem helpers & XDG configuration
# ---------------------------------------------------------------------------

def ensure_private_dir(path: Path) -> None:
    """Create directory if needed and tighten its permissions to 0o700."""
    path.mkdir(parents=True, exist_ok=True)
    with contextlib.suppress(OSError):
        os.chmod(path, 0o700)


def atomic_write(path: Path, text: str, mode: int | None = None) -> None:
    """Atomically write UTF-8 text to `path`, preserving symlinks and permissions.

    Resolves symlinks so symlinked dotfiles/notes update their real target.
    When `mode` is None, preserves an existing file's exact mode or lets the OS
    kernel apply `0o666 & ~umask` on brand-new files via `os.open`.
    """
    target = path.resolve()
    target.parent.mkdir(parents=True, exist_ok=True)

    if mode is not None:
        exact_mode: int | None = mode
        open_mode = mode
    elif target.exists():
        exact_mode = stat.S_IMODE(target.stat().st_mode)
        open_mode = exact_mode
    else:
        exact_mode = None
        open_mode = 0o666

    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL
    while True:
        tmp = target.parent / f".{target.name}.{secrets.token_hex(6)}.tmp"
        try:
            fd = os.open(tmp, flags, open_mode)
            break
        except FileExistsError:
            continue

    try:
        if exact_mode is not None:
            os.fchmod(fd, exact_mode)
        with os.fdopen(fd, "w", encoding="utf-8", newline="") as f:
            f.write(text)
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp, target)
    except BaseException:
        with contextlib.suppress(OSError):
            os.unlink(tmp)
        raise

    dir_fd = -1
    try:
        dir_fd = os.open(target.parent, os.O_RDONLY | getattr(os, "O_DIRECTORY", 0))
        os.fsync(dir_fd)
    except OSError:
        pass
    finally:
        if dir_fd >= 0:
            with contextlib.suppress(OSError):
                os.close(dir_fd)


@contextmanager
def acquire_sync_lock(state_dir: Path, *, blocking: bool = False) -> Iterator[int | None]:
    """Acquire an advisory flock on state_dir/sync.lock (0o600) across feed syncs."""
    ensure_private_dir(state_dir)
    lock_path = state_dir / "sync.lock"
    fd = os.open(lock_path, os.O_RDWR | os.O_CREAT, 0o600)
    locked = False
    try:
        with contextlib.suppress(OSError):
            os.fchmod(fd, 0o600)
        flags = fcntl.LOCK_EX if blocking else (fcntl.LOCK_EX | fcntl.LOCK_NB)
        try:
            fcntl.flock(fd, flags)
            locked = True
        except BlockingIOError:
            locked = False
        yield fd if locked else None
    finally:
        if locked:
            with contextlib.suppress(OSError):
                fcntl.flock(fd, fcntl.LOCK_UN)
        with contextlib.suppress(OSError):
            os.close(fd)


def release_sync_lock_fd(fd: int | None) -> None:
    """Release and close a lock file descriptor handed off to the main thread."""
    if fd is None:
        return
    with contextlib.suppress(OSError):
        fcntl.flock(fd, fcntl.LOCK_UN)
    with contextlib.suppress(OSError):
        os.close(fd)


@dataclass(frozen=True)
class Config:
    notes_dir: Path | None
    save_position: str
    default_feed: str
    wrap_width: int
    max_fetch: int
    state_dir: Path
    config_path: Path
    auth_path: Path
    db_path: Path

    def resolved_notes_dir(self, cwd: Path | None = None) -> Path:
        if self.notes_dir is not None:
            return self.notes_dir
        return (cwd or Path.cwd()).resolve()


def xdg_config_dir() -> Path:
    base = os.environ.get("XDG_CONFIG_HOME", "").strip()
    if base:
        return Path(base).expanduser() / "xskim"
    return Path.home() / ".config" / "xskim"


def xdg_state_dir() -> Path:
    base = os.environ.get("XDG_STATE_HOME", "").strip()
    if base:
        return Path(base).expanduser() / "xskim"
    return Path.home() / ".local" / "state" / "xskim"


def default_config_path() -> Path:
    return xdg_config_dir() / "config.toml"


def validate_config_dict(
    raw: dict[str, Any],
    config_path: Path,
    state_dir: Path | None = None,
    auth_path: Path | None = None,
    db_path: Path | None = None,
) -> Config:
    if not isinstance(raw, dict):
        raise ValueError("config root must be a TOML table")

    unknown = set(raw.keys()) - KNOWN_CONFIG_KEYS
    if unknown:
        raise ValueError(f"unknown config key(s): {', '.join(sorted(unknown))}")

    notes_raw = raw.get("notes_dir", "")
    if not isinstance(notes_raw, str):
        raise ValueError("notes_dir must be a string")
    notes_dir = Path(notes_raw).expanduser().resolve() if notes_raw.strip() else None

    save_position = raw.get("save_position", "top")
    if save_position not in VALID_SAVE_POSITIONS:
        raise ValueError(f"save_position must be one of {VALID_SAVE_POSITIONS}, got {save_position!r}")

    default_feed = raw.get("default_feed", "for_you")
    if default_feed not in FEEDS:
        raise ValueError(f"default_feed must be one of {FEEDS}, got {default_feed!r}")

    wrap_width = raw.get("wrap_width", 74)
    if not isinstance(wrap_width, int) or isinstance(wrap_width, bool) or not (40 <= wrap_width <= 120):
        raise ValueError("wrap_width must be an integer between 40 and 120")

    max_fetch = raw.get("max_fetch", 200)
    if not isinstance(max_fetch, int) or isinstance(max_fetch, bool) or not (1 <= max_fetch <= 800):
        raise ValueError("max_fetch must be an integer between 1 and 800")

    st_dir = state_dir if state_dir is not None else xdg_state_dir()
    a_path = auth_path if auth_path is not None else (st_dir / "auth.toml")
    d_path = db_path if db_path is not None else (st_dir / "state.db")
    return Config(
        notes_dir=notes_dir,
        save_position=save_position,
        default_feed=default_feed,
        wrap_width=wrap_width,
        max_fetch=max_fetch,
        state_dir=st_dir,
        config_path=config_path,
        auth_path=a_path,
        db_path=d_path,
    )


def load_config(
    config_path: Path | None = None,
    state_dir: Path | None = None,
    auth_path: Path | None = None,
    db_path: Path | None = None,
) -> Config:
    path = config_path or default_config_path()
    if not path.exists():
        return validate_config_dict({}, path, state_dir=state_dir, auth_path=auth_path, db_path=db_path)
    raw = tomllib.loads(path.read_text(encoding="utf-8"))
    return validate_config_dict(raw, path, state_dir=state_dir, auth_path=auth_path, db_path=db_path)


# ---------------------------------------------------------------------------
# Auth storage (auth.toml, chmod 600) & clipboard / raw-TTY cURL capture
# ---------------------------------------------------------------------------

def mask_secret(value: str) -> str:
    s = value.strip()
    if len(s) <= 8:
        return "*" * len(s)
    return f"{s[:4]}…{s[-4:]}"


def check_auth_permissions(auth_path: Path) -> tuple[bool, int]:
    mode = stat.S_IMODE(auth_path.stat().st_mode)
    return (mode & 0o077) == 0, mode


def load_auth(auth_path: Path) -> XAuth:
    if not auth_path.exists():
        raise FileNotFoundError(
            f"No X credentials at {auth_path}. Run 'xskim auth' or 'xskim auth --curl' to set up."
        )
    raw = tomllib.loads(auth_path.read_text(encoding="utf-8"))
    if not isinstance(raw, dict):
        raise ValueError("auth.toml root must be a TOML table")
    auth_token = clean_cookie_value(str(raw.get("auth_token", "")), "auth_token")
    ct0 = clean_cookie_value(str(raw.get("ct0", "")), "ct0")
    if not auth_token or not ct0:
        raise ValueError("auth.toml must contain non-empty 'auth_token' and 'ct0'")
    bearer_raw = validate_header_value(str(raw.get("bearer_token", "")), "bearer_token")
    ua_raw = validate_header_value(str(raw.get("user_agent", "")), "user_agent")
    bearer = bearer_raw or DEFAULT_BEARER_TOKEN
    ua = ua_raw or DEFAULT_USER_AGENT
    return XAuth(auth_token=auth_token, ct0=ct0, bearer_token=bearer, user_agent=ua)


def save_auth(
    auth_path: Path,
    *,
    auth_token: str,
    ct0: str,
    bearer_token: str = "",
    user_agent: str = "",
) -> Path:
    at = clean_cookie_value(auth_token, "auth_token")
    c0 = clean_cookie_value(ct0, "ct0")
    clean_bearer = validate_header_value(bearer_token, "bearer_token")
    clean_ua = validate_header_value(user_agent, "user_agent")
    if not at or not c0:
        raise ValueError("both auth_token and ct0 are required")

    lines = [
        "# Private X session cookies for xskim (chmod 600 — NEVER commit to git)",
        f"auth_token = {json.dumps(at)}",
        f"ct0 = {json.dumps(c0)}",
    ]
    if clean_bearer and clean_bearer != DEFAULT_BEARER_TOKEN:
        lines.append(f"bearer_token = {json.dumps(clean_bearer)}")
    if clean_ua and clean_ua != DEFAULT_USER_AGENT:
        lines.append(f"user_agent = {json.dumps(clean_ua)}")

    ensure_private_dir(auth_path.parent)
    atomic_write(auth_path, "\n".join(lines) + "\n", mode=0o600)
    return auth_path


def _clipboard_candidates(*, write: bool) -> list[list[str]]:
    if sys.platform == "darwin":
        return [["pbcopy"]] if write else [["pbpaste"]]
    wl = ["wl-copy"] if write else ["wl-paste", "--no-newline"]
    x11 = (
        [["xclip", "-selection", "clipboard"], ["xsel", "--clipboard", "--input"]]
        if write
        else [["xclip", "-o", "-selection", "clipboard"], ["xsel", "--clipboard", "--output"]]
    )
    return [wl, *x11] if os.environ.get("WAYLAND_DISPLAY") else [*x11, wl]


def _read_from_clipboard() -> str:
    """Best-effort read from the desktop clipboard (never raises)."""
    for cmd in _clipboard_candidates(write=False):
        exe = shutil.which(cmd[0])
        if not exe:
            continue
        try:
            res = subprocess.run(
                [exe, *cmd[1:]],
                stdin=subprocess.DEVNULL,
                capture_output=True,
                text=True,
                timeout=2.0,
                check=False,
            )
            if res.returncode == 0 and res.stdout.strip():
                return res.stdout
        except (OSError, subprocess.TimeoutExpired):
            continue
    return ""


def _read_tty_hidden_multiline(prompt: str) -> str:
    """Read >4 KB multiline paste on a TTY without canonical 4,096-byte truncation or echo."""
    import termios

    fd = sys.stdin.fileno()
    old_attrs = termios.tcgetattr(fd)
    new_attrs = termios.tcgetattr(fd)
    new_attrs[3] &= ~(termios.ECHO | termios.ICANON)
    new_attrs[0] &= ~termios.ICRNL
    new_attrs[6][termios.VMIN] = 1
    new_attrs[6][termios.VTIME] = 0

    print(prompt, file=sys.stderr)
    use_bpaste = hasattr(sys.stderr, "isatty") and sys.stderr.isatty()
    buf = bytearray()
    prev_cr = False
    in_paste = False
    try:
        termios.tcsetattr(fd, termios.TCSADRAIN, new_attrs)
        if use_bpaste:
            sys.stderr.write("\x1b[?2004h")
            sys.stderr.flush()
        while True:
            chunk = os.read(fd, 4096)
            if not chunk:
                break
            if b"\x03" in chunk:
                raise KeyboardInterrupt
            eof_pos = chunk.find(b"\x04")
            part = chunk[:eof_pos] if eof_pos != -1 else chunk
            if prev_cr and part.startswith(b"\n"):
                part = part[1:]
            prev_cr = part.endswith(b"\r") if part else (prev_cr and eof_pos == -1)
            buf.extend(part.replace(b"\r\n", b"\n").replace(b"\r", b"\n"))
            while True:
                p_open = buf.find(b"\x1b[200~")
                p_close = buf.find(b"\x1b[201~")
                if p_open == -1 and p_close == -1:
                    break
                if p_open != -1 and (p_close == -1 or p_open < p_close):
                    in_paste = True
                    del buf[p_open : p_open + 6]
                else:
                    in_paste = False
                    del buf[p_close : p_close + 6]
            if eof_pos != -1:
                break
            if not in_paste and buf.strip() and buf.endswith(b"\n\n"):
                try:
                    more, _, _ = select.select([fd], [], [], 0.05)
                except (OSError, ValueError):
                    more = []
                if not more:
                    break
    finally:
        if use_bpaste:
            with contextlib.suppress(OSError):
                sys.stderr.write("\x1b[?2004l")
                sys.stderr.flush()
        termios.tcsetattr(fd, termios.TCSADRAIN, old_attrs)
        print(file=sys.stderr)

    return buf.decode("utf-8", errors="replace").strip()


def apply_curl_capture(auth_path: Path, db: StateDB, raw_curl: str) -> CurlCapture:
    """Parse a DevTools cURL string, write private auth.toml, and merge GraphQL overrides into StateDB."""
    cap = parse_curl_command(raw_curl)
    save_auth(
        auth_path,
        auth_token=cap.auth_token,
        ct0=cap.ct0,
        bearer_token=cap.bearer_token,
        user_agent=cap.user_agent,
    )
    if cap.query_ids or cap.features:
        db.save_graphql_overrides(cap.query_ids, cap.features)
    db.clear_sync_errors()
    return cap


def run_auth_setup(auth_path: Path, db: StateDB | None = None) -> tuple[str, str]:
    """Read auth_token & ct0 (or auto-detected cURL on stdin) without echoing secrets."""
    if not sys.stdin.isatty():
        raw_stdin = sys.stdin.read()
        stripped = raw_stdin.lstrip()
        if stripped.startswith(("curl ", "curl\t")):
            if db is not None:
                cap = apply_curl_capture(auth_path, db, raw_stdin)
            else:
                cap = parse_curl_command(raw_stdin)
                save_auth(
                    auth_path,
                    auth_token=cap.auth_token,
                    ct0=cap.ct0,
                    bearer_token=cap.bearer_token,
                    user_agent=cap.user_agent,
                )
            return cap.auth_token, cap.ct0
        lines = [ln for ln in raw_stdin.splitlines() if ln.strip()]
        if len(lines) < 2:
            raise ValueError("non-interactive auth expects two non-empty lines on stdin (auth_token then ct0) or a cURL command")
        auth_token, ct0 = lines[0], lines[1]
    else:
        print("xskim reads your X feeds strictly read-only using your browser's session cookies.")
        print("Tip: run 'xskim auth --curl' after 'Copy as cURL (bash)' in DevTools to capture")
        print("     cookies + live GraphQL query IDs in one step, or paste the two cookies below:")
        print()
        auth_token = getpass.getpass("auth_token (input hidden, paste and press Enter): ").strip()
        if not auth_token:
            raise ValueError("cancelled: auth_token was empty")
        ct0 = getpass.getpass("ct0 (input hidden, paste and press Enter): ").strip()
        if not ct0:
            raise ValueError("cancelled: ct0 was empty")

    save_auth(auth_path, auth_token=auth_token, ct0=ct0)
    if db is not None:
        db.clear_sync_errors()
    return clean_cookie_value(auth_token, "auth_token"), clean_cookie_value(ct0, "ct0")


# ---------------------------------------------------------------------------
# SQLite WAL State Store (StateDB)
# ---------------------------------------------------------------------------

_FEED_COL: dict[str, str] = {
    "for_you": "in_for_you",
    "following": "in_following",
}

_SCHEMA_SQL: tuple[str, ...] = (
    """
    CREATE TABLE IF NOT EXISTS posts (
        id           TEXT PRIMARY KEY,
        sort_ts      REAL NOT NULL,
        in_for_you   INTEGER NOT NULL DEFAULT 0,
        in_following INTEGER NOT NULL DEFAULT 0,
        read_ts      REAL NOT NULL DEFAULT 0,
        later_ts     REAL NOT NULL DEFAULT 0,
        data_json    TEXT NOT NULL
    )
    """,
    "CREATE INDEX IF NOT EXISTS idx_posts_sort ON posts(sort_ts DESC, id DESC)",
    "CREATE INDEX IF NOT EXISTS idx_posts_read ON posts(read_ts DESC)",
    "CREATE INDEX IF NOT EXISTS idx_posts_later ON posts(later_ts DESC)",
    """
    CREATE TABLE IF NOT EXISTS seen (
        id      TEXT PRIMARY KEY,
        seen_ts REAL NOT NULL
    )
    """,
    "CREATE INDEX IF NOT EXISTS idx_seen_ts ON seen(seen_ts)",
    """
    CREATE TABLE IF NOT EXISTS meta (
        key   TEXT PRIMARY KEY,
        value TEXT NOT NULL
    )
    """,
)


class StateDB:
    """Single-file SQLite WAL state store (~/.local/state/xskim/state.db, chmod 600)."""

    def __init__(self, db_path: Path, *, readonly: bool = False) -> None:
        self.db_path = db_path
        self.state_dir = db_path.parent
        self.readonly = readonly
        self._in_tx = False
        self._ro_fallback: tuple[str, int] | None = None

        if readonly:
            self.exists = db_path.is_file()
            if self.exists:
                uri = f"{db_path.resolve().as_uri()}?mode=ro"
                self._conn = sqlite3.connect(uri, uri=True, timeout=5.0, isolation_level=None)
                self._conn.execute("PRAGMA busy_timeout=5000;")
                has_posts = bool(
                    self._conn.execute(
                        "SELECT 1 FROM sqlite_master WHERE type='table' AND name='posts'"
                    ).fetchone()
                )
                if not has_posts:
                    jm_row = self._conn.execute("PRAGMA journal_mode").fetchone()
                    uv_row = self._conn.execute("PRAGMA user_version").fetchone()
                    self._ro_fallback = (
                        str(jm_row[0]).lower() if jm_row else "",
                        int(uv_row[0] or 0) if uv_row else 0,
                    )
                    self._conn.close()
                    self._conn = self._open_empty_memory_conn()
            else:
                self._conn = self._open_empty_memory_conn()
            return

        self.exists = True
        ensure_private_dir(self.state_dir)
        fd = os.open(db_path, os.O_RDWR | os.O_CREAT, 0o600)
        try:
            with contextlib.suppress(OSError):
                os.fchmod(fd, 0o600)
        finally:
            os.close(fd)

        self._conn = sqlite3.connect(str(db_path), timeout=5.0, isolation_level=None)
        self._conn.execute("PRAGMA busy_timeout=5000;")
        if self.journal_mode() != "wal":
            self._conn.execute("PRAGMA journal_mode=WAL;")
        self._conn.execute("PRAGMA synchronous=NORMAL;")
        self._init_schema()
        self._tighten_sidecars()

    @staticmethod
    def _open_empty_memory_conn() -> sqlite3.Connection:
        conn = sqlite3.connect(":memory:", isolation_level=None)
        for stmt in _SCHEMA_SQL:
            conn.execute(stmt)
        return conn

    def _tighten_sidecars(self) -> None:
        if self.readonly:
            return
        for suffix in ("-wal", "-shm"):
            sidecar = self.db_path.with_name(self.db_path.name + suffix)
            if sidecar.exists():
                with contextlib.suppress(OSError):
                    os.chmod(sidecar, 0o600)

    def close(self) -> None:
        if not self.readonly:
            self._tighten_sidecars()
        with contextlib.suppress(sqlite3.Error):
            self._conn.close()

    def __enter__(self) -> StateDB:
        return self

    def __exit__(self, *_exc: object) -> None:
        self.close()

    @contextmanager
    def _write_tx(self) -> Iterator[None]:
        if self.readonly:
            raise sqlite3.OperationalError("attempt to write a readonly database")
        if self._in_tx:
            yield
            return
        self._conn.execute("BEGIN IMMEDIATE")
        self._in_tx = True
        try:
            yield
        except BaseException:
            with contextlib.suppress(sqlite3.Error):
                if self._conn.in_transaction:
                    self._conn.execute("ROLLBACK")
            raise
        else:
            self._conn.execute("COMMIT")
        finally:
            self._in_tx = False

    def _init_schema(self) -> None:
        cur_ver = int(self._conn.execute("PRAGMA user_version").fetchone()[0] or 0)
        has_posts = bool(
            self._conn.execute(
                "SELECT 1 FROM sqlite_master WHERE type='table' AND name='posts'"
            ).fetchone()
        )
        if cur_ver >= 1 and has_posts:
            return

        with self._write_tx():
            for stmt in _SCHEMA_SQL:
                self._conn.execute(stmt)
            self._conn.execute("PRAGMA user_version = 1")

    def _select_by_ids(
        self,
        sql_prefix: str,
        ids: list[str],
        *,
        chunk_size: int = 500,
    ) -> list[tuple[Any, ...]]:
        out: list[tuple[Any, ...]] = []
        for off in range(0, len(ids), chunk_size):
            batch = ids[off : off + chunk_size]
            ph = ",".join("?" for _ in batch)
            out.extend(self._conn.execute(f"{sql_prefix} ({ph})", batch).fetchall())
        return out

    def _decode_post_row(self, raw_json: str, default_feed: str = "for_you") -> Post:
        try:
            obj = json.loads(raw_json)
            return Post.from_dict(obj, default_feed=default_feed)
        except (ValueError, KeyError, TypeError) as exc:
            raise ValueError(f"{self.db_path}: unreadable stored post JSON ({exc})") from exc

    def _trim_seen_unlocked(self) -> None:
        total = self._conn.execute("SELECT COUNT(*) FROM seen").fetchone()[0]
        if total > MAX_SEEN_IDS:
            self._conn.execute(
                """
                DELETE FROM seen
                WHERE id NOT IN (
                    SELECT id FROM seen ORDER BY seen_ts DESC, rowid DESC LIMIT ?
                )
                """,
                (MAX_SEEN_IDS,),
            )

    def _trim_unread_feed_unlocked(self, feed: str) -> None:
        col = _FEED_COL[feed]
        unread_cnt = self._conn.execute(
            f"SELECT COUNT(*) FROM posts WHERE {col} = 1"
        ).fetchone()[0]
        if unread_cnt > MAX_UNREAD_PER_FEED:
            self._conn.execute(
                f"""
                UPDATE posts SET {col} = 0
                WHERE {col} = 1
                  AND id NOT IN (
                      SELECT id FROM posts
                      WHERE {col} = 1
                      ORDER BY sort_ts DESC, id DESC
                      LIMIT ?
                  )
                """,
                (MAX_UNREAD_PER_FEED,),
            )

    def _gc_orphan_posts_unlocked(self) -> None:
        """Delete posts not unread in either feed, not in Later, and outside the 500-post Read window."""
        self._conn.execute(
            """
            DELETE FROM posts
            WHERE in_for_you = 0
              AND in_following = 0
              AND later_ts = 0
              AND id NOT IN (
                  SELECT id FROM posts
                  WHERE read_ts > 0
                  ORDER BY read_ts DESC, id DESC
                  LIMIT ?
              )
            """,
            (MAX_READ_HISTORY,),
        )

    def user_version(self) -> int:
        if self._ro_fallback is not None:
            return self._ro_fallback[1]
        row = self._conn.execute("PRAGMA user_version").fetchone()
        return int(row[0]) if row else 0

    def journal_mode(self) -> str:
        if self._ro_fallback is not None:
            return self._ro_fallback[0]
        row = self._conn.execute("PRAGMA journal_mode").fetchone()
        return str(row[0]).lower() if row else ""

    def seen_count(self) -> int:
        return int(self._conn.execute("SELECT COUNT(*) FROM seen").fetchone()[0])

    def load_seen_ordered(self) -> list[str]:
        rows = self._conn.execute("SELECT id FROM seen ORDER BY seen_ts ASC, rowid ASC").fetchall()
        return [str(r[0]) for r in rows]

    def load_seen(self) -> set[str]:
        rows = self._conn.execute("SELECT id FROM seen").fetchall()
        return {str(r[0]) for r in rows}

    def known_ids_for_sync(self, feed: str) -> set[str]:
        """Return seen IDs union unread IDs for `feed` plus absorbed step IDs across unread feeds."""
        if feed not in _FEED_COL:
            raise ValueError(f"unknown feed: {feed!r}")
        col = _FEED_COL[feed]
        known = self.load_seen()
        rows = self._conn.execute(
            f"SELECT id, {col}, data_json FROM posts WHERE in_for_you = 1 OR in_following = 1"
        ).fetchall()
        for pid, in_target_feed, raw_json in rows:
            if int(in_target_feed):
                known.add(str(pid))
            post = self._decode_post_row(str(raw_json), default_feed=feed)
            known.update(post.step_ids())
        return known

    def load_feed(self, tab: str) -> list[Post]:
        if tab in _FEED_COL:
            col = _FEED_COL[tab]
            rows = self._conn.execute(
                f"SELECT data_json FROM posts WHERE {col} = 1 ORDER BY sort_ts DESC, id DESC"
            ).fetchall()
            return [self._decode_post_row(str(r[0]), default_feed=tab) for r in rows]
        if tab == LATER_TAB:
            rows = self._conn.execute(
                "SELECT data_json FROM posts WHERE later_ts > 0 ORDER BY later_ts DESC, id DESC"
            ).fetchall()
            return [self._decode_post_row(str(r[0])) for r in rows]
        if tab == READ_TAB:
            rows = self._conn.execute(
                "SELECT data_json FROM posts WHERE read_ts > 0 ORDER BY read_ts DESC, id DESC LIMIT ?",
                (MAX_READ_HISTORY,),
            ).fetchall()
            return [self._decode_post_row(str(r[0])) for r in rows]
        raise ValueError(f"unknown tab: {tab!r}")

    def load_post_by_id(self, post_id: str) -> Post | None:
        row = self._conn.execute(
            "SELECT data_json FROM posts WHERE id = ?", (post_id.strip(),)
        ).fetchone()
        if row is None:
            return None
        return self._decode_post_row(str(row[0]))

    def feed_count(self, tab: str) -> int:
        if tab in _FEED_COL:
            col = _FEED_COL[tab]
            return int(self._conn.execute(f"SELECT COUNT(*) FROM posts WHERE {col} = 1").fetchone()[0])
        if tab == LATER_TAB:
            return int(self._conn.execute("SELECT COUNT(*) FROM posts WHERE later_ts > 0").fetchone()[0])
        if tab == READ_TAB:
            cnt = int(self._conn.execute("SELECT COUNT(*) FROM posts WHERE read_ts > 0").fetchone()[0])
            return min(cnt, MAX_READ_HISTORY)
        raise ValueError(f"unknown tab: {tab!r}")

    def later_ids(self) -> set[str]:
        rows = self._conn.execute("SELECT id FROM posts WHERE later_ts > 0").fetchall()
        return {str(r[0]) for r in rows}

    def last_sync(self, feed: str) -> str:
        row = self._conn.execute(
            "SELECT value FROM meta WHERE key = ?", (f"last_sync:{feed}",)
        ).fetchone()
        return str(row[0]) if row else "never"

    def last_sync_epoch(self, feed: str) -> float:
        raw = self.last_sync(feed)
        if raw == "never":
            return 0.0
        s = raw[:-1] + "+00:00" if raw.endswith("Z") else raw
        try:
            dt = datetime.fromisoformat(s)
            if dt.tzinfo is None:
                dt = dt.replace(tzinfo=timezone.utc)
            return dt.timestamp()
        except ValueError:
            return 0.0

    def last_error(self, feed: str) -> str:
        row = self._conn.execute(
            "SELECT value FROM meta WHERE key = ?", (f"last_error:{feed}",)
        ).fetchone()
        return str(row[0]) if row else ""

    def last_error_epoch(self, feed: str) -> float:
        row = self._conn.execute(
            "SELECT value FROM meta WHERE key = ?", (f"last_error_ts:{feed}",)
        ).fetchone()
        if not row:
            return 0.0
        try:
            return float(row[0])
        except (TypeError, ValueError):
            return 0.0

    def record_sync_error(self, feed: str, message: str, *, now_ts: float | None = None) -> None:
        ts = time.time() if now_ts is None else now_ts
        iso_utc = datetime.fromtimestamp(ts, tz=timezone.utc).strftime("%Y-%m-%dT%H:%MZ")
        raw_clean = sanitize_text(message, allow_newlines=False).strip()
        if re.match(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}Z:\s", raw_clean):
            clean = raw_clean[:240]
        else:
            clean = f"{iso_utc}: {raw_clean}"[:240]
        with self._write_tx():
            self._conn.execute(
                "INSERT OR REPLACE INTO meta(key, value) VALUES (?, ?)",
                (f"last_error:{feed}", clean),
            )
            self._conn.execute(
                "INSERT OR REPLACE INTO meta(key, value) VALUES (?, ?)",
                (f"last_error_ts:{feed}", f"{ts:.3f}"),
            )

    def clear_sync_error(self, feed: str) -> None:
        with self._write_tx():
            self._conn.execute(
                "DELETE FROM meta WHERE key IN (?, ?)",
                (f"last_error:{feed}", f"last_error_ts:{feed}"),
            )

    def clear_sync_errors(self) -> None:
        with self._write_tx():
            self._conn.execute(
                "DELETE FROM meta WHERE key LIKE 'last_error:%' OR key LIKE 'last_error_ts:%'"
            )

    def is_feed_stale(self, feed: str, max_age_hours: float, *, now_ts: float | None = None) -> bool:
        now = time.time() if now_ts is None else now_ts
        last_ok = self.last_sync_epoch(feed)
        if last_ok <= 0.0 or (now - last_ok) >= max_age_hours * 3600.0:
            err_ts = self.last_error_epoch(feed)
            if err_ts > 0.0 and (now - err_ts) < ERROR_BACKOFF_SECONDS:
                return False
            return True
        return False

    def load_graphql_overrides(self) -> tuple[dict[str, str], dict[str, bool]]:
        q_row = self._conn.execute("SELECT value FROM meta WHERE key = 'query_ids'").fetchone()
        f_row = self._conn.execute("SELECT value FROM meta WHERE key = 'features'").fetchone()
        qids: dict[str, str] = {}
        feats: dict[str, bool] = {}
        if q_row:
            with contextlib.suppress(ValueError):
                raw_q = json.loads(str(q_row[0]))
                if isinstance(raw_q, dict):
                    qids = {
                        k: v.strip()
                        for k, v in raw_q.items()
                        if k in VALID_OPERATIONS and is_valid_query_id(v)
                    }
        if f_row:
            with contextlib.suppress(ValueError):
                raw_f = json.loads(str(f_row[0]))
                if isinstance(raw_f, dict):
                    feats = {
                        k: v
                        for k, v in raw_f.items()
                        if isinstance(k, str) and isinstance(v, bool)
                    }
        return qids, feats

    def save_graphql_overrides(self, query_ids: dict[str, str], features: dict[str, bool]) -> None:
        with self._write_tx():
            cur_q, cur_f = self.load_graphql_overrides()
            for op, qid in query_ids.items():
                if op in VALID_OPERATIONS and is_valid_query_id(qid):
                    cur_q[op] = qid.strip()
            for fk, fv in features.items():
                if isinstance(fk, str) and isinstance(fv, bool):
                    cur_f[fk] = fv
            if cur_q:
                self._conn.execute(
                    "INSERT OR REPLACE INTO meta(key, value) VALUES ('query_ids', ?)",
                    (json.dumps(cur_q, sort_keys=True),),
                )
            if cur_f:
                self._conn.execute(
                    "INSERT OR REPLACE INTO meta(key, value) VALUES ('features', ?)",
                    (json.dumps(cur_f, sort_keys=True),),
                )

    def clear_graphql_overrides(self) -> None:
        with self._write_tx():
            self._conn.execute("DELETE FROM meta WHERE key IN ('query_ids', 'features')")

    def ingest(
        self,
        feed: str,
        incoming: Iterable[Post],
        *,
        synced_at: str | None = None,
        record_sync_time: bool = True,
    ) -> tuple[int, list[Post]]:
        """Conflict-safe UPSERT preserving cross-feed flags, Later/Read timestamps, and hydrated data."""
        if feed not in _FEED_COL:
            raise ValueError(f"unknown feed: {feed!r}")
        col = _FEED_COL[feed]
        fy_bit = 1 if feed == "for_you" else 0
        fl_bit = 1 if feed == "following" else 0
        now_iso = synced_at or datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

        with self._write_tx():
            seen = self.load_seen()
            absorbed: set[str] = set()
            for (raw_json,) in self._conn.execute(
                "SELECT data_json FROM posts WHERE in_for_you = 1 OR in_following = 1"
            ).fetchall():
                p_cur = self._decode_post_row(str(raw_json), default_feed=feed)
                absorbed.update(p_cur.step_ids())

            added = 0
            newly_absorbed: set[str] = set()
            for post in incoming:
                if post.id in seen or post.id in absorbed:
                    continue
                row = self._conn.execute(
                    f"SELECT {col}, data_json FROM posts WHERE id = ?",
                    (post.id,),
                ).fetchone()
                if row is not None:
                    was_in_feed = int(row[0])
                    existing_post = self._decode_post_row(str(row[1]), default_feed=feed)
                    merged_post = merge_post_data(existing_post, post)
                    if not was_in_feed:
                        added += 1
                else:
                    post.feed = feed
                    merged_post = post
                    added += 1

                self._conn.execute(
                    """
                    INSERT INTO posts(id, sort_ts, in_for_you, in_following, read_ts, later_ts, data_json)
                    VALUES (?, ?, ?, ?, 0, 0, ?)
                    ON CONFLICT(id) DO UPDATE SET
                        sort_ts      = excluded.sort_ts,
                        in_for_you   = MAX(posts.in_for_you, excluded.in_for_you),
                        in_following = MAX(posts.in_following, excluded.in_following),
                        data_json    = excluded.data_json
                    """,
                    (
                        merged_post.id,
                        merged_post.sort_timestamp(),
                        fy_bit,
                        fl_bit,
                        merged_post.to_json(),
                    ),
                )
                for tid in merged_post.step_ids():
                    if tid != merged_post.id:
                        absorbed.add(tid)
                        newly_absorbed.add(tid)

            if newly_absorbed:
                self._conn.executemany(
                    "UPDATE posts SET in_for_you = 0, in_following = 0 WHERE id = ?",
                    [(sid,) for sid in newly_absorbed],
                )

            self._trim_unread_feed_unlocked(feed)
            self._gc_orphan_posts_unlocked()
            if record_sync_time:
                self._conn.execute(
                    "INSERT OR REPLACE INTO meta(key, value) VALUES (?, ?)",
                    (f"last_sync:{feed}", now_iso),
                )
                self._conn.execute(
                    "DELETE FROM meta WHERE key IN (?, ?)",
                    (f"last_error:{feed}", f"last_error_ts:{feed}"),
                )
            return added, self.load_feed(feed)

    def import_posts(
        self,
        target: str,
        incoming: Iterable[Post],
        *,
        now_ts: float | None = None,
    ) -> int:
        """Import normalized posts into `for_you`, `following`, or `later` without touching last_sync."""
        items = list(incoming)
        if not items:
            return 0
        if target in _FEED_COL:
            col = _FEED_COL[target]
            fy_bit = 1 if target == "for_you" else 0
            fl_bit = 1 if target == "following" else 0
            added = 0
            with self._write_tx():
                absorbed: set[str] = {
                    sid for p in items for sid in p.step_ids() if sid != p.id
                }
                for (raw_json,) in self._conn.execute(
                    "SELECT data_json FROM posts WHERE in_for_you = 1 OR in_following = 1"
                ).fetchall():
                    absorbed.update(self._decode_post_row(str(raw_json), default_feed=target).step_ids())

                newly_absorbed: set[str] = set()
                unseen_ids: set[str] = set()
                for post in items:
                    if post.id in absorbed:
                        continue
                    row = self._conn.execute(
                        f"SELECT {col}, data_json FROM posts WHERE id = ?",
                        (post.id,),
                    ).fetchone()
                    if row is not None:
                        was_in_feed = int(row[0])
                        merged_post = merge_post_data(
                            self._decode_post_row(str(row[1]), default_feed=target),
                            post,
                        )
                        if not was_in_feed:
                            added += 1
                    else:
                        post.feed = target
                        merged_post = post
                        added += 1

                    self._conn.execute(
                        """
                        INSERT INTO posts(id, sort_ts, in_for_you, in_following, read_ts, later_ts, data_json)
                        VALUES (?, ?, ?, ?, 0, 0, ?)
                        ON CONFLICT(id) DO UPDATE SET
                            sort_ts      = excluded.sort_ts,
                            in_for_you   = MAX(posts.in_for_you, excluded.in_for_you),
                            in_following = MAX(posts.in_following, excluded.in_following),
                            read_ts      = 0,
                            data_json    = excluded.data_json
                        """,
                        (
                            merged_post.id,
                            merged_post.sort_timestamp(),
                            fy_bit,
                            fl_bit,
                            merged_post.to_json(),
                        ),
                    )
                    unseen_ids.add(merged_post.id)
                    for tid in merged_post.step_ids():
                        if tid != merged_post.id:
                            absorbed.add(tid)
                            newly_absorbed.add(tid)
                            unseen_ids.add(tid)

                if newly_absorbed:
                    self._conn.executemany(
                        "UPDATE posts SET in_for_you = 0, in_following = 0 WHERE id = ?",
                        [(sid,) for sid in newly_absorbed],
                    )
                if unseen_ids:
                    self._conn.executemany(
                        "DELETE FROM seen WHERE id = ?",
                        [(sid,) for sid in unseen_ids],
                    )

                self._trim_unread_feed_unlocked(target)
                self._gc_orphan_posts_unlocked()
            return added
        if target != LATER_TAB:
            raise ValueError(f"import target must be for_you, following, or later, got {target!r}")

        ts_base = time.time() if now_ts is None else now_ts
        added = 0
        with self._write_tx():
            total = len(items)
            for idx, post in enumerate(items):
                lts = ts_base + (total - idx) * 1e-6
                row = self._conn.execute(
                    "SELECT later_ts, data_json FROM posts WHERE id = ?",
                    (post.id,),
                ).fetchone()
                if row is not None:
                    was_later = float(row[0]) > 0.0
                    merged_post = merge_post_data(self._decode_post_row(str(row[1])), post)
                    new_lts = float(row[0]) if was_later else lts
                    if not was_later:
                        added += 1
                    self._conn.execute(
                        "UPDATE posts SET sort_ts = ?, later_ts = ?, data_json = ? WHERE id = ?",
                        (merged_post.sort_timestamp(), new_lts, merged_post.to_json(), merged_post.id),
                    )
                else:
                    added += 1
                    self._conn.execute(
                        """
                        INSERT INTO posts(id, sort_ts, in_for_you, in_following, read_ts, later_ts, data_json)
                        VALUES (?, ?, 0, 0, 0, ?, ?)
                        """,
                        (post.id, post.sort_timestamp(), lts, post.to_json()),
                    )
        return added

    def mark_read(self, read_ids: Iterable[str], *, now_ts: float | None = None) -> int:
        """Record read IDs (+ stitched step IDs) in seen, stamp read_ts, and clear both unread feeds."""
        ordered_input = list(dict.fromkeys(pid.strip() for pid in read_ids if pid and pid.strip()))
        if not ordered_input:
            return 0

        base_ts = time.time() if now_ts is None else now_ts
        with self._write_tx():
            rows = self._select_by_ids(
                "SELECT id, sort_ts, in_for_you, in_following, data_json FROM posts WHERE id IN",
                ordered_input,
            )

            rows_sorted = sorted(rows, key=lambda r: (float(r[1]), str(r[0])))
            cleared_memberships = 0
            expanded_seen: list[str] = []
            expanded_set: set[str] = set()
            absorbed_child_ids: set[str] = set()
            direct_ids = {str(r[0]) for r in rows_sorted}

            for step, (pid_raw, _sort_ts, in_fy, in_fl, raw_json) in enumerate(rows_sorted):
                pid = str(pid_raw)
                rts = base_ts + step * 1e-6
                cleared_memberships += int(in_fy) + int(in_fl)
                self._conn.execute(
                    "UPDATE posts SET in_for_you = 0, in_following = 0, read_ts = ? WHERE id = ?",
                    (rts, pid),
                )
                if pid not in expanded_set:
                    expanded_set.add(pid)
                    expanded_seen.append(pid)
                post = self._decode_post_row(str(raw_json))
                for tid in post.step_ids():
                    if tid not in direct_ids:
                        absorbed_child_ids.add(tid)
                    if tid not in expanded_set:
                        expanded_set.add(tid)
                        expanded_seen.append(tid)

            if absorbed_child_ids:
                child_list = list(absorbed_child_ids)
                child_rows = self._select_by_ids(
                    "SELECT in_for_you, in_following FROM posts WHERE id IN",
                    child_list,
                )
                for c_fy, c_fl in child_rows:
                    cleared_memberships += int(c_fy) + int(c_fl)
                self._conn.executemany(
                    "UPDATE posts SET in_for_you = 0, in_following = 0 WHERE id = ?",
                    [(sid,) for sid in child_list],
                )

            for pid in ordered_input:
                if pid not in expanded_set:
                    expanded_set.add(pid)
                    expanded_seen.append(pid)

            self._conn.executemany(
                """
                INSERT INTO seen(id, seen_ts) VALUES (?, ?)
                ON CONFLICT(id) DO UPDATE SET seen_ts = excluded.seen_ts
                """,
                [(sid, base_ts + step * 1e-6) for step, sid in enumerate(expanded_seen)],
            )

            self._trim_seen_unlocked()
            self._gc_orphan_posts_unlocked()
            return cleared_memberships

    def toggle_later(
        self,
        post_id: str,
        *,
        post_fallback: Post | None = None,
        now_ts: float | None = None,
    ) -> bool:
        """Toggle `later_ts` on `post_id`. Returns True if now in Later, False if removed."""
        pid = post_id.strip()
        if not pid:
            raise ValueError("post_id cannot be empty")
        ts = time.time() if now_ts is None else now_ts

        with self._write_tx():
            row = self._conn.execute(
                "SELECT in_for_you, in_following, read_ts, later_ts, data_json FROM posts WHERE id = ?",
                (pid,),
            ).fetchone()
            if row is None:
                if post_fallback is None:
                    return False
                self._conn.execute(
                    """
                    INSERT INTO posts(id, sort_ts, in_for_you, in_following, read_ts, later_ts, data_json)
                    VALUES (?, ?, 0, 0, 0, ?, ?)
                    """,
                    (pid, post_fallback.sort_timestamp(), ts, post_fallback.to_json()),
                )
                return True

            in_fy, in_fl, read_ts, later_ts, raw_json = (
                int(row[0]),
                int(row[1]),
                float(row[2]),
                float(row[3]),
                str(row[4]),
            )
            if later_ts > 0.0:
                new_read_ts = read_ts if (read_ts > 0.0 or in_fy or in_fl) else ts
                self._conn.execute(
                    "UPDATE posts SET later_ts = 0, read_ts = ? WHERE id = ?",
                    (new_read_ts, pid),
                )
                self._gc_orphan_posts_unlocked()
                return False

            updated_json = raw_json
            sort_val: float | None = None
            if post_fallback is not None:
                merged = merge_post_data(self._decode_post_row(raw_json), post_fallback)
                updated_json = merged.to_json()
                sort_val = merged.sort_timestamp()
            if sort_val is not None:
                self._conn.execute(
                    "UPDATE posts SET later_ts = ?, sort_ts = ?, data_json = ? WHERE id = ?",
                    (ts, sort_val, updated_json, pid),
                )
            else:
                self._conn.execute(
                    "UPDATE posts SET later_ts = ? WHERE id = ?",
                    (ts, pid),
                )
            return True

    def remove_later(self, ids: Iterable[str], *, now_ts: float | None = None) -> int:
        """Explicitly remove `ids` from Later, stamping `read_ts` if needed so Read retains them."""
        targets = [pid.strip() for pid in ids if pid and pid.strip()]
        if not targets:
            return 0
        ts = time.time() if now_ts is None else now_ts
        removed = 0
        with self._write_tx():
            for step, pid in enumerate(targets):
                row = self._conn.execute(
                    "SELECT in_for_you, in_following, read_ts, later_ts FROM posts WHERE id = ?",
                    (pid,),
                ).fetchone()
                if row is None or float(row[3]) <= 0.0:
                    continue
                in_fy, in_fl, read_ts = int(row[0]), int(row[1]), float(row[2])
                new_read_ts = read_ts if (read_ts > 0.0 or in_fy or in_fl) else (ts + step * 1e-6)
                self._conn.execute(
                    "UPDATE posts SET later_ts = 0, read_ts = ? WHERE id = ?",
                    (new_read_ts, pid),
                )
                removed += 1
            if removed:
                self._gc_orphan_posts_unlocked()
        return removed

    def update_post_data(self, post: Post, *, prefer_incoming_hydrated: bool = False) -> None:
        """Merge hydrated thread/reply metadata into `posts.data_json` and clear absorbed unread step rows."""
        with self._write_tx():
            row = self._conn.execute(
                "SELECT data_json FROM posts WHERE id = ?", (post.id,)
            ).fetchone()
            if row is None:
                return
            merged = merge_post_data(
                self._decode_post_row(str(row[0])),
                post,
                prefer_incoming_hydrated=prefer_incoming_hydrated,
            )
            self._conn.execute(
                "UPDATE posts SET sort_ts = ?, data_json = ? WHERE id = ?",
                (merged.sort_timestamp(), merged.to_json(), post.id),
            )
            absorbed_steps = [sid for sid in merged.step_ids() if sid != post.id]
            if absorbed_steps:
                self._conn.executemany(
                    "UPDATE posts SET in_for_you = 0, in_following = 0 WHERE id = ?",
                    [(sid,) for sid in absorbed_steps],
                )
                seen_row = self._conn.execute(
                    "SELECT seen_ts FROM seen WHERE id = ?", (post.id,)
                ).fetchone()
                if seen_row is not None:
                    sts = float(seen_row[0])
                    self._conn.executemany(
                        "INSERT INTO seen(id, seen_ts) VALUES (?, ?) ON CONFLICT(id) DO NOTHING",
                        [(sid, sts) for sid in absorbed_steps],
                    )
                self._gc_orphan_posts_unlocked()

    def update_ocr_results(self, post_id: str, ocr_updates: dict[str, tuple[str, bool]]) -> bool:
        """Atomically merge OCR results onto matching media without clobbering flags or replies."""
        if not ocr_updates:
            return False
        with self._write_tx():
            row = self._conn.execute(
                "SELECT data_json FROM posts WHERE id = ?", (post_id.strip(),)
            ).fetchone()
            if row is None:
                return False
            cur = self._decode_post_row(str(row[0]))
            updated, changed = apply_ocr_map_to_post(cur, ocr_updates)
            if not changed:
                return False
            self._conn.execute(
                "UPDATE posts SET data_json = ? WHERE id = ?",
                (updated.to_json(), cur.id),
            )
            return True

    def posts_needing_ocr(self) -> list[Post]:
        """Return unread or Later posts that have image media not yet checked by OCR."""
        rows = self._conn.execute(
            "SELECT data_json FROM posts WHERE in_for_you = 1 OR in_following = 1 OR later_ts > 0 ORDER BY sort_ts DESC"
        ).fetchall()
        out: list[Post] = []
        for (raw_json,) in rows:
            p = self._decode_post_row(str(raw_json))
            if any(
                m.ocr_source_url() and not m.alt_text and not m.ocr_checked and not m.ocr_text
                for m in p.all_media_items()
            ):
                out.append(p)
        return out


# ---------------------------------------------------------------------------
# Dates, Unicode terminal cell width, URL extraction, & Markdown triage
# ---------------------------------------------------------------------------

def format_local_time(ts: str) -> str:
    s = (ts or "").strip()
    if not s:
        return "unknown time"
    if s.endswith("Z"):
        s = s[:-1] + "+00:00"
    try:
        dt = datetime.fromisoformat(s)
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return dt.astimezone().strftime("%Y-%m-%d %H:%M")
    except ValueError:
        return ts


def format_short_date_epoch(ts_epoch: float) -> str:
    if not ts_epoch or ts_epoch <= 0.0:
        return ""
    try:
        return datetime.fromtimestamp(ts_epoch, tz=timezone.utc).astimezone().strftime("%b %d")
    except (OSError, OverflowError, ValueError):
        return ""


def date_bucket_label(ts_epoch: float, *, today: date | None = None) -> str:
    if not ts_epoch or ts_epoch <= 0.0:
        return "Unknown date"
    try:
        post_dt = datetime.fromtimestamp(ts_epoch, tz=timezone.utc).astimezone()
    except (OSError, OverflowError, ValueError):
        return "Unknown date"

    ref = today if today is not None else date.today()
    days = (ref - post_dt.date()).days
    if days <= 0:
        return "Today"
    if days == 1:
        return "Yesterday"
    if days <= 6:
        return f"{post_dt.strftime('%A, %b')} {post_dt.day}"
    if days <= 13:
        return "Last week"
    if days <= 20:
        return "2 weeks ago"
    if days <= 27:
        return "3 weeks ago"
    return post_dt.strftime("%B %Y")


def _normalize_newlines(text: str) -> str:
    return (
        text.replace("\r\n", "\n")
        .replace("\r", "\n")
        .replace("\u2028", "\n")
        .replace("\u2029", "\n\n")
        .replace("\x85", "\n")
        .replace("\t", "    ")
    )


def _char_width(ch: str) -> int:
    cat = unicodedata.category(ch)
    if cat in ("Cc", "Cs", "Mn", "Me", "Cf"):
        return 0
    if unicodedata.east_asian_width(ch) in ("W", "F"):
        return 2
    return 1


def cell_width(text: str) -> int:
    return sum(_char_width(ch) for ch in text)


def trim_to_cells(text: str, max_cells: int) -> str:
    if max_cells <= 0:
        return ""
    used = 0
    out: list[str] = []
    for ch in text:
        w = _char_width(ch)
        if used + w > max_cells:
            break
        out.append(ch)
        used += w
    return "".join(out)


def _split_wide_line(text: str, width: int, cont_indent: str = "") -> list[str]:
    if cell_width(text) <= width:
        return [text]
    res: list[str] = []
    cur = text
    indent = ""
    while cur:
        budget = max(4, width - cell_width(indent))
        if cell_width(cur) <= budget:
            res.append(indent + cur)
            break
        used = 0
        cut = 0
        last_space = -1
        for i, ch in enumerate(cur):
            w = _char_width(ch)
            if used + w > budget:
                break
            used += w
            cut = i + 1
            if ch == " ":
                last_space = i
        if cut == 0:
            cut = 1
            while cut < len(cur) and _char_width(cur[cut]) == 0:
                cut += 1
        elif last_space > 0 and last_space >= cut // 2:
            cut = last_space
        chunk = cur[:cut].rstrip()
        res.append(indent + chunk)
        cur = cur[cut:].lstrip()
        indent = cont_indent
    return res or [""]


def wrap_prose_lines(text: str, width: int) -> list[str]:
    width = max(20, width)
    out: list[str] = []
    raw_lines = _normalize_newlines(text).split("\n")
    for line in raw_lines:
        stripped = line.strip()
        if not stripped:
            if out and out[-1] != "":
                out.append("")
            continue
        prefix = ""
        body = stripped
        if stripped.startswith(("- ", "* ", "• ")):
            prefix = "- "
            body = stripped[2:].strip()
        else:
            idx = 0
            while idx < len(stripped) and stripped[idx].isdigit():
                idx += 1
            if idx > 0 and idx + 1 < len(stripped) and stripped[idx] in (".", ")") and stripped[idx + 1] == " ":
                prefix = stripped[: idx + 2]
                body = stripped[idx + 2 :].strip()

        if prefix:
            wrapped = textwrap.wrap(
                body,
                width=max(16, width - len(prefix)),
                break_long_words=True,
                break_on_hyphens=False,
            ) or [""]
            indent = " " * len(prefix)
            out.extend(_split_wide_line(prefix + wrapped[0], width, cont_indent=indent))
            for cont in wrapped[1:]:
                out.extend(_split_wide_line(indent + cont, width, cont_indent=indent))
        else:
            wrapped = textwrap.wrap(
                stripped,
                width=width,
                break_long_words=True,
                break_on_hyphens=False,
            ) or [""]
            for wln in wrapped:
                out.extend(_split_wide_line(wln, width))
    while out and out[-1] == "":
        out.pop()
    return out


def is_safe_https_url(url: str) -> bool:
    if not url:
        return False
    parsed = urllib.parse.urlsplit(url.strip())
    return parsed.scheme == "https" and bool(parsed.netloc)


_HTTPS_URL_RE = re.compile(r"https://[^\s<>\"'`]+")


def _clean_extracted_url(raw_url: str) -> str:
    u = raw_url.strip()
    while u and u[-1] in ".,;:!?'\"`]>":
        u = u[:-1]
    while u.endswith(")") and u.count(")") > u.count("("):
        u = u[:-1]
    return u


def _collect_quote_urls(out: list[tuple[str, str]], seen: set[str], qp: QuotePost | None, prefix: str = "quote") -> None:
    if qp is None:
        return
    if qp.url:
        u = _clean_extracted_url(qp.url)
        if is_safe_https_url(u) and u not in seen:
            seen.add(u)
            out.append((prefix, u))
    for m in _HTTPS_URL_RE.finditer(qp.text):
        u = _clean_extracted_url(m.group(0))
        if is_safe_https_url(u) and u not in seen:
            seen.add(u)
            out.append((f"{prefix} link", u))
    for qm in qp.media:
        u = _clean_extracted_url(qm.url)
        if is_safe_https_url(u) and u not in seen:
            seen.add(u)
            out.append((f"{prefix} {qm.kind}", u))
    if qp.quote is not None:
        _collect_quote_urls(out, seen, qp.quote, prefix=f"nested {prefix}")


def extract_item_urls(item: Post | QuotePost | ThreadStep) -> list[tuple[str, str]]:
    """Extract deduplicated `(label, https_url)` targets from a Post, ThreadStep, or QuotePost."""
    out: list[tuple[str, str]] = []
    seen: set[str] = set()

    def _add(label: str, raw: str) -> None:
        u = _clean_extracted_url(raw)
        if is_safe_https_url(u) and u not in seen:
            seen.add(u)
            out.append((label, u))

    if item.url:
        _add("post", item.url)

    prose = item.full_body_text(include_thread=True) if isinstance(item, Post) else item.text
    for m in _HTTPS_URL_RE.finditer(prose):
        _add("link", m.group(0))

    _collect_quote_urls(out, seen, item.quote, prefix="quote")

    if isinstance(item, Post):
        for st in item.thread_steps:
            if st.url:
                _add("step", st.url)
            _collect_quote_urls(out, seen, st.quote, prefix="step quote")
            for sm in st.media:
                _add(sm.kind, sm.url)

    for med in item.media:
        _add(med.kind, med.url)

    return out


_MD_HEAD_RE = re.compile(r"#{1,6}(\s|$)")
_MD_RULE_RE = re.compile(r"\s*(?:-{3,}|={3,}|(?:\*\s*){3,}|(?:_\s*){3,}|(?:-\s*){3,})\s*")


def _escape_md_body_line(s: str) -> str:
    lead = s.lstrip()
    if _MD_HEAD_RE.match(lead) or lead.startswith((">", "```", "~~~", "<")) or _MD_RULE_RE.fullmatch(s):
        return "\\" + lead
    return s


def _escape_md_quote_line(s: str) -> str:
    lead = s.lstrip()
    if _MD_HEAD_RE.match(lead) or lead.startswith(("```", "~~~", "<")) or _MD_RULE_RE.fullmatch(s):
        return "\\" + lead
    return s


def _append_quoted_media_markdown(lines: list[str], media: tuple[MediaItem, ...], depth: int = 1) -> None:
    q_pfx = "> " * max(1, depth)
    for item in media:
        lines.append(f"{q_pfx}- {item.label()} {item.url}")
        if item.alt_text:
            for aln in _normalize_newlines(item.alt_text).split("\n"):
                s = _escape_md_quote_line(aln.rstrip()) if aln.strip() else ""
                if s:
                    lines.append(f"{q_pfx}  Alt: {s}")
        if item.ocr_text:
            for oln in _normalize_newlines(item.ocr_text).split("\n"):
                s = _escape_md_quote_line(oln.rstrip()) if oln.strip() else ""
                if s:
                    lines.append(f"{q_pfx}  OCR: {s}")


def _append_quote_markdown(lines: list[str], qp: QuotePost, *, depth: int = 1) -> None:
    q_pfx = "> " * max(1, depth)
    q_handle = f"(@{qp.author_handle})" if qp.author_handle else ""
    q_time = format_local_time(qp.created_at) if qp.created_at else ""
    q_head = " ".join(p for p in (qp.author_name, q_handle) if p)
    if q_time:
        q_head = f"{q_head} · {q_time}"
    lines.append(f"{q_pfx}{_escape_md_quote_line(q_head)}")
    if qp.text:
        for qln in _normalize_newlines(qp.text).split("\n"):
            s = _escape_md_quote_line(qln.rstrip()) if qln.strip() else ""
            lines.append(f"{q_pfx}{s}" if s else q_pfx.rstrip())
    _append_quoted_media_markdown(lines, qp.media, depth=depth)
    if qp.quote is not None and depth < 2:
        lines.append(q_pfx.rstrip())
        _append_quote_markdown(lines, qp.quote, depth=depth + 1)


def format_post_markdown(
    post: Post,
    *,
    include_thread: bool = True,
    include_comments: bool = True,
) -> str:
    """Render a Post as plain Markdown (flush-left main post, `>` quotes/parents, `- ` replies)."""
    lines: list[str] = []
    handle_part = f"(@{post.author_handle})" if post.author_handle else ""
    who = " ".join(p for p in (post.author_name, handle_part) if p) or "unknown"
    lines.append(_escape_md_body_line(f"{who} · {format_local_time(post.created_at)}"))
    if post.url:
        lines.append(post.url)
    if post.reposted_by_handle:
        rb = (
            f"{post.reposted_by_name} (@{post.reposted_by_handle})"
            if post.reposted_by_name
            else f"@{post.reposted_by_handle}"
        )
        rt = f" · {format_local_time(post.reposted_at)}" if post.reposted_at else ""
        lines.append(f"Reposted by {rb}{rt}")
    if post.reply_to_handle and not post.parent_posts:
        lines.append(f"Replying to @{post.reply_to_handle}")

    if post.parent_posts:
        total_parents = len(post.parent_posts)
        for p_idx, parent in enumerate(post.parent_posts):
            lines.append("")
            p_handle = f"(@{parent.author_handle})" if parent.author_handle else ""
            p_time = format_local_time(parent.created_at) if parent.created_at else ""
            p_head = " ".join(x for x in (parent.author_name, p_handle) if x)
            if p_time:
                p_head = f"{p_head} · {p_time}"
            prefix = "Earlier · " if total_parents > 1 and p_idx < total_parents - 1 else "Replying to "
            lines.append(f"> {prefix}{_escape_md_quote_line(p_head)}")
            if parent.text:
                for pln in _normalize_newlines(parent.text).split("\n"):
                    s = _escape_md_quote_line(pln.rstrip()) if pln.strip() else ""
                    lines.append(f"> {s}" if s else ">")
            _append_quoted_media_markdown(lines, parent.media, depth=1)
            if parent.quote is not None:
                lines.append(">")
                _append_quote_markdown(lines, parent.quote, depth=2)

    if post.text.strip():
        lines.append("")
        for ln in _normalize_newlines(post.text.strip()).split("\n"):
            s = ln.rstrip()
            if s.lstrip().startswith("• "):
                s = "- " + s.lstrip()[2:]
            elif s:
                s = _escape_md_body_line(s)
            lines.append(s)

    if post.quote is not None:
        lines.append("")
        _append_quote_markdown(lines, post.quote, depth=1)

    root_media = post.root_media()
    if root_media:
        lines.append("")
        for idx_m, item in enumerate(root_media):
            if idx_m > 0 and (root_media[idx_m - 1].alt_text or root_media[idx_m - 1].ocr_text):
                lines.append("")
            lines.append(f"- {item.label()} {item.url}")
            if item.alt_text:
                lines.append("")
                lines.append("> Alt:")
                for aln in _normalize_newlines(item.alt_text).split("\n"):
                    s = _escape_md_quote_line(aln.rstrip()) if aln.strip() else ""
                    lines.append(f"> {s}" if s else ">")
            if item.ocr_text:
                lines.append("")
                lines.append("> OCR:")
                for oln in _normalize_newlines(item.ocr_text).split("\n"):
                    s = _escape_md_quote_line(oln.rstrip()) if oln.strip() else ""
                    lines.append(f"> {s}" if s else ">")

    if include_thread and post.thread_steps:
        total_parts = len(post.thread_steps) + 1
        for step_num, st in enumerate(post.thread_steps, start=2):
            lines.append("")
            lines.append(f"· {step_num}/{total_parts} ·" + (f" {st.url}" if st.url else ""))
            if st.text:
                for sln in _normalize_newlines(st.text).split("\n"):
                    lines.append(_escape_md_body_line(sln.rstrip()) if sln.strip() else "")
            if st.quote is not None:
                lines.append("")
                _append_quote_markdown(lines, st.quote, depth=1)
            for sm in st.media:
                lines.append(f"- {sm.label()} {sm.url}")
                if sm.alt_text:
                    for aln in _normalize_newlines(sm.alt_text).split("\n"):
                        s = _escape_md_quote_line(aln.rstrip()) if aln.strip() else ""
                        if s:
                            lines.append(f"> Alt: {s}")
                if sm.ocr_text:
                    for oln in _normalize_newlines(sm.ocr_text).split("\n"):
                        s = _escape_md_quote_line(oln.rstrip()) if oln.strip() else ""
                        if s:
                            lines.append(f"> OCR: {s}")

    if include_comments and post.comments:
        lines.append("")
        lines.append(f"Replies ({len(post.comments)}):")
        lines.append("")
        for comment in post.comments:
            lvl = min(max(0, comment.depth), 3)
            bullet = ("  " * lvl) + "- "
            body_indent = "  " * (lvl + 1)
            c_handle = f"(@{comment.author_handle})" if comment.author_handle else ""
            c_time = format_local_time(comment.created_at) if comment.created_at else ""
            c_head = " ".join(x for x in (comment.author_name, c_handle) if x)
            if c_time:
                c_head = f"{c_head} · {c_time}"
            lines.append(f"{bullet}{_escape_md_body_line(c_head)}")
            if comment.text:
                for cln in _normalize_newlines(comment.text).split("\n"):
                    s = _escape_md_body_line(cln.rstrip()) if cln.strip() else ""
                    lines.append(f"{body_indent}{s}" if s else "")
            for m in comment.media:
                lines.append(f"{body_indent}- {m.label()} {m.url}")
                if m.alt_text:
                    for aln in _normalize_newlines(m.alt_text).split("\n"):
                        s = _escape_md_body_line(aln.rstrip()) if aln.strip() else ""
                        if s:
                            lines.append(f"{body_indent}  Alt: {s}")
                if m.ocr_text:
                    for oln in _normalize_newlines(m.ocr_text).split("\n"):
                        s = _escape_md_body_line(oln.rstrip()) if oln.strip() else ""
                        if s:
                            lines.append(f"{body_indent}  OCR: {s}")
            if comment.quote is not None:
                q_lines: list[str] = []
                _append_quote_markdown(q_lines, comment.quote, depth=1)
                for qln in q_lines:
                    lines.append(f"{body_indent}{qln}" if qln else "")

    lines.append("")
    lines.append("---")
    return "\n".join(lines).rstrip() + "\n"


def materialize_conversation_card_as_post(
    focal: Post,
    *,
    ancestor_idx: int | None = None,
    step_idx: int | None = None,
    comment_idx: int | None = None,
) -> Post:
    """Materialize a focused Conversation View card (ancestor, thread step, or reply branch)."""
    if ancestor_idx is not None:
        anc = focal.parent_posts[ancestor_idx]
        anc_id = anc.id or f"{focal.id}-anc-{ancestor_idx}"
        anc_url = anc.url or (
            f"https://x.com/{anc.author_handle}/status/{anc.id}"
            if (anc.author_handle and anc.id and anc.id.isdigit())
            else (f"https://x.com/i/status/{anc.id}" if (anc.id and anc.id.isdigit()) else "")
        )
        return Post(
            id=anc_id,
            author_name=anc.author_name or anc.author_handle or "unknown",
            author_handle=anc.author_handle,
            created_at=anc.created_at,
            text=anc.text,
            url=anc_url,
            feed=focal.feed,
            media=list(anc.media),
            quote=anc.quote,
            parent_posts=list(focal.parent_posts[:ancestor_idx]),
        )

    if step_idx is not None:
        st = focal.thread_steps[step_idx]
        prior_steps = focal.thread_steps[:step_idx]
        prior_quotes = [
            QuotePost(
                author_name=focal.author_name,
                author_handle=focal.author_handle,
                created_at=focal.created_at,
                text=focal.text,
                url=focal.url,
                media=tuple(focal.root_media()),
                id=focal.id,
                quote=focal.quote,
            ),
            *(
                QuotePost(
                    author_name=focal.author_name,
                    author_handle=focal.author_handle,
                    created_at=ps.created_at or focal.created_at,
                    text=ps.text,
                    url=ps.url,
                    media=ps.media,
                    id=ps.id,
                    quote=ps.quote,
                )
                for ps in prior_steps
            ),
        ]
        st_url = st.url or (
            f"https://x.com/{focal.author_handle}/status/{st.id}"
            if (focal.author_handle and st.id and st.id.isdigit())
            else (f"https://x.com/i/status/{st.id}" if (st.id and st.id.isdigit()) else focal.url)
        )
        return Post(
            id=st.id or f"{focal.id}-step-{step_idx + 2}",
            author_name=focal.author_name,
            author_handle=focal.author_handle,
            created_at=st.created_at or focal.created_at,
            text=st.text,
            url=st_url,
            feed=focal.feed,
            media=list(st.media),
            quote=st.quote,
            parent_posts=[*focal.parent_posts, *prior_quotes],
        )

    if comment_idx is None:
        return focal

    target = focal.comments[comment_idx]
    by_id = {c.id: c for c in focal.comments if c.id}

    chain_rev: list[QuotePost] = []
    if target.reply_to_id and target.reply_to_id in by_id:
        seen_up = {target.id} if target.id else set()
        cur_id = target.reply_to_id
        while cur_id and cur_id in by_id and cur_id not in seen_up:
            seen_up.add(cur_id)
            anc_c = by_id[cur_id]
            chain_rev.append(anc_c)
            cur_id = anc_c.reply_to_id
    elif target.depth > 0:
        need_depth = target.depth - 1
        for back_idx in range(comment_idx - 1, -1, -1):
            cand = focal.comments[back_idx]
            if cand.depth == need_depth:
                chain_rev.append(cand)
                need_depth -= 1
                if need_depth < 0:
                    break

    focal_thread_media = list(focal.root_media())
    seen_fm = {(m.kind, m.image_url or m.url) for m in focal_thread_media}
    for st in focal.thread_steps:
        for sm in st.media:
            key = (sm.kind, sm.image_url or sm.url)
            if key not in seen_fm:
                seen_fm.add(key)
                focal_thread_media.append(sm)
    focal_quote = QuotePost(
        author_name=focal.author_name,
        author_handle=focal.author_handle,
        created_at=focal.created_at,
        text=focal.full_body_text(include_thread=True),
        url=focal.url,
        media=tuple(focal_thread_media),
        id=focal.id,
        quote=focal.quote,
    )
    parents = [*focal.parent_posts, focal_quote, *reversed(chain_rev)]

    descendants: list[QuotePost] = []
    base_depth = target.depth + 1
    if target.id:
        subtree_ids = {target.id}
        for nxt in focal.comments[comment_idx + 1 :]:
            if nxt.reply_to_id and nxt.reply_to_id in subtree_ids:
                if nxt.id:
                    subtree_ids.add(nxt.id)
                descendants.append(
                    QuotePost(
                        author_name=nxt.author_name,
                        author_handle=nxt.author_handle,
                        created_at=nxt.created_at,
                        text=nxt.text,
                        url=nxt.url,
                        media=nxt.media,
                        id=nxt.id,
                        reply_to_id=nxt.reply_to_id,
                        depth=max(0, nxt.depth - base_depth),
                        quote=nxt.quote,
                        quoted_status_id=nxt.quoted_status_id,
                    )
                )
    else:
        for nxt in focal.comments[comment_idx + 1 :]:
            if nxt.depth <= target.depth:
                break
            descendants.append(
                QuotePost(
                    author_name=nxt.author_name,
                    author_handle=nxt.author_handle,
                    created_at=nxt.created_at,
                    text=nxt.text,
                    url=nxt.url,
                    media=nxt.media,
                    id=nxt.id,
                    reply_to_id=nxt.reply_to_id,
                    depth=max(0, nxt.depth - base_depth),
                    quote=nxt.quote,
                    quoted_status_id=nxt.quoted_status_id,
                )
            )

    t_id = target.id or f"{focal.id}-reply-{comment_idx}"
    t_url = target.url or (
        f"https://x.com/{target.author_handle}/status/{target.id}"
        if (target.author_handle and target.id and target.id.isdigit())
        else (f"https://x.com/i/status/{target.id}" if (target.id and target.id.isdigit()) else "")
    )
    return Post(
        id=t_id,
        author_name=target.author_name or target.author_handle or "unknown",
        author_handle=target.author_handle,
        created_at=target.created_at,
        text=target.text,
        url=t_url,
        feed=focal.feed,
        media=list(target.media),
        quote=target.quote,
        parent_posts=parents,
        comments=descendants,
        has_replies=bool(descendants),
    )


_SKIP_DIRS = frozenset(
    {"node_modules", "__pycache__", "venv", ".venv", "target", "build", "dist", "vendor"}
)
_YAML_KEY_RE = re.compile(r'^(?:"[^"]+"|\x27[^\x27]+\x27|[^\s#\-][^:]*):(\s|$)')
_LEADING_H1_RE = re.compile(r"^#\s+\S")
_STEP_URL_LINE_RE = re.compile(r"^· \d+/\d+ · (\S+)$")


@dataclass(frozen=True)
class SaveResult:
    path: Path
    created: bool
    duplicate: bool


def _safe_mtime_ns(path: Path) -> int:
    try:
        return path.stat().st_mtime_ns
    except OSError:
        return 0


def _is_safe_note_file(entry: Path, root: Path) -> bool:
    try:
        resolved = entry.resolve(strict=True)
        if not resolved.is_file():
            return False
        resolved.relative_to(root)
        return True
    except (OSError, ValueError):
        return False


def list_markdown_files(notes_dir: Path, *, max_depth: int = 4, max_dirs: int = 500) -> list[str]:
    """Return relative .md paths inside notes_dir (up to `max_depth`), most recently modified first."""
    if not notes_dir.exists() or not notes_dir.is_dir():
        return []
    root = notes_dir.resolve()
    found: list[tuple[str, int]] = []
    visited_dirs = 0

    try:
        for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
            visited_dirs += 1
            if visited_dirs > max_dirs:
                break
            cur = Path(dirpath)
            rel_dir = cur.relative_to(root)
            depth = 0 if rel_dir == Path(".") else len(rel_dir.parts)

            if depth >= max_depth:
                dirnames[:] = []
            else:
                dirnames[:] = sorted(
                    d
                    for d in dirnames
                    if not d.startswith(".") and d not in _SKIP_DIRS and not (cur / d).is_symlink()
                )

            for fn in filenames:
                if fn.startswith(".") or not fn.lower().endswith(".md"):
                    continue
                full = cur / fn
                if not _is_safe_note_file(full, root):
                    continue
                rel = (rel_dir / fn).as_posix() if depth > 0 else fn
                found.append((rel, _safe_mtime_ns(full)))
    except OSError:
        return []

    found.sort(key=lambda item: (-item[1], item[0].lower()))
    return [name for name, _ in found]


def _subseq_span(path_low: str, query_compact: str) -> int | None:
    if not query_compact or len(query_compact) > len(path_low):
        return None
    pos = -1
    first = -1
    for ch in query_compact:
        pos = path_low.find(ch, pos + 1)
        if pos == -1:
            return None
        if first == -1:
            first = pos
    return pos - first


def _strip_md_ext(path_str: str) -> str:
    return path_str[:-3] if path_str.lower().endswith(".md") else path_str


def filter_markdown_files(files: list[str], query: str) -> list[str]:
    raw_q = query.strip().lower()
    if not raw_q:
        return list(files)
    q = _strip_md_ext(raw_q).strip() or raw_q
    tokens = q.split()
    q_compact = "".join(tokens)

    ranked: list[tuple[int, int, int, int, str]] = []
    for idx, fn in enumerate(files):
        stem_path = _strip_md_ext(fn.lower())
        base = stem_path.rsplit("/", 1)[-1]
        if stem_path.startswith(q):
            ranked.append((0, 0, 0, idx, fn))
        elif base.startswith(q):
            ranked.append((1, 0, 0, idx, fn))
        elif q in base:
            ranked.append((2, 0, 0, idx, fn))
        elif q in stem_path or (len(tokens) > 1 and all(t in stem_path for t in tokens)):
            ranked.append((3, 0, 0, idx, fn))
        else:
            span = _subseq_span(stem_path, q_compact)
            if span is not None:
                ranked.append((4, span, len(stem_path), idx, fn))

    ranked.sort(key=lambda item: (item[0], item[1], item[2], item[3]))
    return [item[4] for item in ranked]


def ghost_completion(query: str, matches: list[str]) -> str:
    if not query or not matches:
        return ""
    top = matches[0]
    if top.lower().startswith(query.lower()):
        return top[len(query) :]
    return ""


def normalize_target_filename(raw_name: str) -> str:
    name = raw_name.strip()
    if not name:
        raise ValueError("filename cannot be empty")
    if name.startswith("/") or name.startswith("~") or "\x00" in name:
        raise ValueError("use a filename inside the notes folder, not an absolute path")
    parts = Path(name).parts
    if any(p in ("", ".", "..") for p in parts):
        raise ValueError("filename cannot contain '..' or '.' segments")
    if any(p.startswith(".") for p in parts):
        raise ValueError("filename cannot be hidden (leading dot)")
    if not name.lower().endswith(".md"):
        name += ".md"
    return name


def resolve_safe_target(notes_dir: Path, raw_name: str) -> Path:
    norm = normalize_target_filename(raw_name)
    root = notes_dir.resolve()
    target = (root / norm).resolve()
    try:
        target.relative_to(root)
    except ValueError as exc:
        raise ValueError("target path escapes notes directory") from exc
    return target


def _dominant_eol(raw_lines: list[str]) -> str:
    crlf = sum(1 for ln in raw_lines if ln.endswith("\r\n"))
    lf = sum(1 for ln in raw_lines if ln.endswith("\n") and not ln.endswith("\r\n"))
    return "\r\n" if crlf > lf else "\n"


def _find_frontmatter_end(lines: list[str]) -> int:
    if not lines or lines[0].strip() != "---":
        return 0
    saw_kv = False
    for idx in range(1, len(lines)):
        raw = lines[idx]
        stripped = raw.strip()
        if stripped in ("---", "..."):
            return (idx + 1) if saw_kv else 0
        if not stripped or stripped.startswith("#"):
            continue
        if _YAML_KEY_RE.match(raw):
            saw_kv = True
            continue
        if raw[0] in (" ", "\t") or stripped.startswith("- "):
            continue
        return 0
    return 0


def _find_top_insert_line(plain_lines: list[str]) -> int:
    idx = _find_frontmatter_end(plain_lines)
    probe = idx
    while probe < len(plain_lines) and not plain_lines[probe].strip():
        probe += 1
    if probe < len(plain_lines) and _LEADING_H1_RE.match(plain_lines[probe]):
        return probe + 1
    return idx


def save_post_to_markdown(
    post: Post,
    notes_dir: Path,
    raw_name: str,
    *,
    include_thread: bool = True,
    include_comments: bool = True,
    position: str = "top",
) -> SaveResult:
    """Atomically save `post` to a `.md` note without mutating existing blocks in place."""
    target = resolve_safe_target(notes_dir, raw_name)
    rendered = format_post_markdown(
        post,
        include_thread=include_thread,
        include_comments=include_comments,
    )

    existed = target.exists()
    has_bom = False
    raw_text = ""
    eol = "\n"
    if existed:
        raw_text = target.read_bytes().decode("utf-8")
        if raw_text.startswith("\ufeff"):
            has_bom = True
            raw_text = raw_text[1:]
        raw_lines = raw_text.splitlines(keepends=True)
        eol = _dominant_eol(raw_lines)
        plain_lines = [ln.rstrip("\r\n") for ln in raw_lines]
        if post.url and any(
            ln == post.url or ((m := _STEP_URL_LINE_RE.match(ln)) is not None and m.group(1) == post.url)
            for ln in plain_lines
        ):
            return SaveResult(path=target, created=False, duplicate=True)

    rendered_eol = (rendered.rstrip("\n") + "\n").replace("\n", eol)
    if not raw_text or not raw_text.strip():
        new_text = rendered_eol
    elif position == "bottom":
        base = raw_text.rstrip("\r\n")
        new_text = base + eol + eol + rendered_eol
    else:
        raw_lines = raw_text.splitlines(keepends=True)
        plain_lines = [ln.rstrip("\r\n") for ln in raw_lines]
        top_idx = _find_top_insert_line(plain_lines)
        if top_idx > 0:
            header_block = "".join(raw_lines[:top_idx]).rstrip("\r\n")
            rest_lines = raw_lines[top_idx:]
            idx_first = 0
            while idx_first < len(rest_lines) and not rest_lines[idx_first].strip("\r\n"):
                idx_first += 1
            rest = "".join(rest_lines[idx_first:]).rstrip("\r\n")
            if rest:
                new_text = header_block + eol + eol + rendered_eol + eol + rest + eol
            else:
                new_text = header_block + eol + eol + rendered_eol
        else:
            idx_first = 0
            while idx_first < len(raw_lines) and not raw_lines[idx_first].strip("\r\n"):
                idx_first += 1
            rest = "".join(raw_lines[idx_first:]).rstrip("\r\n")
            new_text = rendered_eol + eol + rest + eol

    if has_bom:
        new_text = "\ufeff" + new_text
    atomic_write(target, new_text)
    return SaveResult(path=target, created=not existed, duplicate=False)


# ---------------------------------------------------------------------------
# Two-Level Curses Reader (Feed View + Conversation View) & State Controller
# ---------------------------------------------------------------------------

class _OfflineClient:
    """Unauthenticated fallback so `xskim --no-sync` works even without auth.toml."""

    def __init__(self, reason: str) -> None:
        self._reason = reason

    def fetch(self, feed: str, seen_ids: set[str], limit: int = 200) -> list[Post]:
        raise AdapterError(self._reason)

    def fetch_thread(self, post: Post) -> ThreadContext:
        raise AdapterError(self._reason)


@dataclass(frozen=True)
class RenderLine:
    card_idx: int  # -1 for date banners and inter-card dividers
    kind: str      # "date_banner", "divider", "banner", "header", "body", "part_sep", "quote", "media", "meta_note", "conn", "blank"
    text: str
    meta: str = ""
    badge: str = ""
    dim: bool = False
    prefix: str = ""


@dataclass(frozen=True)
class CardSpan:
    card_idx: int
    card_id: str
    start_row: int
    end_row: int  # inclusive


@dataclass(frozen=True)
class ConversationCard:
    role: str  # "ancestor", "focal", "step", "reply"
    card_id: str
    item: Post | ThreadStep | QuotePost
    ancestor_idx: int | None = None
    step_idx: int | None = None
    comment_idx: int | None = None
    connect_from_prev: bool = False
    connect_to_next: bool = False


def find_highlight_spans(text: str, terms: list[str]) -> list[tuple[int, int]]:
    """Case-insensitive (Unicode regex IGNORECASE) highlight spans safe across case-folding."""
    if not text or not terms:
        return []
    spans: list[tuple[int, int]] = []
    for term in terms:
        if not term:
            continue
        for m in re.finditer(re.escape(term), text, flags=re.IGNORECASE):
            if m.start() < m.end():
                spans.append((m.start(), m.end()))
    if not spans:
        return []
    spans.sort()
    merged: list[tuple[int, int]] = []
    for s, e in spans:
        if merged and s <= merged[-1][1]:
            merged[-1] = (merged[-1][0], max(merged[-1][1], e))
        else:
            merged.append((s, e))
    return merged


def summarize_media_line(media: Iterable[MediaItem]) -> str:
    """Summarize attached media compactly on one line without repeating 55-char wrapper URLs."""
    items = list(media)
    if not items:
        return ""
    counts: dict[str, int] = {}
    videos: list[str] = []
    for m in items:
        if m.kind == "video":
            videos.append(f"video {m.duration}" if m.duration else "video")
        else:
            counts[m.kind] = counts.get(m.kind, 0) + 1
    parts: list[str] = []
    if counts.get("image"):
        n = counts.pop("image")
        parts.append("image" if n == 1 else f"{n} images")
    parts.extend(videos)
    if counts.get("gif"):
        n = counts.pop("gif")
        parts.append("gif" if n == 1 else f"{n} gifs")
    for kind, n in sorted(counts.items()):
        parts.append(kind if n == 1 else f"{n} {kind}s")
    return "[" + " · ".join(parts) + "]"


def _clip_prose_line(text: str, max_cells: int) -> str:
    """Clip a single-line banner or label to `max_cells` terminal cells with an ellipsis."""
    if max_cells <= 0:
        return ""
    if cell_width(text) <= max_cells:
        return text
    if max_cells == 1:
        return "…"
    return trim_to_cells(text, max_cells - 1).rstrip() + "…"


def _fit_header_fields(
    name: str,
    handle: str,
    time_str: str,
    badges_str: str,
    avail_cols: int,
) -> tuple[str, str, str]:
    """Fit `(display_name, meta_str, badges_str)` strictly within `avail_cols`."""
    avail_cols = max(12, avail_cols)
    b_out = badges_str
    max_badge_cells = max(0, avail_cols - 8)
    if b_out and cell_width(b_out) > max_badge_cells:
        tokens = re.findall(r"\[[^\]]+\]", b_out)
        kept_toks: list[str] = []
        for tok in tokens:
            cand = " ".join([*kept_toks, tok])
            if cell_width(cand) <= max_badge_cells:
                kept_toks.append(tok)
            else:
                break
        if kept_toks:
            b_out = " ".join(kept_toks)
        elif max_badge_cells >= 4:
            b_out = _clip_prose_line(b_out, max_badge_cells)
        else:
            b_out = ""

    h_part = f"@{handle}" if handle else ""
    meta = " · ".join(p for p in (h_part, time_str) if p)
    badge_w = (cell_width(b_out) + 2) if b_out else 0
    meta_w = (cell_width(meta) + 2) if meta else 0

    budget_for_name = avail_cols - meta_w - badge_w
    if budget_for_name < 10 and handle and time_str:
        meta = time_str
        meta_w = cell_width(meta) + 2
        budget_for_name = avail_cols - meta_w - badge_w
    if budget_for_name < 8:
        meta = ""
        budget_for_name = max(4, avail_cols - badge_w)

    disp_name = name or h_part or "unknown"
    if cell_width(disp_name) > budget_for_name:
        disp_name = _clip_prose_line(disp_name, budget_for_name)
    return disp_name, meta, b_out


def _append_media_detail_lines(
    lines: list[RenderLine],
    card_idx: int,
    media: Iterable[MediaItem],
    base_prefix: str,
    prose_w: int,
    *,
    body_dim: bool = False,
) -> None:
    items = list(media)
    if not items:
        return
    lines.append(RenderLine(card_idx, "media", summarize_media_line(items), prefix=base_prefix))
    q_prefix = f"{base_prefix}┃ "
    q_wrap = max(18, prose_w - cell_width(q_prefix))
    with_alt = [(idx, m.alt_text) for idx, m in enumerate(items, start=1) if m.alt_text]
    multi_alt = len(with_alt) > 1
    for idx, alt in with_alt:
        lbl = f"Alt ({idx}): " if multi_alt else "Alt: "
        wrapped = wrap_prose_lines(alt, max(14, q_wrap - len(lbl)))
        for w_i, al in enumerate(wrapped):
            lines.append(
                RenderLine(
                    card_idx,
                    "meta_note",
                    al,
                    badge=(lbl if w_i == 0 else ""),
                    dim=True,
                    prefix=q_prefix,
                )
            )
    with_ocr = [(idx, m.ocr_text) for idx, m in enumerate(items, start=1) if m.ocr_text]
    multi_ocr = len(with_ocr) > 1
    for idx, ocr in with_ocr:
        lbl = f"OCR ({idx}): " if multi_ocr else "OCR: "
        wrapped = wrap_prose_lines(ocr, max(14, q_wrap - len(lbl)))
        for w_i, ol in enumerate(wrapped):
            lines.append(
                RenderLine(
                    card_idx,
                    "meta_note",
                    ol,
                    badge=(lbl if w_i == 0 else ""),
                    dim=body_dim,
                    prefix=q_prefix,
                )
            )


def _append_quote_render_lines(
    lines: list[RenderLine],
    card_idx: int,
    qp: QuotePost,
    q_prefix: str,
    prose_w: int,
    *,
    body_dim: bool = True,
) -> None:
    q_wrap = max(20, prose_w - cell_width(q_prefix))
    qd, qm, _ = _fit_header_fields(
        qp.author_name,
        qp.author_handle,
        format_local_time(qp.created_at) if qp.created_at else "",
        "",
        q_wrap,
    )
    lines.append(RenderLine(card_idx, "quote", qd, meta=qm, dim=False, prefix=q_prefix))
    if qp.text:
        for ql in wrap_prose_lines(qp.text, q_wrap):
            lines.append(RenderLine(card_idx, "quote", ql, dim=body_dim, prefix=q_prefix))
    if qp.media:
        _append_media_detail_lines(lines, card_idx, qp.media, q_prefix, prose_w, body_dim=body_dim)
    if qp.quote is not None:
        q2_prefix = f"{q_prefix}┃ "
        q2_wrap = max(18, prose_w - cell_width(q2_prefix))
        q2 = qp.quote
        q2d, q2m, _ = _fit_header_fields(
            q2.author_name,
            q2.author_handle,
            format_local_time(q2.created_at) if q2.created_at else "",
            "",
            q2_wrap,
        )
        lines.append(RenderLine(card_idx, "quote", q2d, meta=q2m, dim=True, prefix=q2_prefix))
        if q2.text:
            for q2l in wrap_prose_lines(q2.text, q2_wrap):
                lines.append(RenderLine(card_idx, "quote", q2l, dim=True, prefix=q2_prefix))
        if q2.media:
            _append_media_detail_lines(lines, card_idx, q2.media, q2_prefix, prose_w, body_dim=True)


def build_feed_lines(
    posts: list[Post],
    col_width: int,
    *,
    kept_ids: set[str],
    saved_ids: set[str],
    later_ids: set[str],
    today: date | None = None,
) -> tuple[list[RenderLine], list[CardSpan]]:
    """Lay out Feed View posts with inline self-threads, depth-2 quotes, and OCR blocks."""
    lines: list[RenderLine] = []
    spans: list[CardSpan] = []
    prose_w = max(24, col_width - 2)
    ref_day = today if today is not None else date.today()
    prev_bucket: str | None = None

    for idx, post in enumerate(posts):
        bucket = date_bucket_label(post.sort_timestamp(), today=ref_day)
        if bucket != prev_bucket:
            lines.append(RenderLine(-1, "date_banner", bucket))
            prev_bucket = bucket
        elif idx > 0:
            lines.append(RenderLine(-1, "divider", ""))

        start = len(lines)
        badges: list[str] = []
        total_steps = len(post.thread_steps) + 1 if post.thread_steps else 0
        if total_steps > 1:
            badges.append(f"[thread {total_steps}]")
        elif post.is_thread:
            badges.append("[thread]")
        if post.comments:
            badges.append(f"[{len(post.comments)} replies]")
        elif post.has_replies:
            badges.append("[replies]")
        if post.id in later_ids:
            badges.append("[later]")
        if post.id in saved_ids:
            badges.append("[saved]")
        if post.id in kept_ids:
            badges.append("[kept]")
        badges_str = " ".join(badges)

        is_repost = bool(post.reposted_by_handle)
        if is_repost:
            rb = (
                f"{post.reposted_by_name} (@{post.reposted_by_handle})"
                if post.reposted_by_name
                else f"@{post.reposted_by_handle}"
            )
            rt = f" · {format_local_time(post.reposted_at)}" if post.reposted_at else ""
            lines.append(RenderLine(idx, "banner", _clip_prose_line(f"↻ {rb} reposted{rt}", prose_w), dim=True))

        has_parents = bool(post.parent_posts)
        if has_parents:
            for parent in post.parent_posts:
                p_disp, p_meta, _ = _fit_header_fields(
                    parent.author_name,
                    parent.author_handle,
                    format_local_time(parent.created_at) if parent.created_at else "",
                    "",
                    prose_w - 2,
                )
                lines.append(RenderLine(idx, "header", p_disp, meta=p_meta, dim=True, prefix="○ "))
                if parent.text:
                    for pl in wrap_prose_lines(parent.text, max(20, prose_w - 2)):
                        lines.append(RenderLine(idx, "body", pl, dim=True, prefix="│ "))
                if parent.media:
                    _append_media_detail_lines(lines, idx, parent.media, "│ ", prose_w, body_dim=True)
                lines.append(RenderLine(idx, "conn", "│"))

        head_prefix = "● " if has_parents else ""
        disp_name, meta_str, b_str = _fit_header_fields(
            post.author_name,
            post.author_handle,
            format_local_time(post.created_at),
            badges_str,
            prose_w - cell_width(head_prefix),
        )
        lines.append(
            RenderLine(
                idx,
                "header",
                disp_name,
                meta=meta_str,
                badge=b_str,
                dim=is_repost,
                prefix=head_prefix,
            )
        )

        if post.reply_to_handle and not has_parents:
            lines.append(RenderLine(idx, "banner", _clip_prose_line(f"↩ Replying to @{post.reply_to_handle} · Enter for context", prose_w), dim=True))

        body_prefix = "  " if has_parents else ""
        body_wrap = max(20, prose_w - len(body_prefix))
        for bl in wrap_prose_lines(post.text.strip(), body_wrap):
            lines.append(RenderLine(idx, "body" if bl else "blank", bl, dim=is_repost, prefix=body_prefix if bl else ""))

        q_prefix = f"{body_prefix}┃ "
        if post.quote is not None:
            _append_quote_render_lines(lines, idx, post.quote, q_prefix, prose_w, body_dim=True)

        root_media = post.root_media()
        if root_media:
            _append_media_detail_lines(lines, idx, root_media, body_prefix, prose_w, body_dim=is_repost)

        if post.thread_steps:
            tot = len(post.thread_steps) + 1
            for step_num, st in enumerate(post.thread_steps, start=2):
                lines.append(RenderLine(idx, "part_sep", f"· {step_num}/{tot} ·", prefix=body_prefix))
                if st.text.strip():
                    for sl in wrap_prose_lines(st.text.strip(), body_wrap):
                        lines.append(
                            RenderLine(idx, "body" if sl else "blank", sl, dim=is_repost, prefix=body_prefix if sl else "")
                        )
                if st.quote is not None:
                    _append_quote_render_lines(lines, idx, st.quote, q_prefix, prose_w, body_dim=True)
                if st.media:
                    _append_media_detail_lines(lines, idx, st.media, body_prefix, prose_w, body_dim=is_repost)

        while len(lines) - 1 > start and lines[-1].kind == "blank":
            lines.pop()

        spans.append(CardSpan(card_idx=idx, card_id=post.id, start_row=start, end_row=len(lines) - 1))

    return lines, spans


def _comments_connect(parent_cm: QuotePost, child_cm: QuotePost) -> bool:
    if child_cm.depth <= 0:
        return False
    if parent_cm.id and child_cm.reply_to_id:
        return child_cm.reply_to_id == parent_cm.id
    return child_cm.depth > parent_cm.depth


def build_conversation_cards(focal: Post) -> list[ConversationCard]:
    """Flatten `focal` into individually focusable cards: ancestors -> focal -> steps -> replies."""
    cards: list[ConversationCard] = []
    n_anc = len(focal.parent_posts)
    for a_idx, anc in enumerate(focal.parent_posts):
        cid = anc.id or f"{focal.id}:anc:{a_idx}"
        cards.append(
            ConversationCard(
                role="ancestor",
                card_id=cid,
                item=anc,
                ancestor_idx=a_idx,
                connect_from_prev=(a_idx > 0),
                connect_to_next=True,
            )
        )

    has_steps = bool(focal.thread_steps)
    cards.append(
        ConversationCard(
            role="focal",
            card_id=focal.id,
            item=focal,
            connect_from_prev=(n_anc > 0),
            connect_to_next=has_steps,
        )
    )

    total_steps = len(focal.thread_steps)
    for s_idx, st in enumerate(focal.thread_steps):
        cid = st.id or f"{focal.id}:step:{s_idx + 2}"
        cards.append(
            ConversationCard(
                role="step",
                card_id=cid,
                item=st,
                step_idx=s_idx,
                connect_from_prev=True,
                connect_to_next=(s_idx + 1 < total_steps),
            )
        )

    total_cm = len(focal.comments)
    for c_idx, cm in enumerate(focal.comments):
        cid = cm.id or f"{focal.id}:reply:{c_idx}"
        from_prev = c_idx > 0 and _comments_connect(focal.comments[c_idx - 1], cm)
        to_next = (c_idx + 1 < total_cm) and _comments_connect(cm, focal.comments[c_idx + 1])
        cards.append(
            ConversationCard(
                role="reply",
                card_id=cid,
                item=cm,
                comment_idx=c_idx,
                connect_from_prev=from_prev,
                connect_to_next=to_next,
            )
        )
    return cards


def build_conversation_lines(
    focal: Post,
    cards: list[ConversationCard],
    col_width: int,
    *,
    saved_ids: set[str],
    focal_in_later: bool,
) -> tuple[list[RenderLine], list[CardSpan]]:
    """Lay out Conversation View where ancestors, focal, steps, and replies are focusable cards."""
    lines: list[RenderLine] = []
    spans: list[CardSpan] = []
    prose_w = max(24, col_width - 2)
    first_reply_seen = False

    for idx, card in enumerate(cards):
        if card.role == "reply" and not first_reply_seen:
            first_reply_seen = True
            noun = "reply" if len(focal.comments) == 1 else "replies"
            lines.append(RenderLine(-1, "date_banner", f"{len(focal.comments)} {noun}"))
        elif idx > 0:
            if card.connect_from_prev:
                indent_conn = "  " * min(max(0, (card.item.depth - 1) if isinstance(card.item, QuotePost) else 0), 2)
                lines.append(RenderLine(-1, "conn", f"{indent_conn}│"))
            else:
                lines.append(RenderLine(-1, "divider", ""))

        start = len(lines)

        if card.role == "focal":
            assert isinstance(card.item, Post)
            p = card.item
            badges = ["[focal]"]
            if p.thread_steps:
                badges.append(f"[thread 1/{len(p.thread_steps) + 1}]")
            if focal_in_later:
                badges.append("[later]")
            if p.id in saved_ids:
                badges.append("[saved]")
            if p.reposted_by_handle:
                rb = (
                    f"{p.reposted_by_name} (@{p.reposted_by_handle})"
                    if p.reposted_by_name
                    else f"@{p.reposted_by_handle}"
                )
                lines.append(RenderLine(idx, "banner", _clip_prose_line(f"↻ {rb} reposted", prose_w), dim=True))
            head_pfx = "● " if card.connect_from_prev else ""
            d_name, d_meta, d_badge = _fit_header_fields(
                p.author_name,
                p.author_handle,
                format_local_time(p.created_at),
                " ".join(badges),
                prose_w - cell_width(head_pfx),
            )
            lines.append(RenderLine(idx, "header", d_name, meta=d_meta, badge=d_badge, dim=False, prefix=head_pfx))
            if p.reply_to_handle and not p.parent_posts:
                lines.append(RenderLine(idx, "banner", _clip_prose_line(f"↩ Replying to @{p.reply_to_handle}", prose_w), dim=True))
            body_pfx = "  " if head_pfx else ""
            b_wrap = max(20, prose_w - len(body_pfx))
            for bl in wrap_prose_lines(p.text.strip(), b_wrap):
                lines.append(RenderLine(idx, "body" if bl else "blank", bl, dim=False, prefix=body_pfx if bl else ""))
            q_pfx = f"{body_pfx}┃ "
            if p.quote is not None:
                _append_quote_render_lines(lines, idx, p.quote, q_pfx, prose_w, body_dim=True)
            root_media = p.root_media()
            if root_media:
                _append_media_detail_lines(lines, idx, root_media, body_pfx, prose_w, body_dim=False)
        elif card.role == "step":
            assert isinstance(card.item, ThreadStep)
            st = card.item
            tot = len(focal.thread_steps) + 1
            step_num = (card.step_idx or 0) + 2
            badges_s = [f"[step {step_num}/{tot}]"]
            if card.card_id in saved_ids:
                badges_s.append("[saved]")
            head_pfx = "● " if card.connect_to_next else "↳ "
            d_name, d_meta, d_badge = _fit_header_fields(
                focal.author_name,
                focal.author_handle,
                format_local_time(st.created_at) if st.created_at else "",
                " ".join(badges_s),
                prose_w - cell_width(head_pfx),
            )
            lines.append(RenderLine(idx, "header", d_name, meta=d_meta, badge=d_badge, dim=False, prefix=head_pfx))
            body_pfx = "│ " if card.connect_to_next else "  "
            b_wrap = max(20, prose_w - cell_width(body_pfx))
            if st.text:
                for sl in wrap_prose_lines(st.text, b_wrap):
                    lines.append(RenderLine(idx, "body" if sl else "blank", sl, dim=False, prefix=body_pfx if sl else body_pfx.rstrip()))
            if st.quote is not None:
                _append_quote_render_lines(lines, idx, st.quote, f"{body_pfx}┃ ", prose_w, body_dim=True)
            if st.media:
                _append_media_detail_lines(lines, idx, st.media, body_pfx, prose_w, body_dim=False)
        else:
            assert isinstance(card.item, QuotePost)
            q = card.item
            badges_q: list[str] = []
            if card.role == "ancestor":
                badges_q.append("[parent]")
            if card.card_id in saved_ids:
                badges_q.append("[saved]")

            if card.role == "ancestor":
                head_pfx = "○ "
                body_pfx = "│ "
            else:
                indent = "  " * min(max(0, q.depth), 2)
                if q.depth > 0:
                    marker = "○ " if card.connect_to_next else ("● " if card.connect_from_prev else "↳ ")
                    head_pfx = indent + marker
                    body_pfx = indent + ("│ " if card.connect_to_next else "  ")
                else:
                    head_pfx = "○ " if card.connect_to_next else ""
                    body_pfx = "│ " if card.connect_to_next else ""

            d_name, d_meta, d_badge = _fit_header_fields(
                q.author_name,
                q.author_handle,
                format_local_time(q.created_at) if q.created_at else "",
                " ".join(badges_q),
                max(16, prose_w - cell_width(head_pfx)),
            )
            lines.append(RenderLine(idx, "header", d_name, meta=d_meta, badge=d_badge, dim=False, prefix=head_pfx))
            b_wrap = max(20, prose_w - cell_width(body_pfx))
            if q.text:
                for cl in wrap_prose_lines(q.text, b_wrap):
                    lines.append(RenderLine(idx, "body" if cl else "blank", cl, dim=False, prefix=body_pfx if cl else body_pfx.rstrip()))
            if q.quote is not None:
                _append_quote_render_lines(lines, idx, q.quote, f"{body_pfx}┃ ", prose_w, body_dim=True)
            if q.media:
                _append_media_detail_lines(lines, idx, q.media, body_pfx, prose_w, body_dim=False)

        while len(lines) - 1 > start and lines[-1].kind == "blank":
            lines.pop()

        spans.append(CardSpan(card_idx=idx, card_id=card.card_id, start_row=start, end_row=len(lines) - 1))

    return lines, spans


def _collect_quote_haystack(parts: list[str], qp: QuotePost | None) -> None:
    if qp is None:
        return
    parts.extend((qp.author_name, qp.author_handle, qp.text))
    for m in qp.media:
        if m.alt_text:
            parts.append(m.alt_text)
        if m.ocr_text:
            parts.append(m.ocr_text)
    if qp.quote is not None:
        _collect_quote_haystack(parts, qp.quote)


def _card_search_haystack(item: Post | ThreadStep | QuotePost) -> str:
    parts: list[str] = []
    if isinstance(item, Post):
        parts.extend(
            (
                item.author_name,
                item.author_handle,
                item.reposted_by_name,
                item.reposted_by_handle,
                item.full_body_text(include_thread=True),
            )
        )
        for pp in item.parent_posts:
            _collect_quote_haystack(parts, pp)
        _collect_quote_haystack(parts, item.quote)
        for m in item.media:
            if m.alt_text:
                parts.append(m.alt_text)
            if m.ocr_text:
                parts.append(m.ocr_text)
        for st in item.thread_steps:
            if st.text:
                parts.append(st.text)
            _collect_quote_haystack(parts, st.quote)
            for sm in st.media:
                if sm.alt_text:
                    parts.append(sm.alt_text)
                if sm.ocr_text:
                    parts.append(sm.ocr_text)
        for cm in item.comments:
            _collect_quote_haystack(parts, cm)
    elif isinstance(item, ThreadStep):
        if item.text:
            parts.append(item.text)
        _collect_quote_haystack(parts, item.quote)
        for sm in item.media:
            if sm.alt_text:
                parts.append(sm.alt_text)
            if sm.ocr_text:
                parts.append(sm.ocr_text)
    else:
        _collect_quote_haystack(parts, item)
    return " ".join(p for p in parts if p).lower()


class CardViewState:
    """Viewport, scrolling, search, and bounded leave-not-arrive read-watermark state."""

    def __init__(self, *, track_reads: bool = False, col_width: int = 74) -> None:
        self.track_reads = track_reads
        self.col_width = max(28, col_width)
        self.scroll_y = 0
        self.focused_idx = 0
        self.seen_mask: dict[str, int] = {}
        self.span_heights: dict[str, int] = {}
        self.viewed_here: set[str] = set()
        self.later_only_promoted: set[str] = set()
        self.lines: list[RenderLine] = []
        self.spans: list[CardSpan] = []
        self.haystacks: list[str] = []
        self.search_terms: list[str] = []
        self.search_matches: list[int] = []
        self.search_match_pos: int = -1

    def set_layout(
        self,
        lines: list[RenderLine],
        spans: list[CardSpan],
        haystacks: list[str],
        col_width: int,
        *,
        preserve_card_id: str = "",
        preserve_offset: int | None = None,
    ) -> None:
        self.col_width = max(28, col_width)
        self.lines = lines
        self.spans = spans
        self.haystacks = haystacks
        if not spans:
            self.focused_idx = 0
            self.scroll_y = 0
        else:
            if preserve_card_id:
                for idx, sp in enumerate(spans):
                    if sp.card_id == preserve_card_id:
                        self.focused_idx = idx
                        if preserve_offset is not None:
                            self.scroll_y = max(0, sp.start_row - preserve_offset)
                        break
            self.focused_idx = max(0, min(self.focused_idx, len(spans) - 1))

        new_heights = {sp.card_id: (sp.end_row - sp.start_row + 1) for sp in spans}
        if new_heights != self.span_heights:
            for cid, new_h in new_heights.items():
                if self.span_heights.get(cid) != new_h:
                    self.seen_mask.pop(cid, None)
            self.span_heights = new_heights
        self._recompute_search_matches()

    def is_fully_seen(self, card_id: str) -> bool:
        h = self.span_heights.get(card_id, 0)
        if h <= 0:
            return False
        full = (1 << h) - 1
        return (self.seen_mask.get(card_id, 0) & full) == full

    def max_scroll(self, view_h: int) -> int:
        return max(0, len(self.lines) - max(1, view_h))

    def clamp_scroll(self, view_h: int) -> None:
        self.scroll_y = max(0, min(self.scroll_y, self.max_scroll(view_h)))

    def _top_row_for_card(self, idx: int) -> int:
        if idx <= 0:
            return 0
        return max(0, self.spans[idx].start_row - 1)

    def _card_at_row(self, row: int) -> int:
        if not self.spans:
            return 0
        for sp in self.spans:
            if sp.start_row <= row <= sp.end_row or row < sp.start_row:
                return sp.card_idx
        return self.spans[-1].card_idx

    def _top_visible_card(self, view_h: int) -> int:
        if not self.spans or self.scroll_y <= 0:
            return 0
        bottom = self.scroll_y + max(1, view_h) - 1
        for sp in self.spans:
            if sp.end_row < self.scroll_y:
                continue
            vis_rows = min(sp.end_row, bottom) - max(sp.start_row, self.scroll_y) + 1
            if sp.start_row >= self.scroll_y or vis_rows >= 2:
                return sp.card_idx
        return self._card_at_row(self.scroll_y)

    def note_viewport(self, view_h: int, kept_ids: set[str]) -> None:
        """Passively record bitmask row coverage for all visible cards (never mutates viewed_here)."""
        if not self.track_reads or not self.spans:
            return
        vh = max(1, view_h)
        top = self.scroll_y
        bottom = top + vh - 1
        for sp in self.spans:
            ov_start = max(sp.start_row, top)
            ov_end = min(sp.end_row, bottom)
            if ov_start <= ov_end:
                lo = ov_start - sp.start_row
                cnt = ov_end - ov_start + 1
                bits = ((1 << cnt) - 1) << lo
                self.seen_mask[sp.card_id] = self.seen_mask.get(sp.card_id, 0) | bits

    def _promote_if_seen(self, card_id: str, kept_ids: set[str]) -> None:
        if self.track_reads and card_id not in kept_ids and self.is_fully_seen(card_id):
            self.viewed_here.add(card_id)
            self.later_only_promoted.discard(card_id)

    def promote_card_triaged(self, card_id: str, kept_ids: set[str]) -> None:
        """Explicit triage promotion (Enter, s, S)."""
        if self.track_reads and card_id and card_id not in kept_ids:
            self.viewed_here.add(card_id)
            self.later_only_promoted.discard(card_id)

    def promote_card_later(self, card_id: str, kept_ids: set[str]) -> None:
        """Triage promotion when adding to Later via `b` (reversible if immediately un-queued)."""
        if self.track_reads and card_id and card_id not in kept_ids:
            if card_id not in self.viewed_here:
                self.viewed_here.add(card_id)
                self.later_only_promoted.add(card_id)

    def unpromote_card_later(self, card_id: str) -> None:
        """Undo triage-only promotion if `b` removes the post from Later before scrolling past it."""
        if card_id in self.later_only_promoted:
            self.later_only_promoted.discard(card_id)
            self.viewed_here.discard(card_id)

    def ensure_focused_visible(
        self,
        view_h: int,
        *,
        anchor_top: bool = False,
    ) -> None:
        if not self.spans:
            return
        vh = max(1, view_h)
        sp = self.spans[self.focused_idx]
        top_anchor = self._top_row_for_card(self.focused_idx)
        ms = self.max_scroll(vh)

        if anchor_top:
            self.scroll_y = max(0, min(ms, top_anchor))
            return

        bot_align = sp.end_row - vh + 1
        lo = min(top_anchor, bot_align)
        hi = max(top_anchor, bot_align)
        self.scroll_y = max(0, min(ms, max(lo, min(self.scroll_y, hi))))

    def step_card(self, direction: int, view_h: int, kept_ids: set[str]) -> None:
        """Primary `j`/`k` (`↑`/`↓`): scroll tall cards, else step card-by-card with leave-promotion."""
        if not self.spans or direction == 0:
            return
        vh = max(1, view_h)
        self.note_viewport(vh, kept_ids)
        prev_idx = self.focused_idx
        sp = self.spans[prev_idx]
        top_anchor = self._top_row_for_card(prev_idx)
        ms = self.max_scroll(vh)
        page_step = max(3, vh // 2)

        if direction > 0:
            if sp.end_row >= self.scroll_y + vh and self.scroll_y < ms:
                rem = sp.end_row - (self.scroll_y + vh - 1)
                self.scroll_y = min(ms, self.scroll_y + min(page_step, rem))
                self.note_viewport(vh, kept_ids)
            elif prev_idx < len(self.spans) - 1:
                self._promote_if_seen(sp.card_id, kept_ids)
                self.focused_idx = prev_idx + 1
                self.ensure_focused_visible(vh, anchor_top=True)
                self.note_viewport(vh, kept_ids)
            else:
                self._promote_if_seen(sp.card_id, kept_ids)
        else:
            if top_anchor < self.scroll_y and self.scroll_y > 0:
                above = self.scroll_y - top_anchor
                self.scroll_y = max(0, self.scroll_y - min(page_step, above))
            elif prev_idx > 0:
                self.focused_idx = prev_idx - 1
                self.ensure_focused_visible(vh)
            self.note_viewport(vh, kept_ids)

    def skip_card(self, direction: int, view_h: int, kept_ids: set[str]) -> None:
        """`]` / `[`: jump directly to next/prev card header; `]` explicitly marks skipped post read."""
        if not self.spans or direction == 0:
            return
        vh = max(1, view_h)
        self.note_viewport(vh, kept_ids)
        if direction > 0:
            cur_id = self.spans[self.focused_idx].card_id
            if self.track_reads and cur_id not in kept_ids:
                self.viewed_here.add(cur_id)
                self.later_only_promoted.discard(cur_id)
            if self.focused_idx < len(self.spans) - 1:
                self.focused_idx += 1
                self.ensure_focused_visible(vh, anchor_top=True)
        else:
            if self.focused_idx > 0:
                self.focused_idx -= 1
            self.ensure_focused_visible(vh, anchor_top=True)
        self.note_viewport(vh, kept_ids)

    def scroll_lines(self, delta: int, view_h: int, kept_ids: set[str]) -> None:
        if not self.spans or delta == 0:
            return
        vh = max(1, view_h)
        self.note_viewport(vh, kept_ids)
        prev_top = self.scroll_y
        prev_focus = self.focused_idx
        ms = self.max_scroll(vh)

        if delta > 0:
            if self.scroll_y < ms:
                self.scroll_y = min(ms, self.scroll_y + delta)
                cand = self._top_visible_card(vh)
                if cand > self.focused_idx:
                    self.focused_idx = cand
            elif self.focused_idx < len(self.spans) - 1:
                self.focused_idx += 1
            self.note_viewport(vh, kept_ids)
            if self.track_reads:
                new_top = self.scroll_y
                for sp in self.spans:
                    scrolled_off_top = prev_top <= sp.end_row < new_top
                    focus_stepped_past = prev_focus <= sp.card_idx < self.focused_idx and sp.end_row >= prev_top
                    if scrolled_off_top or focus_stepped_past:
                        self._promote_if_seen(sp.card_id, kept_ids)
        else:
            if self.scroll_y > 0:
                self.scroll_y = max(0, self.scroll_y + delta)
                cand = self._top_visible_card(vh)
                if cand < self.focused_idx:
                    self.focused_idx = cand
            elif self.focused_idx > 0:
                self.focused_idx -= 1
            self.note_viewport(vh, kept_ids)

    def jump_edge(self, to_end: bool, view_h: int, kept_ids: set[str]) -> None:
        if not self.spans:
            return
        vh = max(1, view_h)
        if to_end:
            self.focused_idx = len(self.spans) - 1
            self.scroll_y = self.max_scroll(vh)
        else:
            self.focused_idx = 0
            self.scroll_y = 0
        self.note_viewport(vh, kept_ids)

    def _recompute_search_matches(self) -> None:
        if not self.search_terms:
            self.search_matches = []
            self.search_match_pos = -1
            return
        self.search_matches = [
            i for i, hay in enumerate(self.haystacks) if all(t in hay for t in self.search_terms)
        ]
        if not self.search_matches:
            self.search_match_pos = -1
        elif self.focused_idx in self.search_matches:
            self.search_match_pos = self.search_matches.index(self.focused_idx)
        else:
            self.search_match_pos = max(0, min(self.search_match_pos, len(self.search_matches) - 1))

    def apply_search(self, query: str, view_h: int, kept_ids: set[str]) -> tuple[int, int]:
        terms = [t for t in query.strip().lower().split() if t]
        if not terms:
            self.clear_search()
            return 0, 0
        self.search_terms = terms
        self._recompute_search_matches()
        if not self.search_matches:
            return 0, 0
        pos = 0
        for m_pos, c_idx in enumerate(self.search_matches):
            if c_idx >= self.focused_idx:
                pos = m_pos
                break
        self.search_match_pos = pos
        self.focused_idx = self.search_matches[pos]
        self.ensure_focused_visible(view_h, anchor_top=True)
        self.note_viewport(view_h, kept_ids)
        return pos + 1, len(self.search_matches)

    def step_search(self, delta: int, view_h: int, kept_ids: set[str]) -> tuple[int, int]:
        if not self.search_matches:
            return 0, 0
        if self.search_match_pos < 0:
            self.search_match_pos = 0 if delta >= 0 else (len(self.search_matches) - 1)
        else:
            self.search_match_pos = (self.search_match_pos + delta) % len(self.search_matches)
        self.focused_idx = self.search_matches[self.search_match_pos]
        self.ensure_focused_visible(view_h, anchor_top=True)
        self.note_viewport(view_h, kept_ids)
        return self.search_match_pos + 1, len(self.search_matches)

    def clear_search(self) -> None:
        self.search_terms = []
        self.search_matches = []
        self.search_match_pos = -1


@dataclass
class ConversationView:
    focal_post: Post
    source_tab: str
    cards: list[ConversationCard]
    view: CardViewState


def copy_to_clipboard(text: str) -> tuple[bool, str]:
    if not text:
        return False, "empty link"
    found_any = False
    for cmd in _clipboard_candidates(write=True):
        exe = shutil.which(cmd[0])
        if not exe:
            continue
        found_any = True
        try:
            res = subprocess.run(
                [exe, *cmd[1:]],
                input=text.encode("utf-8"),
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                timeout=2.0,
                check=False,
            )
            if res.returncode == 0:
                return True, cmd[0]
        except (OSError, subprocess.TimeoutExpired):
            continue
    if not found_any:
        return False, "install xclip, xsel, or wl-copy"
    return False, "clipboard command failed"


def open_url_detached(url: str) -> bool:
    if not is_safe_https_url(url):
        return False
    opener = shutil.which("open") if sys.platform == "darwin" else shutil.which("xdg-open")
    if not opener:
        return False
    try:
        proc = subprocess.Popen(
            [opener, url],
            stdin=subprocess.DEVNULL,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            start_new_session=True,
        )
        threading.Thread(target=proc.wait, daemon=True).start()
        return True
    except OSError:
        return False


class TUIController:
    """Pure, curses-free state & event controller for Feed View, Conversation View, and async jobs."""

    def __init__(
        self,
        *,
        config: Config,
        db: StateDB,
        client: FeedFetcher,
        notes_dir: Path,
        initial_tab: str | None = None,
        initial_flash: str = "",
        initial_flash_error: bool = False,
        no_sync: bool = False,
        today: date | None = None,
        ocr_runner: Callable[[str], str] = ocr_image_url,
    ) -> None:
        self.config = config
        self.db = db
        self.client = client
        self.notes_dir = notes_dir
        self.no_sync = no_sync
        self.today_override = today
        self.ocr_runner = ocr_runner
        self.col_width = config.wrap_width
        self.active_tab = initial_tab if initial_tab in TABS else config.default_feed

        self.raw_posts: dict[str, list[Post]] = {}
        self.tab_posts: dict[str, list[Post]] = {}
        self.tab_views: dict[str, CardViewState] = {
            tab: CardViewState(track_reads=(tab in FEEDS), col_width=self.col_width)
            for tab in TABS
        }
        self.session_kept: set[str] = set()
        self.session_saved: set[str] = set()
        self.mru_notes: list[str] = []
        self.later_id_set: set[str] = set()
        self.conv: ConversationView | None = None

        self.flash_msg = initial_flash
        self.flash_is_error = bool(initial_flash_error or initial_flash and "error" in initial_flash.lower())
        self.user_interacted = False

        self.show_help = False
        self.confirm_mark_all = False
        self.search_mode = False
        self.search_query = ""

        self.save_mode = False
        self.save_query = ""
        self.save_files: list[str] = []
        self.save_pick = 0
        self.save_scroll = 0
        self.save_target_post: Post | None = None
        self.save_include_comments = False
        self.save_card_id = ""
        self.save_noun = "post"

        self.url_mode = ""
        self.url_choices: list[tuple[str, str]] = []
        self.url_pick = 0

        self.net_queue: queue.Queue[tuple[Any, ...]] = queue.Queue()
        self._shutdown_lock = threading.Lock()
        self._closed = False
        self._ocr_sem = threading.Semaphore(2)
        self.sync_inflight = False
        self.threads_inflight: set[str] = set()
        self.ocr_inflight: set[tuple[str, str]] = set()

        self._reload_all_from_db()

    def _today(self) -> date:
        return self.today_override if self.today_override is not None else date.today()

    def busy_message(self) -> str:
        parts: list[str] = []
        if self.sync_inflight:
            parts.append("Syncing feeds")
        if self.threads_inflight:
            parts.append("loading replies")
        if self.ocr_inflight:
            parts.append("running OCR")
        if not parts:
            return ""
        return "⟳ " + " & ".join(parts) + "…"

    def has_pending_network(self) -> bool:
        return (
            self.sync_inflight
            or bool(self.threads_inflight)
            or bool(self.ocr_inflight)
            or not self.net_queue.empty()
        )

    def set_flash(self, msg: str, *, error: bool = False) -> None:
        self.flash_msg = msg
        self.flash_is_error = error

    def session_viewed_ids(self) -> set[str]:
        viewed = self.tab_views["for_you"].viewed_here | self.tab_views["following"].viewed_here
        return viewed - self.session_kept

    def _compute_visible_tab_posts(self, tab: str) -> list[Post]:
        raw = self.raw_posts.get(tab, [])
        if tab not in FEEDS:
            return list(raw)
        other = "following" if tab == "for_you" else "for_you"
        hidden_from_other = (self.tab_views[other].viewed_here - self.session_kept) - self.tab_views[tab].viewed_here
        if not hidden_from_other:
            return list(raw)
        return [p for p in raw if p.id not in hidden_from_other]

    def _relayout_tab(self, tab: str, *, preserve_id: str = "", preserve_offset: int | None = None) -> None:
        visible = self._compute_visible_tab_posts(tab)
        self.tab_posts[tab] = visible
        lines, spans = build_feed_lines(
            visible,
            self.col_width,
            kept_ids=self.session_kept,
            saved_ids=self.session_saved,
            later_ids=self.later_id_set,
            today=self._today(),
        )
        hays = [_card_search_haystack(p) for p in visible]
        self.tab_views[tab].set_layout(
            lines,
            spans,
            hays,
            self.col_width,
            preserve_card_id=preserve_id,
            preserve_offset=preserve_offset,
        )

    @staticmethod
    def _card_scroll_offset(view: CardViewState, card_id: str) -> int | None:
        if card_id and 0 <= view.focused_idx < len(view.spans):
            sp = view.spans[view.focused_idx]
            if sp.card_id == card_id:
                return sp.start_row - view.scroll_y
        return None

    def _relayout_conversation(
        self,
        *,
        preserve_id: str = "",
        preserve_offset: int | None = None,
    ) -> None:
        if self.conv is None:
            return
        focal = self.conv.focal_post
        cards = build_conversation_cards(focal)
        self.conv.cards = cards
        lines, spans = build_conversation_lines(
            focal,
            cards,
            self.col_width,
            saved_ids=self.session_saved,
            focal_in_later=(focal.id in self.later_id_set),
        )
        hays = [_card_search_haystack(c.item) for c in cards]
        self.conv.view.set_layout(
            lines,
            spans,
            hays,
            self.col_width,
            preserve_card_id=preserve_id,
            preserve_offset=preserve_offset,
        )

    def _reload_all_from_db(self, view_h: int | None = None) -> None:
        self.later_id_set = self.db.later_ids()
        for tab in TABS:
            prev_post = self.focused_feed_post(tab)
            pid = prev_post.id if prev_post else ""
            view = self.tab_views[tab]
            prev_off = self._card_scroll_offset(view, pid)
            self.raw_posts[tab] = self.db.load_feed(tab)
            self._relayout_tab(tab, preserve_id=pid, preserve_offset=prev_off)
            if view_h is not None:
                view.clamp_scroll(view_h)
                if tab == self.active_tab and self.conv is None:
                    view.note_viewport(view_h, self.session_kept)
        if view_h is not None:
            self.active_view().clamp_scroll(view_h)

    def update_col_width(self, max_x: int, view_h: int) -> None:
        target = min(self.config.wrap_width, max(28, max_x - 4))
        if target == self.col_width:
            return
        self.col_width = target
        for tab in TABS:
            fp = self.focused_feed_post(tab)
            pid = fp.id if fp else ""
            self._relayout_tab(
                tab,
                preserve_id=pid,
                preserve_offset=self._card_scroll_offset(self.tab_views[tab], pid),
            )
        if self.conv is not None:
            fc = self.focused_conversation_card()
            cid = fc.card_id if fc else ""
            self._relayout_conversation(
                preserve_id=cid,
                preserve_offset=self._card_scroll_offset(self.conv.view, cid),
            )
        self.active_view().ensure_focused_visible(view_h)
        self.active_view().clamp_scroll(view_h)

    def active_view(self) -> CardViewState:
        return self.conv.view if self.conv is not None else self.tab_views[self.active_tab]

    def focused_feed_post(self, tab: str | None = None) -> Post | None:
        t = tab or self.active_tab
        posts = self.tab_posts.get(t, [])
        v = self.tab_views[t]
        if 0 <= v.focused_idx < len(posts):
            return posts[v.focused_idx]
        return None

    def focused_conversation_card(self) -> ConversationCard | None:
        if self.conv is None:
            return None
        if 0 <= self.conv.view.focused_idx < len(self.conv.cards):
            return self.conv.cards[self.conv.view.focused_idx]
        return None

    def focused_item_for_links(self) -> Post | ThreadStep | QuotePost | None:
        if self.conv is not None:
            card = self.focused_conversation_card()
            return card.item if card is not None else None
        return self.focused_feed_post()

    def switch_tab(self, target_tab: str, view_h: int) -> None:
        if target_tab not in TABS:
            return
        if self.conv is not None:
            self.conv = None
        if target_tab != self.active_tab:
            self.active_tab = target_tab
        fp = self.focused_feed_post(target_tab)
        pid = fp.id if fp else ""
        v = self.tab_views[target_tab]
        self._relayout_tab(target_tab, preserve_id=pid, preserve_offset=self._card_scroll_offset(v, pid))
        v.clamp_scroll(view_h)
        v.note_viewport(view_h, self.session_kept)

    def commit_session_reads(self, *, exclude_ids: set[str] | None = None) -> int:
        excl = exclude_ids or set()
        to_commit = self.session_viewed_ids() - excl
        if not to_commit:
            return 0
        cleared = self.db.mark_read(to_commit)
        for f_tab in FEEDS:
            self.tab_views[f_tab].viewed_here -= to_commit
            self.tab_views[f_tab].later_only_promoted -= to_commit
        return cleared

    def open_conversation(self, view_h: int) -> None:
        post = self.focused_feed_post()
        if post is None:
            return
        if self.active_tab in FEEDS:
            self.tab_views[self.active_tab].promote_card_triaged(post.id, self.session_kept)
        cards = build_conversation_cards(post)
        c_view = CardViewState(track_reads=False, col_width=self.col_width)
        lines, spans = build_conversation_lines(
            post,
            cards,
            self.col_width,
            saved_ids=self.session_saved,
            focal_in_later=(post.id in self.later_id_set),
        )
        hays = [_card_search_haystack(c.item) for c in cards]
        c_view.set_layout(lines, spans, hays, self.col_width, preserve_card_id=post.id)
        c_view.ensure_focused_visible(view_h, anchor_top=True)
        self.conv = ConversationView(focal_post=post, source_tab=self.active_tab, cards=cards, view=c_view)

        if not self.no_sync and not post.thread_expanded:
            self.start_thread_fetch(post)

    def close_conversation(self, view_h: int) -> None:
        if self.conv is None:
            return
        tab = self.conv.source_tab
        focal_id = self.conv.focal_post.id
        self.conv = None
        self.active_tab = tab
        v = self.tab_views[tab]
        prev_off = self._card_scroll_offset(v, focal_id)
        self._relayout_tab(tab, preserve_id=focal_id, preserve_offset=prev_off)
        v.ensure_focused_visible(view_h)
        v.clamp_scroll(view_h)

    def start_thread_fetch(self, post: Post) -> None:
        if post.id in self.threads_inflight:
            return
        self.threads_inflight.add(post.id)
        post_copy = Post.from_dict(post.to_dict(), default_feed=post.feed)
        client = self.client
        q = self.net_queue

        def _worker() -> None:
            try:
                ctx = client.fetch_thread(post_copy)
                q.put(("thread_done", post_copy.id, ctx, None))
            except Exception as exc:
                q.put(("thread_done", post_copy.id, None, exc))

        threading.Thread(target=_worker, daemon=True).start()

    @staticmethod
    def _quote_ocr_urls(qp: QuotePost | None) -> list[str]:
        if qp is None:
            return []
        urls = [m.ocr_source_url() for m in qp.media if m.ocr_source_url()]
        if qp.quote is not None:
            urls.extend(m.ocr_source_url() for m in qp.quote.media if m.ocr_source_url())
        return urls

    def _collect_ocr_urls_for_current_focus(self) -> tuple[str, list[str]]:
        if self.conv is not None:
            focal = self.conv.focal_post
            card = self.focused_conversation_card()
            if card is not None and isinstance(card.item, (ThreadStep, QuotePost)):
                urls = [m.ocr_source_url() for m in card.item.media if m.ocr_source_url()]
                urls.extend(self._quote_ocr_urls(card.item.quote))
                return focal.id, list(dict.fromkeys(urls))
            urls = [m.ocr_source_url() for m in focal.root_media() if m.ocr_source_url()]
            urls.extend(self._quote_ocr_urls(focal.quote))
            return focal.id, list(dict.fromkeys(urls))

        post = self.focused_feed_post()
        if post is None:
            return "", []
        urls = [m.ocr_source_url() for m in post.all_media_items() if m.ocr_source_url()]
        return post.id, list(dict.fromkeys(urls))

    def start_ocr_focused(self) -> None:
        """Run local Tesseract OCR asynchronously (max 2 daemon workers) on focused post/card images."""
        post_id, urls = self._collect_ocr_urls_for_current_focus()
        if not post_id or not urls:
            self.set_flash("No pbs.twimg.com image on this card", error=True)
            return
        queued = 0
        q = self.net_queue
        runner = self.ocr_runner
        sem = self._ocr_sem
        for u in urls:
            key = (post_id, u)
            if key in self.ocr_inflight:
                continue
            self.ocr_inflight.add(key)
            queued += 1

            def _worker(pid: str = post_id, img_url: str = u) -> None:
                with sem:
                    with self._shutdown_lock:
                        if self._closed:
                            return
                    try:
                        txt = runner(img_url)
                        with self._shutdown_lock:
                            if not self._closed:
                                q.put(("ocr_done", pid, img_url, txt, None))
                    except Exception as exc:
                        with self._shutdown_lock:
                            if not self._closed:
                                q.put(("ocr_done", pid, img_url, "", exc))

            threading.Thread(target=_worker, daemon=True).start()
        if queued:
            self.set_flash(f"Running OCR on {queued} image" + ("" if queued == 1 else "s") + "…")

    def start_feed_sync(self) -> None:
        if self.sync_inflight:
            self.set_flash("Sync already in progress…")
            return
        committed = self.commit_session_reads()
        if committed:
            self._reload_all_from_db()

        known_by_feed = {f: self.db.known_ids_for_sync(f) for f in FEEDS}
        max_fetch = self.config.max_fetch
        state_dir = self.config.state_dir
        client = self.client
        q = self.net_queue
        self.sync_inflight = True

        def _worker_locked() -> None:
            ensure_private_dir(state_dir)
            lock_path = state_dir / "sync.lock"
            fd = os.open(lock_path, os.O_RDWR | os.O_CREAT, 0o600)
            try:
                with contextlib.suppress(OSError):
                    os.fchmod(fd, 0o600)
                try:
                    fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    os.close(fd)
                    q.put(("sync_locked",))
                    return
                fetched = _fetch_feeds_network_only(client, known_by_feed, list(FEEDS), max_fetch)
                with self._shutdown_lock:
                    if self._closed:
                        release_sync_lock_fd(fd)
                        return
                    q.put(("sync_done", fetched, fd))
            except BaseException:
                release_sync_lock_fd(fd)
                raise

        threading.Thread(target=_worker_locked, daemon=True).start()

    def close_inflight_locks(self) -> None:
        with self._shutdown_lock:
            self._closed = True
            while True:
                try:
                    ev = self.net_queue.get_nowait()
                except queue.Empty:
                    break
                if ev and ev[0] == "sync_done" and len(ev) > 2:
                    release_sync_lock_fd(ev[2])

    def drain_network_queue(self, view_h: int) -> bool:
        """Apply completed worker results onto `StateDB` on the main thread."""
        changed = False
        while True:
            try:
                event = self.net_queue.get_nowait()
            except queue.Empty:
                break
            changed = True
            kind = event[0]
            if kind == "sync_locked":
                self.sync_inflight = False
                self.set_flash("Sync skipped — another xskim sync is already running", error=True)
            elif kind == "sync_done":
                self.sync_inflight = False
                fetched: dict[str, tuple[list[Post] | None, Exception | None]] = event[1]
                lock_fd: int | None = event[2] if len(event) > 2 else None
                try:
                    ingested, err_parts = ingest_fetched_feeds(self.db, FEEDS, fetched)
                    self._reload_all_from_db(view_h)
                    if err_parts:
                        self.set_flash("Sync error — " + " | ".join(err_parts), error=True)
                    else:
                        added_parts = [f"{FEED_LABELS[f]} +{a} ({t})" for f, a, t in ingested]
                        self.set_flash("Synced: " + ", ".join(added_parts))
                finally:
                    release_sync_lock_fd(lock_fd)

            elif kind == "thread_done":
                _, post_id, ctx, exc = event
                self.threads_inflight.discard(post_id)
                if exc is not None:
                    self.set_flash(f"Could not load replies: {exc}", error=True)
                    continue
                assert isinstance(ctx, ThreadContext)
                self._apply_thread_context(post_id, ctx, view_h)

            elif kind == "ocr_done":
                _, post_id, img_url, ocr_txt, exc = event
                self.ocr_inflight.discard((post_id, img_url))
                if exc is not None:
                    if isinstance(exc, OCRPermanentError):
                        self.db.update_ocr_results(post_id, {img_url: ("", True)})
                    self.set_flash(f"OCR failed: {exc}", error=True)
                    continue
                self.db.update_ocr_results(post_id, {img_url: (ocr_txt, True)})
                refreshed = self.db.load_post_by_id(post_id)
                if refreshed is not None and self.conv is not None and self.conv.focal_post.id == post_id:
                    fc = self.focused_conversation_card()
                    cid = fc.card_id if fc else post_id
                    c_off = self._card_scroll_offset(self.conv.view, cid)
                    self.conv.focal_post = refreshed
                    self._relayout_conversation(preserve_id=cid, preserve_offset=c_off)
                    self.conv.view.ensure_focused_visible(view_h)
                    self.conv.view.clamp_scroll(view_h)
                self._reload_all_from_db(view_h)
                self.set_flash("OCR complete" if ocr_txt else "OCR finished (no text detected)")

        return changed

    def _apply_thread_context(self, post_id: str, ctx: ThreadContext, view_h: int) -> None:
        target_posts: list[Post] = []
        for posts in self.raw_posts.values():
            for p in posts:
                if p.id == post_id:
                    target_posts.append(p)
        if self.conv is not None and self.conv.focal_post.id == post_id and self.conv.focal_post not in target_posts:
            target_posts.append(self.conv.focal_post)
        if not target_posts:
            return

        primary = target_posts[0]
        if ctx.parents:
            primary.parent_posts = list(ctx.parents)
        if ctx.focal_quote is not None:
            primary.quote = ctx.focal_quote
        if ctx.steps:
            primary.is_thread = True
            primary.thread_steps = list(ctx.steps)
        if ctx.comments:
            primary.has_replies = True
            primary.comments = list(ctx.comments)
        if ctx.found_focal or ctx.parents or ctx.steps or ctx.comments:
            primary.thread_expanded = True

        self.db.update_post_data(primary, prefer_incoming_hydrated=True)
        db_persisted = self.db.load_post_by_id(post_id)
        persisted = db_persisted or primary

        if db_persisted is not None:
            self._reload_all_from_db(view_h)
        else:
            for posts in self.raw_posts.values():
                for i, p in enumerate(posts):
                    if p.id == post_id:
                        posts[i] = persisted
            for tab in TABS:
                fp = self.focused_feed_post(tab)
                pid = fp.id if fp else ""
                self._relayout_tab(
                    tab,
                    preserve_id=pid,
                    preserve_offset=self._card_scroll_offset(self.tab_views[tab], pid),
                )

        if self.conv is not None and self.conv.focal_post.id == post_id:
            fc = self.focused_conversation_card()
            keep_cid = fc.card_id if fc is not None else post_id
            c_off = self._card_scroll_offset(self.conv.view, keep_cid)
            self.conv.focal_post = persisted
            self._relayout_conversation(preserve_id=keep_cid, preserve_offset=c_off)
            self.conv.view.ensure_focused_visible(view_h)
            self.conv.view.clamp_scroll(view_h)

        n_rep = len(persisted.comments)
        n_par = len(persisted.parent_posts)
        n_steps = len(persisted.thread_steps)
        if n_rep or n_par or n_steps:
            parts = []
            if n_par:
                parts.append(f"{n_par} parent" + ("" if n_par == 1 else "s"))
            if n_steps:
                parts.append(f"{n_steps + 1}-step thread")
            if n_rep:
                parts.append(f"{n_rep} " + ("reply" if n_rep == 1 else "replies"))
            self.set_flash("Loaded " + ", ".join(parts))
        else:
            self.set_flash("No additional parents or replies under this post")

    def toggle_later_focused(self, view_h: int) -> None:
        if self.conv is not None:
            focal = self.conv.focal_post
            queued = self.db.toggle_later(focal.id, post_fallback=focal)
            if self.conv.source_tab in FEEDS:
                if queued:
                    self.tab_views[self.conv.source_tab].promote_card_later(focal.id, self.session_kept)
                else:
                    self.tab_views[self.conv.source_tab].unpromote_card_later(focal.id)
            self.later_id_set = self.db.later_ids()
            self.raw_posts[LATER_TAB] = self.db.load_feed(LATER_TAB)
            self.raw_posts[READ_TAB] = self.db.load_feed(READ_TAB)
            for tab in TABS:
                fp = self.focused_feed_post(tab)
                pid = fp.id if fp else ""
                self._relayout_tab(
                    tab,
                    preserve_id=pid,
                    preserve_offset=self._card_scroll_offset(self.tab_views[tab], pid),
                )
            fc = self.focused_conversation_card()
            cid = fc.card_id if fc else focal.id
            self._relayout_conversation(
                preserve_id=cid,
                preserve_offset=self._card_scroll_offset(self.conv.view, cid),
            )
            self.set_flash("Later: queued focal post" if queued else "Later: removed focal post")
            return

        post = self.focused_feed_post()
        if post is None:
            return
        queued = self.db.toggle_later(post.id, post_fallback=post)
        if self.active_tab in FEEDS:
            if queued:
                self.tab_views[self.active_tab].promote_card_later(post.id, self.session_kept)
            else:
                self.tab_views[self.active_tab].unpromote_card_later(post.id)
        self.later_id_set = self.db.later_ids()
        self.raw_posts[LATER_TAB] = self.db.load_feed(LATER_TAB)
        self.raw_posts[READ_TAB] = self.db.load_feed(READ_TAB)
        for tab in TABS:
            fp = self.focused_feed_post(tab)
            keep_id = "" if (tab == LATER_TAB and not queued and fp and fp.id == post.id) else (fp.id if fp else "")
            self._relayout_tab(
                tab,
                preserve_id=keep_id,
                preserve_offset=self._card_scroll_offset(self.tab_views[tab], keep_id),
            )
        self.active_view().ensure_focused_visible(view_h)
        self.active_view().clamp_scroll(view_h)
        cnt = len(self.later_id_set)
        self.set_flash(f"Added to Later ({cnt})" if queued else f"Removed from Later ({cnt})")

    def remove_from_later_key(self, view_h: int) -> None:
        if self.conv is not None or self.active_tab != LATER_TAB:
            self.set_flash("Press b to toggle Later (d removes inside 3 Later)")
            return
        post = self.focused_feed_post(LATER_TAB)
        if post is None:
            return
        self.db.remove_later([post.id])
        self.later_id_set = self.db.later_ids()
        self.raw_posts[LATER_TAB] = self.db.load_feed(LATER_TAB)
        self.raw_posts[READ_TAB] = self.db.load_feed(READ_TAB)
        for tab in TABS:
            fp = self.focused_feed_post(tab)
            keep_id = "" if tab == LATER_TAB else (fp.id if fp else "")
            self._relayout_tab(
                tab,
                preserve_id=keep_id,
                preserve_offset=self._card_scroll_offset(self.tab_views[tab], keep_id),
            )
        self.tab_views[LATER_TAB].ensure_focused_visible(view_h)
        self.tab_views[LATER_TAB].clamp_scroll(view_h)
        self.set_flash("Removed from Later (kept in Read archive)")

    def toggle_keep_unread(self) -> None:
        if self.conv is not None:
            pid = self.conv.focal_post.id
        else:
            if self.active_tab not in FEEDS:
                self.set_flash(f"{TAB_LABELS[self.active_tab]} never clears automatically")
                return
            post = self.focused_feed_post()
            if post is None:
                return
            pid = post.id

        if pid in self.session_kept:
            self.session_kept.remove(pid)
            kept = False
        else:
            self.session_kept.add(pid)
            for f_tab in FEEDS:
                self.tab_views[f_tab].viewed_here.discard(pid)
                self.tab_views[f_tab].later_only_promoted.discard(pid)
            kept = True

        for f_tab in FEEDS:
            fp = self.focused_feed_post(f_tab)
            pid_f = fp.id if fp else ""
            self._relayout_tab(
                f_tab,
                preserve_id=pid_f,
                preserve_offset=self._card_scroll_offset(self.tab_views[f_tab], pid_f),
            )
        self.set_flash("Kept unread across feeds" if kept else "Removed [kept] — will clear once read")

    def _focused_triage_target(
        self,
        *,
        full_conversation: bool = False,
        promote: bool = False,
    ) -> tuple[Post, bool, str, str] | None:
        if self.conv is not None:
            focal = self.conv.focal_post
            if promote and self.conv.source_tab in FEEDS:
                self.tab_views[self.conv.source_tab].promote_card_triaged(focal.id, self.session_kept)
            if full_conversation:
                return focal, True, focal.id, "full thread"
            card = self.focused_conversation_card()
            if card is None:
                return None
            if card.role == "ancestor":
                target = materialize_conversation_card_as_post(focal, ancestor_idx=card.ancestor_idx)
                return target, False, card.card_id, "parent post"
            if card.role == "step":
                target = materialize_conversation_card_as_post(focal, step_idx=card.step_idx)
                return target, False, card.card_id, "thread step"
            if card.role == "reply":
                target = materialize_conversation_card_as_post(focal, comment_idx=card.comment_idx)
                return target, True, card.card_id, "reply branch"
            return focal, False, focal.id, ("thread" if focal.thread_steps else "post")

        post = self.focused_feed_post()
        if post is None:
            return None
        if promote and self.active_tab in FEEDS:
            self.tab_views[self.active_tab].promote_card_triaged(post.id, self.session_kept)
        inc_comments = bool(full_conversation and post.comments)
        noun = "thread" if (post.thread_steps or inc_comments) else "post"
        return post, inc_comments, post.id, noun

    def open_save_picker(self, *, full_conversation: bool = False) -> None:
        resolved = self._focused_triage_target(full_conversation=full_conversation, promote=True)
        if resolved is None:
            return
        target, inc_comments, cid, noun = resolved

        disk_files = list_markdown_files(self.notes_dir)
        disk_set = set(disk_files)
        ordered = [f for f in self.mru_notes if f in disk_set]
        seen_o = set(ordered)
        ordered.extend(f for f in disk_files if f not in seen_o)

        self.save_files = ordered
        self.save_query = ""
        self.save_pick = 0
        self.save_scroll = 0
        self.save_target_post = target
        self.save_include_comments = inc_comments
        self.save_card_id = cid
        self.save_noun = noun
        self.save_mode = True
        self.set_flash("")

    def save_options(self) -> tuple[list[str], list[tuple[str, str, str]]]:
        matches = filter_markdown_files(self.save_files, self.save_query)
        pos_tag = f"(add to {self.config.save_position})"
        opts: list[tuple[str, str, str]] = [(fn, pos_tag, "existing") for fn in matches]
        q = self.save_query.strip()
        if q:
            q_md = q.lower() if q.lower().endswith(".md") else f"{q.lower()}.md"
            exact = any(fn.lower() == q_md for fn in self.save_files)
            if not exact:
                target_lbl = q if q.lower().endswith(".md") else f"{q}.md"
                opts.append((f"+ Create {target_lbl}", "(new file)", "create"))
        return matches, opts

    def yank_focused_markdown(self) -> None:
        resolved = self._focused_triage_target(full_conversation=False, promote=False)
        if resolved is None:
            return
        target, inc_comments, _cid, _noun = resolved
        md = format_post_markdown(target, include_thread=True, include_comments=inc_comments)
        ok, detail = copy_to_clipboard(md)
        if ok:
            self.set_flash("Yanked Markdown to clipboard")
        else:
            self.set_flash(f"Could not yank ({detail})", error=True)

    def open_or_copy_links(self, action: str) -> None:
        item = self.focused_item_for_links()
        if item is None:
            return
        urls = extract_item_urls(item)
        if not urls:
            self.set_flash("No https:// link on this item", error=True)
            return
        if len(urls) == 1:
            self._execute_url_action(action, urls[0][1])
            return
        self.url_mode = action
        self.url_choices = urls[:9]
        self.url_pick = 0
        self.set_flash("")

    def _execute_url_action(self, action: str, url: str) -> None:
        self.url_mode = ""
        self.url_choices = []
        if action == "copy":
            ok, detail = copy_to_clipboard(url)
            if ok:
                self.set_flash(f"Copied: {url}")
            else:
                self.set_flash(f"Could not copy ({detail}) — {url}", error=True)
        else:
            if open_url_detached(url):
                self.set_flash(f"Opened in browser: {url}")
            else:
                self.set_flash(f"Link: {url}")

    def handle_key(self, wch: str | int, view_h: int) -> str | None:
        """Process one `get_wch()` event. Returns `'quit_commit'`, `'quit_discard'`, or `None`."""
        self.user_interacted = True

        if self.show_help:
            self.show_help = False
            return None

        if self.confirm_mark_all:
            self.confirm_mark_all = False
            if wch in ("y", "Y"):
                v = self.tab_views[self.active_tab]
                for p in self.tab_posts.get(self.active_tab, []):
                    if p.id not in self.session_kept:
                        v.viewed_here.add(p.id)
                        v.later_only_promoted.discard(p.id)
                self.set_flash("Marked tab read — press q to commit, or Q to discard")
            else:
                self.set_flash("Cancelled")
            return None

        if self.url_mode:
            self._handle_url_picker_key(wch)
            return None

        if self.save_mode:
            self._handle_save_picker_key(wch)
            return None

        if self.search_mode:
            self._handle_search_prompt_key(wch, view_h)
            return None

        self.set_flash("")
        v = self.active_view()

        if wch == "q":
            self.commit_session_reads()
            return "quit_commit"
        if wch == "Q":
            return "quit_discard"
        if wch == "?":
            self.show_help = True
            return None

        if isinstance(wch, str) and wch in ("1", "2", "3", "4"):
            self.switch_tab(TABS[int(wch) - 1], view_h)
            return None

        if wch == "\x1b":
            if v.search_terms:
                v.clear_search()
                self.set_flash("Search cleared")
            elif self.conv is not None:
                self.close_conversation(view_h)
            return None

        if self.conv is not None and wch in (curses.KEY_LEFT, "h", "\x7f", "\x08", curses.KEY_BACKSPACE):
            self.close_conversation(view_h)
            return None

        if self.conv is None:
            if wch in ("\t", curses.KEY_RIGHT, "l"):
                idx = TABS.index(self.active_tab)
                self.switch_tab(TABS[(idx + 1) % len(TABS)], view_h)
                return None
            if wch in (curses.KEY_LEFT, "h") or (
                isinstance(wch, int) and wch == getattr(curses, "KEY_BTAB", -999)
            ):
                idx = TABS.index(self.active_tab)
                self.switch_tab(TABS[(idx - 1) % len(TABS)], view_h)
                return None

        if wch in (curses.KEY_DOWN, "j"):
            v.step_card(1, view_h, self.session_kept)
        elif wch in (curses.KEY_UP, "k"):
            v.step_card(-1, view_h, self.session_kept)
        elif wch == "]":
            v.skip_card(1, view_h, self.session_kept)
        elif wch == "[":
            v.skip_card(-1, view_h, self.session_kept)
        elif wch in ("\x04", "J"):
            v.scroll_lines(max(1, view_h // 2), view_h, self.session_kept)
        elif wch in ("\x15", "K"):
            v.scroll_lines(-max(1, view_h // 2), view_h, self.session_kept)
        elif wch in (curses.KEY_NPAGE, " "):
            v.scroll_lines(max(1, view_h - 2), view_h, self.session_kept)
        elif wch == curses.KEY_PPAGE:
            v.scroll_lines(-max(1, view_h - 2), view_h, self.session_kept)
        elif wch in (curses.KEY_HOME, "g"):
            v.jump_edge(False, view_h, self.session_kept)
        elif wch in (curses.KEY_END, "G"):
            v.jump_edge(True, view_h, self.session_kept)
        elif wch in ("\n", "\r", curses.KEY_ENTER, "t"):
            if self.conv is None:
                self.open_conversation(view_h)
        elif wch == "b":
            self.toggle_later_focused(view_h)
        elif wch == "d":
            self.remove_from_later_key(view_h)
        elif wch == "u":
            self.toggle_keep_unread()
        elif wch == "s":
            self.open_save_picker(full_conversation=False)
        elif wch == "S":
            self.open_save_picker(full_conversation=True)
        elif wch == "y":
            self.yank_focused_markdown()
        elif wch == "i":
            self.start_ocr_focused()
        elif wch == "c":
            self.open_or_copy_links("copy")
        elif wch == "o":
            self.open_or_copy_links("open")
        elif wch == "/":
            self.search_mode = True
            self.search_query = ""
        elif wch in ("n", "N"):
            if v.search_terms:
                pos, tot = v.step_search(1 if wch == "n" else -1, view_h, self.session_kept)
                if tot:
                    self.set_flash(f"Match {pos}/{tot} for '{' '.join(v.search_terms)}'")
                else:
                    self.set_flash("No matches", error=True)
            else:
                self.set_flash("No active search — press / to search")
        elif wch == "A":
            if self.conv is not None:
                self.set_flash("Return to Feed View (Esc) to mark a tab read")
            elif self.active_tab not in FEEDS:
                self.set_flash(f"{TAB_LABELS[self.active_tab]} is a local queue/archive — nothing to mark read")
            elif self.tab_posts.get(self.active_tab):
                self.confirm_mark_all = True
        elif wch == "r":
            if self.conv is not None:
                self.start_thread_fetch(self.conv.focal_post)
            else:
                self.start_feed_sync()
        return None

    def _handle_url_picker_key(self, wch: str | int) -> None:
        action = self.url_mode
        if wch == "\x1b":
            self.url_mode = ""
            self.url_choices = []
            return
        if wch in (curses.KEY_UP, "k", "\x10"):
            self.url_pick = max(0, self.url_pick - 1)
            return
        if wch in (curses.KEY_DOWN, "j", "\x0e"):
            self.url_pick = min(len(self.url_choices) - 1, self.url_pick + 1)
            return
        if wch in ("\n", "\r", curses.KEY_ENTER) or (action == "open" and wch == "o") or (action == "copy" and wch == "c"):
            self._execute_url_action(action, self.url_choices[self.url_pick][1])
            return
        if isinstance(wch, str) and len(wch) == 1 and "1" <= wch <= "9":
            idx = int(wch) - 1
            if idx < len(self.url_choices):
                self._execute_url_action(action, self.url_choices[idx][1])

    def _sync_save_window(self, num_opts: int) -> None:
        if num_opts <= 0:
            self.save_pick = 0
            self.save_scroll = 0
            return
        self.save_pick = max(0, min(self.save_pick, num_opts - 1))
        if self.save_pick < self.save_scroll:
            self.save_scroll = self.save_pick
        elif self.save_pick >= self.save_scroll + 3:
            self.save_scroll = self.save_pick - 2
        self.save_scroll = max(0, min(self.save_scroll, max(0, num_opts - 3)))

    def _handle_save_picker_key(self, wch: str | int) -> None:
        matches, options = self.save_options()
        self._sync_save_window(len(options))
        if wch == "\x1b":
            self.save_mode = False
            self.save_query = ""
            self.save_scroll = 0
            self.save_target_post = None
            self.set_flash("")
            return
        if wch in (curses.KEY_UP, "\x10"):
            if options:
                self.save_pick = max(0, self.save_pick - 1)
                self._sync_save_window(len(options))
            self.set_flash("")
            return
        if wch in (curses.KEY_DOWN, "\x0e"):
            if options:
                self.save_pick = min(len(options) - 1, self.save_pick + 1)
                self._sync_save_window(len(options))
            self.set_flash("")
            return
        if wch == "\t":
            completed = ""
            if options and options[self.save_pick][2] == "existing":
                completed = options[self.save_pick][0]
            elif matches:
                completed = matches[0]
            if completed:
                self.save_query = completed
                self.save_pick = 0
                self.save_scroll = 0
            self.set_flash("")
            return
        if wch in (curses.KEY_BACKSPACE, "\x7f", "\x08"):
            self.save_query = self.save_query[:-1]
            self.save_pick = 0
            self.save_scroll = 0
            self.set_flash("")
            return
        if wch in ("\n", "\r", curses.KEY_ENTER):
            chosen = ""
            if options and self.save_pick < len(options):
                lbl, _tag, kind = options[self.save_pick]
                if kind == "existing":
                    chosen = lbl
                elif kind == "create":
                    chosen = self.save_query.strip()
            if not chosen:
                chosen = self.save_query.strip()
            if not chosen:
                return
            target_post = self.save_target_post
            if target_post is None:
                self.save_mode = False
                return
            try:
                res = save_post_to_markdown(
                    target_post,
                    self.notes_dir,
                    chosen,
                    include_thread=True,
                    include_comments=self.save_include_comments,
                    position=self.config.save_position,
                )
            except (ValueError, OSError) as exc:
                self.set_flash(f"Cannot save: {exc}", error=True)
                return

            try:
                disp = res.path.relative_to(self.notes_dir.resolve()).as_posix()
            except ValueError:
                disp = res.path.name
            self.mru_notes = [disp] + [f for f in self.mru_notes if f != disp]
            if self.save_card_id:
                self.session_saved.add(self.save_card_id)
            self.save_mode = False
            self.save_query = ""
            self.save_scroll = 0
            self.save_target_post = None

            for tab in TABS:
                fp = self.focused_feed_post(tab)
                pid = fp.id if fp else ""
                self._relayout_tab(
                    tab,
                    preserve_id=pid,
                    preserve_offset=self._card_scroll_offset(self.tab_views[tab], pid),
                )
            if self.conv is not None:
                fc = self.focused_conversation_card()
                cid = fc.card_id if fc else ""
                self._relayout_conversation(
                    preserve_id=cid,
                    preserve_offset=self._card_scroll_offset(self.conv.view, cid),
                )

            if res.duplicate:
                self.set_flash(f"Already saved in {disp}")
            elif res.created:
                self.set_flash(f"Created {disp} and saved {self.save_noun}")
            else:
                self.set_flash(f"Saved {self.save_noun} to {disp} ({self.config.save_position})")
            return

        if isinstance(wch, str) and len(wch) == 1 and wch.isprintable():
            self.save_query += wch
            self.save_pick = 0
            self.save_scroll = 0
            self.set_flash("")

    def _handle_search_prompt_key(self, wch: str | int, view_h: int) -> None:
        if wch == "\x1b":
            self.search_mode = False
            self.search_query = ""
            return
        if wch in (curses.KEY_BACKSPACE, "\x7f", "\x08"):
            self.search_query = self.search_query[:-1]
            return
        if wch in ("\n", "\r", curses.KEY_ENTER):
            q = self.search_query.strip()
            self.search_mode = False
            v = self.active_view()
            if not q:
                v.clear_search()
                return
            pos, total = v.apply_search(q, view_h, self.session_kept)
            if total:
                self.set_flash(f"Match {pos}/{total} for '{q}' (n/N next/prev, Esc clear)")
            else:
                v.clear_search()
                self.set_flash(f"No matches for '{q}'", error=True)
            return
        if isinstance(wch, str) and len(wch) == 1 and wch.isprintable():
            self.search_query += wch


class TUIApp:
    """Thin curses view & UTF-8 `get_wch()` event loop around `TUIController`."""

    def __init__(self, controller: TUIController) -> None:
        self.ctrl = controller
        self.use_color = False

    def _init_colors(self) -> None:
        if os.environ.get("NO_COLOR") is not None or not curses.has_colors():
            self.use_color = False
            return
        curses.start_color()
        curses.use_default_colors()
        curses.init_pair(1, curses.COLOR_YELLOW, -1)
        curses.init_pair(2, curses.COLOR_CYAN, -1)
        curses.init_pair(3, curses.COLOR_GREEN, -1)
        curses.init_pair(4, curses.COLOR_RED, -1)
        self.use_color = True

    def _attr(self, pair: int = 0, *, bold: bool = False, dim: bool = False, reverse: bool = False) -> int:
        a = 0
        if self.use_color and pair:
            a |= curses.color_pair(pair)
        if bold:
            a |= curses.A_BOLD
        if dim:
            a |= curses.A_DIM
        if reverse:
            a |= curses.A_REVERSE
        return a

    def _safe_addstr(
        self,
        stdscr: curses.window,
        y: int,
        x: int,
        text: str,
        attr: int = 0,
        *,
        max_col: int | None = None,
    ) -> None:
        max_y, max_x = stdscr.getmaxyx()
        bound_x = min(max_x, max_col) if max_col is not None else max_x
        if y < 0 or y >= max_y or x >= bound_x:
            return
        avail = bound_x - x
        if bound_x == max_x and y == max_y - 1 and avail > 0:
            avail = max(0, avail - 1)
        if avail <= 0:
            return
        clipped = trim_to_cells(text, avail)
        if not clipped:
            return
        with contextlib.suppress(curses.error):
            stdscr.addstr(y, x, clipped, attr)

    def _draw_highlighted(
        self,
        stdscr: curses.window,
        y: int,
        x: int,
        text: str,
        base_attr: int,
        terms: list[str],
        *,
        max_col: int | None = None,
    ) -> None:
        if not text:
            return
        spans = find_highlight_spans(text, terms)
        if not spans:
            self._safe_addstr(stdscr, y, x, text, base_attr, max_col=max_col)
            return
        cur_x = x
        idx = 0
        hl_attr = base_attr | curses.A_REVERSE
        for s, e in spans:
            if max_col is not None and cur_x >= max_col:
                return
            if s > idx:
                pre = text[idx:s]
                self._safe_addstr(stdscr, y, cur_x, pre, base_attr, max_col=max_col)
                cur_x += cell_width(pre)
            if max_col is not None and cur_x >= max_col:
                return
            hit = text[s:e]
            self._safe_addstr(stdscr, y, cur_x, hit, hl_attr, max_col=max_col)
            cur_x += cell_width(hit)
            idx = e
        if idx < len(text) and (max_col is None or cur_x < max_col):
            self._safe_addstr(stdscr, y, cur_x, text[idx:], base_attr, max_col=max_col)

    def _footer_rows(self) -> int:
        if self.ctrl.save_mode:
            return 6
        if self.ctrl.url_mode:
            return min(5, len(self.ctrl.url_choices) + 2)
        if self.ctrl.search_mode or self.ctrl.confirm_mark_all:
            return 2
        return 1

    def _body_bounds(self, max_y: int) -> tuple[int, int]:
        top = 1
        bottom = max(top + 1, max_y - self._footer_rows())
        return top, bottom

    def _display_notes_dir(self) -> str:
        home = Path.home().resolve()
        try:
            rel = self.ctrl.notes_dir.relative_to(home)
            return "~" if str(rel) == "." else f"~/{rel}"
        except ValueError:
            return str(self.ctrl.notes_dir)

    def _draw_top_bar(self, stdscr: curses.window) -> None:
        left_x = 2
        right_edge = left_x + self.ctrl.col_width
        x = left_x

        if self.ctrl.conv is not None:
            focal = self.ctrl.conv.focal_post
            back = "[← Thread]"
            self._safe_addstr(stdscr, 0, x, back, self._attr(1, bold=True))
            x += cell_width(back) + 2
            who = f"@{focal.author_handle}" if focal.author_handle else focal.author_name
            rep_n = len(focal.comments)
            sub = f"{who} · {rep_n} " + ("reply" if rep_n == 1 else "replies")
            self._safe_addstr(stdscr, 0, x, trim_to_cells(sub, max(0, right_edge - x - 14)), self._attr(0, dim=True))
            v = self.ctrl.conv.view
            right_candidates = [f"Card {v.focused_idx + 1}/{len(v.spans)}"]
        else:
            compact_tabs = self.ctrl.col_width < 60
            for idx, tab in enumerate(TABS, start=1):
                lbl = TAB_LABELS[tab] if compact_tabs else f"{idx} {TAB_LABELS[tab]}"
                if tab == self.ctrl.active_tab:
                    tok = f"[{lbl}]"
                    self._safe_addstr(stdscr, 0, x, tok, self._attr(1, bold=True))
                    x += cell_width(tok) + 2
                else:
                    self._safe_addstr(stdscr, 0, x, lbl, self._attr(0, dim=True))
                    x += cell_width(lbl) + 2

            tab = self.ctrl.active_tab
            posts = self.ctrl.tab_posts.get(tab, [])
            if tab == READ_TAB:
                right_candidates = [f"{len(posts)} read"]
            elif tab == LATER_TAB:
                right_candidates = [f"{len(posts)} later"]
            else:
                v = self.ctrl.tab_views[tab]
                vis_ids = {p.id for p in posts}
                read_here = len((v.viewed_here - self.ctrl.session_kept) & vis_ids)
                oldest = format_short_date_epoch(min((p.sort_timestamp() for p in posts), default=0.0))
                full_s = f"{len(posts)} unread since {oldest}" if (posts and oldest) else f"{len(posts)} unread"
                if read_here:
                    right_candidates = [
                        f"{full_s} · {read_here} read",
                        f"{len(posts)} unread · {read_here} read",
                        f"{len(posts)} unread",
                    ]
                else:
                    right_candidates = [full_s, f"{len(posts)} unread"]

        avail = right_edge - (x + 1)
        chosen = next((c for c in right_candidates if cell_width(c) <= avail), "")
        if chosen:
            rx = right_edge - cell_width(chosen)
            self._safe_addstr(stdscr, 0, rx, chosen, self._attr(0, dim=True))

    def _draw_body(self, stdscr: curses.window, max_y: int) -> int:
        top, bottom = self._body_bounds(max_y)
        view_h = max(1, bottom - top)
        v = self.ctrl.active_view()
        v.clamp_scroll(view_h)
        col_w = self.ctrl.col_width

        if not v.spans:
            if self.ctrl.active_tab == LATER_TAB:
                msg = "No posts queued in Later."
                sub = "Press 'b' on any post in For You, Following, Read, or a thread to queue it here."
            elif self.ctrl.active_tab == READ_TAB:
                msg = "No read posts archived yet."
                sub = "Read posts move here when you quit with 'q' or refresh with 'r'."
            else:
                msg = f"All caught up in {TAB_LABELS[self.ctrl.active_tab]}."
                sub = "Press 'r' to sync, 1-4 to switch tabs, or 'q' to quit."
            self._safe_addstr(stdscr, top + 1, 4, trim_to_cells(msg, col_w - 2), self._attr(0, bold=True))
            self._safe_addstr(stdscr, top + 3, 4, trim_to_cells(sub, col_w - 2), self._attr(0, dim=True))
            return view_h

        v.note_viewport(view_h, self.ctrl.session_kept)
        visible = v.lines[v.scroll_y : v.scroll_y + view_h]
        terms = v.search_terms
        in_conv = self.ctrl.conv is not None
        right_edge = 2 + col_w

        for row_off, rline in enumerate(visible):
            y = top + row_off
            if rline.kind == "date_banner":
                pfx = f"━━ {rline.text} "
                tail = "━" * max(0, col_w - cell_width(pfx))
                self._safe_addstr(stdscr, y, 2, pfx + tail, self._attr(0, bold=True, dim=True), max_col=right_edge)
                continue
            if rline.kind == "divider":
                self._safe_addstr(stdscr, y, 2, "─" * col_w, self._attr(0, dim=True), max_col=right_edge)
                continue

            is_focused = rline.card_idx == v.focused_idx
            if is_focused:
                self._safe_addstr(stdscr, y, 2, "▎", self._attr(1, bold=True), max_col=right_edge)

            conv_dim = in_conv and not is_focused
            x = 4
            if rline.kind == "conn":
                self._safe_addstr(stdscr, y, x, rline.text, self._attr(2, dim=conv_dim), max_col=right_edge)
            elif rline.kind == "banner":
                self._draw_highlighted(stdscr, y, x, rline.text, self._attr(2, dim=True), terms, max_col=right_edge)
            elif rline.kind == "header":
                cur_x = x
                is_dim = rline.dim or conv_dim
                if rline.prefix:
                    self._safe_addstr(
                        stdscr,
                        y,
                        cur_x,
                        rline.prefix,
                        self._attr(2, bold=("●" in rline.prefix and not is_dim), dim=is_dim),
                        max_col=right_edge,
                    )
                    cur_x += cell_width(rline.prefix)
                name_attr = self._attr(0, dim=is_dim, bold=not is_dim)
                self._draw_highlighted(stdscr, y, cur_x, rline.text, name_attr, terms, max_col=right_edge)
                cur_x += cell_width(rline.text) + 2
                if rline.meta:
                    self._draw_highlighted(stdscr, y, cur_x, rline.meta, self._attr(0, dim=True), terms, max_col=right_edge)
                    cur_x += cell_width(rline.meta) + 2
                if rline.badge:
                    self._safe_addstr(stdscr, y, cur_x, rline.badge, self._attr(2, bold=not conv_dim, dim=conv_dim), max_col=right_edge)
            elif rline.kind == "body":
                cur_x = x
                if rline.prefix:
                    if rline.prefix.strip():
                        self._safe_addstr(stdscr, y, cur_x, rline.prefix, self._attr(2, dim=conv_dim), max_col=right_edge)
                    cur_x += cell_width(rline.prefix)
                b_attr = self._attr(0, dim=(rline.dim or conv_dim))
                self._draw_highlighted(stdscr, y, cur_x, rline.text, b_attr, terms, max_col=right_edge)
            elif rline.kind == "part_sep":
                self._safe_addstr(stdscr, y, x + cell_width(rline.prefix), rline.text, self._attr(2, dim=True), max_col=right_edge)
            elif rline.kind == "quote":
                pfx = rline.prefix or "┃ "
                lead = len(pfx) - len(pfx.lstrip(" "))
                self._safe_addstr(stdscr, y, x + lead, pfx[lead:], self._attr(2, dim=True), max_col=right_edge)
                tx = x + cell_width(pfx)
                q_attr = self._attr(0, dim=True) if rline.dim else self._attr(0, bold=not conv_dim, dim=conv_dim)
                self._draw_highlighted(stdscr, y, tx, rline.text, q_attr, terms, max_col=right_edge)
                if rline.meta:
                    self._draw_highlighted(
                        stdscr, y, tx + cell_width(rline.text) + 2, rline.meta, self._attr(0, dim=True), terms, max_col=right_edge
                    )
            elif rline.kind == "media":
                cur_x = x
                if rline.prefix:
                    if rline.prefix.strip():
                        lead = len(rline.prefix) - len(rline.prefix.lstrip(" "))
                        self._safe_addstr(stdscr, y, cur_x + lead, rline.prefix[lead:], self._attr(2, dim=conv_dim), max_col=right_edge)
                    cur_x += cell_width(rline.prefix)
                self._safe_addstr(stdscr, y, cur_x, rline.text, self._attr(2, bold=not conv_dim, dim=conv_dim), max_col=right_edge)
            elif rline.kind == "meta_note":
                pfx = rline.prefix or "┃ "
                lead = len(pfx) - len(pfx.lstrip(" "))
                self._safe_addstr(stdscr, y, x + lead, pfx[lead:], self._attr(2, dim=True), max_col=right_edge)
                tx = x + cell_width(pfx)
                if rline.badge:
                    self._safe_addstr(stdscr, y, tx, rline.badge, self._attr(2, dim=True), max_col=right_edge)
                    tx += cell_width(rline.badge)
                m_attr = self._attr(0, dim=(rline.dim or conv_dim))
                self._draw_highlighted(stdscr, y, tx, rline.text, m_attr, terms, max_col=right_edge)

        return view_h

    def _draw_footer(self, stdscr: curses.window, max_y: int) -> None:
        left_x = 2
        col_w = self.ctrl.col_width
        right_edge = left_x + col_w
        rule = "─" * col_w

        if self.ctrl.save_mode:
            base = max_y - 6
            self._safe_addstr(stdscr, base, left_x, rule, self._attr(0, dim=True))
            raw_pfx = f"Save {self.ctrl.save_noun} to {self._display_notes_dir()}/: "
            pfx = trim_to_cells(raw_pfx, max(12, col_w - 14))
            matches, opts = self.ctrl.save_options()
            ghost = ghost_completion(self.ctrl.save_query, matches)
            self._safe_addstr(stdscr, base + 1, left_x, pfx, self._attr(0, dim=True))
            pfx_w = cell_width(pfx)
            q_budget = max(2, col_w - pfx_w - 1)
            vis_q = self.ctrl.save_query
            if cell_width(vis_q) > q_budget:
                acc = 0
                tail_chars: list[str] = []
                for ch in reversed(vis_q):
                    w = _char_width(ch)
                    if acc + w > q_budget - 1:
                        break
                    tail_chars.append(ch)
                    acc += w
                vis_q = "…" + "".join(reversed(tail_chars))
                ghost = ""
            qx = left_x + pfx_w
            self._safe_addstr(stdscr, base + 1, qx, vis_q, self._attr(0, bold=True))
            cx = qx + cell_width(vis_q)
            if cx < right_edge:
                self._safe_addstr(stdscr, base + 1, cx, " ", self._attr(0, reverse=True))
            rem_ghost = right_edge - (cx + 1)
            if ghost and rem_ghost > 0:
                self._safe_addstr(stdscr, base + 1, cx + 1, trim_to_cells(ghost, rem_ghost), self._attr(0, dim=True))

            self.ctrl._sync_save_window(len(opts))
            win_start = self.ctrl.save_scroll
            vis_opts = opts[win_start : win_start + 3]
            for off, (lbl, tag, _kind) in enumerate(vis_opts):
                y = base + 2 + off
                sel = (win_start + off) == self.ctrl.save_pick
                caret = "> " if sel else "  "
                attr = self._attr(1, bold=True) if sel else self._attr(0)
                self._safe_addstr(stdscr, y, left_x, trim_to_cells(caret + lbl, col_w - 16), attr)
                if tag and cell_width(caret + lbl) + cell_width(tag) + 2 <= col_w:
                    self._safe_addstr(stdscr, y, right_edge - cell_width(tag), tag, self._attr(0, dim=True))
            if len(vis_opts) < 3 and not self.ctrl.save_query.strip():
                hint_y = base + 2 + len(vis_opts)
                hint_txt = (
                    "  + Type filename to create a .md file"
                    if not vis_opts
                    else "  + Type a new filename to create a .md file"
                )
                self._safe_addstr(stdscr, hint_y, left_x, trim_to_cells(hint_txt, col_w), self._attr(0, dim=True))

            counter = f"{self.ctrl.save_pick + 1}/{len(opts)}" if len(opts) > 3 else ""
            c_w = (cell_width(counter) + 2) if counter else 0
            left_budget = max(10, col_w - c_w)
            if self.ctrl.flash_msg:
                f_attr = self._attr(4, bold=True) if self.ctrl.flash_is_error else self._attr(3, bold=True)
                self._safe_addstr(stdscr, max_y - 1, left_x, trim_to_cells(self.ctrl.flash_msg, left_budget), f_attr)
            else:
                self._safe_addstr(
                    stdscr,
                    max_y - 1,
                    left_x,
                    trim_to_cells("Tab Fill · ↑↓/^n/^p Pick · Enter Save · Esc Cancel", left_budget),
                    self._attr(0, dim=True),
                )
            if counter and c_w <= col_w:
                self._safe_addstr(
                    stdscr,
                    max_y - 1,
                    right_edge - cell_width(counter),
                    counter,
                    self._attr(0, dim=True),
                )
            return

        if self.ctrl.url_mode:
            rows_n = min(5, len(self.ctrl.url_choices) + 2)
            base = max_y - rows_n
            self._safe_addstr(stdscr, base, left_x, rule, self._attr(0, dim=True))
            verb = "Copy link" if self.ctrl.url_mode == "copy" else "Open link"
            hdr = f"{verb} (1-{len(self.ctrl.url_choices)}, ↑↓/Enter, Esc cancel):"
            self._safe_addstr(stdscr, base + 1, left_x, trim_to_cells(hdr, col_w), self._attr(1, bold=True))
            vis_slots = rows_n - 2
            start_i = max(0, min(self.ctrl.url_pick - vis_slots + 1, len(self.ctrl.url_choices) - vis_slots))
            for off, idx in enumerate(range(start_i, min(len(self.ctrl.url_choices), start_i + vis_slots))):
                lbl, u = self.ctrl.url_choices[idx]
                sel = idx == self.ctrl.url_pick
                caret = ">" if sel else " "
                line_s = f"{caret}[{idx + 1}] {lbl}: {u}"
                attr = self._attr(1, bold=True) if sel else self._attr(0)
                self._safe_addstr(stdscr, base + 2 + off, left_x, trim_to_cells(line_s, col_w), attr)
            return

        if self.ctrl.search_mode:
            self._safe_addstr(stdscr, max_y - 2, left_x, rule, self._attr(0, dim=True))
            q_budget = max(3, col_w - 1)
            prompt = f"/{self.ctrl.search_query}"
            if cell_width(prompt) > q_budget:
                acc = 0
                tail_chars = []
                for ch in reversed(self.ctrl.search_query):
                    w = _char_width(ch)
                    if acc + w > q_budget - 2:
                        break
                    tail_chars.append(ch)
                    acc += w
                prompt = "/…" + "".join(reversed(tail_chars))
            self._safe_addstr(stdscr, max_y - 1, left_x, prompt, self._attr(1, bold=True))
            cx = left_x + cell_width(prompt)
            if cx < right_edge:
                self._safe_addstr(stdscr, max_y - 1, cx, " ", self._attr(0, reverse=True))
            return

        if self.ctrl.confirm_mark_all:
            self._safe_addstr(stdscr, max_y - 2, left_x, rule, self._attr(0, dim=True))
            self._safe_addstr(
                stdscr,
                max_y - 1,
                left_x,
                trim_to_cells("Mark every post in this tab read?  y Yes · n Cancel", col_w),
                self._attr(1, bold=True),
            )
            return

        v = self.ctrl.active_view()
        counter_parts: list[str] = []
        if v.search_terms:
            pos_s = str(v.search_match_pos + 1) if v.search_match_pos >= 0 else "0"
            counter_parts.append(f"[{pos_s}/{len(v.search_matches)}]")
        if v.spans:
            counter_parts.append(f"{v.focused_idx + 1}/{len(v.spans)}")
        counter = " ".join(counter_parts)
        c_w = (cell_width(counter) + 2) if counter else 0
        left_budget = max(10, col_w - c_w)

        busy = self.ctrl.busy_message()
        if self.ctrl.flash_msg:
            f_attr = self._attr(4, bold=True) if self.ctrl.flash_is_error else self._attr(3, bold=True)
            msg = f"{self.ctrl.flash_msg}  ({busy})" if busy else self.ctrl.flash_msg
            self._safe_addstr(stdscr, max_y - 1, left_x, trim_to_cells(msg, left_budget), f_attr)
        elif busy:
            self._safe_addstr(stdscr, max_y - 1, left_x, trim_to_cells(busy, left_budget), self._attr(1, bold=True))
        elif self.ctrl.conv is not None:
            hints = "j/k Card · s Save · S All · i OCR · b Later · o/c Link · Esc Back"
            self._safe_addstr(stdscr, max_y - 1, left_x, trim_to_cells(hints, left_budget), self._attr(0, dim=True))
        elif self.ctrl.active_tab == LATER_TAB:
            hints = "j/k Move · Enter Thread · i OCR · o/c Link · b/d Remove · ? Help"
            self._safe_addstr(stdscr, max_y - 1, left_x, trim_to_cells(hints, left_budget), self._attr(0, dim=True))
        else:
            hints = "j/k Move · ]/[ Skip · Enter Thread · i OCR · b Later · s Save · ? Help"
            self._safe_addstr(stdscr, max_y - 1, left_x, trim_to_cells(hints, left_budget), self._attr(0, dim=True))

        if counter:
            self._safe_addstr(stdscr, max_y - 1, right_edge - cell_width(counter), counter, self._attr(0, dim=True))

    def _draw_help_overlay(self, stdscr: curses.window, max_y: int, max_x: int) -> None:
        rows = [
            f"xskim v{__version__} — keyboard shortcuts",
            "",
            "Navigation",
            "  ↑/↓ (j/k)          Scroll tall card or step card-by-card",
            "  ] / [              Skip directly to next / prev post header",
            "  J/K (^d/^u)        Half-page down / up",
            "  Space / PgDn/PgUp  Full-page down / up",
            "  Home/End (g/G)     Jump to top / bottom",
            "  ←/→ (h/l, Tab,1-4) Switch 1 For You | 2 Following | 3 Later | 4 Read",
            "  / (n/N, Esc)       Multi-word search, next/prev match, clear",
            "",
            "Conversation View & Triage",
            "  Enter (or t)       Open Conversation View (Esc / ← / h to return)",
            "  s / S              Save card or full thread to .md",
            "  y / i              Yank card Markdown / Run OCR on card images",
            "  b  (d in Later)    Toggle focal post in Later queue",
            "  o / c              Open / copy link (1-9 picker when 2+ URLs)",
            "  u                  Keep unread across feeds",
            "  r / A              Refresh (commits viewed in Feed View) / Mark tab read",
            "  q / Q (or ^C)      Quit & commit reads / Quit without committing",
            "",
            f"Notes: {self._display_notes_dir()}/ ({self.ctrl.config.save_position}) · Any key to close",
        ]
        inner_w = min(max_x - 6, max(cell_width(r) for r in rows) + 2)
        box_w = inner_w + 2
        inner_h = min(max_y - 4, len(rows))
        box_h = inner_h + 2
        sy = max(0, (max_y - box_h) // 2)
        sx = max(0, (max_x - box_w) // 2)

        border_attr = self._attr(2, bold=True)
        self._safe_addstr(stdscr, sy, sx, "┌" + ("─" * inner_w) + "┐", border_attr)
        for i in range(inner_h):
            line = trim_to_cells(rows[i], inner_w - 2)
            pad = " " * max(0, inner_w - 1 - cell_width(line))
            self._safe_addstr(stdscr, sy + 1 + i, sx, "│", border_attr)
            txt_attr = self._attr(1, bold=True) if i == 0 else self._attr(0)
            self._safe_addstr(stdscr, sy + 1 + i, sx + 1, " " + line + pad, txt_attr)
            self._safe_addstr(stdscr, sy + 1 + i, sx + inner_w + 1, "│", border_attr)
        self._safe_addstr(stdscr, sy + box_h - 1, sx, "└" + ("─" * inner_w) + "┘", border_attr)

    def _has_open_modal(self) -> bool:
        return bool(
            self.ctrl.show_help
            or self.ctrl.confirm_mark_all
            or self.ctrl.save_mode
            or self.ctrl.url_mode
            or self.ctrl.search_mode
        )

    def draw_frame(self, stdscr: curses.window) -> int | None:
        stdscr.erase()
        max_y, max_x = stdscr.getmaxyx()
        if max_y < 8 or max_x < 36:
            self._safe_addstr(stdscr, 0, 0, "Resize terminal (min 36x8) or press q/Q to quit.")
            stdscr.refresh()
            return None
        top, bottom = self._body_bounds(max_y)
        view_h = max(1, bottom - top)
        self.ctrl.update_col_width(max_x, view_h)
        self._draw_top_bar(stdscr)
        self._draw_body(stdscr, max_y)
        self._draw_footer(stdscr, max_y)
        if self.ctrl.show_help:
            self._draw_help_overlay(stdscr, max_y, max_x)
        stdscr.refresh()
        return view_h

    def run(self, stdscr: curses.window) -> int:
        if hasattr(curses, "set_escdelay"):
            curses.set_escdelay(25)
        with contextlib.suppress(curses.error):
            curses.curs_set(0)
        stdscr.keypad(True)
        with contextlib.suppress(curses.error):
            curses.mousemask(curses.ALL_MOUSE_EVENTS)
        self._init_colors()

        shutdown_flag = {"triggered": False}
        prev_handlers: dict[int, Any] = {}

        if threading.current_thread() is threading.main_thread():
            def _on_shutdown_signal(_signum: int, _frame: object) -> None:
                shutdown_flag["triggered"] = True

            for sig_name in ("SIGTERM", "SIGHUP"):
                sig = getattr(signal, sig_name, None)
                if sig is not None:
                    with contextlib.suppress(OSError, ValueError):
                        prev_handlers[sig] = signal.getsignal(sig)
                        signal.signal(sig, _on_shutdown_signal)

        last_view_h = 20
        try:
            while True:
                if shutdown_flag["triggered"]:
                    if self.ctrl.user_interacted:
                        self.ctrl.commit_session_reads()
                    return 0

                self.ctrl.drain_network_queue(last_view_h)
                view_h = self.draw_frame(stdscr)
                if view_h is not None:
                    last_view_h = view_h

                stdscr.timeout(80 if self.ctrl.has_pending_network() else -1)
                try:
                    wch = stdscr.get_wch()
                except curses.error:
                    continue

                if shutdown_flag["triggered"]:
                    if self.ctrl.user_interacted:
                        self.ctrl.commit_session_reads()
                    return 0

                if wch == curses.KEY_RESIZE:
                    continue

                if view_h is None:
                    if wch == "q":
                        self.ctrl.commit_session_reads()
                        return 0
                    if wch == "Q":
                        return 0
                    continue

                if wch == curses.KEY_MOUSE:
                    try:
                        _id, _mx, _my, _mz, bstate = curses.getmouse()
                    except curses.error:
                        continue
                    if self._has_open_modal():
                        continue
                    self.ctrl.user_interacted = True
                    v = self.ctrl.active_view()
                    if bstate & curses.BUTTON4_PRESSED:
                        v.scroll_lines(-3, view_h, self.ctrl.session_kept)
                    elif bstate & getattr(curses, "BUTTON5_PRESSED", 0x200000):
                        v.scroll_lines(3, view_h, self.ctrl.session_kept)
                    continue

                outcome = self.ctrl.handle_key(wch, view_h)
                if outcome in ("quit_commit", "quit_discard"):
                    return 0
        except KeyboardInterrupt:
            return 0
        finally:
            self.ctrl.close_inflight_locks()
            for sig, prev in prev_handlers.items():
                with contextlib.suppress(OSError, ValueError):
                    signal.signal(sig, prev)


def run_tui(
    *,
    config: Config,
    db: StateDB,
    client: FeedFetcher,
    notes_dir: Path,
    initial_tab: str | None = None,
    initial_flash: str = "",
    initial_flash_error: bool = False,
    no_sync: bool = False,
) -> int:
    with contextlib.suppress(locale.Error):
        locale.setlocale(locale.LC_ALL, "")
    ctrl = TUIController(
        config=config,
        db=db,
        client=client,
        notes_dir=notes_dir,
        initial_tab=initial_tab,
        initial_flash=initial_flash,
        initial_flash_error=initial_flash_error,
        no_sync=no_sync,
    )
    app = TUIApp(ctrl)
    return curses.wrapper(app.run)


# ---------------------------------------------------------------------------
# Sync orchestration, OCR batch pass, & CLI subcommands
# ---------------------------------------------------------------------------

def make_client(config: Config, db: StateDB) -> XClient:
    try:
        auth = load_auth(config.auth_path)
    except Exception as exc:
        raise AdapterError(str(exc)) from exc
    qids, feats = db.load_graphql_overrides()
    return XClient(auth, query_ids=qids, features=feats)


def _fetch_feeds_network_only(
    client: FeedFetcher,
    known_by_feed: dict[str, set[str]],
    feeds: list[str],
    max_fetch: int,
) -> dict[str, tuple[list[Post] | None, Exception | None]]:
    """Fetch `feeds` in parallel on daemon threads without touching SQLite."""
    results: dict[str, tuple[list[Post] | None, Exception | None]] = {}

    def _one(feed: str) -> None:
        try:
            posts = client.fetch(feed, seen_ids=known_by_feed[feed], limit=max_fetch)
            results[feed] = (posts, None)
        except Exception as exc:
            results[feed] = (None, exc)

    if len(feeds) <= 1:
        for f in feeds:
            _one(f)
        return results

    threads = [threading.Thread(target=_one, args=(f,), daemon=True) for f in feeds]
    for t in threads:
        t.start()
    for t in threads:
        t.join()
    return results


def run_batch_ocr(
    db: StateDB,
    *,
    ocr_runner: Callable[[str], str] = ocr_image_url,
    max_workers: int = 2,
    print_summary: bool = False,
) -> tuple[int, int]:
    """Run local Tesseract OCR across unread/Later posts with un-checked images (max 2 workers)."""
    targets = db.posts_needing_ocr()
    jobs: list[tuple[str, str]] = []
    seen_jobs: set[tuple[str, str]] = set()
    for post in targets:
        for m in post.all_media_items():
            src = m.ocr_source_url()
            if src and not m.alt_text and not m.ocr_checked and not m.ocr_text:
                key = (post.id, src)
                if key not in seen_jobs:
                    seen_jobs.add(key)
                    jobs.append(key)

    if not jobs:
        if print_summary:
            print("OCR: 0 pending images")
        return 0, 0

    if ocr_runner is ocr_image_url and shutil.which("tesseract") is None:
        if print_summary:
            print("ocr skipped: tesseract not found (install package 'tesseract-ocr')", file=sys.stderr)
        return 0, 1

    done_cnt = 0
    err_cnt = 0
    with ThreadPoolExecutor(max_workers=max(1, min(2, max_workers))) as pool:
        future_map = {
            pool.submit(ocr_runner, img_url): (pid, img_url)
            for pid, img_url in jobs
        }
        for fut in as_completed(future_map):
            pid, img_url = future_map[fut]
            try:
                txt = fut.result()
                db.update_ocr_results(pid, {img_url: (txt, True)})
                done_cnt += 1
            except OCRPermanentError as exc:
                db.update_ocr_results(pid, {img_url: ("", True)})
                err_cnt += 1
                if print_summary:
                    print(f"ocr skipped ({pid}): {exc}", file=sys.stderr)
            except AdapterError as exc:
                err_cnt += 1
                if print_summary:
                    print(f"ocr error ({pid}): {exc}", file=sys.stderr)

    if print_summary:
        print(f"OCR: {done_cnt} processed, {err_cnt} errors")
    return done_cnt, err_cnt


def ingest_fetched_feeds(
    db: StateDB,
    feeds: Iterable[str],
    fetched: dict[str, tuple[list[Post] | None, Exception | None]],
    *,
    reraise_unexpected: bool = False,
) -> tuple[list[tuple[str, int, int]], list[str]]:
    """Ingest fetched feed results into `db` and record non-transient sync errors."""
    ingested: list[tuple[str, int, int]] = []
    errors: list[str] = []
    for feed in feeds:
        posts, exc = fetched[feed]
        if exc is None and posts is not None:
            added, merged = db.ingest(feed, posts)
            ingested.append((feed, added, len(merged)))
        elif isinstance(exc, NetworkTransientError):
            errors.append(f"{FEED_LABELS[feed]}: offline/transient ({exc})")
        elif isinstance(exc, AdapterError) or (exc is not None and not reraise_unexpected):
            db.record_sync_error(feed, str(exc))
            errors.append(f"{FEED_LABELS[feed]}: {exc}")
        elif exc is not None:
            raise exc
    return ingested, errors


def sync_feeds(
    config: Config,
    db: StateDB,
    client: FeedFetcher,
    feeds: list[str],
    *,
    allow_prompt: bool,
    print_counts: bool,
) -> tuple[FeedFetcher, list[str]]:
    """Parallel network fetch + single-thread SQLite ingest & per-feed error recording."""
    known_by_feed = {f: db.known_ids_for_sync(f) for f in feeds}
    fetched = _fetch_feeds_network_only(client, known_by_feed, feeds, config.max_fetch)

    auth_failed = [f for f in feeds if isinstance(fetched[f][1], AuthRejectedError)]
    if auth_failed and allow_prompt and isinstance(client, XClient) and sys.stdin.isatty() and sys.stdout.isatty():
        first_err = fetched[auth_failed[0]][1]
        print(f"\n{first_err}", file=sys.stderr)
        try:
            ans = input("Paste fresh X cookies now? [Y/n] ").strip().lower()
        except (EOFError, KeyboardInterrupt):
            ans = "n"
        if not ans or ans.startswith("y"):
            try:
                run_auth_setup(config.auth_path, db)
                client = make_client(config, db)
                retried = _fetch_feeds_network_only(
                    client,
                    {f: db.known_ids_for_sync(f) for f in auth_failed},
                    auth_failed,
                    config.max_fetch,
                )
                fetched.update(retried)
            except (ValueError, AdapterError, EOFError, KeyboardInterrupt) as exc2:
                print(f"{exc2}", file=sys.stderr)

    ingested, warnings = ingest_fetched_feeds(db, feeds, fetched, reraise_unexpected=True)
    if print_counts:
        for feed, added, total in ingested:
            print(f"{FEED_LABELS[feed]}: +{added} new ({total} unread)")
    return client, warnings


def cmd_sync(config: Config, db: StateDB, args: argparse.Namespace) -> int:
    requested = list(FEEDS) if args.feed == "all" else [args.feed]
    if_stale_hours: float | None = args.if_stale
    if if_stale_hours is not None and (not math.isfinite(if_stale_hours) or if_stale_hours <= 0.0):
        print("error: --if-stale HOURS must be a positive finite number", file=sys.stderr)
        return 1

    with acquire_sync_lock(config.state_dir, blocking=False) as lock_fd:
        if lock_fd is None:
            if if_stale_hours is not None:
                return 0
            print("sync skipped: another xskim sync is already running.", file=sys.stderr)
            return 1

        if if_stale_hours is not None:
            stale_feeds = [f for f in requested if db.is_feed_stale(f, if_stale_hours)]
            if not stale_feeds:
                if args.ocr:
                    run_batch_ocr(db, print_summary=True)
                return 0
            feeds_to_fetch = stale_feeds
        else:
            feeds_to_fetch = requested

        try:
            client = make_client(config, db)
        except AdapterError as exc:
            if if_stale_hours is not None:
                for f in feeds_to_fetch:
                    db.record_sync_error(f, str(exc))
            print(f"error: {exc}", file=sys.stderr)
            return 1

        _client, warnings = sync_feeds(
            config, db, client, feeds_to_fetch, allow_prompt=False, print_counts=True
        )
        for w in warnings:
            print(f"sync failed: {w}", file=sys.stderr)

        if args.ocr:
            run_batch_ocr(db, print_summary=True)

        return 1 if warnings else 0


def cmd_edit(config: Config) -> int:
    """Create default config.toml if missing, open in $VISUAL/$EDITOR/vi, validate on exit."""
    config.config_path.parent.mkdir(parents=True, exist_ok=True)
    if not config.config_path.exists():
        atomic_write(config.config_path, DEFAULT_CONFIG_TEMPLATE)

    editor_cmd = (os.environ.get("VISUAL") or os.environ.get("EDITOR") or "").strip()
    if editor_cmd:
        try:
            editor_args = shlex.split(editor_cmd)
        except ValueError as exc:
            print(f"error: invalid EDITOR/VISUAL ({exc})", file=sys.stderr)
            return 1
    else:
        editor_args = []
    if not editor_args:
        editor_args = [shutil.which("vi") or "vi"]
    try:
        res = subprocess.run([*editor_args, str(config.config_path)], check=False)
    except OSError as exc:
        print(f"error: could not launch editor ({exc})", file=sys.stderr)
        return 1
    if res.returncode != 0:
        return res.returncode
    try:
        load_config(config.config_path, state_dir=config.state_dir)
    except Exception as exc:
        print(f"config validation failed: {exc}", file=sys.stderr)
        return 1
    print(f"Validated {config.config_path}")
    return 0


def _resolve_curl_input(source_arg: str | None) -> tuple[str, str]:
    """Return `(raw_curl_text, source_label)` from file, stdin, clipboard, or raw TTY."""
    if source_arg and source_arg != "AUTO":
        p_str = source_arg[1:] if source_arg.startswith("@") else source_arg
        p = Path(p_str).expanduser()
        if not p.is_file():
            raise ValueError(f"cURL file not found: {p}")
        return p.read_text(encoding="utf-8"), str(p)

    if not sys.stdin.isatty():
        return sys.stdin.read(), "stdin"

    clip = _read_from_clipboard()
    if re.match(r"^\s*curl(?:\.exe)?(?:\s|$)", clip, flags=re.IGNORECASE):
        try:
            parse_curl_command(clip)
            return clip, "clipboard"
        except ValueError as exc:
            if "x.com" in clip.lower() or "twitter.com" in clip.lower():
                raise ValueError(f"clipboard cURL invalid: {exc}") from exc

    raw = _read_tty_hidden_multiline(
        "Paste 'Copy as cURL (bash)' from DevTools, then press Enter twice (or Ctrl+D) — input hidden:"
    )
    return raw, "terminal paste"


def cmd_auth(config: Config, db: StateDB, args: argparse.Namespace) -> int:
    auth_path = config.auth_path
    if args.clear:
        db.clear_graphql_overrides()
        db.clear_sync_errors()
        if auth_path.exists():
            auth_path.unlink()
            print(f"Removed {auth_path} and cleared stored GraphQL overrides")
        else:
            print(f"No credentials file at {auth_path} (cleared stored GraphQL overrides)")
        return 0

    if args.status:
        if not auth_path.exists():
            print(f"No credentials stored ({auth_path}). Run 'xskim auth' or 'xskim auth --curl'.")
            return 1
        try:
            auth = load_auth(auth_path)
        except Exception as exc:
            print(f"Invalid auth file ({auth_path}): {exc}", file=sys.stderr)
            return 1
        safe, mode = check_auth_permissions(auth_path)
        perm_note = f"{oct(mode)}" if safe else f"{oct(mode)} (WARNING: run chmod 600 {auth_path})"
        qids, feats = db.load_graphql_overrides()
        print(f"File:       {auth_path} ({perm_note})")
        print(f"auth_token: {mask_secret(auth.auth_token)}")
        print(f"ct0:        {mask_secret(auth.ct0)}")
        if qids:
            q_summary = ", ".join(f"{op}={qid}" for op, qid in sorted(qids.items()))
            print(f"query_ids:  {q_summary} (+{len(feats)} feature flags)")
        else:
            print("query_ids:  built-in defaults")
        return 0

    if args.curl is not None:
        try:
            raw_curl, src_label = _resolve_curl_input(args.curl)
            cap = apply_curl_capture(auth_path, db, raw_curl)
        except (ValueError, OSError, KeyboardInterrupt, EOFError) as exc:
            print(f"\nerror: {exc}", file=sys.stderr)
            return 1
        ops_note = (
            f"; updated {', '.join(sorted(cap.query_ids))} (+{len(cap.features)} features)"
            if cap.query_ids
            else ""
        )
        print(f"Captured X cookies from {src_label} -> {auth_path} (chmod 600{ops_note}).")
        return 0

    try:
        run_auth_setup(auth_path, db)
    except (ValueError, KeyboardInterrupt, EOFError) as exc:
        print(f"\n{exc}", file=sys.stderr)
        return 1
    print(f"Saved private cookies to {auth_path} (chmod 600).")
    return 0


def parse_jsonl_stream(raw_text: str, *, default_feed: str = "for_you") -> list[Post]:
    posts: list[Post] = []
    for lineno, raw in enumerate(raw_text.splitlines(), start=1):
        s = raw.strip()
        if not s:
            continue
        try:
            obj = json.loads(s)
            posts.append(Post.from_dict(obj, default_feed=default_feed))
        except (ValueError, KeyError, TypeError) as exc:
            raise ValueError(f"line {lineno}: invalid JSONL post ({exc})") from exc
    return posts


def cmd_import(db: StateDB, args: argparse.Namespace) -> int:
    if args.file is not None:
        if not args.file.is_file():
            print(f"error: file not found: {args.file}", file=sys.stderr)
            return 1
        raw_text = args.file.read_text(encoding="utf-8")
    else:
        if sys.stdin.isatty():
            print("error: 'xskim import' expects JSONL on stdin (or pass --file PATH)", file=sys.stderr)
            return 1
        raw_text = sys.stdin.read()

    default_feed = args.feed if args.feed in FEEDS else "for_you"
    try:
        posts = parse_jsonl_stream(raw_text, default_feed=default_feed)
    except ValueError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1

    added = db.import_posts(args.feed, posts)
    label = TAB_LABELS[args.feed]
    print(f"Imported +{added} new ({len(posts)} parsed) into {label}.")
    return 0


def cmd_export(db: StateDB, args: argparse.Namespace) -> int:
    if args.clear and args.tab != LATER_TAB:
        print("error: --clear is only supported for --tab later", file=sys.stderr)
        return 1

    posts = db.load_feed(args.tab)
    if args.format == "urls":
        out_lines = [p.url for p in posts if p.url]
        payload = ("\n".join(out_lines) + "\n") if out_lines else ""
    elif args.format == "jsonl":
        payload = ("\n".join(p.to_json() for p in posts) + "\n") if posts else ""
    else:
        payload = ("\n\n".join(format_post_markdown(p).rstrip("\n") for p in posts) + "\n") if posts else ""

    try:
        if payload:
            sys.stdout.write(payload)
            sys.stdout.flush()
    except BrokenPipeError:
        return 1

    if args.clear and posts:
        db.remove_later([p.id for p in posts])
    return 0


def cmd_status(config: Config, db: StateDB) -> int:
    notes_dir = config.resolved_notes_dir()
    db_suffix = "" if db.exists else " [not initialized]"
    print(f"Notes folder ('s'):  {notes_dir} (save_position={config.save_position})")
    print(f"State database:      {config.db_path} (seen={db.seen_count()}){db_suffix}")
    for feed in FEEDS:
        cnt = db.feed_count(feed)
        last = db.last_sync(feed)
        err = db.last_error(feed)
        err_note = f"  [last error: {err}]" if err else ""
        print(f"  {FEED_LABELS[feed]:<10} {cnt:>4} unread   (last sync: {last}){err_note}")
    print(f"  {'Later':<10} {db.feed_count(LATER_TAB):>4} queued")
    print(f"  {'Read':<10} {db.feed_count(READ_TAB):>4} archived")
    return 0


def cmd_doctor(config: Config, db: StateDB, args: argparse.Namespace) -> int:
    errors = 0
    print(f"xskim {__version__}")
    py_ok = sys.version_info >= (3, 11)
    print(f"  python:        {sys.version.split()[0]} ({'ok' if py_ok else 'ERROR: need 3.11+'})")
    if not py_ok:
        errors += 1

    cfg_status = "found" if config.config_path.exists() else "defaults"
    print(f"  config:        {config.config_path} ({cfg_status})")
    print(f"  default tab:   {FEED_LABELS[config.default_feed]}")
    print(f"  save position: {config.save_position}")
    print(f"  notes dir:     {config.resolved_notes_dir()}")

    if db.exists:
        db_mode = stat.S_IMODE(config.db_path.stat().st_mode)
        db_safe = (db_mode & 0o077) == 0
        jmode = db.journal_mode()
        u_ver = db.user_version()
        perm_msg = "chmod 600 ok" if db_safe else f"WARNING permissions {oct(db_mode)} too open (run chmod 600 {config.db_path})"
        print(f"  state.db:      {config.db_path} (journal={jmode}, schema=v{u_ver}, {perm_msg})")
        if not db_safe:
            errors += 1
    else:
        print(f"  state.db:      {config.db_path} (not initialized yet)")
    for feed in FEEDS:
        err = db.last_error(feed)
        if err:
            print(f"  sync error:    {FEED_LABELS[feed]}: {err}")
    qids, feats = db.load_graphql_overrides()
    if qids:
        print(f"  query_ids:     overrides active ({', '.join(sorted(qids))}; {len(feats)} features)")
    else:
        print("  query_ids:     built-in defaults")

    tess = shutil.which("tesseract")
    print(f"  tesseract:     {tess or 'not installed (optional for i / --ocr)'}")

    if config.auth_path.exists():
        try:
            auth = load_auth(config.auth_path)
            safe, mode = check_auth_permissions(config.auth_path)
            if safe:
                print(f"  auth.toml:     ok ({config.auth_path}, {oct(mode)}, auth_token={mask_secret(auth.auth_token)})")
            else:
                print(f"  auth.toml:     WARNING permissions {oct(mode)} too open (run chmod 600 {config.auth_path})")
                errors += 1
        except Exception as exc:
            print(f"  auth.toml:     ERROR {exc}")
            errors += 1
    else:
        print(f"  auth.toml:     missing at {config.auth_path} (run 'xskim auth' or 'xskim auth --curl')")
        errors += 1

    if args.check_live:
        try:
            client = make_client(config, db)
        except AdapterError as exc:
            print(f"  live check:    ERROR {exc}")
            return 1
        first_post = None
        for feed in FEEDS:
            try:
                sample = client.fetch(feed, seen_ids=set(), limit=5)
                print(f"  {FEED_LABELS[feed]:<13}  ok (fetched {len(sample)} posts)")
                if first_post is None and sample:
                    first_post = sample[0]
            except AdapterError as exc:
                print(f"  {FEED_LABELS[feed]:<13}  ERROR {exc}")
                errors += 1
        if first_post is not None:
            try:
                ctx = client.fetch_thread(first_post)
                print(
                    f"  thread api:    ok (checked post {first_post.id}, "
                    f"{len(ctx.parents)} parents, +{len(ctx.steps)} steps, {len(ctx.comments)} replies)"
                )
            except AdapterError as exc:
                print(f"  thread api:    ERROR {exc}")
                errors += 1

    return 1 if errors else 0


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="xskim",
        description="Chronological, plain-text terminal reader and Markdown note triager for X.",
    )
    parser.add_argument("--version", action="version", version=f"xskim {__version__}")
    parser.add_argument("--config", type=Path, default=None, help="Path to config.toml")
    parser.add_argument("--state-dir", type=Path, default=None, help="Override state directory")
    parser.add_argument("--notes-dir", type=Path, default=None, help="Override parent folder where 's' saves .md notes")
    feed_group = parser.add_mutually_exclusive_group()
    feed_group.add_argument("--for-you", action="store_true", help="Open directly on the For You tab")
    feed_group.add_argument("--following", action="store_true", help="Open directly on the Following tab")
    parser.add_argument("--no-sync", action="store_true", help="Open local inbox without syncing first")

    sub = parser.add_subparsers(dest="subcommand")
    p_sync = sub.add_parser("sync", help="Fetch new unread posts into state.db without opening the reader")
    p_sync.add_argument(
        "--feed",
        choices=("all", *FEEDS),
        default="all",
        help="Which feed to sync (default: all)",
    )
    p_sync.add_argument(
        "--if-stale",
        nargs="?",
        const=DEFAULT_IF_STALE_HOURS,
        type=float,
        default=None,
        metavar="HOURS",
        help="Skip feed fetch if last clean sync is newer than HOURS (default: 12)",
    )
    p_sync.add_argument(
        "--ocr",
        action="store_true",
        help="Run local Tesseract OCR on un-checked images in unread/Later posts",
    )

    p_auth = sub.add_parser("auth", help="Save X cookies or parse DevTools 'Copy as cURL'")
    auth_group = p_auth.add_mutually_exclusive_group()
    auth_group.add_argument(
        "--curl",
        nargs="?",
        const="AUTO",
        default=None,
        metavar="FILE",
        help="Capture cookies + live query IDs from clipboard, stdin, or FILE",
    )
    auth_group.add_argument("--status", action="store_true", help="Show masked auth status and active overrides")
    auth_group.add_argument("--clear", action="store_true", help="Delete saved auth.toml")

    p_imp = sub.add_parser("import", help="Import normalized post JSONL from stdin or --file into state.db")
    p_imp.add_argument(
        "--feed",
        choices=(*FEEDS, LATER_TAB),
        default="for_you",
        help="Target queue for imported posts (default: for_you)",
    )
    p_imp.add_argument("--file", type=Path, default=None, help="Read JSONL from FILE instead of stdin")

    p_exp = sub.add_parser("export", help="Export posts or URLs from a tab to stdout")
    p_exp.add_argument(
        "--tab",
        choices=TABS,
        default=LATER_TAB,
        help="Source tab to export (default: later)",
    )
    p_exp.add_argument(
        "--format",
        choices=("urls", "md", "jsonl"),
        default="urls",
        help="Export format (default: urls)",
    )
    p_exp.add_argument(
        "--clear",
        action="store_true",
        help="Remove exported items from Later (--tab later only)",
    )

    sub.add_parser("edit", help="Open config.toml in $VISUAL/$EDITOR and validate on exit")

    p_doc = sub.add_parser("doctor", help="Read-only diagnostics (config, state.db, auth, optional live check)")
    p_doc.add_argument("--check-live", action="store_true", help="Run a small read-only test fetch against X")

    sub.add_parser("status", help="Show unread/Later/Read counts, notes folder, and last sync times")
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)

    try:
        config = load_config(args.config, state_dir=args.state_dir)
    except Exception as exc:
        print(f"Config error: {exc}", file=sys.stderr)
        return 1

    if args.subcommand == "edit":
        return cmd_edit(config)

    if args.subcommand is None and (not sys.stdin.isatty() or not sys.stdout.isatty()):
        print(
            "error: xskim reader requires an interactive terminal (try 'xskim status' or 'xskim sync').",
            file=sys.stderr,
        )
        return 1

    readonly_db = (
        args.subcommand in ("doctor", "status")
        or (args.subcommand == "auth" and bool(args.status))
        or (args.subcommand == "export" and not bool(args.clear))
    )
    try:
        with StateDB(config.db_path, readonly=readonly_db) as db:
            if args.subcommand == "auth":
                return cmd_auth(config, db, args)
            if args.subcommand == "doctor":
                return cmd_doctor(config, db, args)
            if args.subcommand == "status":
                return cmd_status(config, db)
            if args.subcommand == "import":
                return cmd_import(db, args)
            if args.subcommand == "export":
                return cmd_export(db, args)
            if args.subcommand == "sync":
                return cmd_sync(config, db, args)

            notes_dir = args.notes_dir.expanduser().resolve() if args.notes_dir else config.resolved_notes_dir()
            if args.following:
                initial_tab = "following"
            elif args.for_you:
                initial_tab = "for_you"
            else:
                initial_tab = config.default_feed

            client: FeedFetcher
            sync_warnings: list[str] = []
            attempted_live_sync = False
            if args.no_sync:
                try:
                    client = make_client(config, db)
                except AdapterError as exc:
                    client = _OfflineClient(str(exc))
            else:
                try:
                    client = make_client(config, db)
                except AdapterError as exc:
                    print(f"{exc}", file=sys.stderr)
                    try:
                        run_auth_setup(config.auth_path, db)
                        client = make_client(config, db)
                    except (ValueError, AdapterError, EOFError, KeyboardInterrupt) as exc2:
                        print(f"error: {exc2}", file=sys.stderr)
                        return 1
                with acquire_sync_lock(config.state_dir, blocking=False) as lock_fd:
                    if lock_fd is not None:
                        attempted_live_sync = True
                        client, sync_warnings = sync_feeds(
                            config,
                            db,
                            client,
                            list(FEEDS),
                            allow_prompt=True,
                            print_counts=False,
                        )
                    else:
                        sync_warnings = ["Background sync already running — opened local state"]

            persisted_errs = (
                []
                if attempted_live_sync
                else [f"{FEED_LABELS[f]}: {db.last_error(f)}" for f in FEEDS if db.last_error(f)]
            )
            flash_parts = [*sync_warnings, *persisted_errs]
            return run_tui(
                config=config,
                db=db,
                client=client,
                notes_dir=notes_dir,
                initial_tab=initial_tab,
                initial_flash="  |  ".join(flash_parts),
                initial_flash_error=bool(flash_parts),
                no_sync=args.no_sync,
            )
    except ValueError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1
    except KeyboardInterrupt:
        return 0


if __name__ == "__main__":
    raise SystemExit(main())
