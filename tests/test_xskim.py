# SPDX-License-Identifier: AGPL-3.0-or-later
"""Offline black-box invariant test suite for xskim v0.1.0 (zero network, zero external deps)."""

from __future__ import annotations

import contextlib
import curses
from datetime import date, datetime, timezone
import email.message
import gzip
import http.server
import importlib.util
import io
import json
import os
from pathlib import Path
import pty
import signal
import sqlite3
import stat
import subprocess
import sys
import tempfile
import termios
import threading
import time
import tracemalloc
import unittest
import urllib.error
from unittest import mock

_HERE = Path(__file__).resolve().parent
_ROOT = _HERE if (_HERE / "xskim.py").is_file() else _HERE.parent
if str(_ROOT) not in sys.path:
    sys.path.insert(0, str(_ROOT))

import x_api


def _load_xskim_module():
    spec = importlib.util.spec_from_file_location("xskim_mod", _ROOT / "xskim.py")
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


xskim = _load_xskim_module()


def _sample_tweet(
    tid: str,
    uid: str,
    name: str,
    handle: str,
    created_at: str,
    text: str,
    *,
    urls: list[dict] | None = None,
    note_text: str = "",
    note_urls: list[dict] | None = None,
    media: list[dict] | None = None,
    quote: dict | None = None,
    quoted_status_id: str = "",
    retweet: dict | None = None,
    self_thread_id: str = "",
    conversation_id: str = "",
    reply_to: str = "",
    reply_to_uid: str = "",
    reply_to_screen_name: str = "",
    display_text_range: list[int] | None = None,
    favorite_count: int = 0,
    reply_count: int = 0,
) -> dict:
    legacy: dict = {
        "id_str": tid,
        "created_at": created_at,
        "full_text": text,
        "entities": {"urls": list(urls or [])},
        "favorite_count": favorite_count,
        "reply_count": reply_count,
    }
    if display_text_range is not None:
        legacy["display_text_range"] = display_text_range
    if reply_to:
        legacy["in_reply_to_status_id_str"] = reply_to
    if reply_to_uid:
        legacy["in_reply_to_user_id_str"] = reply_to_uid
    if reply_to_screen_name:
        legacy["in_reply_to_screen_name"] = reply_to_screen_name
    if conversation_id:
        legacy["conversation_id_str"] = conversation_id
    if quoted_status_id:
        legacy["quoted_status_id_str"] = quoted_status_id
    if media:
        legacy["extended_entities"] = {"media": media}
    if retweet:
        legacy["retweeted_status_result"] = {"result": retweet}
    if self_thread_id:
        legacy["self_thread"] = {"id_str": self_thread_id}
    obj: dict = {
        "__typename": "Tweet",
        "rest_id": tid,
        "core": {
            "user_results": {
                "result": {
                    "rest_id": uid,
                    "legacy": {"name": name, "screen_name": handle},
                }
            }
        },
        "legacy": legacy,
    }
    if note_text:
        obj["note_tweet"] = {
            "note_tweet_results": {
                "result": {
                    "text": note_text,
                    "entity_set": {"urls": list(note_urls or [])},
                }
            }
        }
    if quote:
        obj["quoted_status_result"] = {"result": quote}
    return obj


def _timeline_payload(tweets: list[dict], cursor: str = "") -> dict:
    entries = [
        {
            "entryId": f"tweet-{i}",
            "content": {
                "entryType": "TimelineTimelineItem",
                "itemContent": {"tweet_results": {"result": t}},
            },
        }
        for i, t in enumerate(tweets)
    ]
    if cursor:
        entries.append(
            {
                "entryId": "cursor-bottom-0",
                "content": {
                    "entryType": "TimelineTimelineCursor",
                    "cursorType": "Bottom",
                    "value": cursor,
                },
            }
        )
    return {
        "data": {
            "home": {
                "home_timeline_urt": {
                    "instructions": [{"type": "TimelineAddEntries", "entries": entries}]
                }
            }
        }
    }


def _tweet_detail_payload(tweets: list[dict]) -> dict:
    entries = [
        {
            "entryId": f"tweet-{t['rest_id']}",
            "content": {
                "entryType": "TimelineTimelineItem",
                "itemContent": {"tweet_results": {"result": t}},
            },
        }
        for t in tweets
    ]
    return {
        "data": {
            "threaded_conversation_with_injections_v2": {
                "instructions": [{"type": "TimelineAddEntries", "entries": entries}]
            }
        }
    }


class _FakeCursesWindow:
    """Deterministic in-memory curses window double for testing TUIApp.run() & draw_frame()."""

    def __init__(
        self,
        height: int = 24,
        width: int = 90,
        inputs: list[str | int | BaseException] | None = None,
    ) -> None:
        self.height = height
        self.width = width
        self.inputs = list(inputs or [])
        self.writes: list[tuple[int, int, str, int]] = []
        self.timeouts: list[int] = []

    def getmaxyx(self) -> tuple[int, int]:
        return self.height, self.width

    def erase(self) -> None:
        self.writes.clear()

    def refresh(self) -> None:
        return

    def keypad(self, _flag: bool) -> None:
        return

    def timeout(self, delay: int) -> None:
        self.timeouts.append(delay)

    def addstr(self, y: int, x: int, text: str, attr: int = 0) -> None:
        self.writes.append((y, x, text, attr))

    def get_wch(self) -> str | int:
        if not self.inputs:
            return "q"
        nxt = self.inputs.pop(0)
        if isinstance(nxt, BaseException):
            raise nxt
        return nxt


class TestSecurityAndAuthCLI(unittest.TestCase):
    def test_curl_parser_shorthand_flags_ansi_c_quoting_and_host_whitelist(self) -> None:
        chrome_curl = (
            "curl 'https://x.com/i/api/graphql/NewHomeQid_99/HomeTimeline"
            "?variables=%7B%22count%22%3A20%7D"
            "&features=%7B%22new_x_flag%22%3Atrue%2C%22articles_preview_enabled%22%3Afalse%7D' \\\n"
            "  -b $'guest_id=v1%3A1; auth_token=11112222333344445555666677778888; "
            "ct0=abcdef0123456789abcdef0123456789; lang=\\'en\\'' \\\n"
            "  -H 'user-agent: Mozilla/5.0 Chrome/135.0'"
        )
        cap = x_api.parse_curl_command(chrome_curl)
        self.assertEqual(cap.auth_token, "11112222333344445555666677778888")
        self.assertEqual(cap.ct0, "abcdef0123456789abcdef0123456789")
        self.assertEqual(cap.user_agent, "Mozilla/5.0 Chrome/135.0")
        self.assertEqual(cap.query_ids, {"HomeTimeline": "NewHomeQid_99"})
        self.assertTrue(cap.features["new_x_flag"])

        # Attached shorthand flags (-b..., -A..., -d..., -H...)
        shorthand_curl = (
            "curl 'https://api.x.com/i/api/graphql/Q1/TweetDetail' "
            "-H'x-csrf-token: cccccccccccccccccccccccccccccccc' "
            "-b'auth_token=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa' "
            "-A'CustomAgent/2.0' "
            "-d'{\"queryId\":\"Q2\",\"features\":{\"post_feat\":true}}'"
        )
        cap_short = x_api.parse_curl_command(shorthand_curl)
        self.assertEqual(cap_short.auth_token, "a" * 32)
        self.assertEqual(cap_short.ct0, "c" * 32)
        self.assertEqual(cap_short.user_agent, "CustomAgent/2.0")
        self.assertEqual(cap_short.query_ids, {"TweetDetail": "Q2"})
        self.assertTrue(cap_short.features["post_feat"])

        with self.assertRaisesRegex(ValueError, "https://x.com"):
            x_api.parse_curl_command(
                "curl 'https://evil.example/i/api/graphql/abc/HomeTimeline' "
                "-b 'auth_token=aaaaaaaaaaaaaaaaaaaaaaaa; ct0=bbbbbbbbbbbbbbbbbbbbbbbb'"
            )
        with self.assertRaisesRegex(ValueError, "Windows cmd.exe"):
            x_api.parse_curl_command('curl ^"https://x.com/home^" ^\n -H ^"Cookie: a=b^"')

    def test_control_bytes_rejected_in_cookies_headers_and_auth_toml(self) -> None:
        for bad in ("tok\r\nInjected: 1", "tok\nline2", "tok\x00nul", "tok\x1b[31m", "tok\x7fdel", "tok\x85nel"):
            with self.assertRaises(ValueError):
                x_api.clean_cookie_value(bad, "auth_token")
            with self.assertRaises(ValueError):
                x_api.XAuth(auth_token="a" * 32, ct0="c" * 32, user_agent=f"UA {bad}")

        with tempfile.TemporaryDirectory() as td:
            auth_path = Path(td) / "state" / "auth.toml"
            with self.assertRaises(ValueError):
                xskim.save_auth(auth_path, auth_token="a" * 32, ct0="c" * 32, bearer_token="b\r\nx")
            auth_path.parent.mkdir(parents=True, exist_ok=True)
            auth_path.write_text(
                'auth_token = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"\n'
                'ct0 = "cccccccccccccccccccccccccccccccc"\n'
                'user_agent = "Mozilla\\nInjected: true"\n',
                encoding="utf-8",
            )
            with self.assertRaises(ValueError):
                xskim.load_auth(auth_path)

    def test_auth_cli_clipboard_gt_4kb_crlf_pty_paste_and_mutually_exclusive_flags(self) -> None:
        padding = "&pad=" + ("A" * 4400)
        multiline_crlf_curl = (
            f"curl 'https://x.com/i/api/graphql/BigQid_77/HomeLatestTimeline?variables=%7B%7D{padding}' \\\r\n"
            "  -H 'Accept: */*' \\\r\n"
            "  -b 'auth_token=1234567890abcdef1234567890abcdef; ct0=fedcba0987654321fedcba0987654321'"
        )
        self.assertGreater(len(multiline_crlf_curl), 4500)

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            st = root / "state"
            cfg_path = root / "config.toml"
            bin_dir = root / "bin"
            bin_dir.mkdir()

            # 1. Clipboard auto-capture via PATH xclip / pbpaste binaries (Linux & macOS portable)
            curl_payload_file = root / "clip.txt"
            curl_payload_file.write_text(multiline_crlf_curl, encoding="utf-8")
            fake_xclip = bin_dir / "xclip"
            fake_pbpaste = bin_dir / "pbpaste"
            for clip_bin in (fake_xclip, fake_pbpaste):
                clip_bin.write_text(
                    f'#!/bin/sh\ncat "{curl_payload_file}"\n',
                    encoding="utf-8",
                )
                clip_bin.chmod(0o755)

            tty_in = mock.MagicMock()
            tty_in.isatty.return_value = True
            clean_env = {
                "PATH": f"{bin_dir}:{os.environ.get('PATH', '')}",
                "HOME": str(root),
            }
            with (
                mock.patch.dict(os.environ, clean_env, clear=True),
                mock.patch.object(sys, "stdin", tty_in),
                mock.patch.object(sys, "stdout", io.StringIO()) as out_clip,
            ):
                rc_clip = xskim.main(["--state-dir", str(st), "--config", str(cfg_path), "auth", "--curl"])
            self.assertEqual(rc_clip, 0)
            self.assertIn("clipboard", out_clip.getvalue())
            self.assertEqual(stat.S_IMODE((st / "auth.toml").stat().st_mode), 0o600)

            with mock.patch.object(sys, "stdout", io.StringIO()) as out_status:
                self.assertEqual(xskim.main(["--state-dir", str(st), "--config", str(cfg_path), "auth", "--status"]), 0)
            self.assertIn("BigQid_77", out_status.getvalue())

            with mock.patch.object(sys, "stdout", io.StringIO()):
                self.assertEqual(xskim.main(["--state-dir", str(st), "--config", str(cfg_path), "auth", "--clear"]), 0)
            self.assertFalse((st / "auth.toml").exists())

            # 2. >4.5 KB multiline CRLF paste over a real PTY with empty clipboard
            for clip_bin in (fake_xclip, fake_pbpaste):
                clip_bin.write_text("#!/bin/sh\nexit 1\n", encoding="utf-8")
            with xskim.StateDB(st / "state.db") as db:
                db.record_sync_error("following", "stale 401 before re-auth")

            master_fd, slave_fd = pty.openpty()
            try:
                fake_stdin = io.TextIOWrapper(os.fdopen(slave_fd, "rb", closefd=False))
                rc_holder: dict[str, int] = {}

                def _run_pty_auth() -> None:
                    with (
                        mock.patch.dict(os.environ, {"PATH": str(bin_dir), "HOME": str(root)}, clear=True),
                        mock.patch.object(sys, "stdin", fake_stdin),
                        mock.patch.object(sys, "stdout", io.StringIO()),
                        mock.patch.object(sys, "stderr", io.StringIO()),
                    ):
                        rc_holder["rc"] = xskim.main(["--state-dir", str(st), "--config", str(cfg_path), "auth", "--curl"])

                th = threading.Thread(target=_run_pty_auth)
                th.start()
                pty_deadline = time.monotonic() + 1.5
                while time.monotonic() < pty_deadline:
                    if not (termios.tcgetattr(slave_fd)[3] & termios.ICANON):
                        break
                    time.sleep(0.005)
                self.assertFalse(bool(termios.tcgetattr(slave_fd)[3] & termios.ICANON))
                # Include mid-paste blank line on a chunk boundary + split ESC[20 + 1~ end marker
                head_chunk = (
                    "\x1b[200~"
                    + multiline_crlf_curl.replace("  -H 'Accept: */*' \\\r\n", "  -H 'Accept: */*' \\\r\n\r\n", 1)
                ).encode("utf-8")
                split_idx = head_chunk.index(b"\r\n\r\n") + 4
                os.write(master_fd, head_chunk[:split_idx])
                time.sleep(0.08)
                rest = head_chunk[split_idx:]
                for off in range(0, len(rest), 1024):
                    os.write(master_fd, rest[off : off + 1024])
                    time.sleep(0.01)
                os.write(master_fd, b"\x1b[20")
                time.sleep(0.02)
                os.write(master_fd, b"1~\r\n\r\n")
                th.join(timeout=3.0)
                self.assertFalse(th.is_alive())
                self.assertEqual(rc_holder.get("rc"), 0)
                restored_lflag = termios.tcgetattr(slave_fd)[3]
                self.assertTrue(bool(restored_lflag & termios.ICANON))
            finally:
                with contextlib.suppress(OSError):
                    fake_stdin.close()
                with contextlib.suppress(OSError):
                    os.close(master_fd)
                with contextlib.suppress(OSError):
                    os.close(slave_fd)

            with xskim.StateDB(st / "state.db") as db:
                qids, _ = db.load_graphql_overrides()
                self.assertEqual(qids.get("HomeLatestTimeline"), "BigQid_77")
                self.assertEqual(db.last_error("following"), "")

            # 3. Mutually exclusive CLI flags exit 2
            with mock.patch.object(sys, "stderr", io.StringIO()):
                with self.assertRaises(SystemExit) as ctx_auth:
                    xskim.main(["auth", "--status", "--clear"])
                self.assertEqual(ctx_auth.exception.code, 2)
                with self.assertRaises(SystemExit) as ctx_tabs:
                    xskim.main(["--for-you", "--following", "status"])
                self.assertEqual(ctx_tabs.exception.code, 2)

    def test_no_redirect_302_blocking_and_pbs_image_content_type_and_size_gates(self) -> None:
        with self.assertRaises(x_api.OCRPermanentError):
            x_api.fetch_pbs_image_bytes("https://evil.example/a.png")

        hits: list[str] = []
        server_mode = {"kind": "302"}

        class _Handler(http.server.BaseHTTPRequestHandler):
            def do_GET(self) -> None:
                hits.append(self.path)
                if server_mode["kind"] == "302":
                    self.send_response(302)
                    self.send_header("Location", "http://127.0.0.1:1/leak")
                    self.end_headers()
                elif server_mode["kind"] == "html":
                    self.send_response(200)
                    self.send_header("Content-Type", "text/html; charset=utf-8")
                    self.end_headers()
                    self.wfile.write(b"<html>error page</html>")
                elif server_mode["kind"] == "oversize":
                    self.send_response(200)
                    self.send_header("Content-Type", "image/png")
                    self.end_headers()
                    self.wfile.write(b"X" * 2048)
                else:
                    self.send_response(200)
                    self.send_header("Content-Type", "image/png")
                    self.end_headers()
                    self.wfile.write(b"\x89PNG\r\n\x1a\nok")

            def log_message(self, _fmt: str, *_args: object) -> None:
                return

        srv = http.server.HTTPServer(("127.0.0.1", 0), _Handler)
        th = threading.Thread(target=srv.serve_forever, daemon=True)
        th.start()
        try:
            orig_req = x_api.urllib.request.Request

            def _local_rewrite(url: str, *args: object, **kwargs: object):
                rewritten = url.replace("https://x.com", f"http://127.0.0.1:{srv.server_port}").replace(
                    "https://pbs.twimg.com", f"http://127.0.0.1:{srv.server_port}"
                )
                return orig_req(rewritten, *args, **kwargs)  # type: ignore[arg-type]

            cl = x_api.XClient(x_api.XAuth(auth_token="a" * 32, ct0="c" * 32))
            with mock.patch.object(x_api.urllib.request, "Request", side_effect=_local_rewrite):
                # 1. XClient.fetch blocks 302 without following Location
                with self.assertRaises(x_api.AuthRejectedError):
                    cl.fetch("for_you", set(), limit=5)
                self.assertEqual(len(hits), 1)

                # 2. fetch_pbs_image_bytes blocks 302 without following Location
                with self.assertRaises(x_api.OCRPermanentError):
                    x_api.fetch_pbs_image_bytes("https://pbs.twimg.com/media/r.png")
                self.assertEqual(len(hits), 2)

                # 3. fetch_pbs_image_bytes rejects HTTP 200 text/html Content-Type
                server_mode["kind"] = "html"
                with self.assertRaisesRegex(x_api.OCRPermanentError, "Content-Type"):
                    x_api.fetch_pbs_image_bytes("https://pbs.twimg.com/media/html.png")
                self.assertEqual(len(hits), 3)

                # 4. fetch_pbs_image_bytes enforces streaming max_bytes cap
                server_mode["kind"] = "oversize"
                with self.assertRaises(x_api.OCRPermanentError):
                    x_api.fetch_pbs_image_bytes("https://pbs.twimg.com/media/big.png", max_bytes=1024)

                # 5. Valid image/png succeeds
                server_mode["kind"] = "png"
                data = x_api.fetch_pbs_image_bytes("https://pbs.twimg.com/media/ok.png")
                self.assertTrue(data.startswith(b"\x89PNG"))
        finally:
            srv.shutdown()
            srv.server_close()

    def test_graphql_gzip_streaming_caps_bad_gzip_classification_and_error_detail_cap(self) -> None:
        valid_gz = gzip.compress(b'{"data":{"ok":1}}') + gzip.compress(b"")
        self.assertEqual(json.loads(x_api._gunzip_if_needed(valid_gz, "gzip")), {"data": {"ok": 1}})

        # Valid-header truncations / CRC mismatches / 0-1 byte drops -> NetworkTransientError (no 60m backoff)
        for transient_raw in (b"", b"\x1f", b"\x1f\x8b", b"\x1f\x8b\x08\x00", valid_gz[:10], valid_gz[:-2] + b"\xff\xff"):
            with self.assertRaises(x_api.NetworkTransientError):
                x_api._gunzip_if_needed(transient_raw, "gzip")

        # Non-gzip body (captive portal / broken proxy HTML) -> permanent AdapterError
        for bad_raw in (b"<html>Captive Portal</html>", b"X", b'{"plain":true}'):
            with self.assertRaises(x_api.AdapterError) as ctx_bad:
                x_api._gunzip_if_needed(bad_raw, "gzip")
            self.assertNotIsInstance(ctx_bad.exception, x_api.NetworkTransientError)

        # Streamed decompression cap stops a 50 MiB gzip bomb under 1 MiB cap without gigabyte allocation
        bomb_gz = gzip.compress(b"\x00" * (50 * 1024 * 1024), compresslevel=9)
        self.assertLess(len(bomb_gz), 100_000)
        tracemalloc.start()
        try:
            with self.assertRaises(x_api.AdapterError) as ctx_bomb:
                x_api._gunzip_if_needed(bomb_gz, "gzip", max_bytes=1024 * 1024)
            self.assertNotIsInstance(ctx_bomb.exception, x_api.NetworkTransientError)
            _, peak_bytes = tracemalloc.get_traced_memory()
        finally:
            tracemalloc.stop()
        self.assertLess(peak_bytes, 5 * 1024 * 1024)

        # HTTP error detail helper also enforces _MAX_ERROR_DETAIL_BYTES on gzip error payloads
        cl = x_api.XClient(x_api.XAuth(auth_token="a" * 32, ct0="c" * 32))
        hdrs = email.message.Message()
        hdrs["Content-Encoding"] = "gzip"
        http_exc = urllib.error.HTTPError("https://x.com", 400, "Bad Request", hdrs, io.BytesIO(bomb_gz))
        try:
            self.assertEqual(cl._read_http_error_detail(http_exc), "")
        finally:
            http_exc.close()

        # Live HTTP server check: truncated gzip & empty HTTP 200 -> NetworkTransientError; oversize -> AdapterError
        mode = {"kind": "trunc_gz"}

        class _GzHandler(http.server.BaseHTTPRequestHandler):
            def do_GET(self) -> None:
                if mode["kind"] == "trunc_gz":
                    self.send_response(200)
                    self.send_header("Content-Encoding", "gzip")
                    self.end_headers()
                    self.wfile.write(valid_gz[:9])
                elif mode["kind"] == "empty":
                    self.send_response(200)
                    self.end_headers()
                else:
                    self.send_response(200)
                    self.send_header("Content-Length", str(x_api.MAX_GRAPHQL_COMPRESSED_BYTES + 1024))
                    self.end_headers()

            def log_message(self, _fmt: str, *_args: object) -> None:
                return

        srv = http.server.HTTPServer(("127.0.0.1", 0), _GzHandler)
        th = threading.Thread(target=srv.serve_forever, daemon=True)
        th.start()
        try:
            url = f"http://127.0.0.1:{srv.server_port}/graphql"
            with self.assertRaises(x_api.NetworkTransientError):
                cl._default_get_json(url, {})
            mode["kind"] = "empty"
            with self.assertRaises(x_api.NetworkTransientError):
                cl._default_get_json(url, {})
            mode["kind"] = "oversize_cl"
            with self.assertRaises(x_api.AdapterError) as ctx_cl:
                cl._default_get_json(url, {})
            self.assertNotIsInstance(ctx_cl.exception, x_api.NetworkTransientError)
        finally:
            srv.shutdown()
            srv.server_close()


class TestStateDBAndSyncCLI(unittest.TestCase):
    def test_readonly_status_doctor_non_creation_loose_modes_and_reimport_seen_posts(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            st = root / "state"
            cfg_path = root / "config.toml"

            # 1. Read-only inspection commands never create state_dir or state.db (B8)
            with mock.patch.object(sys, "stdout", io.StringIO()) as st_out:
                self.assertEqual(xskim.main(["--state-dir", str(st), "--config", str(cfg_path), "status"]), 0)
            self.assertIn("[not initialized]", st_out.getvalue())
            self.assertFalse(st.exists())

            with mock.patch.object(sys, "stdout", io.StringIO()):
                self.assertEqual(
                    xskim.main(["--state-dir", str(st), "--config", str(cfg_path), "export", "--tab", "later"]),
                    0,
                )
            self.assertFalse(st.exists())

            # Loose auth.toml (0o644) fails doctor exit status without creating state.db
            xskim.save_auth(st / "auth.toml", auth_token="a" * 32, ct0="c" * 32)
            os.chmod(st / "auth.toml", 0o644)
            with mock.patch.object(sys, "stdout", io.StringIO()) as doc_loose_auth:
                self.assertEqual(xskim.main(["--state-dir", str(st), "--config", str(cfg_path), "doctor"]), 1)
            self.assertIn("WARNING permissions", doc_loose_auth.getvalue())
            self.assertFalse((st / "state.db").exists())

            # Tight auth.toml (0o600) + missing state.db succeeds cleanly without creating state.db
            os.chmod(st / "auth.toml", 0o600)
            with mock.patch.object(sys, "stdout", io.StringIO()) as doc_no_db:
                self.assertEqual(xskim.main(["--state-dir", str(st), "--config", str(cfg_path), "doctor"]), 0)
            self.assertIn("not initialized yet", doc_no_db.getvalue())
            self.assertFalse((st / "state.db").exists())

            # Existing state.db with loose permissions (0o644) is detected & fails doctor WITHOUT auto-chmodding
            p_thread = x_api.Post(
                id="900",
                author_name="Alice",
                author_handle="alice",
                created_at="2026-12-20T10:00:00Z",
                text="Root post",
                url="https://x.com/alice/status/900",
                thread_steps=[x_api.ThreadStep(id="901", text="Step 2", url="https://x.com/alice/status/901")],
            )
            with xskim.StateDB(st / "state.db") as db:
                self.assertEqual(db.user_version(), 1)
                self.assertEqual(db.journal_mode(), "wal")
                db.ingest("for_you", [p_thread])
                db.toggle_later("900", post_fallback=p_thread)
                db.mark_read(["900"])
                self.assertTrue({"900", "901"}.issubset(db.load_seen()))
                self.assertEqual(db.feed_count("for_you"), 0)
                self.assertEqual(db.feed_count("read"), 1)
                self.assertEqual(db.feed_count("later"), 1)

            os.chmod(st / "state.db", 0o644)
            with mock.patch.object(sys, "stdout", io.StringIO()) as doc_loose_db:
                self.assertEqual(xskim.main(["--state-dir", str(st), "--config", str(cfg_path), "doctor"]), 1)
            self.assertIn("WARNING permissions", doc_loose_db.getvalue())
            self.assertEqual(stat.S_IMODE((st / "state.db").stat().st_mode), 0o644)

            # 2. Explicit import into unread feed bypasses seen, deletes root+steps from seen, clears read_ts, keeps later_ts (B6)
            backup_jsonl = p_thread.to_json() + "\n"
            with (
                mock.patch.object(sys, "stdin", io.StringIO(backup_jsonl)),
                mock.patch.object(sys, "stdout", io.StringIO()) as imp_out,
            ):
                self.assertEqual(
                    xskim.main(["--state-dir", str(st), "--config", str(cfg_path), "import", "--feed", "for_you"]),
                    0,
                )
            self.assertIn("+1 new", imp_out.getvalue())
            self.assertEqual(stat.S_IMODE((st / "state.db").stat().st_mode), 0o600)

            with xskim.StateDB(st / "state.db", readonly=True) as ro_db:
                self.assertTrue({"900", "901"}.isdisjoint(ro_db.load_seen()))
                self.assertEqual(ro_db.feed_count("for_you"), 1)
                self.assertEqual(ro_db.feed_count("read"), 0)
                self.assertEqual(ro_db.feed_count("later"), 1)

            # 3. Large >32,766-ID batches succeed without SQLite SQLITE_MAX_VARIABLE_NUMBER OperationalError
            with xskim.StateDB(st / "state.db") as db_bulk:
                bulk_posts = [
                    x_api.Post(f"bulk-imp-{i}", "B", "b", "2026-12-20T10:00:00Z", "x", f"https://x.com/b/status/bulk-imp-{i}")
                    for i in range(1100)
                ]
                self.assertEqual(db_bulk.import_posts("following", bulk_posts), 1100)
                db_bulk.mark_read([f"var-cap-{i}" for i in range(34_000)])
                self.assertEqual(db_bulk.seen_count(), xskim.MAX_SEEN_IDS)

    def test_readonly_open_fast_path_under_active_writer_and_concurrent_writers(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            st = Path(td) / "state"
            cfg_path = Path(td) / "config.toml"
            xskim.save_auth(st / "auth.toml", auth_token="a" * 32, ct0="c" * 32)
            with xskim.StateDB(st / "state.db") as db:
                db.ingest(
                    "for_you",
                    [x_api.Post(id="1", author_name="A", author_handle="a", created_at="2026-12-20T10:00:00Z", text="hi", url="https://x.com/a/status/1")],
                )

            ext_conn = sqlite3.connect(str(st / "state.db"), timeout=0.1, isolation_level=None)
            try:
                ext_conn.execute("BEGIN IMMEDIATE")
                with mock.patch.object(sys, "stdout", io.StringIO()) as st_out:
                    self.assertEqual(xskim.main(["--state-dir", str(st), "--config", str(cfg_path), "status"]), 0)
                self.assertIn("1 unread", st_out.getvalue())
                with mock.patch.object(sys, "stdout", io.StringIO()) as doc_out:
                    self.assertEqual(xskim.main(["--state-dir", str(st), "--config", str(cfg_path), "doctor"]), 0)
                self.assertIn("schema=v1", doc_out.getvalue())
            finally:
                ext_conn.execute("ROLLBACK")
                ext_conn.close()

            # Concurrent WAL writers (sync ingest + reader mark_read)
            errors: list[Exception] = []

            def _writer_ingest() -> None:
                try:
                    with xskim.StateDB(st / "state.db") as db_a:
                        for b in range(4):
                            db_a.ingest(
                                "following",
                                [
                                    x_api.Post(
                                        id=f"c-{b}-{i}",
                                        author_name="W",
                                        author_handle="w",
                                        created_at="2026-12-20T10:00:00Z",
                                        text="x",
                                        url=f"https://x.com/w/status/c-{b}-{i}",
                                    )
                                    for i in range(15)
                                ],
                            )
                except Exception as exc:
                    errors.append(exc)

            def _writer_read() -> None:
                try:
                    with xskim.StateDB(st / "state.db") as db_b:
                        for i in range(15):
                            db_b.mark_read([f"c-0-{i}"])
                except Exception as exc:
                    errors.append(exc)

            t1 = threading.Thread(target=_writer_ingest)
            t2 = threading.Thread(target=_writer_read)
            t1.start()
            t2.start()
            t1.join()
            t2.join()
            self.assertEqual(errors, [])

    def test_conflict_upsert_cross_feed_absorption_and_bounded_retention(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            st = Path(td) / "state"
            old_umask = os.umask(0o000)
            try:
                with xskim.StateDB(st / "state.db") as db:
                    for suffix in ("-wal", "-shm"):
                        sidecar = st / f"state.db{suffix}"
                        if sidecar.exists():
                            self.assertEqual(stat.S_IMODE(sidecar.stat().st_mode), 0o600)

                    child_only = x_api.Post(
                        id="201",
                        author_name="Author",
                        author_handle="author",
                        created_at="2026-12-20T10:01:00Z",
                        text="Step 2 standalone",
                        url="https://x.com/author/status/201",
                    )
                    db.ingest("following", [child_only])
                    self.assertEqual(db.feed_count("following"), 1)

                    root_thread = x_api.Post(
                        id="200",
                        author_name="Author",
                        author_handle="author",
                        created_at="2026-12-20T10:00:00Z",
                        text="Step 1 root",
                        url="https://x.com/author/status/200",
                        thread_steps=[x_api.ThreadStep(id="201", text="Step 2 standalone", url="https://x.com/author/status/201")],
                    )
                    db.ingest("for_you", [root_thread])
                    self.assertEqual(db.feed_count("following"), 0)
                    self.assertIn("201", db.known_ids_for_sync("following"))

                    self.assertTrue(db.toggle_later("200", now_ts=10.0))
                    overflow = [
                        x_api.Post(
                            id=f"bulk-{i:04d}",
                            author_name="B",
                            author_handle="b",
                            created_at="2026-12-21T11:00:00Z",
                            text="bulk",
                            url=f"https://x.com/b/status/bulk-{i:04d}",
                        )
                        for i in range(xskim.MAX_UNREAD_PER_FEED + 20)
                    ]
                    db.ingest("following", [root_thread, *overflow])
                    self.assertEqual(db.feed_count("following"), xskim.MAX_UNREAD_PER_FEED)
                    self.assertIn("200", db.later_ids())

                    db.mark_read(["200", *[f"bulk-{i:04d}" for i in range(xskim.MAX_READ_HISTORY + 25)]], now_ts=100.0)
                    self.assertEqual(db.feed_count("read"), xskim.MAX_READ_HISTORY)
                    self.assertIn("200", [p.id for p in db.load_feed("later")])
                    self.assertTrue({"200", "201"}.issubset(db.load_seen()))

                    db.mark_read([f"seen-overflow-{i}" for i in range(xskim.MAX_SEEN_IDS + 10)], now_ts=500.0)
                    self.assertEqual(db.seen_count(), xskim.MAX_SEEN_IDS)
                    ordered_seen = db.load_seen_ordered()
                    self.assertNotIn("200", ordered_seen)
                    self.assertEqual(ordered_seen[-1], f"seen-overflow-{xskim.MAX_SEEN_IDS + 9}")
            finally:
                os.umask(old_umask)

    def test_if_stale_validation_utc_errors_batch_ocr_alt_skip_import_export_and_edit(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            st = root / "state"
            cfg_path = root / "dotfiles" / "config.toml"
            cfg_path.parent.mkdir()
            os.chmod(cfg_path.parent, 0o755)
            xskim.save_auth(st / "auth.toml", auth_token="a" * 32, ct0="c" * 32)

            # 1. Invalid --if-stale values rejected; missing auth under --if-stale prints to stderr & records last_error
            noauth_st = root / "noauth_state"
            with mock.patch.object(sys, "stderr", io.StringIO()) as stale_noauth_err:
                self.assertEqual(
                    xskim.main(["--state-dir", str(noauth_st), "--config", str(cfg_path), "sync", "--if-stale", "12"]),
                    1,
                )
            self.assertIn("error:", stale_noauth_err.getvalue())
            with xskim.StateDB(noauth_st / "state.db") as db_na:
                self.assertIn("No X credentials", db_na.last_error("for_you"))

            for bad_val in ("0", "-3", "nan"):
                with mock.patch.object(sys, "stderr", io.StringIO()):
                    self.assertEqual(
                        xskim.main(["--state-dir", str(st), "--config", str(cfg_path), "sync", "--if-stale", bad_val]),
                        1,
                    )

            # 2. UTC ISO timestamp on record_sync_error + batch OCR skipping alt_text + missing tesseract pre-check
            now = time.time()
            recent_iso = datetime.fromtimestamp(now - 1200, tz=timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
            p_with_alt = x_api.Post(
                id="alt-1",
                author_name="A",
                author_handle="a",
                created_at="2026-12-20T10:00:00Z",
                text="Has alt",
                url="https://x.com/a/status/alt-1",
                media=[x_api.MediaItem(kind="image", url="https://x.com/a/status/alt-1/photo/1", image_url="https://pbs.twimg.com/media/has_alt.jpg", alt_text="Author alt text")],
            )
            p_reply_only_img = x_api.Post(
                id="rep-only-1",
                author_name="C",
                author_handle="c",
                created_at="2026-12-20T10:00:30Z",
                text="Only hydrated reply has an image",
                url="https://x.com/c/status/rep-only-1",
                comments=[
                    x_api.QuotePost(
                        author_name="R",
                        author_handle="r",
                        created_at="2026-12-20T10:02:00Z",
                        text="Hidden reply image",
                        media=(x_api.MediaItem(kind="image", url="https://x.com/r/status/9/photo/1", image_url="https://pbs.twimg.com/media/reply_only.jpg"),),
                        id="9",
                    )
                ],
            )
            p_needs_ocr = x_api.Post(
                id="ocr-1",
                author_name="B",
                author_handle="b",
                created_at="2026-12-20T10:01:00Z",
                text="Needs OCR",
                url="https://x.com/b/status/ocr-1",
                media=[x_api.MediaItem(kind="image", url="https://x.com/b/status/ocr-1/photo/1", image_url="https://pbs.twimg.com/media/needs_ocr.jpg")],
            )
            with xskim.StateDB(st / "state.db") as db:
                db.ingest("for_you", [p_with_alt, p_reply_only_img, p_needs_ocr], synced_at=recent_iso)
                db.ingest("following", [], synced_at=recent_iso)
                self.assertEqual([p.id for p in db.posts_needing_ocr()], ["ocr-1"])

                db.record_sync_error("following", "HTTP 401", now_ts=1798675200.0)
                self.assertRegex(db.last_error("following"), r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}Z: HTTP 401$")
                db.clear_sync_errors()

                # When tesseract is absent from PATH, run_batch_ocr exits before touching network
                with (
                    mock.patch.dict(os.environ, {"PATH": ""}, clear=False),
                    mock.patch.object(x_api, "fetch_pbs_image_bytes", side_effect=AssertionError("downloaded without tesseract!")),
                ):
                    self.assertEqual(xskim.run_batch_ocr(db), (0, 1))

            # 3. `xskim import` via stdin & `xskim export --clear` restricted to `--tab later`
            jsonl_line = '{"id":"imp-99","author":"imp","created_at":"2026-12-20T15:00:00Z","text":"Imported to later"}\n'
            with (
                mock.patch.object(sys, "stdin", io.StringIO(jsonl_line)),
                mock.patch.object(sys, "stdout", io.StringIO()) as imp_out,
            ):
                self.assertEqual(xskim.main(["--state-dir", str(st), "--config", str(cfg_path), "import", "--feed", "later"]), 0)
            self.assertIn("+1 new", imp_out.getvalue())

            with mock.patch.object(sys, "stderr", io.StringIO()) as err_fy:
                self.assertEqual(
                    xskim.main(["--state-dir", str(st), "--config", str(cfg_path), "export", "--tab", "for_you", "--clear"]),
                    1,
                )
            self.assertIn("--tab later", err_fy.getvalue())

            with mock.patch.object(sys, "stdout", io.StringIO()) as exp_out:
                self.assertEqual(
                    xskim.main(["--state-dir", str(st), "--config", str(cfg_path), "export", "--tab", "later", "--clear"]),
                    0,
                )
            self.assertIn("https://x.com/imp/status/imp-99", exp_out.getvalue())

            # 4. `xskim edit` preserves dotfiles folder mode (0o755) and parses quoted $VISUAL via shlex
            editor_script = root / "my editor.sh"
            editor_script.write_text('#!/bin/sh\n[ "$1" = "--check-arg" ] || exit 3\nexit 0\n', encoding="utf-8")
            editor_script.chmod(0o755)
            with (
                mock.patch.dict(os.environ, {"VISUAL": f'"{editor_script}" --check-arg'}),
                mock.patch.object(sys, "stdout", io.StringIO()),
            ):
                self.assertEqual(xskim.main(["--config", str(cfg_path), "--state-dir", str(st), "edit"]), 0)
            self.assertEqual(stat.S_IMODE(cfg_path.parent.stat().st_mode), 0o755)

            bad_editor = root / "bad_edit.sh"
            bad_editor.write_text('#!/bin/sh\necho "unknown_key = 1" >> "$1"\n', encoding="utf-8")
            bad_editor.chmod(0o755)
            with (
                mock.patch.dict(os.environ, {"VISUAL": str(bad_editor)}),
                mock.patch.object(sys, "stderr", io.StringIO()) as ed_err,
            ):
                self.assertEqual(xskim.main(["--config", str(cfg_path), "--state-dir", str(st), "edit"]), 1)
            self.assertIn("unknown config key", ed_err.getvalue())
            self.assertIn("unknown_key = 1", cfg_path.read_text(encoding="utf-8"))


class TestWireParsingQuotesAndOCR(unittest.TestCase):
    def test_bidi_sanitization_tco_splicing_depth2_quotes_and_step_dedup(self) -> None:
        self.assertEqual(x_api.sanitize_text("Hello\u200f\u202eWorld\x1b[31m", allow_newlines=True), "Hello\u200fWorld[31m")
        self.assertEqual(x_api.sanitize_text("user\u200f\u202e\u2028name\u2029", allow_newlines=False), "user name ")

        raw_body = "@bob A &amp; B https://t.co/abc1 and https://t.co/abc12"
        i1 = raw_body.index("https://t.co/abc1 ")
        i2 = raw_body.index("https://t.co/abc12")
        q_c = _sample_tweet("300", "u3", "Carol", "carol", "Sun Dec 20 08:00:00 +0000 2026", "Hydrated leaf C")
        q_b_stub = _sample_tweet(
            "200",
            "u2",
            "Bob",
            "bob",
            "Sun Dec 20 09:00:00 +0000 2026",
            "Mid B https://x.com/carol/status/300",
            quoted_status_id="300",
            media=[{"id_str": "v1", "type": "video", "url": "https://t.co/v", "expanded_url": "https://x.com/bob/status/200/video/1", "video_info": {"duration_millis": 65000}}],
        )
        t_a = _sample_tweet(
            "100",
            "u1",
            "Alice",
            "alice",
            "Sun Dec 20 10:00:00 +0000 2026",
            raw_body,
            display_text_range=[5, len(raw_body)],
            urls=[
                {"url": "https://t.co/abc1", "expanded_url": "https://example.com/1", "indices": [i1, i1 + 17]},
                {"url": "https://t.co/abc12", "expanded_url": "https://example.com/12", "indices": [i2, i2 + 18]},
            ],
            quote=q_b_stub,
        )
        s1 = _sample_tweet(
            "101",
            "u1",
            "Alice",
            "alice",
            "Sun Dec 20 10:01:00 +0000 2026",
            "Same step caption",
            reply_to="100",
            media=[{"id_str": "m1", "type": "photo", "url": "https://t.co/p1", "expanded_url": "https://x.com/alice/status/101/photo/1", "media_url_https": "https://pbs.twimg.com/media/step1.jpg"}],
        )
        s2 = _sample_tweet("102", "u1", "Alice", "alice", "Sun Dec 20 10:02:00 +0000 2026", "Same step caption", reply_to="101")

        posts, _ = x_api.parse_timeline_response(_timeline_payload([t_a, s1, s2]))
        self.assertEqual(len(posts), 1)
        root_p = posts[0]
        self.assertEqual(root_p.text, "A & B https://example.com/1 and https://example.com/12")
        self.assertEqual([st.id for st in root_p.thread_steps], ["101", "102"])
        assert root_p.quote is not None
        self.assertEqual(root_p.quote.media[0].label(), "[video 1:05]")

        # TweetDetail hydrates stubbed depth-2 quote C and strips redundant URL from B
        ctx = x_api.parse_tweet_detail_thread(_tweet_detail_payload([t_a, q_c, s1, s2]), root_p)
        assert ctx.focal_quote is not None and ctx.focal_quote.quote is not None
        self.assertEqual(ctx.focal_quote.quote.text, "Hydrated leaf C")
        self.assertNotIn("https://x.com/carol/status/300", ctx.focal_quote.text)

        # Shared image URL across Step 1 and Step 4 stays intact in root_media() and omits shadow keys (B4 + L1)
        shared_img = x_api.MediaItem(
            kind="image",
            url="https://x.com/alice/status/100/photo/1",
            image_url="https://pbs.twimg.com/media/shared_chart.png",
        )
        reused_p = x_api.Post(
            id="100",
            author_name="Alice",
            author_handle="alice",
            created_at="2026-12-20T10:00:00Z",
            text="Root with chart",
            url="https://x.com/alice/status/100",
            media=[shared_img],
            thread_steps=[x_api.ThreadStep(id="104", text="Step 4 re-posting chart", media=(shared_img,))],
        )
        self.assertEqual(len(reused_p.root_media()), 1)
        self.assertEqual(len(reused_p.thread_steps[0].media), 1)
        self.assertEqual(len(reused_p.all_media_items()), 1)
        serialized = reused_p.to_dict()
        self.assertNotIn("thread_parts", serialized)
        self.assertNotIn("thread_ids", serialized)
        self.assertNotIn("from_thread", json.dumps(serialized))

        # Legacy thread_parts / from_thread rows normalize cleanly in Post.from_dict() without broken /status/100:part:2 URLs
        leg_p = x_api.Post.from_dict(
            {
                "id": "100",
                "author_name": "Alice",
                "author_handle": "alice",
                "created_at": "2026-12-20T10:00:00Z",
                "text": "Root",
                "url": "https://x.com/alice/status/100",
                "media": [
                    {"kind": "image", "url": "https://pbs.twimg.com/media/root.jpg"},
                    {"kind": "image", "url": "https://pbs.twimg.com/media/step.jpg", "from_thread": True},
                ],
                "thread_parts": ["Legacy part 2"],
            }
        )
        self.assertEqual(leg_p.thread_steps[0].url, "")
        self.assertEqual([m.url for m in leg_p.root_media()], ["https://pbs.twimg.com/media/root.jpg"])

    def test_merge_preserves_cached_replies_on_empty_refresh_and_tesseract_fallback(self) -> None:
        m_ocr = x_api.MediaItem(
            kind="image",
            url="https://x.com/a/status/1/photo/1",
            image_url="https://pbs.twimg.com/media/1.jpg",
            ocr_text="Cached OCR",
            ocr_checked=True,
        )
        base = x_api.Post(
            id="1",
            author_name="A",
            author_handle="a",
            created_at="2026-12-20T10:00:00Z",
            text="Root",
            url="https://x.com/a/status/1",
            media=[m_ocr],
            comments=[x_api.QuotePost(author_name="R1", author_handle="r1", created_at="2026-12-20T10:05:00Z", text="Cached reply", id="50")],
        )
        # Empty incoming comments (throttled TweetDetail) must NOT wipe cached replies
        empty_inc = x_api.Post(
            id="1",
            author_name="A",
            author_handle="a",
            created_at="2026-12-20T10:00:00Z",
            text="Root",
            url="https://x.com/a/status/1",
            comments=[],
        )
        merged_throttled = x_api.merge_post_data(base, empty_inc, prefer_incoming_hydrated=True)
        self.assertEqual([c.id for c in merged_throttled.comments], ["50"])
        self.assertEqual(merged_throttled.media[0].ocr_text, "Cached OCR")

        # Non-empty incoming comments replace base (e.g. refreshed 30-reply list)
        fresh_inc = x_api.Post(
            id="1",
            author_name="A",
            author_handle="a",
            created_at="2026-12-20T10:00:00Z",
            text="Root",
            url="https://x.com/a/status/1",
            comments=[x_api.QuotePost(author_name="R2", author_handle="r2", created_at="2026-12-20T10:06:00Z", text="New reply", id="51")],
        )
        merged_fresh = x_api.merge_post_data(base, fresh_inc, prefer_incoming_hydrated=True)
        self.assertEqual([c.id for c in merged_fresh.comments], ["51"])

        # Non-hydrated merge with MORE incoming parent_posts preserves cached parent OCR on matching parent IDs
        p1_cached = x_api.QuotePost(
            author_name="P1",
            author_handle="p1",
            created_at="2026-12-20T09:00:00Z",
            text="Parent 1",
            id="10",
            media=(
                x_api.MediaItem(
                    kind="image",
                    url="https://x.com/p1/status/10/photo/1",
                    image_url="https://pbs.twimg.com/media/p1.jpg",
                    ocr_text="Cached parent OCR",
                    ocr_checked=True,
                ),
            ),
        )
        p0_inc = x_api.QuotePost(author_name="P0", author_handle="p0", created_at="2026-12-20T08:00:00Z", text="Parent 0", id="9")
        p1_inc = x_api.QuotePost(
            author_name="P1",
            author_handle="p1",
            created_at="2026-12-20T09:00:00Z",
            text="Parent 1",
            id="10",
            media=(x_api.MediaItem(kind="image", url="https://x.com/p1/status/10/photo/1", image_url="https://pbs.twimg.com/media/p1.jpg"),),
        )
        base_with_par = x_api.Post(id="2", author_name="A", author_handle="a", created_at="2026-12-20T10:00:00Z", text="Child", url="https://x.com/a/status/2", parent_posts=[p1_cached])
        inc_two_pars = x_api.Post(id="2", author_name="A", author_handle="a", created_at="2026-12-20T10:00:00Z", text="Child", url="https://x.com/a/status/2", parent_posts=[p0_inc, p1_inc])
        merged_pars = x_api.merge_post_data(base_with_par, inc_two_pars, prefer_incoming_hydrated=False)
        self.assertEqual([pp.id for pp in merged_pars.parent_posts], ["9", "10"])
        self.assertEqual(merged_pars.parent_posts[1].media[0].ocr_text, "Cached parent OCR")

        # Tesseract OMP_THREAD_LIMIT=1, --psm 6, single-pass tesseract-ocr-eng hint, and corrupt image classification
        with tempfile.TemporaryDirectory() as td:
            tess_ok = Path(td) / "tess_ok.sh"
            tess_ok.write_text(
                "#!/bin/sh\n"
                'printf "OMP=%s ARGS=%s\\n" "$OMP_THREAD_LIMIT" "$*"\n',
                encoding="utf-8",
            )
            tess_ok.chmod(0o755)
            out = x_api.run_tesseract_bytes(b"PNGDATA", tesseract_bin=str(tess_ok))
            self.assertIn("OMP=1", out)
            self.assertIn("--psm 6 -l eng", out)

            calls_log = Path(td) / "calls.txt"
            tess_no_eng = Path(td) / "tess_no_eng.sh"
            tess_no_eng.write_text(
                f'#!/bin/sh\necho 1 >> "{calls_log}"\n'
                'echo "Failed loading language eng (eng.traineddata)" >&2\n'
                "exit 1\n",
                encoding="utf-8",
            )
            tess_no_eng.chmod(0o755)
            with self.assertRaisesRegex(x_api.AdapterError, "tesseract-ocr-eng") as ctx_eng:
                x_api.run_tesseract_bytes(b"PNGDATA", tesseract_bin=str(tess_no_eng))
            self.assertNotIsInstance(ctx_eng.exception, x_api.OCRPermanentError)
            self.assertEqual(len(calls_log.read_text(encoding="utf-8").splitlines()), 1)

            tess_corrupt = Path(td) / "tess_corrupt.sh"
            tess_corrupt.write_text('#!/bin/sh\necho "Error in pixReadStream: corrupt image" >&2\nexit 1\n', encoding="utf-8")
            tess_corrupt.chmod(0o755)
            with self.assertRaises(x_api.OCRPermanentError):
                x_api.run_tesseract_bytes(b"BAD", tesseract_bin=str(tess_corrupt))


class TestMarkdownTriageAndAtomicSave(unittest.TestCase):
    def test_frontmatter_h1_bom_symlink_dedup_nested_quotes_and_path_traversal_guards(self) -> None:
        fsync_fds: list[int] = []
        real_fsync = os.fsync

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            outside = root / "outside.md"
            outside.write_text("outside\n", encoding="utf-8")
            notes = root / "notes"
            notes.mkdir()

            with mock.patch.object(os, "fsync", side_effect=lambda fd: (fsync_fds.append(fd), real_fsync(fd))[1]):
                xskim.atomic_write(notes / "probe.md", "durable\n", mode=0o600)
            self.assertGreaterEqual(len(fsync_fds), 2)

            # Path traversal, absolute paths, hidden dotfiles, and escaping symlinks rejected
            for unsafe in ("../outside", "/etc/passwd", "~/secret", ".hidden", "sub/../../outside"):
                with self.assertRaises(ValueError):
                    xskim.resolve_safe_target(notes, unsafe)
            (notes / "escape.md").symlink_to(outside)
            self.assertNotIn("escape.md", xskim.list_markdown_files(notes))

            # Filter strips .md suffix from both candidates and Tab-completed queries before ranking (N3)
            self.assertEqual(xskim.filter_markdown_files(["alpha.md", "notes-d.md"], "d"), ["notes-d.md"])
            self.assertEqual(xskim.filter_markdown_files(["alpha.md", "notes-d.md"], "notes-d.md"), ["notes-d.md"])

            # Nested quotes in parent, main post (depth-2), step, and comment + URL extraction
            nested_leaf = x_api.QuotePost(author_name="Leaf", author_handle="leaf", created_at="2026-12-20T07:00:00Z", text="Leaf https://example.com/leaf", url="https://x.com/leaf/status/7", id="7")
            mid_quote = x_api.QuotePost(author_name="Mid", author_handle="mid", created_at="2026-12-20T08:00:00Z", text="Mid quote", url="https://x.com/mid/status/8", id="8", quote=nested_leaf)
            parent_qp = x_api.QuotePost(
                author_name="Parent",
                author_handle="par",
                created_at="2026-12-20T09:00:00Z",
                text="Parent setup",
                url="https://x.com/par/status/9",
                id="9",
                quote=x_api.QuotePost(author_name="PQuote", author_handle="pq", created_at="2026-12-20T08:30:00Z", text="Quoted inside parent", url="https://x.com/pq/status/6", id="6"),
            )
            step_qp = x_api.QuotePost(author_name="SQuote", author_handle="sq", created_at="2026-12-20T09:30:00Z", text="Step quote https://example.com/stepq", url="https://x.com/sq/status/5", id="5")
            focal = x_api.Post(
                id="10",
                author_name="Author",
                author_handle="auth",
                created_at="2026-12-20T10:00:00Z",
                text="# Heading injection\nRead (https://en.wikipedia.org/wiki/SQLite_(software)).",
                url="https://x.com/auth/status/10",
                quote=mid_quote,
                parent_posts=[parent_qp],
                thread_steps=[x_api.ThreadStep(id="11", created_at="2026-12-20T10:01:00Z", text="Step 2", url="https://x.com/auth/status/11", quote=step_qp)],
                comments=[
                    x_api.QuotePost(
                        author_name="ReplyA",
                        author_handle="ra",
                        created_at="2026-12-20T10:05:00Z",
                        text="Reply A",
                        url="https://x.com/ra/status/20",
                        id="20",
                        reply_to_id="10",
                        depth=0,
                        quote=x_api.QuotePost(author_name="CQuote", author_handle="cq", created_at="2026-12-20T10:04:00Z", text="Quoted in reply", url="https://x.com/cq/status/21", id="21"),
                    ),
                    x_api.QuotePost(
                        author_name="ReplyB",
                        author_handle="rb",
                        created_at="2026-12-20T10:06:00Z",
                        text="Sibling reply B",
                        url="https://x.com/rb/status/22",
                        id="22",
                        reply_to_id="10",
                        depth=0,
                    ),
                ],
            )

            urls = dict(xskim.extract_item_urls(focal))
            self.assertEqual(urls["link"], "https://en.wikipedia.org/wiki/SQLite_(software)")
            self.assertIn(("step", "https://x.com/auth/status/11"), xskim.extract_item_urls(focal))
            self.assertIn(("nested quote link", "https://example.com/leaf"), xskim.extract_item_urls(focal))
            self.assertIn(("quote", "https://x.com/pq/status/6"), xskim.extract_item_urls(parent_qp))

            md = xskim.format_post_markdown(focal)
            self.assertIn("\\# Heading injection", md)
            self.assertIn("> > Leaf (@leaf)", md)
            self.assertIn("> > PQuote (@pq)", md)
            self.assertIn("> CQuote (@cq)", md)

            real_note = notes / "study.md"
            real_note.write_bytes("\ufeff---\ntitle: Notes\n---\r\n\r\n# Main Title\r\n".encode("utf-8"))
            real_note.chmod(0o664)
            alias = notes / "alias.md"
            alias.symlink_to(real_note)

            r1 = xskim.save_post_to_markdown(xskim.materialize_conversation_card_as_post(focal, comment_idx=0), notes, "alias", position="top")
            r2 = xskim.save_post_to_markdown(xskim.materialize_conversation_card_as_post(focal, comment_idx=1), notes, "alias", position="top")
            r3 = xskim.save_post_to_markdown(xskim.materialize_conversation_card_as_post(focal, step_idx=0), notes, "alias", position="top")
            r_dup = xskim.save_post_to_markdown(xskim.materialize_conversation_card_as_post(focal, step_idx=0), notes, "alias", position="top")
            self.assertFalse(r1.duplicate)
            self.assertFalse(r2.duplicate)
            self.assertFalse(r3.duplicate)
            self.assertTrue(r_dup.duplicate)
            self.assertTrue(alias.is_symlink())
            self.assertEqual(stat.S_IMODE(real_note.stat().st_mode), 0o664)
            saved = real_note.read_bytes().decode("utf-8")
            self.assertLess(saved.index("# Main Title"), saved.index("https://x.com/auth/status/11"))

            # Saving full thread writes inline `· 2/2 · <step_url>`; later saving Step 2 alone detects duplicate (B9)
            full_note = notes / "full_thread.md"
            r_full = xskim.save_post_to_markdown(focal, notes, "full_thread.md")
            self.assertTrue(r_full.created and not r_full.duplicate)
            self.assertIn("· 2/2 · https://x.com/auth/status/11", full_note.read_text(encoding="utf-8"))
            r_step_after_full = xskim.save_post_to_markdown(
                xskim.materialize_conversation_card_as_post(focal, step_idx=0),
                notes,
                "full_thread.md",
            )
            self.assertTrue(r_step_after_full.duplicate)


class TestTUIReadPromotionAndAsyncWorkflows(unittest.TestCase):
    def _make_ctrl(
        self,
        td: str,
        *,
        for_you: list[x_api.Post] | None = None,
        following: list[x_api.Post] | None = None,
        ocr_runner=None,
    ) -> tuple[xskim.StateDB, xskim.TUIController]:
        root = Path(td)
        cfg = xskim.load_config(root / "config.toml", state_dir=root / "state")
        notes = root / "notes"
        notes.mkdir(exist_ok=True)
        db = xskim.StateDB(cfg.db_path)
        if for_you:
            db.ingest("for_you", for_you)
        if following:
            db.ingest("following", following)

        class _Client:
            def fetch(self, feed: str, seen_ids: set[str], limit: int = 200) -> list[x_api.Post]:
                return [
                    x_api.Post(
                        id=f"fresh-{feed}",
                        author_name="Fresh",
                        author_handle="fresh",
                        created_at="2026-12-21T12:00:00Z",
                        text=f"Fresh in {feed}",
                        url=f"https://x.com/fresh/status/fresh-{feed}",
                    )
                ]

            def fetch_thread(self, post: x_api.Post) -> x_api.ThreadContext:
                return x_api.ThreadContext(found_focal=True)

        ctrl = xskim.TUIController(
            config=cfg,
            db=db,
            client=_Client(),
            notes_dir=notes,
            no_sync=True,
            today=date(2026, 12, 21),
            ocr_runner=ocr_runner or (lambda u: f"OCR<{u.rsplit('/', 1)[-1]}>"),
        )
        return db, ctrl

    def test_tall_card_non_arrival_bounded_scroll_b_undo_and_u_untoggle(self) -> None:
        tall_text = "\n\n".join(f"Paragraph {i} of tall essay." for i in range(16))
        posts = [
            x_api.Post(id="p1", author_name="U1", author_handle="u1", created_at="2026-12-21T10:06:00Z", text="Short 1", url="https://x.com/u1/status/p1"),
            x_api.Post(id="p2", author_name="U2", author_handle="u2", created_at="2026-12-21T10:05:00Z", text="Short 2", url="https://x.com/u2/status/p2"),
            x_api.Post(id="p3", author_name="U3", author_handle="u3", created_at="2026-12-21T10:04:00Z", text="Short 3", url="https://x.com/u3/status/p3"),
            x_api.Post(id="tall", author_name="Tall", author_handle="tall", created_at="2026-12-21T10:03:00Z", text=tall_text, url="https://x.com/tall/status/tall"),
            x_api.Post(id="tail1", author_name="T1", author_handle="t1", created_at="2026-12-21T10:02:00Z", text="Tail 1", url="https://x.com/t1/status/tail1"),
            x_api.Post(id="tail2", author_name="T2", author_handle="t2", created_at="2026-12-21T10:01:00Z", text="Tail 2", url="https://x.com/t2/status/tail2"),
        ]
        with tempfile.TemporaryDirectory() as td:
            db, ctrl = self._make_ctrl(td, for_you=posts)
            try:
                vh = 11
                v = ctrl.active_view()
                # 1. Frame-0 passive paint fills seen_mask on p1..p3 without promoting any card.
                win = _FakeCursesWindow(height=13, width=80, inputs=[KeyboardInterrupt()])
                app = xskim.TUIApp(ctrl)
                with mock.patch.object(curses, "has_colors", return_value=False):
                    app.run(win)
                self.assertEqual(ctrl.session_viewed_ids(), set())

                # 2. Jump to bottom (G), step up onto tall's bottom, then scroll down 1 line via J:
                #    p1..p3 were above prev_top before the jump and MUST NOT be swept into viewed_here!
                ctrl.handle_key("G", vh)
                ctrl.handle_key("k", vh)
                ctrl.handle_key("k", vh)
                self.assertEqual(ctrl.focused_feed_post().id, "tall")  # type: ignore[union-attr]
                ctrl.handle_key("J", vh)
                self.assertTrue({"p1", "p2", "p3"}.isdisjoint(ctrl.session_viewed_ids()))

                # 3. Jump top (g), paint, page forward (Space) -> p1..p3 traversed & promoted together.
                ctrl.handle_key("g", vh)
                v.note_viewport(vh, ctrl.session_kept)
                ctrl.handle_key(" ", vh)
                self.assertTrue({"p1", "p2", "p3"}.issubset(ctrl.session_viewed_ids()))
                self.assertNotIn("tall", ctrl.session_viewed_ids())

                # 4. Focus `tall` and press `j` until bottom row arrives on screen -> STILL NOT promoted!
                while ctrl.focused_feed_post().id != "tall":  # type: ignore[union-attr]
                    ctrl.handle_key("j", vh)
                tall_span = v.spans[v.focused_idx]
                while tall_span.end_row >= v.scroll_y + vh:
                    ctrl.handle_key("j", vh)
                self.assertEqual(ctrl.focused_feed_post().id, "tall")  # type: ignore[union-attr]
                self.assertTrue(v.is_fully_seen("tall"))
                self.assertNotIn("tall", ctrl.session_viewed_ids())

                # Next `j` leaves `tall` -> NOW promoted!
                ctrl.handle_key("j", vh)
                self.assertEqual(ctrl.focused_feed_post().id, "tail1")  # type: ignore[union-attr]
                self.assertIn("tall", ctrl.session_viewed_ids())

                # 5. On `tail1`: `b` promotes on add; second `b` undoes triage-only promotion; `u` on/off does not eagerly promote!
                v.note_viewport(vh, ctrl.session_kept)
                self.assertNotIn("tail1", ctrl.session_viewed_ids())
                ctrl.handle_key("b", vh)
                self.assertIn("tail1", ctrl.session_viewed_ids())
                ctrl.handle_key("b", vh)
                self.assertNotIn("tail1", ctrl.session_viewed_ids())

                ctrl.handle_key("u", vh)
                self.assertEqual(ctrl.flash_msg, "Kept unread across feeds")
                ctrl.handle_key("u", vh)
                self.assertEqual(ctrl.flash_msg, "Removed [kept] — will clear once read")
                self.assertNotIn("tail1", ctrl.session_viewed_ids())
            finally:
                ctrl.close_inflight_locks()
                db.close()

    def test_ancestor_quote_i_ocr_lock_cleanup_throttled_replies_and_header_footer_bounds(self) -> None:
        anc_img = x_api.MediaItem(kind="image", url="https://x.com/anc/status/9/photo/1", image_url="https://pbs.twimg.com/media/anc.jpg")
        anc_q_img = x_api.MediaItem(kind="image", url="https://x.com/aq/status/8/photo/1", image_url="https://pbs.twimg.com/media/anc_q.jpg")
        anc = x_api.QuotePost(
            author_name="Ancestor",
            author_handle="anc",
            created_at="2026-12-21T09:00:00Z",
            text="Ancestor post",
            url="https://x.com/anc/status/9",
            media=(anc_img,),
            id="9",
            quote=x_api.QuotePost(
                author_name="AncQuoted",
                author_handle="aq",
                created_at="2026-12-21T08:00:00Z",
                text="Nested quote on ancestor",
                url="https://x.com/aq/status/8",
                media=(anc_q_img,),
                id="8",
            ),
        )
        hidden_rep_img = x_api.MediaItem(
            kind="image",
            url="https://x.com/cr/status/501/photo/1",
            image_url="https://pbs.twimg.com/media/hidden_reply.jpg",
        )
        repost_with_anc = x_api.Post(
            id="100",
            author_name="Author",
            author_handle="author",
            created_at="2026-12-21T10:00:00Z",
            text="Main repost body",
            url="https://x.com/author/status/100",
            reposted_by_name="SharerWithVeryLongDisplayName_" + ("S" * 75),
            reposted_by_handle="sharer_long_handle",
            reposted_at="2026-12-21T11:00:00Z",
            parent_posts=[anc],
            comments=[
                x_api.QuotePost(
                    author_name="CachedReply",
                    author_handle="cr",
                    created_at="2026-12-21T10:05:00Z",
                    text="Keep me on empty refresh",
                    media=(hidden_rep_img,),
                    id="501",
                )
            ],
            thread_expanded=True,
        )
        reply_img_only_post = x_api.Post(
            id="90",
            author_name="NoVisImg",
            author_handle="novis",
            created_at="2026-12-21T08:00:00Z",
            text="Only reply has image",
            url="https://x.com/novis/status/90",
            comments=[
                x_api.QuotePost(
                    author_name="R",
                    author_handle="r",
                    created_at="2026-12-21T08:05:00Z",
                    text="Reply img",
                    media=(hidden_rep_img,),
                    id="502",
                )
            ],
            thread_expanded=True,
        )

        with tempfile.TemporaryDirectory() as td:
            db, ctrl = self._make_ctrl(td, for_you=[repost_with_anc, reply_img_only_post])
            try:
                vh = 18
                # 1. Long repost banner & stacked badges stay <= 2 + col_width on wide (160) & narrow (44) terminals,
                #    and repost header in Feed View uses A_DIM without A_BOLD.
                ctrl.session_saved.add("100")
                app = xskim.TUIApp(ctrl)
                win_narrow = _FakeCursesWindow(height=24, width=44)
                app.draw_frame(win_narrow)
                self.assertLessEqual(
                    max(x + xskim.cell_width(txt) for (_y, x, txt, _a) in win_narrow.writes),
                    2 + ctrl.col_width,
                )
                win_feed = _FakeCursesWindow(height=24, width=160)
                app.draw_frame(win_feed)
                max_col = max(x + xskim.cell_width(txt) for (_y, x, txt, _a) in win_feed.writes)
                self.assertLessEqual(max_col, 2 + 74)
                author_hdr_attrs = [a for (_y, _x, txt, a) in win_feed.writes if txt == "Author"]
                self.assertTrue(author_hdr_attrs)
                self.assertTrue(bool(author_hdr_attrs[0] & curses.A_DIM))
                self.assertFalse(bool(author_hdr_attrs[0] & curses.A_BOLD))

                # 2. Long `/` search and `s` save queries clip cleanly within col_width (2 + 74).
                ctrl.handle_key("/", vh)
                for ch in ("x" * 110):
                    ctrl.handle_key(ch, vh)
                win_search = _FakeCursesWindow(height=24, width=120, inputs=[KeyboardInterrupt()])
                app.draw_frame(win_search)
                self.assertLessEqual(max(x + xskim.cell_width(txt) for (_y, x, txt, _a) in win_search.writes), 2 + 74)
                ctrl.handle_key("\x1b", vh)

                ctrl.handle_key("s", vh)
                for ch in ("very-long-note-filename-" * 5):
                    ctrl.handle_key(ch, vh)
                win_save = _FakeCursesWindow(height=24, width=120, inputs=[KeyboardInterrupt()])
                app.draw_frame(win_save)
                self.assertLessEqual(max(x + xskim.cell_width(txt) for (_y, x, txt, _a) in win_save.writes), 2 + 74)
                ctrl.handle_key("\x1b", vh)

                # 3. Open Conversation View -> refresh (`r`) returning empty comments preserves cached reply!
                ctrl.handle_key("\n", vh)
                assert ctrl.conv is not None
                ctrl.handle_key("r", vh)
                deadline = time.time() + 2.0
                while ctrl.has_pending_network() and time.time() < deadline:
                    ctrl.drain_network_queue(vh)
                    time.sleep(0.01)
                ctrl.drain_network_queue(vh)
                self.assertEqual(len(ctrl.conv.focal_post.comments), 1)

                # 4. Step up to `ancestor` card (card 0) and press `i`: OCR runs on BOTH anc.jpg and anc_q.jpg!
                ctrl.handle_key("k", vh)
                self.assertEqual(ctrl.focused_conversation_card().role, "ancestor")  # type: ignore[union-attr]
                ctrl.handle_key("i", vh)
                deadline = time.time() + 2.0
                while ctrl.has_pending_network() and time.time() < deadline:
                    ctrl.drain_network_queue(vh)
                    time.sleep(0.01)
                ctrl.drain_network_queue(vh)

                updated = db.load_post_by_id("100")
                assert updated is not None
                self.assertEqual(updated.parent_posts[0].media[0].ocr_text, "OCR<anc.jpg>")
                assert updated.parent_posts[0].quote is not None
                self.assertEqual(updated.parent_posts[0].quote.media[0].ocr_text, "OCR<anc_q.jpg>")
                self.assertEqual(updated.comments[0].media[0].ocr_text, "")

                # Return to Feed View, move to `reply_img_only_post` (id=90), press `i` -> hidden reply image is NOT OCRed!
                ctrl.handle_key("\x1b", vh)
                ctrl.handle_key("]", vh)
                self.assertEqual(ctrl.focused_feed_post().id, "90")  # type: ignore[union-attr]
                ctrl.handle_key("i", vh)
                self.assertIn("No pbs.twimg.com image", ctrl.flash_msg)

                # Subprocess exit check: blocked daemon OCR worker does not hang Python exit!
                fast_exit_py = (
                    "import sys, tempfile, time\n"
                    "from pathlib import Path\n"
                    f"sys.path.insert(0, {str(_ROOT)!r})\n"
                    "import x_api, xskim\n"
                    "td = tempfile.mkdtemp()\n"
                    "root = Path(td)\n"
                    "cfg = xskim.load_config(root / 'c.toml', state_dir=root / 'st')\n"
                    "db = xskim.StateDB(cfg.db_path)\n"
                    "img = x_api.MediaItem('image', 'https://x.com/a/status/1/photo/1', image_url='https://pbs.twimg.com/media/1.jpg')\n"
                    "db.ingest('for_you', [x_api.Post('1', 'A', 'a', '2026-12-30T10:00:00Z', 'hi', 'https://x.com/a/status/1', media=[img])])\n"
                    "class _S:\n"
                    "    def fetch(self, *a, **k): return []\n"
                    "    def fetch_thread(self, *a, **k): return x_api.ThreadContext(found_focal=True)\n"
                    "ctrl = xskim.TUIController(config=cfg, db=db, client=_S(), notes_dir=root, no_sync=True, ocr_runner=lambda _u: (time.sleep(8.0), 'x')[1])\n"
                    "ctrl.start_ocr_focused()\n"
                    "time.sleep(0.03)\n"
                    "ctrl.close_inflight_locks()\n"
                    "db.close()\n"
                )
                t0 = time.monotonic()
                sub_ocr = subprocess.run([sys.executable, "-B", "-c", fast_exit_py], timeout=3.0, check=False)
                self.assertEqual(sub_ocr.returncode, 0)
                self.assertLess(time.monotonic() - t0, 2.0)

                # 5. Start background feed sync, wait until queued in net_queue, then close_inflight_locks() -> lock FD released!
                ctrl.handle_key("\x1b", vh)
                ctrl.start_feed_sync()
                deadline = time.time() + 2.0
                while ctrl.net_queue.empty() and time.time() < deadline:
                    time.sleep(0.01)
                with xskim.acquire_sync_lock(ctrl.config.state_dir, blocking=False) as held_fd:
                    self.assertIsNone(held_fd)
                ctrl.close_inflight_locks()
                with xskim.acquire_sync_lock(ctrl.config.state_dir, blocking=False) as freed_fd:
                    self.assertIsNotNone(freed_fd)
            finally:
                ctrl.close_inflight_locks()
                db.close()

    def test_modal_blocks_mouse_wheel_sighup_commit_and_python_311_and_nontty_guards(self) -> None:
        self.assertEqual(xskim.cell_width("\x1b\x07"), 0)
        self.assertEqual(xskim.cell_width(xskim.trim_to_cells("日本語🚀テスト", 5)), 4)

        launcher = _ROOT / "xskim.py"
        py_guard = (
            "import runpy, sys; "
            "sys.version_info = (3, 10, 0, 'final', 0); "
            f"runpy.run_path({str(launcher)!r}, run_name='__main__')"
        )
        res = subprocess.run([sys.executable, "-c", py_guard], capture_output=True, text=True)
        self.assertEqual(res.returncode, 1)
        self.assertIn("Python 3.11", res.stderr)

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            fresh_st = root / "fresh"
            with (
                mock.patch.object(sys, "stdin", io.StringIO("")),
                mock.patch.object(sys, "stdout", io.StringIO()),
                mock.patch.object(sys, "stderr", io.StringIO()) as err_ntty,
            ):
                self.assertEqual(xskim.main(["--state-dir", str(fresh_st), "--config", str(root / "c.toml")]), 1)
            self.assertFalse((fresh_st / "state.db").exists())
            self.assertIn("interactive terminal", err_ntty.getvalue())

            p1 = x_api.Post(id="s1", author_name="S1", author_handle="s1", created_at="2026-12-21T10:00:00Z", text="Line\n" * 25, url="https://x.com/s1/status/s1")
            db, ctrl = self._make_ctrl(td, for_you=[p1])
            try:
                ctrl.show_help = True
                win = _FakeCursesWindow(height=16, width=80, inputs=[curses.KEY_MOUSE, KeyboardInterrupt()])
                app = xskim.TUIApp(ctrl)
                with (
                    mock.patch.object(curses, "has_colors", return_value=False),
                    mock.patch.object(curses, "getmouse", return_value=(0, 0, 0, 0, getattr(curses, "BUTTON5_PRESSED", 0x200000))),
                ):
                    app.run(win)
                self.assertEqual(ctrl.active_view().scroll_y, 0)

                ctrl.show_help = False
                ctrl.handle_key("]", 14)

                class _SignalWindow(_FakeCursesWindow):
                    def get_wch(self) -> str | int:
                        os.kill(os.getpid(), signal.SIGHUP)
                        raise curses.error("eintr")

                with mock.patch.object(curses, "has_colors", return_value=False):
                    app.run(_SignalWindow(height=16, width=80))
                self.assertIn("s1", [p.id for p in db.load_feed("read")])
            finally:
                ctrl.close_inflight_locks()
                db.close()

    def test_top_anchored_stepping_scroll_probe_save_window_later_removal_mark_all_refresh_and_hydration(self) -> None:
        cards_15 = [
            x_api.Post(
                id=f"c{i:02d}",
                author_name=f"User {i}",
                author_handle=f"u{i}",
                created_at=f"2026-12-21T11:{59 - i:02d}:00Z",
                text=("Top 1-liner" if i == 0 else "Line 1\nLine 2\nLine 3"),
                url=f"https://x.com/u{i}/status/c{i:02d}",
            )
            for i in range(15)
        ]
        root_img = x_api.MediaItem(kind="image", url="https://x.com/t/status/t1/photo/1", image_url="https://pbs.twimg.com/media/root_only.png")
        step_img = x_api.MediaItem(kind="image", url="https://x.com/t/status/t2/photo/1", image_url="https://pbs.twimg.com/media/step_only.png")
        standalone_step = x_api.Post(
            id="t2",
            author_name="Threader",
            author_handle="thr",
            created_at="2026-12-21T10:05:00Z",
            text="Standalone continuation",
            url="https://x.com/thr/status/t2",
            media=[step_img],
        )

        with tempfile.TemporaryDirectory() as td:
            db, ctrl = self._make_ctrl(td, for_you=cards_15, following=[standalone_step])
            try:
                vh = 18
                v = ctrl.active_view()
                v.note_viewport(vh, ctrl.session_kept)

                # 1. B1: Downward j anchors top; reversing with k scrolls viewport upward on the VERY FIRST keypress
                for expected_idx in range(1, 6):
                    prev_sy = v.scroll_y
                    ctrl.handle_key("j", vh)
                    self.assertEqual(v.focused_idx, expected_idx)
                    self.assertGreater(v.scroll_y, prev_sy)
                sy_at_5 = v.scroll_y
                ctrl.handle_key("k", vh)
                self.assertEqual(v.focused_idx, 4)
                self.assertLess(v.scroll_y, sy_at_5)

                # Upward scroll_lines back to scroll_y == 0 focuses 1-line Card 0 instead of sticking on Card 1
                v.scroll_lines(16, vh, ctrl.session_kept)
                self.assertGreater(v.focused_idx, 0)
                v.scroll_lines(-40, vh, ctrl.session_kept)
                self.assertEqual(v.scroll_y, 0)
                self.assertEqual(v.focused_idx, 0)

                # Tall card unified clamp: neither jumps downward, nor strands above top_anchor,
                # nor snaps back to top_anchor on `b`, `Enter`/`Esc`, parent hydration, OCR, or width resize
                tall_body = "\n".join(f"Row {r} with words that wrap when terminal narrows" for r in range(32))
                tall_img = x_api.MediaItem("image", "https://x.com/b/status/x2/photo/1", image_url="https://pbs.twimg.com/media/x2.png")
                tall_list = [
                    x_api.Post("x1", "A", "a", "2026-12-21T12:03:00Z", "Short top", "https://x.com/a/status/x1"),
                    x_api.Post("x2", "B", "b", "2026-12-21T12:02:00Z", tall_body, "https://x.com/b/status/x2", media=[tall_img], thread_expanded=True),
                    x_api.Post("x3", "C", "c", "2026-12-21T12:01:00Z", "Short bottom", "https://x.com/c/status/x3"),
                ]
                tl, ts = xskim.build_feed_lines(tall_list, 74, kept_ids=set(), saved_ids=set(), later_ids=set(), today=date(2026, 12, 21))
                tv = xskim.CardViewState(track_reads=False, col_width=74)
                tv.set_layout(tl, ts, ["", "", ""], 74)
                tall_top = tv._top_row_for_card(1)
                tv.focused_idx = 2
                tv.scroll_y = tall_top + 2
                tv.step_card(-1, vh, set())
                self.assertEqual((tv.focused_idx, tv.scroll_y), (1, tall_top + 2))
                tv.scroll_y = 0
                tv.ensure_focused_visible(vh)
                self.assertEqual(tv.scroll_y, tall_top)

                db.ingest("for_you", tall_list)
                ctrl._reload_all_from_db(vh)
                ctrl.handle_key("g", vh)
                while ctrl.focused_feed_post().id != "x2":  # type: ignore[union-attr]
                    ctrl.handle_key("j", vh)
                x2_top_sy = v.scroll_y
                ctrl.handle_key("j", vh)
                ctrl.handle_key("j", vh)
                x2_mid_sy = v.scroll_y
                self.assertGreater(x2_mid_sy, x2_top_sy + 5)
                ctrl.handle_key("b", vh)
                self.assertEqual(v.scroll_y, x2_mid_sy)
                ctrl.handle_key("b", vh)
                self.assertEqual(v.scroll_y, x2_mid_sy)
                ctrl.handle_key("\n", vh)
                assert ctrl.conv is not None
                ctrl.handle_key("j", vh)
                cv_off_before = ctrl.conv.view.spans[ctrl.conv.view.focused_idx].start_row - ctrl.conv.view.scroll_y
                par_q = x_api.QuotePost("Parent", "par", "2026-12-21T11:55:00Z", "Parent line 1\nParent line 2\nParent line 3", id="p0")
                ctrl._apply_thread_context("x2", x_api.ThreadContext(parents=[par_q], found_focal=True), vh)
                cv_off_after = ctrl.conv.view.spans[ctrl.conv.view.focused_idx].start_row - ctrl.conv.view.scroll_y
                self.assertEqual(cv_off_after, cv_off_before)
                ctrl.net_queue.put(("ocr_done", "x2", "https://pbs.twimg.com/media/x2.png", "OCR line", None))
                ctrl.drain_network_queue(vh)
                self.assertEqual(
                    ctrl.conv.view.spans[ctrl.conv.view.focused_idx].start_row - ctrl.conv.view.scroll_y,
                    cv_off_before,
                )
                ctrl.handle_key("\x1b", vh)
                self.assertGreater(v.scroll_y, v._top_row_for_card(v.focused_idx) + 5)
                ctrl.update_col_width(52, vh)
                self.assertGreater(v.scroll_y, v._top_row_for_card(v.focused_idx) + 5)
                ctrl.update_col_width(90, vh)

                # 2. B2 + N3 + Counter: Empty notes_dir has 0 selectable options (Tab/Enter are safe no-ops);
                #    6+ .md files scroll via 3-row window, render k/N counter within col_width, and Tab-completed .md query keeps matching existing file
                ctrl.handle_key("s", vh)
                self.assertEqual(ctrl.save_options()[1], [])
                ctrl.handle_key("\t", vh)
                ctrl.handle_key("\n", vh)
                self.assertTrue(ctrl.save_mode and not ctrl.flash_is_error)
                ctrl.handle_key("\x1b", vh)

                for f_idx in range(6):
                    (ctrl.notes_dir / f"topic_{f_idx}.md").write_text(f"# Topic {f_idx}\n", encoding="utf-8")
                ctrl.handle_key("s", vh)
                _, all_opts = ctrl.save_options()
                self.assertEqual(len(all_opts), 6)
                for _ in range(5):
                    ctrl.handle_key(curses.KEY_DOWN, vh)
                self.assertEqual((ctrl.save_pick, ctrl.save_scroll), (5, 3))
                app_footer = xskim.TUIApp(ctrl)
                win_cnt = _FakeCursesWindow(height=24, width=90)
                app_footer.draw_frame(win_cnt)
                self.assertIn("6/6", [txt for (_y, _x, txt, _a) in win_cnt.writes])
                self.assertLessEqual(max(x + xskim.cell_width(txt) for (_y, x, txt, _a) in win_cnt.writes), 2 + ctrl.col_width)
                picked_md = all_opts[5][0]
                ctrl.handle_key("\t", vh)
                self.assertEqual(ctrl.save_query, picked_md)
                matches_tab, opts_tab = ctrl.save_options()
                self.assertIn(picked_md, matches_tab)
                self.assertTrue(all(kind != "create" for _, _, kind in opts_tab))
                ctrl.handle_key("\x1b", vh)

                # 3. B3: Deleting a tall post at bottom of 3 Later keeps newly focused post on screen
                db.toggle_later("x1", post_fallback=tall_list[0])
                db.toggle_later("x2", post_fallback=tall_list[1])
                ctrl._reload_all_from_db(vh)
                ctrl.switch_tab("later", vh)
                lv = ctrl.active_view()
                lv.jump_edge(True, vh, set())
                ctrl.handle_key("d", vh)
                rem_sp = lv.spans[lv.focused_idx]
                self.assertFalse(rem_sp.end_row < lv.scroll_y or rem_sp.start_row >= lv.scroll_y + vh)

                # 4. B9 + N1 + N2: Hydrating thread root clears standalone step from DB & live Following tab without polluting root_media
                t_root = x_api.Post("t1", "Threader", "thr", "2026-12-21T10:00:00Z", "Thread root", "https://x.com/thr/status/t1", media=[root_img])
                db.ingest("for_you", [t_root])
                ctrl._reload_all_from_db(vh)
                self.assertEqual([p.id for p in ctrl.tab_posts["following"]], ["t2"])
                ctx_hyd = x_api.ThreadContext(
                    steps=[x_api.ThreadStep(id="t2", text="Standalone continuation", url="https://x.com/thr/status/t2", media=(step_img,))],
                    found_focal=True,
                )
                ctrl._apply_thread_context("t1", ctx_hyd, vh)
                self.assertEqual(db.load_feed("following"), [])
                self.assertEqual(ctrl.tab_posts["following"], [])
                hyd_t1 = db.load_post_by_id("t1")
                assert hyd_t1 is not None
                self.assertEqual([m.image_url for m in hyd_t1.root_media()], ["https://pbs.twimg.com/media/root_only.png"])

                # 5. B7: `A -> y` ("Mark tab read") followed by `r` commits ALL posts in For You (0 old posts left behind)
                ctrl.switch_tab("for_you", vh)
                ctrl.handle_key("A", vh)
                ctrl.handle_key("y", vh)
                ctrl.handle_key("r", vh)
                deadline = time.time() + 2.0
                while ctrl.has_pending_network() and time.time() < deadline:
                    ctrl.drain_network_queue(vh)
                    time.sleep(0.01)
                ctrl.drain_network_queue(vh)
                remaining_ids = [p.id for p in db.load_feed("for_you")]
                self.assertEqual(remaining_ids, ["fresh-for_you"])
            finally:
                ctrl.close_inflight_locks()
                db.close()


if __name__ == "__main__":
    unittest.main()
