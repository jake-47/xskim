# xskim Specification, v0.1.0

Runtime: Python 3.11+ standard library only (Linux and macOS; zero PyPI dependencies)
Optional host binaries: `tesseract` (`tesseract-ocr` + `tesseract-ocr-eng` for `i` / `--ocr`), `xclip` / `xsel` / `wl-clipboard` (`pbcopy` / `pbpaste` on macOS), `xdg-open` (`open` on macOS)
License: `AGPL-3.0-or-later`
Posture: Unofficial, strictly read-only X client (never posts, likes, reposts, bookmarks, or follows)

---

## 1. Architecture & Module Split

`xskim` ships as a two-file Python application so X wire-format churn stays isolated from local storage, Markdown triage, and the curses UI:

| File | Responsibility |
| :--- | :--- |
| `x_api.py` | Isolated X GraphQL `GET` wire client (`XClient`, `_NoRedirect`, bounded `16 MiB` compressed / `32 MiB` streamed JSON reads), C0/C1 + bidi text sanitizer (`sanitize_text`), HTTP credential/header control-byte validator (`validate_header_value`, `clean_cookie_value`, `XAuth`), reverse-index `t.co` entity splicer, normalized data models (`MediaItem`, `QuotePost`, `ThreadStep`, `ThreadContext`, `Post`), conflict-safe post/step/parent/comment/OCR mergers (`merge_post_data`, `apply_ocr_map_to_post`), DevTools *Copy as cURL (bash)* parser (`parse_curl_command`), and unauthenticated `pbs.twimg.com` image downloader + local `tesseract` runner (`fetch_pbs_image_bytes`, `run_tesseract_bytes`, `ocr_image_url`). |
| `xskim.py` | Python 3.11+ entrypoint (`sys.dont_write_bytecode = True`), XDG config loader/validator (`Config`, `load_config`), private `auth.toml` store & clipboard/raw-TTY cURL capture, SQLite WAL state database (`StateDB`, including non-creating `readonly=True` inspection mode), advisory `flock` sync locking (`acquire_sync_lock`, `release_sync_lock_fd`), batch & daemon-thread OCR orchestration (`run_batch_ocr`, `TUIController.start_ocr_focused`), Unicode cell-width layout & atomic Markdown note triager, two-level curses TUI (`CardViewState`, `TUIController`, `TUIApp`), and CLI (`sync`, `auth`, `import`, `export`, `edit`, `doctor`, `status`). |

---

## 2. Security Invariants

1. **Private state permissions vs. dotfile-safe config:**
   - State directory (`~/.local/state/xskim` or `$XDG_STATE_HOME/xskim`): created/tightened to `0o700` on write paths.
   - `auth.toml`, `state.db` (plus `-wal` and `-shm` sidecars), and `sync.lock`: created/tightened to `0o600` on write paths. Read-only inspection commands (`status`, `doctor`, `auth --status`, and `export` without `--clear`) never create `state_dir`/`state.db` or `chmod` existing files, and `xskim doctor` exits `1` when `auth.toml` or an existing `state.db` has group/world permissions (`mode & 0o077 != 0`).
   - `config.toml` (`~/.config/xskim/config.toml` or `--config PATH`) holds no secrets; `xskim edit` creates missing parent folders via `mkdir(parents=True, exist_ok=True)` without altering existing dotfiles directory permissions and writes new config files using the active OS umask.
2. **Credential & header control-byte rejection & TTY paste draining:**
   - `validate_header_value()`, `clean_cookie_value()`, `XAuth.__post_init__()`, `load_auth()`, `save_auth()`, and `parse_curl_command()` reject any C0/C1/DEL control character (`0x00..0x1F`, `0x7F..0x9F`, including CR/LF) across `auth_token`, `ct0`, `bearer_token`, and `user_agent`.
   - Interactive cookie and cURL prompts disable terminal echo; `_read_tty_hidden_multiline()` disables `ICANON | ECHO`, toggles bracketed paste (`\x1b[?2004h` / `\x1b[?2004l` when `stderr` is a TTY), strips ordered `\x1b[200~` / `\x1b[201~` markers across chunk boundaries, and drains buffered paste bursts via `select.select([fd], [], [], 0.05)` before terminating on `\n\n` so trailing cookie bytes do not leak onto the parent shell; `auth --status` and `doctor` mask secrets via `mask_secret()`.
3. **No redirects, strict host allowlists, & bounded wire reads:**
   - `_NoRedirect` blocks all HTTP `3xx` responses on X GraphQL calls (`AuthRejectedError`) and image downloads (`OCRPermanentError`) so session headers or host boundaries cannot leak across redirects.
   - `XClient._default_get_json()` caps compressed GraphQL bodies at `16 MiB` (`MAX_GRAPHQL_COMPRESSED_BYTES`) and streams gzip decompression via `gzip.GzipFile.read(max_bytes + 1)` capped at `32 MiB` (`MAX_GRAPHQL_JSON_BYTES`; `256 KiB` `_MAX_ERROR_DETAIL_BYTES` for HTTP error details). Empty HTTP 200 bodies, `0/1`-byte `\x1f` truncations, and valid-header (`\x1f\x8b`) `EOFError` / `zlib.error` / `gzip.BadGzipFile` raise `NetworkTransientError`, while non-gzip bodies labeled `Content-Encoding: gzip` or cap breaches raise `AdapterError`.
   - `parse_curl_command()` accepts only `https://` URLs on `x.com`, `api.x.com`, `twitter.com`, or `api.twitter.com` (supporting space-separated, `--flag=`, and attached `-H...`, `-b...`, `-A...`, `-d...` tokens via `_take_opt()`, plus `$'...'` ANSI-C quoting; rejecting Windows `cmd.exe` `^` escapes).
   - `fetch_pbs_image_bytes()` accepts only `https://pbs.twimg.com/<path>`, sends zero X auth/cookie headers, requires `Content-Type: image/*` before streaming body bytes, caps downloads at `15 MiB` (`MAX_OCR_IMAGE_BYTES`), and enforces a `15s` timeout.
4. **Untrusted text, terminal, & filesystem boundaries:**
   - `sanitize_text(raw, allow_newlines=...)` strips C0/C1 controls and explicit Unicode bidi overrides/isolates (`U+202A..U+202E`, `U+2066..U+2069`) everywhere; multi-line prose (`allow_newlines=True`) retains implicit directional marks (`U+200E`, `U+200F`, `U+061C`), while single-line identifiers/handles/URLs (`allow_newlines=False`) strip them and replace `
`, `	`, `U+2028`, and `U+2029` with spaces.
   - `_char_width()` assigns `0` cells to `Cc`, `Cs`, `Mn`, `Me`, and `Cf` categories; `_normalize_newlines()` expands `	` to 4 spaces.
   - `resolve_safe_target()` and `list_markdown_files()` reject absolute paths, `~`, `..`, hidden dot-files, and symlinks resolving outside `notes_dir`. `save_post_to_markdown()` checks existing notes for both standalone `<post.url>` lines and inline thread-step headers matching `^· \d+/\d+ · <post.url>$` before writing. `atomic_write()` resolves valid in-tree note symlinks, preserves target file permissions, writes to a sibling `.tmp` file with `O_CREAT | O_EXCL`, `fsync`s the file descriptor, atomically `os.replace`s, and `fsync`s the parent directory descriptor.

---

## 3. Normalized Data Model & Merge Rules

### 3.1 Entities (`posts.data_json` & JSONL)

- **`MediaItem`**: `{kind, url, duration?, alt_text?, image_url?, ocr_text?, ocr_checked?}`. `image_url` stores validated `https://pbs.twimg.com/...` photo binaries from `media_url_https` alongside the post/photo page `url`.
- **`QuotePost`**: `{author_name, author_handle, created_at, text, url, media?, id?, reply_to_id?, depth?, quote?, quoted_status_id?}`. Nested `quote` is bounded at depth 2 (`A -> B -> C`). Timeline stubs that omit `C`'s payload retain `quoted_status_id` and hydrate `C` automatically when `TweetDetail` (or same-batch nodes) supply tweet `C`, stripping the redundant status link from `B`'s text.
- **`ThreadStep`**: `{id, created_at?, text?, url?, media?, quote?}`. Continuation self-posts are deduplicated by tweet ID (`seen_step_ids`) so steps with identical captions or media-only payloads survive intact. Status URLs are synthesized only when `id.isdigit()`.
- **`ThreadContext`**: `{parents, steps, comments, focal_quote, found_focal}` assembled from `TweetDetail` conversations.
- **`Post`**: `{id, author_name, author_handle, created_at, text, url, feed, media?, quote?, reposted_by_name?, reposted_by_handle?, reposted_at?, reply_to_handle?, is_thread?, has_replies?, thread_expanded?, parent_posts?, thread_steps?, comments?}`.
  - `Post.media` stores root-post (Step 1) media exclusively (`Post.root_media()` returns `list(self.media)` so images reused across Step 1 and later steps stay intact on both); continuation media lives solely in `ThreadStep.media`.
  - `Post.step_ids()` returns deduplicated non-root, non-synthetic tweet IDs across `thread_steps`.
  - `Post.to_dict()` serializes `thread_steps` only, while `Post.from_dict()` retains read normalization for legacy `thread_parts` / `thread_ids` fields and filters out legacy `from_thread=True` items from `Post.media`.
  - `Post.all_media_items(include_comments: bool = False)` returns deduplicated media across `root_media()`, `quote` (depth 1–2), `thread_steps` (and step quotes), and `parent_posts` (and parent quotes), excluding `comments` unless `include_comments=True`.

### 3.2 Conflict-Safe Merging (`merge_post_data`)

- Media lists merge by `(kind, image_url or url)` and `(kind, url)`, preserving any existing `ocr_text`, `ocr_checked`, `alt_text`, and `duration`.
- `_merge_parent_posts()` matches parent IDs across both `prefer_incoming_hydrated=True` and non-hydrated `len(incoming.parent_posts) > len(base.parent_posts)` branches so cached parent OCR metadata is never dropped.
- `_merge_comments()`: when `prefer_incoming_hydrated=True` and `incoming.comments` is **non-empty**, replaces `base.comments` with `incoming.comments` (merging matching reply IDs to preserve reply OCR while reflecting refreshed 30-reply lists or deleted replies). When `incoming.comments` is **empty**, `base.comments` is preserved so throttled/partial `TweetDetail` responses never wipe cached replies.

---

## 4. SQLite WAL State Store (`state.db`)

### 4.1 Connection, Read-Only Inspection & Batching Contract

- **Write mode (`StateDB(db_path, readonly=False)`):** Creates/tightens `state_dir` (`0o700`) and `state.db` + `-wal`/`-shm` sidecars (`0o600`), connects with `isolation_level=None` and `timeout=5.0`, and executes:
  1. `PRAGMA busy_timeout=5000;`
  2. `PRAGMA journal_mode=WAL;` (only when `journal_mode() != "wal"`)
  3. `PRAGMA synchronous=NORMAL;`
  `_init_schema()` checks `PRAGMA user_version` and `sqlite_master` read-only first, running schema setup only when `user_version < 1` or `posts` is absent.
- **Read-only mode (`StateDB(db_path, readonly=True)`):** Used by `xskim status`, `xskim doctor`, `xskim auth --status`, and `xskim export` (without `--clear`). Never creates `state_dir`/`state.db` or mutates permissions/pragmas: missing or uninitialized files fall back to an in-memory schema (`db.exists == False` when missing), while existing databases open via `?mode=ro` SQLite URI with `PRAGMA busy_timeout=5000;` so inspection runs concurrently behind an active writer lock.
- **Single-thread transactions & parameter bounds:** Every mutation runs inside `BEGIN IMMEDIATE` (`_write_tx()`). Background threads perform network/subprocess I/O only and never share a `StateDB` handle. Multi-ID `SELECT ... WHERE id IN (...)` queries chunk at `500` IDs (`_select_by_ids`) and batch `UPDATE`/`DELETE`/`INSERT INTO seen` statements use `executemany()` so arbitrarily large imports or read commits stay within `SQLITE_MAX_VARIABLE_NUMBER`.

### 4.2 Tables & Meta Keys (`user_version = 1`)

- `posts(id TEXT PRIMARY KEY, sort_ts REAL NOT NULL, in_for_you INTEGER NOT NULL DEFAULT 0, in_following INTEGER NOT NULL DEFAULT 0, read_ts REAL NOT NULL DEFAULT 0, later_ts REAL NOT NULL DEFAULT 0, data_json TEXT NOT NULL)`
- `seen(id TEXT PRIMARY KEY, seen_ts REAL NOT NULL)`
- `meta(key TEXT PRIMARY KEY, value TEXT NOT NULL)`:
  - `last_sync:<feed>`: UTC ISO-8601 timestamp (`YYYY-MM-DDTHH:MM:SSZ`) of last clean sync.
  - `last_error:<feed>`: `<YYYY-MM-DDTHH:MMZ>: <sanitized message>` recorded on persistent sync failure; cleared on clean sync for `<feed>` or any `xskim auth` update/clear.
  - `last_error_ts:<feed>`: POSIX float timestamp used for 60-minute error backoff.
  - `query_ids`, `features`: JSON overrides captured via `xskim auth --curl`.

### 4.3 Retention Bounds, Unread Re-Import & Thread Absorption

- Unread feeds cap at `MAX_UNREAD_PER_FEED = 2_000` newest posts per feed; `Read` caps at `MAX_READ_HISTORY = 500` most recently read posts; `seen` caps at `MAX_SEEN_IDS = 20_000` FIFO entries. Rows with `later_ts > 0` (`3 Later`) are exempt from unread/read eviction and orphan GC.
- `StateDB.import_posts()` into `for_you` or `following` bypasses `seen` filtering, sets the target feed flag to `1` and `read_ts = 0` while preserving `later_ts` and sibling feed membership, clears unread flags on absorbed `step_ids()`, and deletes imported root + step IDs from `seen` without touching `last_sync:<feed>`.
- `StateDB.update_post_data()` clears `in_for_you = 0, in_following = 0` (preserving `later_ts`) on newly hydrated `step_ids()` (`sid != post.id`), propagates `seen` to absorbed steps when the root post is already in `seen`, and `TUIController._apply_thread_context()` reloads live tab views from `StateDB` so absorbed standalone continuation rows disappear immediately.

---

## 5. Sync Locking, Staleness & Error Backoff

- **Advisory lock (`sync.lock`):** `acquire_sync_lock()` acquires non-blocking `flock(LOCK_EX | LOCK_NB)` on `state_dir/sync.lock` (`0o600`). In TUI background sync (`start_feed_sync`), the worker acquires the lock FD and hands ownership through `net_queue` (`("sync_done", fetched, fd)`) so the lock remains held until main-thread `db.ingest()` finishes; `close_inflight_locks()` sets `_closed = True` under `_shutdown_lock` and drains/releases any queued `sync_done` FD on exit.
- **Per-feed `--if-stale [HOURS]` (default `12.0`):**
  - Requires `HOURS` to be a finite positive float (`> 0`).
  - When `sync.lock` is already held, `xskim sync --if-stale` exits `0` silently (manual `xskim sync` prints a skip message to `stderr` and exits `1`).
  - `StateDB.is_feed_stale(feed, hours)` returns `True` when `last_sync:<feed>` is `"never"` or older than `hours * 3600s`, **unless** `last_error_ts:<feed>` is younger than `ERROR_BACKOFF_SECONDS = 3600s` (60-minute backoff preventing 15-minute cron loops from hammering X on expired cookies).
  - `NetworkTransientError` (offline/DNS/timeout/HTTP 5xx, empty HTTP 200 bodies, and truncated/corrupt valid-header gzip streams) prints a transient warning without recording `last_error*`. Persistent `AdapterError` / `AuthRejectedError` records `last_error:<feed>` + `last_error_ts:<feed>` and prints to `stderr`.

---

## 6. Local Screenshot OCR (`i` & `xskim sync --ocr`)

- **Subprocess contract (`run_tesseract_bytes`):** Pipes raw image bytes to `tesseract stdin stdout --psm 6 -l eng quiet` with `OMP_THREAD_LIMIT=1` and a `20s` timeout. Missing `eng.traineddata` raises a non-permanent `AdapterError` naming `tesseract-ocr-eng` (single pass, no redundant retry); corrupt image data raises `OCRPermanentError`.
- **Batch CLI (`xskim sync --ocr` / `run_batch_ocr`):**
  - Scans unread and `Later` posts (`in_for_you = 1 OR in_following = 1 OR later_ts > 0`) across feed-visible media (`post.all_media_items(include_comments=False)`), skipping items with existing `alt_text`, `ocr_text`, or `ocr_checked=True`.
  - Pre-checks `shutil.which("tesseract")` before downloading images; runs a 2-worker pool; catches `AdapterError` per image and sets `ocr_checked=True` only on success or `OCRPermanentError`.
  - When feeds are fresh under `xskim sync --if-stale --ocr`, skips X GraphQL requests and runs local OCR catch-up on any pending unread/`Later` images before exiting `0`.
- **Interactive TUI (`i` / `start_ocr_focused`):**
  - Forces re-OCR even if `alt_text` or `ocr_checked` is set.
  - Feed View inspects `post.all_media_items(include_comments=False)` (ignoring unrendered hydrated replies). Conversation View inspects the focused card (`ancestor`, `focal`, `step`, or `reply`) plus its depth 1–2 `.quote` media.
  - Spawns `daemon=True` threads bounded by `threading.Semaphore(2)` (checking `_closed` on acquire so quitting mid-OCR never stalls interpreter exit) and emits per-image `("ocr_done", post_id, img_url, ocr_txt, exc)` events to `net_queue`. `StateDB.update_ocr_results()` merges OCR text onto matching media without clobbering concurrent flags or replies.

---

## 7. Two-Level Curses TUI & Read-Promotion Rules

### 7.1 Bounded Leave-Not-Arrive Read Promotion

1. **Passive row-coverage bitmask (`note_viewport`):** Updates `seen_mask[card_id]` for every card overlapping `[scroll_y, scroll_y + view_h)` and never mutates `viewed_here`.
2. **Non-promoting navigation:** Frame-0 paint, tab switches (`1`–`4`, `Tab`, `←`/`→`, `h`/`l`), edge jumps (`g`/`G`, `Home`/`End`), upward scroll/step (`k`/`↑`, `[`, `K`/`^u`, `PgUp`, wheel-up), and search jumps (`/`, `n`, `N`) never mark posts read.
3. **Top-anchored stepping, intra-card scroll preservation & sequential forward promotion:**
   - `j` / `↓` (`step_card(+1)`): scrolls tall cards half-page by half-page without promoting when the last line arrives on screen; when advancing onto `prev_idx + 1`, promotes `prev_idx` if `is_fully_seen(card_id)` is true and top-anchors `prev_idx + 1` at `_top_row_for_card(idx)` (`anchor_top=True`) so reversing direction with `k` / `↑` scrolls upward on the first keypress.
   - Non-`anchor_top` `ensure_focused_visible(view_h)` clamps `scroll_y` to `[min(top_anchor, sp.end_row - vh + 1), max(top_anchor, sp.end_row - vh + 1)]`, and tab/conversation relayouts preserve `sp.start_row - view.scroll_y` (`preserve_offset`) so `b`, `d` (in `3 Later`), `Esc`, async `ocr_done`/`thread_done`, and terminal width resizes keep intra-card reading position on tall posts without stranding focus off-screen.
   - `J` / `^d`, `K` / `^u`, `Space` / `PgDn`, `PgUp`, and mouse wheel (`scroll_lines(delta)`): probes `_top_visible_card(vh)` (`0` when `scroll_y == 0`, else the first visible card with `sp.start_row >= scroll_y` or `>= 2` visible rows) and promotes `is_fully_seen(card_id)` cards on forward scroll only when `prev_top <= sp.end_row < new_top` or (`prev_focus <= sp.card_idx < focused_idx` and `sp.end_row >= prev_top`).
   - `]` (`skip_card(+1)`): immediately marks the skipped card read and jumps to the next card header.
4. **Explicit triage & overrides:**
   - `Enter`/`t` (open Conversation View) and `s`/`S` (open save picker) promote the unread post.
   - `b` promotes via `later_only_promoted` when **adding** an unread post to `Later`; pressing `b` again before scrolling past undoes that promotion (`unpromote_card_later`).
   - `u` toggles `session_kept` across both unread tabs; untoggling `u` does not eagerly mark the post read and flashes `"Removed [kept] — will clear once read"`.
   - Reads commit to SQLite on `q`, `r` (in Feed View, committing every card in `viewed_here`—including full-tab `A -> y`—while un-left cursor cards stay unread), and `SIGTERM`/`SIGHUP` after user interaction; `Q` and `Ctrl+C` discard uncommitted reads.

### 7.2 Layout, Contrast & Modals

- All rendering is bounded to `col_width = min(config.wrap_width, max(28, max_x - 4))` at left margin `x = 2` (hard right edge `2 + col_width` enforced across headers, clipped `↻`/`↩` banners, stacked badges, prose, quotes, media, and tail-clipped `s`/`/` prompts).
- Feed View dims repost headers (without `A_BOLD`), banners, repost prose, quotes (`┃ ` depth 1, `┃ ┃ ` depth 2), and inline parent context (`○ ` / `│ `).
- Conversation View splits `ancestors -> focal (step 1) -> steps 2..N -> replies` into focusable cards; the focused `▎` card renders at normal contrast while unfocused cards render dimmed.
- `Alt:` and `OCR:` badges render as dimmed chrome prefixes outside `_draw_highlighted()`, while `alt_text` and `ocr_text` prose are indexed by `/` search and saved in Markdown (`> Alt:` / `> OCR:`).
- Save picker (`s` / `S`): `filter_markdown_files()` strips `.md` from both candidate paths and queries; `save_options()` returns all matching `.md` files (plus `"create"` when `save_files` has no exact match), rendered through a 3-row sliding window with passive non-selectable hint text and a right-aligned dim `k/N` counter when `> 3` options match.
- `KEY_MOUSE` wheel scrolling is ignored whenever `?`, `A`, `s`/`S`, `o`/`c`, or `/` modals are active. Overlapping thread hydrations track in-flight post IDs in `threads_inflight: set[str]`.

---

## 8. Configuration & CLI Contract

### 8.1 `~/.config/xskim/config.toml`

Optional 5-key TOML table (unknown keys fail closed):
- `notes_dir`: string path (default `""` -> current working directory)
- `save_position`: `"top"` (below YAML frontmatter and leading `# H1`) or `"bottom"` (default `"top"`)
- `default_feed`: `"for_you"` or `"following"` (default `"for_you"`)
- `wrap_width`: integer `40..120` (default `74`)
- `max_fetch`: integer `1..800` (default `200`; `for_you` caps at `80` per sync)

### 8.2 CLI Commands

```text
xskim [--version] [--config PATH] [--state-dir PATH] [--notes-dir PATH]
      [--for-you | --following] [--no-sync]

xskim sync   [--feed all|for_you|following] [--if-stale [HOURS]] [--ocr]
xskim auth   [--curl [FILE] | --status | --clear]
xskim import [--feed for_you|following|later] [--file PATH]
xskim export [--tab later|for_you|following|read] [--format urls|md|jsonl] [--clear]
xskim edit
xskim status
xskim doctor [--check-live]
```

- `--for-you` and `--following` are mutually exclusive; `--curl`, `--status`, and `--clear` under `xskim auth` are mutually exclusive.
- `xskim status`, `xskim doctor`, `xskim auth --status`, and `xskim export` (without `--clear`) open `StateDB(..., readonly=True)` without creating files or mutating permissions; `xskim doctor` reports missing `state.db` as `not initialized yet` (`0` errors) and exits `1` if `auth.toml` or an existing `state.db` has group/world permissions (`mode & 0o077 != 0`).
- `xskim export --clear` is permitted strictly with `--tab later` (exits `1` on other tabs so piped exports cannot bulk-clear unread feeds or `Read`).
- `xskim edit` parses `$VISUAL` / `$EDITOR` with `shlex.split()` (fallback `vi`) and validates `config.toml` on exit, returning `1` without deleting user edits if validation fails.
