# xskim, v0.1.0

A calm, chronological, plain-text terminal reader and Markdown note triager for X.

*Unofficial, strictly read-only client. Never posts, likes, reposts, bookmarks, or follows.*

## Why xskim

- **Read on your schedule, not X's:** Pull `For You` and `Following` into a single local SQLite WAL database (`state.db`), sorted newest-first with ads, avatars, and engagement counters stripped. Posts mark read only when you scroll past them sequentially or triage them—never on initial paint, tab switches, or jumps—clearing both unread feeds into a 500-post `Read` archive.
- **Two-level reading (`Feed View` → `Conversation View`):** Author self-threads and nested depth-2 quotes (`┃ ┃ `) render inline in `Feed View` (`]` skips past any long post in one key), while reposts dim automatically so original writing stands out. Pressing `Enter` opens `Conversation View` (`ancestors → focal post → thread steps → replies`), where every ancestor, thread continuation step, and reply is individually focusable and `Esc` returns to your exact feed scroll offset.
- **Surgical Markdown triage (`s` / `S` / `y`), `Later` queue (`b`), & local OCR (`i`):** Press `s` to save a post (or a single thread step, parent, or reply branch under its own URL) cleanly to any `.md` note below YAML frontmatter and any leading `# H1`, or `y` to yank its Markdown to the clipboard. Press `i` on any screenshot post or card (or run `xskim sync --ocr`) to extract searchable, saveable image text locally with `tesseract` via unauthenticated `pbs.twimg.com` fetches. Press `b` to queue posts in `Later` and pipe them out anytime with `xskim export`.
- **Self-healing DevTools auth (`xskim auth --curl`) & zero lock-in:** Capture session cookies and live GraphQL query IDs/features straight from your clipboard after *Copy as cURL (bash)* in browser DevTools—zero browser SQLite scraping, zero third-party network calls, and zero PyPI dependencies. Exported JSONL backups re-import cleanly anytime with `xskim import`.

## Requirements

- **Python 3.11+** (standard library only; Linux or macOS)
- **Optional (screenshot OCR for `i` & `xskim sync --ocr`):** `tesseract` (`tesseract-ocr` + `tesseract-ocr-eng`)
- **Optional (clipboard for `c`, `y` & `xskim auth --curl`):** `xclip`, `xsel`, or `wl-clipboard` on Linux (`pbcopy`/`pbpaste` on macOS)
- **Optional (browser open for `o`):** `xdg-open` on Linux (`open` on macOS)

## Install & quick verification

```bash
git clone https://github.com/jake-47/xskim.git
cd xskim
chmod +x ./xskim.py
mkdir -p ~/.local/bin
ln -sf "$PWD/xskim.py" ~/.local/bin/xskim

# 1. Verify offline test suite & CLI health
python3 -B -W error -m unittest discover -s tests -v
xskim --version

# 2. Authenticate: in Firefox/Chromium DevTools (F12 -> Network), right-click any logged-in
#    HomeTimeline or TweetDetail request -> Copy -> Copy as cURL (bash), then run:
xskim auth --curl
xskim auth --status
xskim doctor --check-live

# 3. Sync & launch reader (or read offline anytime with `xskim --no-sync`)
xskim
```

*(Prefer pasting just two cookies instead of cURL? Run `xskim auth` and paste `auth_token` and `ct0` at the hidden prompts, or pipe two lines on stdin.)*

## Optional background capture (`crontab`)

Capture stale feeds every 12 hours and pre-extract screenshot OCR on a desktop or sleeping laptop without a background daemon (`--if-stale 12` checks per-feed `last_sync` timestamps in `state.db`, backs off for 60 minutes and records `last_error` in `xskim status` / TUI launch if cookies expire, and exits `0` cleanly if another sync holds `sync.lock`):

```cron
*/15 * * * * ~/.local/bin/xskim sync --if-stale 12 --ocr >/dev/null 2>&1
```

## Where every file lives

| Path | Purpose |
| :--- | :--- |
| `xskim.py` | Executable launcher, config, `auth.toml` + `state.db` (SQLite WAL, read-only inspection mode), sync locking, OCR orchestration, Markdown triager, two-level curses TUI, and CLI. |
| `x_api.py` | Isolated X GraphQL wire client (`_NoRedirect`), control/bidi text sanitizer, reverse-index `t.co` entity splicer, thread/reply/depth-2 quote parser, unauthenticated `pbs.twimg.com` + `tesseract` OCR runner, and `Copy as cURL` parser. |
| `SPEC.md` | Architecture, SQLite WAL + JSON schema, security invariants, read-promotion contract, and CLI specification. |
| `LICENSE` | GNU `AGPL-3.0-or-later` license text. |
| `~/.config/xskim/config.toml` | Optional 5-key config (`notes_dir`, `save_position`, `default_feed`, `wrap_width`, `max_fetch`) — safe for dotfiles (`xskim edit` opens and validates it). |
| `~/.local/state/xskim/auth.toml` | Private X session cookies (`chmod 600` in `chmod 700` dir). |
| `~/.local/state/xskim/state.db` | SQLite WAL state store (`chmod 600`, including `-wal` / `-shm` sidecars). |
| `~/.local/state/xskim/sync.lock` | Advisory `chmod 600` `flock` file preventing overlapping feed syncs. |

## Configuration (`~/.config/xskim/config.toml`)

Run `xskim edit` to create/open `config.toml` in `$VISUAL` or `$EDITOR` and validate it on exit. All keys are optional:

```toml
notes_dir = "~/Documents/notes"
save_position = "top"      # "top" (below YAML frontmatter & leading # H1) or "bottom"
default_feed = "for_you"   # "for_you" or "following"
wrap_width = 74            # 40..120 (bounds prose, banners, dividers, and bars)
max_fetch = 200            # 1..800 (Following); For You caps at 80 per sync
```

## Keyboard shortcuts

| Action | Key | Also works |
| :--- | :--- | :--- |
| Scroll tall card or step card-by-card *(top-anchored)* | `↑` / `↓` | `k` / `j`, mouse wheel |
| Skip straight to next / prev post header | `]` / `[` | `]` marks skipped post read |
| Half-page / full-page scroll | `J` / `K` | `Ctrl+d` / `Ctrl+u`, `PgUp` / `PgDn`, `Space` |
| Jump to top / bottom *(does not mark skipped read)* | `Home` / `End` | `g` / `G` |
| Switch `1 For You` \| `2 Following` \| `3 Later` \| `4 Read` | `1`–`4` | `←` / `→`, `h` / `l`, `Tab` |
| Open `Conversation View` / return to `Feed View` | `Enter` | `t` to open; `Esc`, `←`, `h`, `Backspace` to return |
| Toggle focal post in `Later` / remove inside `Later` | `b` | `d` (inside `3 Later`) |
| Save focused post, thread step, parent, or reply branch to `.md` *(scrollable 3-row picker)* | `s` | `↑`/`↓`, `Ctrl+n`/`p`, `Tab` |
| Save focal post + full thread & loaded replies to `.md` | `S` | `Shift+S` |
| Yank focused card as plain-text Markdown | `y` | Copies to system clipboard |
| Run local `tesseract` OCR on card's `pbs.twimg.com` image(s) | `i` | Searchable with `/` & saved by `s`/`S` |
| Open / copy link *(1 key, or `1-9` picker if 2+ URLs)* | `o` / `c` | — |
| Toggle `[kept]` to keep unread across both unread feeds | `u` | — |
| Background refresh *(commits all `· N read` posts in Feed View, including `A` → `y`; refreshes thread in Conversation View)* | `r` | — |
| Multi-word UTF-8 search / next & prev / clear | `/` | `n` / `N`, `Esc` |
| Mark current unread tab read | `A` | Confirms with `y` / `n` |
| Help / Quit & commit reads / Quit without committing | `?` / `q` / `Q` | `Ctrl+C` aborts without committing |

## CLI commands

```bash
xskim                           # sync unread feeds and open TUI
xskim --following               # open directly on 2 Following (--for-you for 1 For You)
xskim --no-sync                 # open local state offline (works even without auth.toml)
xskim sync [--feed all|for_you|following] [--if-stale [HOURS]] [--ocr]
xskim auth [--curl [FILE] | --status | --clear]
xskim import [--feed for_you|following|later] [--file PATH]
xskim export [--tab later|for_you|following|read] [--format urls|md|jsonl] [--clear]
xskim edit                      # open config.toml in $VISUAL/$EDITOR and validate
xskim status
xskim doctor [--check-live]
```

- `xskim status`, `xskim doctor`, `xskim auth --status`, and `xskim export` (without `--clear`) open `state.db` read-only without creating files or mutating permissions; `xskim doctor` exits `1` if `auth.toml` or an existing `state.db` has group/world permissions (`chmod 600` required).
- `xskim import --feed for_you|following` restores previously seen JSONL posts back into the target unread queue (clearing `seen` and `read_ts` while keeping any existing `Later` bookmark).
- `xskim export --clear` is supported only with `--tab later` so piped exports never bulk-clear unread feeds or `Read`.

## Data recovery without xskim

Saved notes are plain UTF-8 Markdown files in `notes_dir`. All local queue state lives in standard SQLite (`~/.local/state/xskim/state.db`) and can be queried directly with `sqlite3` without `xskim`:

```bash
# List queued Later URLs newest-first
sqlite3 ~/.local/state/xskim/state.db \
  "SELECT json_extract(data_json, '$.url') FROM posts WHERE later_ts > 0 ORDER BY later_ts DESC;"

# Dump unread Following posts (handle, timestamp, URL, body)
sqlite3 ~/.local/state/xskim/state.db \
  "SELECT json_extract(data_json, '$.author_handle'), json_extract(data_json, '$.created_at'), json_extract(data_json, '$.url'), json_extract(data_json, '$.text') FROM posts WHERE in_following = 1 ORDER BY sort_ts DESC;"

# Export all Later posts as raw JSONL
sqlite3 ~/.local/state/xskim/state.db \
  "SELECT data_json FROM posts WHERE later_ts > 0 ORDER BY later_ts DESC;"
```

## License

GNU Affero General Public License v3.0 or later (`AGPL-3.0-or-later`). See [`LICENSE`](./LICENSE).
