#!/usr/bin/env python3
"""Build an RSS feed of changes to Blackbaud's Raiser's Edge NXT features grid.

The page at https://host.nxt.blackbaud.com/renxt-features-grid/ has no feed of
its own. Its feature list and its Changelog tab are compiled into the page's
main script file on Blackbaud's CDN, so this script:

  1. loads the page's HTML to find the current script file,
  2. pulls the changelog (and the grid itself) out of that script,
  3. writes one RSS item per changelog date, and
  4. adds an extra item if the grid changes without a new changelog entry.

Standard library only (Python 3.9+). Run with --help for options.
"""

import argparse
import hashlib
import json
import os
import re
import sys
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timezone
from email.utils import format_datetime
from html import escape, unescape
from zoneinfo import ZoneInfo

PAGE_URL = "https://host.nxt.blackbaud.com/renxt-features-grid/"
EASTERN = ZoneInfo("America/New_York")
MAX_DETECTED_ITEMS = 30
MAX_DIFF_LINES = 60

HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
        "(KHTML, like Gecko) Chrome/131.0 Safari/537.36"
    ),
    "Accept": "text/html,application/xhtml+xml,application/javascript,*/*;q=0.8",
    "Accept-Language": "en-US,en;q=0.9",
}

# <script src=".../skyuxapps/renxt-features-grid/main.<hash>.js">
SCRIPT_RE = re.compile(
    r"""<script[^>]+src=["']([^"']*skyuxapps/renxt-features-grid/[^"']+\.js)["']""",
    re.IGNORECASE,
)
# JSON.parse('...') with a single-quoted JS string literal (unrolled loop: fast on big files)
JSON_PARSE_RE = re.compile(r"JSON\.parse\('([^'\\]*(?:\\.[^'\\]*)*)'\)")

# Web view / database view codes used in the grid data
STATUS_LABELS = {
    "complete": "Available",
    "partially": "Partially available",
    "planned": "Planned",
    "undecided": "Undecided",
    "never": "Never moving to web view",
    "supported-elsewhere": "Supported now through a different experience",
    "planned-elsewhere": "Planned through a different experience",
    "none": "(none)",
}


# --------------------------------------------------------------------------- fetching

def fetch(url, tries=3):
    last_error = None
    for attempt in range(tries):
        try:
            req = urllib.request.Request(url, headers=HEADERS)
            with urllib.request.urlopen(req, timeout=60) as resp:
                charset = resp.headers.get_content_charset() or "utf-8"
                return resp.read().decode(charset, "replace")
        except (urllib.error.URLError, TimeoutError, ConnectionError) as exc:
            last_error = exc
            if attempt < tries - 1:
                time.sleep(5 * (attempt + 1))
    raise SystemExit(f"ERROR: could not fetch {url}: {last_error}")


def load_scripts_from_page(page_url):
    html = fetch(page_url)
    srcs = []
    for src in SCRIPT_RE.findall(html):
        full = urllib.parse.urljoin(page_url, src)
        if full not in srcs:
            srcs.append(full)
    if not srcs:
        raise SystemExit(
            "ERROR: the page loaded, but no renxt-features-grid script was found in it. "
            "Blackbaud may have changed how the page is built."
        )
    # main.*.js holds the data; check it first
    srcs.sort(key=lambda s: 0 if "/main." in s else 1)
    return srcs, [fetch(s) for s in srcs]


# --------------------------------------------------------------------------- parsing

_SIMPLE_ESCAPES = {"n": "\n", "r": "\r", "t": "\t", "b": "\b", "f": "\f", "v": "\v", "0": "\0"}


def decode_js_string(s):
    """Decode the body of a single-quoted JavaScript string literal."""
    out, i, n = [], 0, len(s)
    while i < n:
        j = s.find("\\", i)
        if j == -1:
            out.append(s[i:])
            break
        out.append(s[i:j])
        i = j + 1
        if i >= n:
            break
        e = s[i]
        if e == "u":
            if i + 1 < n and s[i + 1] == "{":
                end = s.index("}", i)
                out.append(chr(int(s[i + 2:end], 16)))
                i = end + 1
            else:
                out.append(chr(int(s[i + 1:i + 5], 16)))
                i += 5
        elif e == "x":
            out.append(chr(int(s[i + 1:i + 3], 16)))
            i += 3
        elif e in _SIMPLE_ESCAPES:
            out.append(_SIMPLE_ESCAPES[e])
            i += 1
        elif e in "\r\n\u2028\u2029":  # line continuation
            i += 1
            if e == "\r" and i < n and s[i] == "\n":
                i += 1
        else:  # \' \" \\ \/ and anything else map to the character itself
            out.append(e)
            i += 1
    # re-pair any \uD83D\uDE00-style surrogate halves
    return "".join(out).encode("utf-16", "surrogatepass").decode("utf-16")


def extract_data(js_texts):
    """Return (changelog_entries, grid_modules) found in the bundle text."""
    changelog, modules = None, []
    for js in js_texts:
        for match in JSON_PARSE_RE.finditer(js):
            raw = match.group(1)
            if '"entries"' not in raw and '"module"' not in raw:
                continue
            try:
                obj = json.loads(decode_js_string(raw))
            except (ValueError, IndexError):
                continue
            if not isinstance(obj, dict):
                continue
            entries = obj.get("entries")
            if (
                isinstance(entries, list)
                and entries
                and all(isinstance(e, dict) and "date" in e for e in entries)
            ):
                if changelog is not None:
                    raise SystemExit("ERROR: found more than one changelog in the script; check the page.")
                changelog = entries
            elif isinstance(obj.get("module"), list):
                modules.append(obj["module"])
    if changelog is None:
        raise SystemExit(
            "ERROR: no changelog found in the page's script. "
            "Blackbaud may have changed how the page stores its data."
        )
    return changelog, modules


DATE_FORMATS = ("%B %d %Y", "%b %d %Y", "%d %B %Y", "%m/%d/%Y", "%Y-%m-%d")


def parse_date(text):
    """Parse changelog dates, tolerating typos like "July 6 2026" or "Nov. 3rd, 2026"."""
    s = re.sub(r"[,.]", " ", str(text or ""))
    s = re.sub(r"(\d)(st|nd|rd|th)\b", r"\1", s, flags=re.IGNORECASE)
    s = re.sub(r"\bSept\b", "Sep", s, flags=re.IGNORECASE)
    s = " ".join(s.split())
    for fmt in DATE_FORMATS:
        try:
            return datetime.strptime(s, fmt)
        except ValueError:
            pass
    return None


def friendly_date(day):
    return f"{day:%B} {day.day}, {day.year}"


# --------------------------------------------------------------------------- grid snapshot

def short_hash(value):
    data = json.dumps(value, sort_keys=True, ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(data).hexdigest()[:12]


def grid_snapshot(modules):
    """Flatten the grid into {key: [dbview, webview, details_hash]}."""
    snap = {}
    for rows in modules:
        if not rows:
            continue
        anchor = str(rows[0].get("name", "?"))  # first section name identifies the tab
        section, parent = "", ""
        for row in rows:
            name = str(row.get("name", "")).strip()
            sub = row.get("sub", 1)
            if sub == 0:
                section, parent = name, ""
                key = f"{anchor} / {section}"
            elif sub == 1:
                parent = name
                key = f"{anchor} / {section} / {name}"
            else:
                key = f"{anchor} / {section} / {parent} / {name}"
            details = {k: row.get(k) for k in ("description", "limitations", "alternative") if row.get(k)}
            base, n = key, 2
            while key in snap:
                key = f"{base} #{n}"
                n += 1
            snap[key] = [row.get("dbview"), row.get("webview"), short_hash(details) if details else ""]
    return snap


def label(code):
    return STATUS_LABELS.get(code, str(code))


def diff_snapshots(old, new):
    lines = []

    def pretty(key):
        parts = key.split(" / ")
        return " › ".join(parts[1:]) if len(parts) > 1 else key

    for key in sorted(new.keys() - old.keys()):
        db, web, _ = new[key]
        lines.append(f"Added: {pretty(key)} (database view: {label(db)}; web view: {label(web)})")
    for key in sorted(old.keys() - new.keys()):
        lines.append(f"Removed: {pretty(key)}")
    for key in sorted(old.keys() & new.keys()):
        (odb, oweb, odet), (ndb, nweb, ndet) = old[key], new[key]
        changes = []
        if oweb != nweb:
            changes.append(f"web view {label(oweb)} → {label(nweb)}")
        if odb != ndb:
            changes.append(f"database view {label(odb)} → {label(ndb)}")
        if odet != ndet:
            changes.append("description or notes edited")
        if changes:
            lines.append(f"Changed: {pretty(key)} ({'; '.join(changes)})")
    return lines


# --------------------------------------------------------------------------- feed

def changelog_items(entries, page_url):
    # Parse each entry's date. If one can't be read at all, borrow the date of the
    # nearest readable entry (the changelog is listed newest first).
    parsed = [parse_date(e.get("date")) for e in entries]
    for i, day in enumerate(parsed):
        if day is None:
            before = next((d for d in reversed(parsed[:i]) if d), None)
            after = next((d for d in parsed[i + 1:] if d), None)
            parsed[i] = before or after or datetime(1970, 1, 1)

    by_date = {}
    for entry, day in zip(entries, parsed):
        by_date.setdefault(day, []).append(entry)

    items = []
    for day, group in by_date.items():
        date_text = friendly_date(day)
        when = day.replace(hour=12, tzinfo=EASTERN)

        sections = {}
        for e in group:
            where = " › ".join(x for x in (e.get("tab"), e.get("section")) if x)
            sections.setdefault(where or "Other", []).append(e)

        parts, md_parts = [], []
        for where, rows in sections.items():
            parts.append(f"<p><strong>{escape(where)}</strong></p><ul>")
            md_parts.append(f"**{md(where)}**\n")
            for e in rows:
                feature, field = str(e.get("feature", "")), str(e.get("field", "status"))
                frm, to = str(e.get("from", "")), str(e.get("to", ""))
                parts.append(
                    f"<li><strong>{escape(feature)}</strong>: {escape(field)} changed from "
                    f"<em>{escape(frm)}</em> to <em>{escape(to)}</em></li>"
                )
                md_parts.append(f"- **{md(feature)}**: {md(field)} changed from *{md(frm)}* to *{md(to)}*")
            parts.append("</ul>")
            md_parts.append("")

        count = len(group)
        items.append({
            "title": f"RE NXT features grid: {count} change{'s' if count != 1 else ''} on {date_text}",
            "link": page_url,
            "guid": f"renxt-changelog-{when.date().isoformat()}-{short_hash(group)}",
            "date": when,
            "html": "".join(parts),
            "md": "\n".join(md_parts).strip(),
        })
    return items


def detected_items(detected, page_url):
    items = []
    for d in detected:
        lines = d["lines"]
        shown = "".join(f"<li>{escape(line)}</li>" for line in lines[:MAX_DIFF_LINES])
        more = f"<p>…and {len(lines) - MAX_DIFF_LINES} more.</p>" if len(lines) > MAX_DIFF_LINES else ""
        items.append({
            "title": d["title"],
            "link": page_url,
            "guid": d["id"],
            "date": datetime.fromisoformat(d["time"]),
            "html": "<p>The grid changed, but no new changelog entry was added.</p>"
                    f"<ul>{shown}</ul>{more}",
            "md": "The grid changed, but no new changelog entry was added.\n\n"
                  + "\n".join(f"- {md(line)}" for line in lines[:MAX_DIFF_LINES])
                  + (f"\n\n…and {len(lines) - MAX_DIFF_LINES} more." if len(lines) > MAX_DIFF_LINES else ""),
        })
    return items


# --------------------------------------------------------------------------- notifications

_MD_SPECIAL = re.compile(r"([\\`*_\[\]<>#|~])")
MAX_ISSUE_BODY = 60000  # GitHub's limit is 65,536 characters


def md(text):
    """Escape text for GitHub Markdown, and keep '@' from pinging anyone."""
    return _MD_SPECIAL.sub(r"\\\1", str(text)).replace("@", "@​")


def read_guids(feed_path):
    try:
        with open(feed_path, encoding="utf-8") as f:
            return {unescape(g) for g in re.findall(r"<guid[^>]*>([^<]+)</guid>", f.read())}
    except FileNotFoundError:
        return None


def build_notification(items, old_guids, page_url, mention=None, test=False):
    """Return (title, markdown body) for items not in the previous feed, or None."""
    items = sorted(items, key=lambda it: (it["date"], it["guid"]), reverse=True)
    if test:
        new = items[:1]
    elif old_guids is None:  # first run: don't announce the whole history
        return None
    else:
        new = [it for it in items if it["guid"] not in old_guids]
    if not new:
        return None

    old_days = {g.rsplit("-", 1)[0] for g in (old_guids or ()) if g.startswith("renxt-changelog-")}

    def heading(it):
        g = it["guid"]
        updated = (g.startswith("renxt-changelog-") and g not in (old_guids or ())
                   and g.rsplit("-", 1)[0] in old_days)
        return it["title"] + (" (updated: more changes were added to this date)" if updated else "")

    if test:
        title = "Test: RE NXT features grid notifications are working"
        intro = "This is a test. When the grid changes, you'll get an email like this one. The latest update was:"
    elif len(new) == 1:
        title, intro = heading(new[0]), ""
    else:
        title = f"RE NXT features grid: {len(new)} new updates"
        intro = ""

    parts = [intro] if intro else []
    for it in new:
        parts.append(f"## {md(heading(it))}\n\n{it['md']}")
    footer = f"---\n[Open the features grid]({page_url}) · sent by your renxt-feed workflow"
    if mention:
        footer += f" · cc @{mention}"
    body = "\n\n".join(parts)
    if len(body) > MAX_ISSUE_BODY:
        body = body[:MAX_ISSUE_BODY] + "\n\n…(cut short; see the feed for the rest)"
    return title, body + "\n\n" + footer + "\n"


def render_rss(items, page_url, self_url=None):
    items = sorted(items, key=lambda it: (it["date"], it["guid"]), reverse=True)
    out = [
        '<?xml version="1.0" encoding="UTF-8"?>',
        '<rss version="2.0" xmlns:atom="http://www.w3.org/2005/Atom">',
        "<channel>",
        "<title>Raiser's Edge NXT features grid: changes (unofficial)</title>",
        f"<link>{escape(page_url)}</link>",
        "<description>Changes to Blackbaud's “What's available in Raiser's Edge NXT?” "
        "features grid, taken from the page's own changelog.</description>",
        "<language>en-us</language>",
    ]
    if self_url:
        out.append(f'<atom:link href="{escape(self_url)}" rel="self" type="application/rss+xml"/>')
    for it in items:
        out += [
            "<item>",
            f"<title>{escape(it['title'])}</title>",
            f"<link>{escape(it['link'])}</link>",
            f'<guid isPermaLink="false">{escape(it["guid"])}</guid>',
            f"<pubDate>{format_datetime(it['date'])}</pubDate>",
            f"<description>{escape(it['html'])}</description>",
            "</item>",
        ]
    out += ["</channel>", "</rss>", ""]
    return "\n".join(out)


# --------------------------------------------------------------------------- files

def write_atomic(path, text):
    folder = os.path.dirname(os.path.abspath(path))
    os.makedirs(folder, exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=folder, prefix=".tmp-")
    with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)
    os.replace(tmp, path)


def load_state(path):
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except FileNotFoundError:
        return {}


# --------------------------------------------------------------------------- main

def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", default="docs/feed.xml", help="where to write the RSS feed")
    ap.add_argument("--state", default="data/state.json", help="where to keep the grid snapshot")
    ap.add_argument("--self-url", help="public URL of the feed, added as atom:link (optional)")
    ap.add_argument("--page-url", default=PAGE_URL, help=argparse.SUPPRESS)
    ap.add_argument("--bundle", nargs="+", metavar="FILE",
                    help="read the page's script from local file(s) instead of the web (for testing)")
    ap.add_argument("--notify-file", metavar="FILE",
                    help="if there are items that weren't in the previous feed, write an alert here "
                         "(first line: title, then a blank line, then a Markdown body)")
    ap.add_argument("--notify-test", action="store_true",
                    help="write a test alert with the latest item, even if nothing is new")
    ap.add_argument("--mention", metavar="LOGIN", help="GitHub user to cc in the alert")
    args = ap.parse_args(argv)
    old_guids = read_guids(args.out)  # what the previous run published

    if args.bundle:
        sources = args.bundle
        js_texts = [open(p, encoding="utf-8").read() for p in args.bundle]
    else:
        sources, js_texts = load_scripts_from_page(args.page_url)

    changelog, modules = extract_data(js_texts)
    state = load_state(args.state)
    detected = state.get("detected", [])
    changelog_sha = short_hash(changelog)

    snapshot = grid_snapshot(modules) if modules else None
    previous = state.get("grid")
    if snapshot is None:
        print("WARNING: grid data not found; only the changelog will be used.", file=sys.stderr)
        snapshot = previous
    elif previous and snapshot != previous and state.get("changelog_sha") == changelog_sha:
        lines = diff_snapshots(previous, snapshot)
        if lines:
            now = datetime.now(timezone.utc).replace(microsecond=0)
            detected.insert(0, {
                "id": f"renxt-grid-change-{now.strftime('%Y%m%dT%H%M%SZ')}",
                "time": now.isoformat(),
                "title": f"RE NXT features grid changed without a changelog entry "
                         f"({len(lines)} change{'s' if len(lines) != 1 else ''})",
                "lines": lines,
            })
    detected = detected[:MAX_DETECTED_ITEMS]

    new_state = {"version": 1, "changelog_sha": changelog_sha, "grid": snapshot, "detected": detected}
    write_atomic(args.state, json.dumps(new_state, indent=1, sort_keys=True, ensure_ascii=False) + "\n")

    items = changelog_items(changelog, args.page_url) + detected_items(detected, args.page_url)
    write_atomic(args.out, render_rss(items, args.page_url, args.self_url))

    days = sorted({d for d in (parse_date(e.get("date")) for e in changelog) if d})
    unreadable = sorted({str(e.get("date")) for e in changelog if not parse_date(e.get("date"))})
    if unreadable:
        print(f"NOTE: couldn't read these changelog dates, used the nearest entry's date: {unreadable}",
              file=sys.stderr)
    print(f"Read {len(sources)} script file(s); {len(changelog)} changelog entries across "
          f"{len(days)} dates (latest: {friendly_date(days[-1]) if days else 'n/a'}); "
          f"{len(snapshot or {})} grid rows; {len(detected)} unlogged-change item(s).")
    print(f"Wrote {args.out} with {len(items)} item(s).")

    if args.notify_file:
        if os.path.exists(args.notify_file):
            os.remove(args.notify_file)
        note = build_notification(items, old_guids, args.page_url, args.mention, args.notify_test)
        if note:
            write_atomic(args.notify_file, f"{note[0]}\n\n{note[1]}")
            print(f"Alert written to {args.notify_file}: {note[0]}")
        elif old_guids is None:
            print("No previous feed to compare with, so no alert this time.")
        else:
            print("Nothing new since the last run; no alert.")


if __name__ == "__main__":
    main()
