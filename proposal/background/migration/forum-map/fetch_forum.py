#!/usr/bin/env python3
"""Rebuild the forum export that the map was made from, for the link check.

Reads the topic ids from FORUM-INDEX.tsv and fetches each topic's posts through the forum's public JSON
interface, slowly, one topic at a time. Writes one text file per topic (each post under a heading with its
author, date and likes, followed by a `Link:` line) and an INDEX.tsv. The posts belong to their authors: the
export is for checking the map's citations locally and is not redistributed here.

Likes, views and later posts change over time, so a fresh export can differ from the one of 12 December 2026 in
those fields; the link check reads authors, post numbers, links and quoted phrases.

Usage: python3 fetch_forum.py FORUM-INDEX.tsv OUT_DIR
"""
import csv
import json
import pathlib
import sys
import time
import urllib.request

BASE = "https://delvingbitcoin.org"
AGENT = "forum-map-fetch/1.0"


def get(url):
    last = None
    for attempt in range(5):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": AGENT, "Accept": "application/json"})
            with urllib.request.urlopen(req, timeout=40) as r:
                return json.loads(r.read().decode())
        except Exception as error:
            last = error
            if getattr(error, "code", None) == 429:
                raise SystemExit("the forum asked us to slow down (429): stop and try again later")
            time.sleep(5.0 * (attempt + 1))
    raise last


def topic_text(t, posts, url):
    tags = ", ".join(x if isinstance(x, str) else x.get("name", "") for x in t.get("tags", []))
    lines = [f"# {t['title']}", "", f"Topic {t['id']}: {url}",
             f"Created {t['created_at'][:10]}, {len(posts)} posts, {t.get('views', 0)} views, tags: {tags}", ""]
    for p in posts:
        likes = sum(a.get("count", 0) for a in p.get("actions_summary", []) if a.get("id") == 2)
        reply = f", reply to post {p['reply_to_post_number']}" if p.get("reply_to_post_number") else ""
        lines += [f"## Post {p['post_number']} by {p['username']} on {p['created_at'][:10]}{reply}, {likes} likes",
                  f"Link: {url}/{p['post_number']}", "", (p.get("raw") or "").strip(), ""]
    return "\n".join(lines)


def main(index_path, out_dir):
    out = pathlib.Path(out_dir)
    out.mkdir(parents=True, exist_ok=True)
    with open(index_path, newline="") as f:
        ids = [int(r["topic"]) for r in csv.DictReader(f, delimiter="\t")]
    index = []
    for tid in ids:
        t = get(f"{BASE}/t/{tid}.json")
        stream = t["post_stream"]["stream"]
        posts = []
        for i in range(0, len(stream), 20):
            q = "&".join(f"post_ids[]={p}" for p in stream[i:i + 20])
            posts += get(f"{BASE}/t/{tid}/posts.json?{q}&include_raw=true")["post_stream"]["posts"]
            time.sleep(1.0)
        url = f"{BASE}/t/{t.get('slug', str(tid))}/{tid}"
        (out / f"{tid}.md").write_text(topic_text(t, posts, url))
        index.append((tid, t["title"], url, len(posts), t["created_at"][:10], (t.get("last_posted_at") or "")[:10], t.get("views", 0)))
        print(tid, len(posts), t["title"][:70])
        time.sleep(1.5)
    (out / "INDEX.tsv").write_text("topic\ttitle\turl\tposts\tcreated\tlast_post\tviews\n"
                                   + "".join("\t".join(map(str, r)) + "\n" for r in index))
    print("topics written", len(index), "posts", sum(r[3] for r in index))


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    main(sys.argv[1], sys.argv[2])
