# Moving old outputs: the map, the earlier counts and a measurement

Material behind a forum topic on what becomes of existing Bitcoin outputs if elliptic-curve signatures can no
longer be trusted. The topic sorts holders by what they still hold, sets beside each group the mechanisms others
have proposed, and asks how large each group is. The first four folders are what its posts point to; the fifth was added after the topic. Each can be
checked from its own files.

| Folder | What it is | Check it |
|---|---|---|
| [forum-map/](forum-map/) | What the forum has said: 72 topics, about 816 posts, 17 questions with every position linked to its post, and 215 proposed mechanisms and variants. It counts posts. It is not a poll. | `python3 -B check_links.py` after rebuilding the export with `fetch_forum.py` |
| [earlier-measurements/](earlier-measurements/) | Every earlier count, estimate or classification of exposure we found on the forum, with its block, its rule and its figures, and where two counts differ. | `python3 -I -B check_links.py ../forum-map/forum-export` |
| [exposure-census/](exposure-census/) | Our own pass over the chain at block 978,959: which unspent outputs already have their key or script on chain, split by the year the script was first paid and by whether the coin arrived before or after the publication. The tool, a second reader written separately, the tables and the queries. | the six commands at the top of its page |
| [signed-pairs/](signed-pairs/) | A study of one way to prepare a migration and then go offline: each owner signs one input with the output at the same position, so one owner's early spend does not void the others. A simulation under stated assumptions, with the restriction it would need stated first. | the six commands at the end of its page |
| [rate-limit/](rate-limit/) | Two small exhaustive models of the rule in the topic's section 1.4, which limits what leaves an old output per period when its holder has only the key. On a grid of a few units of value they test which ways of carrying the limit through fees, splits, a second party's input and reorganizations hold, and print the smallest failure of each that does not. A candidate rule, run by its authors only. A third model, in [rate-limit/with-evidence/](rate-limit/with-evidence/), adds a holder whose evidence predates the break and compares the ways that evidence can reach the remainder. | `python3 -B check.py` |

**What is confirmation and what is added.** The totals of the measurement agree with two earlier counts on the
forum, by duncan0k and by shridlock, within 1.5% on the totals. They are not a new number. Added here: the count, over the whole
unspent set, of value that arrived after its key or script was already public; the year each script was first
paid, for matched and unmatched scripts alike; and the comparison of every earlier figure we could find with one
snapshot.

**Limits that apply to all five.** The chain shows no owners, backups or intentions, and nothing here says who
holds a coin or what a holder will do. The measurement describes one block; value has moved since. A statement
about security is one term of an accounting, not a proof. Mechanisms belong to the authors credited beside them.
