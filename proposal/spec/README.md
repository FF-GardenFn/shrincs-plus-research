# Pinned outside documents (not committed)

The scripts under `proposal/` use these outside sources. Their contents are not committed:

| File expected here | Source | Revision |
|---|---|---|
| `SHRINCS.md` | the specification the proposal links, [SHRINCS/shrincs-bip](https://github.com/SHRINCS/shrincs-bip) | `f6ec72bce4835a4b881a759c464c34c1aeb6d7a8` |
| `RULES.md` | the signature-size challenge, [Layr-Labs/shrincs.golf](https://github.com/Layr-Labs/shrincs.golf) | `cc25945a7da0bdd6a0287bc165d7e3535871a9e6` |
| `vnprc/` | [vnprc's migration code and snapshot](https://gitlab.com/vnprc/covenant-pq-migration-analysis/-/tree/1bc1cbe686e7fc013e05f7640c7cc977e8e237e9) | `1bc1cbe686e7fc013e05f7640c7cc977e8e237e9` |

Run `python3 proposal/fetch_sources.py` from the repository root. It downloads each file at the revision above and
checks its SHA-256 against [sources.lock.json](../../sources.lock.json). vnprc's repository is cloned with `git` at its
pinned commit when `git` is available, because GitLab limits the rate of single-file downloads; without `git` the script
fetches the files one by one, slowly, and waits when GitLab asks it to. Use `--only documents` or `--only vnprc`
to fetch just that source set. Use `--from DIR` for local copies of the two documents, or `--only vnprc --from DIR`
for a local copy of the migration repository. Both apply the same checks. Files that differ are never overwritten.
With `--check` it verifies the cache without downloading or writing anything.
