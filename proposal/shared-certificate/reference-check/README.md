# The nine test signatures against the draft's reference code

The nine signatures in [../vectors/](../vectors/) were produced and verified by [our stateless.py](../stateless.py), an
independent implementation written from the specification's text. This folder runs them through the draft's own
reference implementation, `impl/shrincs.py` of [SHRINCS/shrincs-bip](https://github.com/SHRINCS/shrincs-bip), in both
directions.

**Result, CHECKED.** At all four revisions of the draft's repository tried, the reference code accepts all nine
signatures and rejects all 36 altered copies (a flipped message bit, a context of one byte, signature byte 17 flipped,
the last byte of the companion root flipped). The reference signer, given each signature's message and randomizer,
reproduces all nine byte for byte, and the reference key generation gives the manifest's public key. In the other
direction our `stateless.py` verifies every signature the reference makes and produces the same bytes from the same
inputs, including the reference repository's own stateless test vector (its fourth, a depth-6 key that is not ours).

| Revision | Date | Why this one | Accepted | Altered rejected | Re-signed byte for byte |
|---|---|---|---:|---:|---:|
| `ab78e53e` | 2026-11-30 | Pinned as `shrincs_spec` in [sources.lock.json](../../../sources.lock.json) (`SHRINCS.md` SHA-256 `f280f6da...`) | 9/9 | 36/36 | 9/9 |
| `f6ec72bc` | 2026-12-07 | Cited by the proposal thread's opening post; the one `fetch_sources.py` fetches | 9/9 | 36/36 | 9/9 |
| `6717352` | 2026-12-09 | Another implementer reported matching it byte for byte (Delving Bitcoin topic 3338, post 119) | 9/9 | 36/36 | 9/9 |
| `b9464f9` | 2026-12-10 | The repository's head on that day | 9/9 | 36/36 | 9/9 |

Each revision's run of `adapter.py` is in [results/](results/): the commit, the SHA-256 of its `SHRINCS.md`,
`impl/shrincs.py` and our `stateless.py`, every verdict, and the hashes of the signatures each side produced. The
outputs of `refvectors.py` and `spec_sync.py` at the four revisions are [results/refvectors.txt](results/refvectors.txt)
and [results/spec_sync.txt](results/spec_sync.txt). Run on December 10, 2026 with Python 3.15.2, one process at a
time: `adapter.py` exit 0 at each revision (55 to 66 seconds), `refvectors.py` exit 0 at each, `spec_sync.py` exit 1
(the `b9464f9` block below) and with `--plant` exit 1, the planted change reported at all four.

**What changed in the reference code between the revisions** (read from `git diff` on `impl/`): docstrings, a moved
function, byte helpers, a renamed address method, a tree-shape byte in place of a boolean with the same value for
shapes 0 and 1, and a new formula for a constant that still evaluates to 3. None changes a stateless byte, which the
runs confirm. At `b9464f9` one code block of `SHRINCS.md` shows `sha256` as a signature with no body, deliberately
(the repository's `pydoc_insert.py`); no byte depends on it, and `spec_sync.py` reports it as the one block not found
in the code. At the other three revisions all 47 code blocks are found in order.

## What it does not establish

- Only the default stateless parameter set (5,777 bytes) and one key of ours; the stateful path is not in our code.
- The two implementations agree with each other; they do not agree with a separately written text. `SHRINCS.md` is
  generated from `impl/shrincs.py`, so the specification our code was written from is the reference code's own text.
- The other implementer's bytes at `6717352` were not seen; only our agreement with that revision.
- Nothing about security: agreement of two implementations is not a proof of the scheme.

## Running it

The reference repository states no licence. It is not copied here: clone it yourself and give its path to the scripts,
which import it from there. Python 3.11 or later (the reference code's requirement), standard library only. From the
root of this repository, with a checkout of the draft's repository at `<checkout>` set to one revision:

```
python3 -I -B proposal/shared-certificate/reference-check/adapter.py <checkout> \
    proposal/shared-certificate proposal/shared-certificate/vectors ab78e53 <out.json>
python3 -I -B proposal/shared-certificate/reference-check/refvectors.py <checkout> \
    proposal/shared-certificate <scratch directory>
python3 -I -B proposal/shared-certificate/reference-check/spec_sync.py <checkout>
python3 -I -B proposal/shared-certificate/reference-check/spec_sync.py --plant <checkout>
```

| Script | What it checks | Exit 0 when |
|---|---|---|
| [adapter.py](adapter.py) | the reference verifies the nine signatures (through `shrincs_verify` and the direct `slh_dsa_verify`) and rejects the 36 altered copies; the reference key generation gives our public key; our code verifies and reproduces three fresh reference signatures; the reference signer reproduces the nine signatures from their recovered randomizers | every comparison holds; about one minute |
| [refvectors.py](refvectors.py) | the reference repository's own test vectors, regenerated outside its checkout, match its committed fingerprints; our code verifies and reproduces its stateless vector | every comparison holds; about 10 seconds |
| [spec_sync.py](spec_sync.py) | each code block of `SHRINCS.md` appears in order in `impl/shrincs.py` at the same revision | no block is missing (exit 1 at `b9464f9`, which reports the bodiless `sha256` block described above); with `--plant` the changed block is reported at every revision, exit 1 |

`adapter.py` writes only its output file, `refvectors.py` only under its scratch directory, `spec_sync.py` nothing.
In `adapter.py` and `refvectors.py` the reference module is imported ahead of ours on the path, and both check that
`impl.shrincs` came from the checkout given and `stateless` from our folder.
