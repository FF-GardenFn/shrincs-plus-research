# The 5,131-byte mixed-layer design, implemented and measured

The first change of [the proposal note](../../README.md#1-mixed-layers), mixed layers, was a cost model
([../REPORT.md](../REPORT.md)). This folder holds a working implementation of its 5,131-byte row in Python (standard
library), its tests, test vectors and measurements. It was written from our
[stateless.py](../../shared-certificate/stateless.py), the study and the draft's text, not from the draft's reference
code.

**Status.** LOCAL: executed and cross-checked locally; no proof, no Lean.

## Result

CHECKED by [test_mixed.py](test_mixed.py) on 20 independent seeded keys, 32-byte messages, empty contexts:

| Quantity | Measured | Model |
|---|---|---|
| Signature size | 5,131 bytes, every signature | 5,131 |
| Verification | 1,571 compressions, every valid signature with message plus context of at most 53 bytes; 1,572 from 54 to 117 bytes (as for the draft) | 1,571 |
| Stateless key generation | 267,263 | 267,263 |
| Signing, mean of 20 | 1,631,393 (0.64 standard errors below the model) | 1,632,585 |

Set to the draft's parameters, the same code produces signatures byte-identical to our `stateless.py`, which the draft's
reference code accepts and reproduces ([../../shared-certificate/reference-check/](../../shared-certificate/reference-check/)).
The draft's reference verifier rejects a mixed-layer signature under either key of a seed
([reference-check.txt](reference-check.txt)).

## Review

An adversarial review of the first version found no forgery and no malformed signature accepted by the real verifier:
every one of the 5,131 bytes flipped, fields swapped between layers, second counters and second randomizers. It
recomputed sizes and counts by hand and with a meter on the real hash calls, and an independent verifier written from
the wire description accepted the vectors. It had three findings, each fixed in the version here:

1. **High: no test made the fixed-sum check decisive.** Deleting it passed all 15 tests of the first version, and on a
   toy parameter set a signature on a fresh message assembled from one victim signature is accepted without that check.
   Fixed in the tests, the verifier unchanged: the toy forgery is a test that the verifier must reject, two negative
   vectors are rejected by the sum check alone, and [mutants.py](mutants.py) deletes each check in turn.
2. **Medium: the draft and mixed suites shared all seed material under one seed,** so signing in both would reuse
   one-time keys. Fixed: a mixed-layer key expands the caller's 48 seed bytes with HKDF-SHA256 under the label
   `SHRINCS stateless mixed-5131 v1`, while the draft suite uses them as the draft does. One seed gives keys that share
   no secret value, public seed or root, and no mixed-layer opening is a valid draft opening. Cost: 13 compressions
   once per key.
3. **Low: the public-key length check was untested.** Fixed: a test and a negative vector.

Also adopted: the draft's grind-hash layout (8 zero bytes before the counter; no metered count changed). Stated: signing
can fail (`SearchExhausted`), at about 2^-139.6 over a key's 2^40 signatures (the study's bound), and the 1,571 holds
for a message plus context of at most 53 bytes.

**Mutation check.** [mutants.py](mutants.py) runs the whole suite once unchanged and once per one-line mutant of
`mixed.py`. The unchanged copy passes and all 10 mutants make the suite fail, among them the sum check, the public-key
length, the filter, the tag, the root and the suite derivation ([table](RUNS.md#mutation-check),
[run](mutants-run.txt)).

## Choices that are ours, not the draft's or the study's

Each would be a sentence in a specification:

- the suite-labelled seed derivation and its label;
- address type 7 for the stateless grind, unused by the draft at the four revisions checked;
- no suite marker inside the signature, because the draft's indicator byte has no free value (255 is stateless, every
  lower value a stateful height): the suite must be fixed by key type or leaf version; today the length alone happens
  to tell 5,131 from 5,777 and from every stateful length (548 to 4,619);
- the order of the counter search: the signer takes the smallest two-byte counter that passes, counting up from
  zero. The scheme's security analysis makes the same order normative for the draft's stateful one-time signatures
  (draft of 23 December 2026, page 15). Two signers on one seed that searched in different orders would produce
  different signatures for the same message;
- stateless signing that can fail with negligible probability, where the draft's cannot.

## What is not established

- **Security of the mixed design.** The study calls its transfer a conjecture. The figures are classical accounting,
  not a proof, and say nothing about a quantum attacker.
- **Interoperability** beyond one independent verifier that follows the same written conventions.
- **The toy forgery at full size.** Its cost against a verifier without the sum check was estimated by the review at
  the order of 2^44 hashes; it was not run.
- **Timings.** Pure-Python timings are not hardware figures.

## Reproducing

From the repository root, Python 3, standard library only:

```
python3 -B -u proposal/mixed-layers/impl/test_mixed.py              # 23 tests, about 31 s
python3 -B -u proposal/mixed-layers/impl/mutants.py                 # the control and 10 mutants, about 6 minutes
python3 -B proposal/mixed-layers/impl/reference_check.py <reference checkout>/impl/shrincs.py   # about 15 s
python3 -B proposal/mixed-layers/impl/experiment.py --write-vectors # rewrites vectors/, byte for byte
```

The tests read [../model.py](../model.py) and [../../shared-certificate/stateless.py](../../shared-certificate/stateless.py),
both read-only; they need neither the specification nor the reference code. The draft's reference code states no
licence and is not copied here: `reference_check.py` imports it from the path given, a checkout of
[SHRINCS/shrincs-bip](https://github.com/SHRINCS/shrincs-bip).

| File | What |
|---|---|
| [mixed.py](mixed.py) | key generation, signing and verification for both suites, with a meter on every hash call |
| [experiment.py](experiment.py) | the seed schedule, a check-by-check replay of verification, the negative vectors and the vector writer |
| [test_mixed.py](test_mixed.py) | the 23 tests; [test-run.txt](test-run.txt) is a run's transcript |
| [mutants.py](mutants.py) | the mutation check; [mutants-run.txt](mutants-run.txt) is a run's transcript |
| [reference_check.py](reference_check.py) | the draft suite against the draft's reference code; [reference-check.txt](reference-check.txt) is a run at `ab78e53e` |
| [vectors/](vectors/) | five valid signatures and five negative vectors, each negative one rejected by exactly one named check; [manifest.json](vectors/manifest.json) |
| [RUNS.md](RUNS.md) | the full run record: changes after review, the mutation table, measured figures, wire decisions, command log |
