# Window42: recovering counters from aligned windows

**Question.** Can a verifier recover omitted counter bits by searching aligned windows while staying within its compression limit?

**Approach.** The wire omits 18 counter bits over six searches. It packs the retained counter fields and relies on the first successful probe in each window.

**Result.** The compact signature is 3,450 bytes. The parameter calculation allows 42 extra blocks above the base 2,785, giving 2,827 against the 2,829 limit; this is not a full machine bound.

**Status.** LOCAL, unfinished.

`parameters.json` gives the arithmetic and its security assumptions. `codec.py` and `candidate_ref.py` define the wire and reference; `images/` and `vectors/` hold the programs and fixtures. `kernel.json`, `retry.json` and `preflight.json` document the component proofs and checker outcome.
