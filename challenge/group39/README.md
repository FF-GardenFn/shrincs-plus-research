# Group39: 3,307-byte signatures

**Question.** Can grouped counter searches and a compact quotient rank shorten the 3,308-byte #156 signature?

**Approach.** The wire uses message windows of 256 and layer windows of 64. The wire proof relates the compact encoding to the 3,312-byte full-counter form; the replay compares ordered queries with an independent message gate and the #156 verifier.

**Result.** Two fixtures produced 3,307-byte signatures. Their public query streams matched byte for byte; the three programs total 9,616 bytes.

**Status.** LOCAL, unfinished.

`design.py` defines the adapters and `reference.py` the public check. `replay.py`, `images/` and `vectors/` cover the executions. `wire.json`, `admission.json` and `resources.json` distinguish the checked wire and image properties from conditional whole-program bounds.
