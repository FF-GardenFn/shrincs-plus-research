# Background studies

Three first studies of the proposal's draft, the review that followed them, and two note files the studies read.
The two results they led to are in [../mixed-layers/](../mixed-layers/) and
[../shared-certificate/](../shared-certificate/); the overview is [../README.md](../README.md).

| Folder or file | What it is |
|---|---|
| [stateful/](stateful/) | Lane A: the challenge's techniques on the stateful path. Under one byte; a tidier header saves a few. |
| [stateless-costs/](stateless-costs/) | Lane B: stateless sizes at the proposal's own costs, family by family. It assumed one chain format for all layers and capped only the worst-case verification; the mixed-layer study lifts both. |
| [no-transition/](no-transition/) | Lane C: places where bytes can be saved with no change to what a signing device produces. `witness.py` there executes code blocks taken from the specification file; it was not rerun for this repository. |
| [REVIEW.md](REVIEW.md) | The review of the three studies that raised the mixed-layer design and the chosen overlap. |
| [THREAD-NOTES.md](THREAD-NOTES.md) | Paraphrased notes on the proposal's public discussion, with post numbers. |
| [BOARD-NOTES.md](BOARD-NOTES.md) | The signature-size challenge's contract and how its entries reached 2,803 bytes. |
