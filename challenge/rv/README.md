# RISC-V images for the fixed-sum signature

**Question.** What program images implement the 5,232-byte signature, and how can their outputs and costs be checked?

**Approach.** The build emits key generation, signing and verification images. The local interpreter counts instructions and hash compressions; the checks compare the images with the reference and fixed public vectors.

**Result.** The image manifest records 319,240 program bytes in total: 736 for key generation, 159,692 for signing and 158,812 for verification.

**Status.** LOCAL.

`candidate.c`, `emit.py` and `build.py` define and build the programs. `images/` contains their code, data, listings and manifest. `runner.c` interprets the images, `check.py` compares outputs and costs, and `baseline.py` replays the promoted baseline.
