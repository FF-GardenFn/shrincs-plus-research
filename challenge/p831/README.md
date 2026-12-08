# Removing one byte from the top authentication path

**Question.** Can the top sibling lose a byte without putting a search counter in the signature?

**Approach.** Key generation and signing vary the label of an unused subtree until the two top half-roots agree on their low 8 bits. The verifier uses the half it computes and the message residue to restore the missing quotient byte before the last join.

**Result.** The signature shrank from 2,832 to 2,831 bytes. The programs occupy 19,976 bytes; verification takes at most 2,322 compressions, with proved component bounds totaling 549,263 cycles. The release note records a clean build of the certificate and a successful submission file check.

**Status.** CERTIFIED: our own clean build of the full certificate under the organizer's compile limits; never submitted.

`COMMON.md` describes the construction; `MACHINE.md` gives the image changes and their costs. `ref/` contains the reference implementation and vectors, `machine/` the assembly and interpreter checks, and `lean/` and `notes/` the proof changes. `release/NOTE.md` records the certificate build and checks.
