# Archive: earlier directions

Earlier work on the challenge, superseded by the folders under [challenge/](../challenge/) and kept in full. Each
folder's README opens with the question, the approach, the result and the status. The status levels are defined in
[the front page](../README.md#status-of-each-part); the current directions are listed in
[challenge/README.md](../challenge/README.md).

[CONSTRUCTION.md](CONSTRUCTION.md) describes the first construction (FixedSum29, 5,232 bytes), to which `ref/`,
`rv/`, `proofs/`, `evidence/`, `research/` and `vectors/` belong.

The folders were moved here from `challenge/` as they were; the only edits are four link targets in `carry1/` that
point back to `challenge/radical/`. Two things follow from the move:

- Scripts that read an unpacked tree of the organizer's project look for it in `.cache/` beside the entry folders.
  For the folders here that is `archive/.cache/` (ignored by git).
- Comments in a few tool files under `challenge/` name `../../carry1/asm/` as their origin. That folder is now
  [carry1/asm/](carry1/asm/).

| Folder | Direction | Question | Result | Status |
|---|---|---|---|---|
| [tail7](tail7/) | Tail7: a 2,887-byte signature | Can seven bits omitted from the final Merkle sibling be recovered from the other child of the top root? | Dropping seven agreed bits and one pad bit gives 2,887 bytes. | CERTIFIED |
| [tail8](tail8/) | Tail8: an eight-bit agreement on the top siblings | Can the 2,887-byte #403 signature lose its final byte even though it has no pad bit? | The signature occupies 2,886 bytes. | CERTIFIED |
| [carry1](carry1/) | Carry1: four layer digits for one authenticated node | Can four WOTS digests carry digits of the top sibling already used by the message gate? | The base wire uses 2,874 bytes; the verifier proof bounds it at 2,352 blocks and 554,903 cycles. | PARTIAL BUILD, unfinished |
| [proofs](proofs/) | FixedSum29 proof obligations and checked modules | Which parts of the 5,232-byte FixedSum29 construction have proofs, and what is still needed for a challenge certificate? | Every honest signature in the algebraic model verifies and has exactly 5,232 node bytes. | PARTIAL BUILD, unfinished |
| [loweragree](loweragree/) | Lower-tree sibling agreement | Can the top siblings of lower merged trees carry enough omitted bits to reach 2,885 bytes while removing a WOTS chain step? | The fields occupy exactly 23,080 bits with no pad, and the ideal verifier uses 2,366 blocks. | PAPER, unfinished |
| [tail9](tail9/) | Tail9: sibling agreement without a top-tree cache | Can the top-sibling agreement technique shorten signatures in a family whose signer does not build a top-tree cache? | For #414, the 2,881-byte design fits the stated budgets at 2,362 blocks against a limit of 2,363. | PAPER, unfinished |
| [bgs37](bgs37/) | BGS37: counter windows and compact counters | Can the BGS signature be shortened while staying within the verifier’s compression allowance? | The screen gives 2,996 bytes and a proposed ceiling of 2,452 blocks without a new image. | LOCAL, unfinished |
| [enum15](enum15/) | Enum15 · fixed-target decoding for a 2,891-byte signature | Can four WOTS digests carry enough of their Merkle siblings to shorten the 2,892-byte entry certified by the #338 archive and organizer receipt? | The complete RV64IM images reproduced the 2,891-byte layout on two synthetic signatures. | LOCAL, unfinished |
| [evidence](evidence/) | Local evidence for signature size, execution, and proof claims | Which measurements and independent checks support the FixedSum29 construction and its resource bounds? | For the 5,232-byte candidate, the valid verification trace uses 1,911 compressions and 320,201 cycles. | LOCAL |
| [group39](group39/) | Group39: 3,307-byte signatures | Can grouped counter searches and a compact quotient rank shorten the 3,308-byte #156 signature? | Two fixtures produced 3,307-byte signatures. | LOCAL, unfinished |
| [joint39](joint39/) | Joint39: 3,311 local signature bytes | Can the [3,312-byte A39 promotion](https://github.com/Layr-Labs/shrincs.golf/pull/144#issuecomment-7408383349) use a smaller counter field while keeping its authentication nodes? | The stateless construction uses 3,311 signature bytes. | LOCAL, unfinished |
| [jointtrit](jointtrit/) | JointTrit · from the public 2,935-byte ternary construction | Can the five search windows and 140 node trits of the 2,935-byte ternary construction fit in one fewer byte? | The complete programs produced two 2,934-byte signatures. | LOCAL, unfinished |
| [match15](match15/) | Match15: four 2,886-byte signatures | Can agreement between the top root’s two children save 15 sibling bits without adding a verifier hash? | Two synthetic keys produced four complete 2,886-byte signatures. | LOCAL, unfinished |
| [packed](packed/) | Packed W2 · 4,241-byte research candidate | Can a verifier recover low counter bits and shorten the 4,243-byte W2 signature? | Two synthetic keys produced identical Python and RV signatures of 4,241 bytes. | LOCAL, superseded |
| [ref](ref/) | FixedSum29 reference scheme | How can a 128-bit root select WOTS digits with a fixed verification cost? | The parameters specify a 5,232-byte signature. | LOCAL |
| [research](research/) | Signature encodings, verifier costs, and security bounds | Which size and cost reductions follow from the encoding, and which security bounds carry over to the actual signature scheme? | Under the frozen Gate16 assumptions, the residue encoding needs at least 23,109 bits for a 23,104-bit target, even without a signer-fuel limit. | LOCAL, unfinished |
| [root20](root20/) | Root20: four 2,888-byte signatures | Can a public verifier recover an omitted radix-20 digit from the last Merkle sibling? | Four 2,888-byte signatures verified. | LOCAL, unfinished |
| [rv](rv/) | RISC-V images for the fixed-sum signature | What program images implement the 5,232-byte signature, and how can their outputs and costs be checked? | The image manifest records 319,240 program bytes in total: 736 for key generation, 159,692 for signing and 158,812 for verification. | LOCAL |
| [seedstream](seedstream/) | SeedStream · 29-byte trailer experiment | Can a 29-byte trailer encode five counter windows while keeping the 2,912-byte authentication prefix? | The three programs produced 2,941-byte signatures on two synthetic fixtures. | LOCAL, unfinished |
| [shared50](shared50/) | Shared50: a 2,896-byte parameter profile | Can four WOTS searches share one budget of 50 probes and still allow public recovery? | Two 2,896-byte wires exercised the codec with synthetic authentication data. | LOCAL, unfinished |
| [sparse](sparse/) | Sparse W2A · 4,226 bytes | Can the 4,228-byte W2A signature lose two bytes while retaining every authentication node? | Independent Python and RV64IM signers and verifiers agreed on two complete 4,226-byte vectors. | LOCAL, unfinished |
| [sparsejoint](sparsejoint/) | SparseJoint · 2,927 bytes on the promoted sparse forest | Can the sparse forest signature save one byte without hashing candidate counters to recover them? | Two complete 2,927-byte signatures produced the same ordered public query bytes in RV64IM and the reference. | LOCAL, unfinished |
| [upperpad](upperpad/) | UpperPad7: four complete 2,887-byte local signatures | Can agreement on seven bits of the two top root children shorten the verified compact #370 signature? | Two deterministic synthetic keys produced four 2,887-byte signatures, one byte below #370. | LOCAL, unfinished |
| [v3window](v3window/) | V3Window: 2,942 publicly verifiable bytes | Can larger counter windows and a different third-layer WOTS sum shorten a publicly verifiable V3 signature? | The three RV64IM programs generated and verified 2,942-byte signatures. | LOCAL, unfinished |
| [vectors](vectors/) | FixedSum29 public test vectors | Do key generation, signing and verification agree on reproducible synthetic inputs? | Both signatures are 5,232 bytes. | LOCAL |
| [wct](wct/) | WCT5: a 3,598-byte signature | Can the 3,599-byte WCT5 signature lose one byte without adding a hash query? | Two independent complete signings agreed at 3,598 bytes. | LOCAL, unfinished |
| [wct42](wct42/) | WCT5-H42: ranking the six counter high parts | Can six bounded counter fields in the 3,453-byte signature be packed into one fewer byte? | The 1,031,744 permitted high-part tuples fit in 20 bits. | LOCAL, unfinished |
| [wct43](wct43/) | WCT5-H43: packing six counters into a smaller tail | Can the 3,550-byte WCT5 signature lose a byte by bounding the jointly encoded counter high parts? | The 3,818,880 representable high-part tuples fit in 22 bits. | LOCAL, unfinished |
| [window42](window42/) | Window42: recovering counters from aligned windows | Can a verifier recover omitted counter bits by searching aligned windows while staying within its compression limit? | The compact signature is 3,450 bytes. | LOCAL, unfinished |
