# Research directions

One folder per direction. Each folder's README opens with the question, the approach, the result and the status;
this page lists them. The status levels are defined in [the front page](../README.md#status-of-each-part).

## Current

The four entries the challenge organizer verified, the entries certified here, the unfinished 2,822-byte design and
the design studies.

| Folder | Direction | Question | Result | Status |
|---|---|---|---|---|
| [p844f](p844f/) | Folded rank tables for 2,844-byte signatures | Can the fixed-sum decoder use smaller tables without changing the signature or the verification cycle bound? | Program size fell from 483,956 to 176,420 bytes; signatures remain 2,844 bytes and the cycle bound remains 568,800. | VERIFIED |
| [p848](p848/) | Ranked layer digests for 2,848-byte signatures | Can the four layer digests carry enough additional sibling bits to remove one byte from the 2,849-byte signature? | The signature is 2,848 bytes. | VERIFIED |
| [p851](p851/) | Ranked layer digests for 2,851-byte signatures | Can fixed-sum ranking remove one byte from the radix-155 construction while staying within the lower compression allowance? | The signature fell from 2,852 to 2,851 bytes. | VERIFIED |
| [p852](p852/) | Ranked layer digests for 2,852-byte signatures | Can the four layer digests carry enough sibling bits to shorten the 2,854-byte signature by two bytes? | The signature is 2,852 bytes and the three programs occupy 489,512 bytes. | VERIFIED |
| [f5](f5/) | F5: ranked WOTS digests at 2,870 bytes | Can denser WOTS labels omit more bits of the four sibling leaves while preserving the acceptance bound used for completeness? | Nine more sibling bits can be omitted. | CERTIFIED |
| [p831](p831/) | Removing one byte from the top authentication path | Can the top sibling lose a byte without putting a search counter in the signature? | The signature shrank from 2,832 to 2,831 bytes. | CERTIFIED |
| [p848f](p848f/) | Folded rank tables for 2,848-byte signatures | How much of the 2,848-byte design's program size comes from redundant rank-table entries? | The folded tables occupy 79,488 bytes in each signing and verification image. | CERTIFIED |
| [p824](p824/) | Padding searches on the 2,825-byte tree | Can a signature omit bytes from three authentication paths while keeping the physical tree indices and meeting the verifier's compression limit? | On all 20 primary test vectors the machine signer matched the reference byte for byte. | PARTIAL BUILD, unfinished |
| [p826](p826/) | Fixed-address padding search | How much can a signature shrink if key generation and signing search unused subtrees for matching half-root bits? | The 2,826-byte design has paper bounds of 2,318 verifier blocks and a signing moment of 63,403 against 65,536. | PAPER |
| [radical](radical/) | Compact signatures under the SHRINCS+ budgets | How much can a signature shrink if a digest carries part of a Merkle sibling, several openings share a path, or the signer searches unused parts of a tree? | All 56,027 cost-feasible bank layouts in the linking search fail on physical coverage lower bounds. | PAPER, unfinished |

## Archive

Earlier work, superseded by the folders above and kept in full under [archive/](../archive/): the first encodings,
from 5,232 bytes down, and the earlier one-byte steps.

| Folder | Direction | Question | Result | Status |
|---|---|---|---|---|
| [tail7](../archive/tail7/) | Tail7: a 2,887-byte signature | Can seven bits omitted from the final Merkle sibling be recovered from the other child of the top root? | Dropping seven agreed bits and one pad bit gives 2,887 bytes. | CERTIFIED |
| [tail8](../archive/tail8/) | Tail8: an eight-bit agreement on the top siblings | Can the 2,887-byte #403 signature lose its final byte even though it has no pad bit? | The signature occupies 2,886 bytes. | CERTIFIED |
| [carry1](../archive/carry1/) | Carry1: four layer digits for one authenticated node | Can four WOTS digests carry digits of the top sibling already used by the message gate? | The base wire uses 2,874 bytes; the verifier proof bounds it at 2,352 blocks and 554,903 cycles. | PARTIAL BUILD, unfinished |
| [proofs](../archive/proofs/) | FixedSum29 proof obligations and checked modules | Which parts of the 5,232-byte FixedSum29 construction have proofs, and what is still needed for a challenge certificate? | Every honest signature in the algebraic model verifies and has exactly 5,232 node bytes. | PARTIAL BUILD, unfinished |
| [loweragree](../archive/loweragree/) | Lower-tree sibling agreement | Can the top siblings of lower merged trees carry enough omitted bits to reach 2,885 bytes while removing a WOTS chain step? | The fields occupy exactly 23,080 bits with no pad, and the ideal verifier uses 2,366 blocks. | PAPER, unfinished |
| [tail9](../archive/tail9/) | Tail9: sibling agreement without a top-tree cache | Can the top-sibling agreement technique shorten signatures in a family whose signer does not build a top-tree cache? | For #414, the 2,881-byte design fits the stated budgets at 2,362 blocks against a limit of 2,363. | PAPER, unfinished |
| [bgs37](../archive/bgs37/) | BGS37: counter windows and compact counters | Can the BGS signature be shortened while staying within the verifier’s compression allowance? | The screen gives 2,996 bytes and a proposed ceiling of 2,452 blocks without a new image. | LOCAL, unfinished |
| [enum15](../archive/enum15/) | Enum15 · fixed-target decoding for a 2,891-byte signature | Can four WOTS digests carry enough of their Merkle siblings to shorten the 2,892-byte entry certified by the #338 archive and organizer receipt? | The complete RV64IM images reproduced the 2,891-byte layout on two synthetic signatures. | LOCAL, unfinished |
| [evidence](../archive/evidence/) | Local evidence for signature size, execution, and proof claims | Which measurements and independent checks support the FixedSum29 construction and its resource bounds? | For the 5,232-byte candidate, the valid verification trace uses 1,911 compressions and 320,201 cycles. | LOCAL |
| [group39](../archive/group39/) | Group39: 3,307-byte signatures | Can grouped counter searches and a compact quotient rank shorten the 3,308-byte #156 signature? | Two fixtures produced 3,307-byte signatures. | LOCAL, unfinished |
| [joint39](../archive/joint39/) | Joint39: 3,311 local signature bytes | Can the [3,312-byte A39 promotion](https://github.com/Layr-Labs/shrincs.golf/pull/144#issuecomment-7408383349) use a smaller counter field while keeping its authentication nodes? | The stateless construction uses 3,311 signature bytes. | LOCAL, unfinished |
| [jointtrit](../archive/jointtrit/) | JointTrit · from the public 2,935-byte ternary construction | Can the five search windows and 140 node trits of the 2,935-byte ternary construction fit in one fewer byte? | The complete programs produced two 2,934-byte signatures. | LOCAL, unfinished |
| [match15](../archive/match15/) | Match15: four 2,886-byte signatures | Can agreement between the top root’s two children save 15 sibling bits without adding a verifier hash? | Two synthetic keys produced four complete 2,886-byte signatures. | LOCAL, unfinished |
| [packed](../archive/packed/) | Packed W2 · 4,241-byte research candidate | Can a verifier recover low counter bits and shorten the 4,243-byte W2 signature? | Two synthetic keys produced identical Python and RV signatures of 4,241 bytes. | LOCAL, superseded |
| [ref](../archive/ref/) | FixedSum29 reference scheme | How can a 128-bit root select WOTS digits with a fixed verification cost? | The parameters specify a 5,232-byte signature. | LOCAL |
| [research](../archive/research/) | Signature encodings, verifier costs, and security bounds | Which size and cost reductions follow from the encoding, and which security bounds carry over to the actual signature scheme? | Under the frozen Gate16 assumptions, the residue encoding needs at least 23,109 bits for a 23,104-bit target, even without a signer-fuel limit. | LOCAL, unfinished |
| [root20](../archive/root20/) | Root20: four 2,888-byte signatures | Can a public verifier recover an omitted radix-20 digit from the last Merkle sibling? | Four 2,888-byte signatures verified. | LOCAL, unfinished |
| [rv](../archive/rv/) | RISC-V images for the fixed-sum signature | What program images implement the 5,232-byte signature, and how can their outputs and costs be checked? | The image manifest records 319,240 program bytes in total: 736 for key generation, 159,692 for signing and 158,812 for verification. | LOCAL |
| [seedstream](../archive/seedstream/) | SeedStream · 29-byte trailer experiment | Can a 29-byte trailer encode five counter windows while keeping the 2,912-byte authentication prefix? | The three programs produced 2,941-byte signatures on two synthetic fixtures. | LOCAL, unfinished |
| [shared50](../archive/shared50/) | Shared50: a 2,896-byte parameter profile | Can four WOTS searches share one budget of 50 probes and still allow public recovery? | Two 2,896-byte wires exercised the codec with synthetic authentication data. | LOCAL, unfinished |
| [sparse](../archive/sparse/) | Sparse W2A · 4,226 bytes | Can the 4,228-byte W2A signature lose two bytes while retaining every authentication node? | Independent Python and RV64IM signers and verifiers agreed on two complete 4,226-byte vectors. | LOCAL, unfinished |
| [sparsejoint](../archive/sparsejoint/) | SparseJoint · 2,927 bytes on the promoted sparse forest | Can the sparse forest signature save one byte without hashing candidate counters to recover them? | Two complete 2,927-byte signatures produced the same ordered public query bytes in RV64IM and the reference. | LOCAL, unfinished |
| [upperpad](../archive/upperpad/) | UpperPad7: four complete 2,887-byte local signatures | Can agreement on seven bits of the two top root children shorten the verified compact #370 signature? | Two deterministic synthetic keys produced four 2,887-byte signatures, one byte below #370. | LOCAL, unfinished |
| [v3window](../archive/v3window/) | V3Window: 2,942 publicly verifiable bytes | Can larger counter windows and a different third-layer WOTS sum shorten a publicly verifiable V3 signature? | The three RV64IM programs generated and verified 2,942-byte signatures. | LOCAL, unfinished |
| [vectors](../archive/vectors/) | FixedSum29 public test vectors | Do key generation, signing and verification agree on reproducible synthetic inputs? | Both signatures are 5,232 bytes. | LOCAL |
| [wct](../archive/wct/) | WCT5: a 3,598-byte signature | Can the 3,599-byte WCT5 signature lose one byte without adding a hash query? | Two independent complete signings agreed at 3,598 bytes. | LOCAL, unfinished |
| [wct42](../archive/wct42/) | WCT5-H42: ranking the six counter high parts | Can six bounded counter fields in the 3,453-byte signature be packed into one fewer byte? | The 1,031,744 permitted high-part tuples fit in 20 bits. | LOCAL, unfinished |
| [wct43](../archive/wct43/) | WCT5-H43: packing six counters into a smaller tail | Can the 3,550-byte WCT5 signature lose a byte by bounding the jointly encoded counter high parts? | The 3,818,880 representable high-part tuples fit in 22 bits. | LOCAL, unfinished |
| [window42](../archive/window42/) | Window42: recovering counters from aligned windows | Can a verifier recover omitted counter bits by searching aligned windows while staying within its compression limit? | The compact signature is 3,450 bytes. | LOCAL, unfinished |
