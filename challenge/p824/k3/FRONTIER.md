# Pricing a forest of 16 seed trees with a message-selected frontier

Target: a signature of 2,799 bytes or less. Leaving the rest of the verifier unchanged, at 2,799 bytes the forest gets
506 compression blocks (limit 2,295; the other parts use 1,789). The existing forest carries about 816.07 bytes of
nominal field width; saving 23 whole-signature bytes leaves about 793.07 bytes before exact repacking.

**Construction.** 16 independently addressed binary trees, each of height 10. A seed at an internal node
derives two child seeds with separate addressed hash calls. At a leaf, hash its seed to obtain a base value. At an
internal node, hash both children's final values to obtain a base value. At every node apply three addressed chain
steps from base to final value. Leaf bases, internal bases, steps and downward derivation have distinct input
encodings. The 16 tree roots are committed under an outer binary tree compatible with the wrapper's child-pair
interface. One accepted message digest specifies the tree index and a canonical frontier: a set of nodes covering every leaf
exactly once.
- Eight frontier entries reveal SEEDS for subtrees covering exactly 12 leaves in total. The verifier recomputes
  everything inside those subtrees; it cannot recover their parent seeds.
- The other 37 entries reveal intermediate hash values. The number of forward steps left at each is 0 to 3; over the
  37 entries those numbers sum to 55. Elsewhere the verifier works upward from child endpoints. Tags, frontier shape
  and step counts are derived from the digest; they are not wire fields.
- The signature carries those 45 values and four outer sibling values. Proposed widths: 129 bits per frontier value,
  128 per sibling: 6,317 bits, 790 bytes. Model: at most 307 verifier blocks; 163,775 blocks to generate the full
  bank of trees once (one 64-byte block per addressed hash, including a two-child merge; two child-seed derivations and a
  seed derivation per tree). Component figures only.

**Why consider it.** In the ideal model (unseen seeds not guessed, distinct addressed outputs do not coincide), a
single old opening supplies no different complete opening in the same tree: all seeds that can be supplied descend
from the eight exposed seeds; a second valid choice must also cover 12 seed-derived leaves, so its seed leaf set is
identical, and with exactly eight seed entries it cannot strictly subdivide the old seed cover; outside it a closed
node can be advanced along its chain and adjacent endpoints merged upward, but a digest cannot be split into children,
so the unchanged number of closed entries forces the same closed frontier; and forward steps cannot produce a different
digit word of the same sum. Count: 9,479,500,464,485,683,230,263,808 frontier shapes times
1,100,069,396,653,853,657,564 digit words per tree (152.87 bits of choices; a replay count, not security).

**Two-opening coverage test.** Two independent earlier accepted openings visit the same tree. Count the probability
that their combined known seeds, chain suffixes and computable parents supply a third independent target, including
every node obtainable by computing from both sets together, plus identical targets. At the extended load
2^40 + 2^32 + 2^21 uniform position selections over 992^2 * 512 * 416 positions and 16 trees per position, the
probability of exactly two prior visits is 0.0389761. With the retained message gate (about 1/128500), if conditional
coverage for exactly two visits exceeds 2^(-105.3473), this class alone exceeds the whole raw 2^-127 allowance.
Clearing it is not acceptance: more visits, bindings across nodes and openings, fresh signatures on an old message,
all-message signing, and the real wire and machine accounting remain open.

docs/frontier-price.py reproduces the counts, the 307 / 163,775 / 6,317 figures and the 105.3473 threshold.
