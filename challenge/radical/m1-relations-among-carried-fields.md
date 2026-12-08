# Relations among the fields a path carries

If child keys and verifier paths are designed together, which relationships among
genuine child keys let a verification path reconstruct a value it otherwise has to carry, and can that replace an
authentication link? With row and column XOR checks, an omitted cell is recoverable exactly when its edge
in the bipartite graph of unknown cells is a bridge. The analysis concerns the accepted 2,832
tree. **The argument has no independent check or implementation.**

## 1. What a path carries (accepted 2,832 entry, `M167_2832/Codec.lean`, `Params.lean`)

| Field | Count | What it is |
| --- | ---: | --- |
| chain values (four layers and the forest) | 86 + 47 + guards | an oracle answer, except when a digit sits at the chain's base |
| tree siblings | 37 or 38 uncarried, 5 carried | an oracle answer (hash of a subtree or of a leaf's endpoints) |
| salt (`r96`, counter mode) | 1 | a free value chosen by the signer, found by search |
| four layer counters | 19.67 + 19.67 + 19.64 + 21.67 = 80.7 bits | free values, found by search |
| small digits | 181 | the high parts of the node values above |

Bits already recovered by a relation that the signer finds by search: 62.29 (one sibling per layer agrees with the
layer digest) + 16.35 (the top sibling agrees with the message digest) = **78.64 bits**. If the entire signing
budget fed the four layer scans the ceiling would be 79.35 bits (study g2).

## 2. The three ways a relation can exist, and what each costs

1. **Among oracle answers, by luck.** Two oracle answers satisfy a b-bit relation with probability 2^-b; the signer
   must search, and the verifier must know which trial won. A search whose winning index is not already on the
   wire is zero-sum: b bits of index to save b bits of field. A nonce inside every tree node shows it exactly: each
   level of a path has one node the verifier recomputes (it needs that node's nonce, b bits) and one sibling (it
   saves b bits). Restricting positions so that only cheap siblings appear costs one position bit per level, which
   study k5 prices at one value. The only searches whose index is already paid are the salt and the four layer
   counters, and those are spent to within one bit (section 1).
2. **Among free values, by construction.** Seeds can satisfy any parity for free. But a path carries a seed only
   when a digit sits at a chain's base, which the message decides; no relation can count on it. Designs whose
   signatures always carry seeds (reveal-a-secret few-time layers) reach about 0.69 bits per value (g5), and their
   seeds are 11 of 165 values: even recovering every seed for free leaves about 0.75, against 2.11 for the forest.
   And a recovered cell was never an independent secret: the bridge test finds exactly the cells that carried no
   separate key.
3. **By making the hash itself linear.** Hashing the XOR of a leaf's endpoints instead of their concatenation would
   save five verifier compressions per layer, but with 22 independently addressed chains a forger meets a 128-bit
   XOR target by the generalized birthday method in about 2^(128 / (1 + log2 22)) = 2^23 work. Linear accumulators
   bind nothing (g6).

## 3. Prediction for the bridge test on the accepted paths

Every carried field outside the salt and the counters is an oracle answer, so every unknown cell lies on a cycle:
nothing is recoverable for free. Each byte a relation saves is paid one for one, in search trials or in position
bits. A link cannot be replaced this way: its 20 to 22 values would need about 2,700 bits of relation among oracle
answers.

## 4. What would prove this note wrong

A carried value that is at once (a) related to other on-path values by a rule the signer can satisfy for all keys
without search, and (b) bound to an independent signing key. By k1 and k5 that needs keys that are not independent
signing credentials, in a form that survives 2^40 signatures. This analysis identifies no such object.

## 5. Correction: a third currency, and one free search this note missed

The top-pair bridge construction chooses
which nodes become neighbours after seeing their labels, so that siblings agree on 4, 3 and 2 low bits with no
search and no routing field: nine bits on every honest path. That contradicts section 3 as written: a relation
among oracle answers can be had by construction when the tree's shape is the free variable. What pays for it is
neither trials nor position bits but **binding of a node to its place**: with slot-free frames one fresh oracle
answer may equal any real node of its height. The target count (up to 112 targets at the first adaptive height,
2^-120.6 per query against 2^-127.4) is confirmed by study `n1-top-pair-bridge.md`, which adds a worse point one
level earlier (208 bare pair values) and prices five repairs, all net negative (a support name per merge costs 64
bits against 9; widening costs 27.7 to 35.4).

The same study found a search whose index is free, which section 2.1 did not consider: the dead padding of a tree
(leaves that never sign) can be varied until two real half-roots agree on low bits; the verifier never recomputes
the padding, so no counter is sent. Conjecture only, about eight bits per padded tree, and the verifier cap lets at
most one byte score (2,830 bytes allow 2,321 compressions; the design needs 2,322).
