# Signature designs aimed at 1,500 to 2,000 bytes

Produced by GPT 6.2 Astra; kept as produced, not compiled in Lean.

This study tests whether the contract permits a signature of 1,500 to 2,000 bytes.
The 2,836-byte design depends on a security lemma marked OPEN.

---

## 1. WHERE THE BYTES ARE

**CONJECTURE: the smallest unresolved design in this comparison is 2,836 bytes.** It uses 2,326 verifier blocks, exactly its allowance. It saves 18 bytes against the supplied tree and 17 against the accepted 2,853-byte entry. The arithmetic works; the new security transfer and the RV64IM certificate are **OPEN**. No defensible 2,000-byte design emerged. A 1,826-byte design passes all three compression budgets and demonstrably fails security.

**CHECKED: the 2,854-byte wire is already within one byte of its information content.** Its regions are 2,025 bytes of chain lows, 578 of Merkle lows, 171 of middle bits and an 80-byte tail. A chain value has \(126+\log_2 5=128.322\) bits; a Merkle value has \(125+\log_2 5=127.322\). `leader-2854-accepted/submission/ShrincsGolfCandidate/F5_2871/Wire.lean:6`; `leader-2854-accepted/submission/ShrincsGolfCandidate/F5_2871/Requests.lean:21`.

| CHECKED: logical content | Count | Bytes before carries |
|---|---:|---:|
| Few-time forest, including its six-node top path | 50 chain + 5 Merkle | 881.59 |
| Four one-time signatures | 22 + 22 + 21 + 20 chain | 1,363.42 |
| Four binary authentication paths | 10 + 10 + 9 + 8 Merkle | 588.86 |
| Salt, counters, minus carried bits | \(129+23+23+(20+\log_2 5)+22-65\) bits | 19.29 |

**CHECKED: total 22,825.303 bits in 22,832 bits: 6.697 spare.** The 65 carried bits are \(13+13+12+11+16\). The forest contributes 49 actual round openings plus the chain-width bottom sibling of its top path. Those openings, four separate one-time receipts, and one sibling per binary level are structural costs of this construction. The precise chain counts, widths, carries and counter capacities are parameters. `accepted 2,854-byte entry:15`; `accepted 2,854-byte entry:33`; `leader-2854-accepted/submission/ShrincsGolfCandidate/F5_2871/Machine/BgsSignProof.lean:27`.

**CHECKED: reaching 2,000 requires two cuts at once.** Keeping the same side information, even deleting the widest values first requires `ceil((22825.303−16000)/128.322) = 54` deletions out of 177. The 135 chain values alone occupy **2,165.43 bytes**. Verification is \(1+445+434+434+486+541=2,341\) blocks; the four chain walks alone are \(417+417+470+526=1,830\). At 2,000 the cap is 1,640: **701 blocks must go**. At 1,500 the corresponding cuts are 85 values and 1,111 blocks. These are comparisons with this tree, not lower bounds on hash signatures. `leader-2854-accepted/submission/ShrincsGolfCandidate/F5_2871/Spec.lean:1564`; `leader-2854-accepted/submission/ShrincsGolfCandidate/F5_2871/Digits.lean:95`.

## 2. CANDIDATES

**CHECKED: accounting convention.** The Python calculations give the cardinalities, packing, occupancy bounds and moments below. `K` and `Sign` are upper bounds rounded up in **compression-equivalent units**: for budget \(B\), the column is \((B/16)\log_2 E[2^{16N/B}]\), not mean compressions. Limits are 395,263 and 3,744,996. `V/cap` includes rejection paths. The security game counts oracle **calls**, including honest calls and final verification; a six-block call counts once there. `leader-2854-accepted/ShrincsGolf/Statements.lean:26`; `leader-2854-accepted/ShrincsGolf/Oracle.lean:24`; `leader-2854-accepted/ShrincsGolf/Security.lean:102`.

| Design | S | V/cap | K | Sign | Outcome |
|---|---:|---:|---:|---:|---|
| A. Four-way top of layer 0 | 2,870 | 2,341/2,354 | 355,071 | 3,726,284 | CONJECTURE: fits; larger |
| B. Lamport top layer | 6,643 | 2,002/5,449 | 147,967 | 3,481,606 | CONJECTURE: fits; larger |
| C. Mine public siblings; verifier repeats the search | 2,852 | 10,529/2,339 | 355,102 | 3,726,405 | CHECKED: verifier fails |
| D. Direct secret opening at \(2^{36}\) positions | **1,826** | **1,187/1,497** | **200,447** | **1,410,674** | CHECKED: coverage fails |
| E. XOR of two hashes as public key | 2,856 | 2,342/2,342 | 355,072 | 3,726,286 | CHECKED: binding fails |
| F. Match lists of public subtree roots | **2,836** | **2,326/2,326** | **360,194** | **3,743,544** | CONJECTURE: best; proof obligations below |

**CHECKED: security yardstick for every row.** In units \(u=1/(5·2^{256})\), use \(r_H=(8·2^{128}+45)u\) for binding and \(r_L=(2·2^{128}-45)u\) for coverage. Their sum is exactly \(2^{-127}\). One Merkle target, or a hidden chain-input guess plus a chain-output hit, fits the high share with the board’s small pair-probe accounting. The accepted forest costs \(0.3999265763·2^{-128}\) against a low share of approximately \(0.4·2^{-128}\). The calculation does **not** replace the sum by a maximum. `leader-2854-accepted/submission/ShrincsGolfCandidate/F5_2871/Rates.lean:18`; `leader-2854-accepted/submission/ShrincsGolfCandidate/F5_2871/Rates.lean:569`; `leader-2854-accepted/submission/ShrincsGolfCandidate/F5_2871/OccDP.lean:279`.

**A: CONJECTURE.** Replace the highest two binary levels of layer 0 by one addressed four-child hash. Four packed children occupy 64 bytes **before** the address: charge two blocks. Three sibling values replace two; building the subtree saves one block.\
Binding still compares one addressed parent output; the four public child commitments add no secret-chain guesses. The original forest pays \(r_L\).

**B: CONJECTURE.** At each top leaf commit to 128 pairs of 128-bit endpoints of independent 129-bit secrets. Open one secret and the opposite endpoint per digest bit. A leaf costs \(256+256+65=577\) blocks; verifying the top costs \(1+128+65+8=202\). Remove its WOTS counter and its 11-bit carry.\
A guessed hidden secret plus an endpoint hit costs at most \(2^{-129}+2^{-128}<r_H\); a fixed 128-bit digest costs \(2^{-128}\). The other layers and \(r_L\) are unchanged. Cheap key generation does not compensate for transmitting 256 fields.

**C: CHECKED failure.** At the top pair of each XMSS tree, independently try up to 2,048 addressed nonces per child until four specified output bits are zero. Omit those bits from the sibling. Verification reconstructs the active node using the first successful nonce.\
Failed trials cannot hit the designated target; fresh raw outputs still have the ordinary binding mass, and forest coverage is unchanged. But an arbitrary oracle can force the last trial at every layer: \(2341+4(2048-1)=10529\). The honest mean of 16 trials is irrelevant to this ceiling.

**D: CHECKED failure.** Use heights `(9,10,9,8)`. Open a single 129-bit PRF secret at the routed bottom leaf; the three upper receipts each use 25 chains, radix 31, sum 375, a 20-bit counter and a seven-block leaf. A secret-derived 129-bit salt routes the message to 36 bits with no gate. Wire: `ceil((129+129+75·129+36·128+60)/8)=1826`.\
Binding can afford 129-bit chains and 128-bit Merkle values. **Coverage cannot:** after just one signature, submit its exact bytes on a different message. A fresh route matches with probability \(2^{-36}\); the experiment uses fewer than \(2^{23}\) calls even at the signing cutoffs. The contract allows at most \(2^{-104}\) there. This is the concrete cost of deleting the few-time layer.

**E: CHECKED failure.** Keep the board below the root; set the public key to the XOR of separate 128-bit addressed hashes of the two top children. Pad canonically to 2,856. This adds one root block; forest coverage still fits \(r_L\).\
Binding no longer has one target per query. Vary a penultimate sibling on the active side and the supplied top sibling on the other, retaining its 16 gate bits. Two lists of order \(2^{64}\) give a constant chance of a matching XOR. Even \(2^{67}\) calls buy less than \(2^{-60}\) under the contract.

**F: CONJECTURE.** Give a subtree several possible public roots. Before committing its parent, pair two roots that agree on specified bits. On verification the active child supplies those bits of its sibling. A choice at the bottom of the list construction supports several matches farther up.\
Unlike C, verification follows exactly one path. Unlike E, every parent is still an addressed hash of both children. The important new security condition is uniqueness among the oracle outputs that the signer has already computed.

## 3. THE BEST DESIGN

**CONJECTURE: parameters.** Keep the 37-bit position, 129-bit folded salt, \(2^{25}\) salt trials, gate 1919, and all twelve BGS rounds, transitions between subtrees, caps and digit sums exactly as specified at `leader-2854-accepted/submission/ShrincsGolfCandidate/F5_2871/BgsCode.lean:14`. Change the five upper Merkle merges of the forest and the upper seven levels of each XMSS tree as follows.

| Bottom to top | XMSS 0 | XMSS 1 | XMSS 2 | XMSS 3 |
|---|---:|---:|---:|---:|
| Height / chains / radix | 10/22/43 | 10/22/43 | 9/21/53 | 8/20/69 |
| Digit sum / verifier chain steps | 510/414 | 511/413 | 627/465 | 838/522 |
| Label radix \(T\) | 49,152 | 49,152 | 40,960 | 36,864 |
| Counter capacity, exclusive | 5,975,645 | 5,705,590 | 4,667,901 | 3,709,409 |

**CONJECTURE: building the lists.** The *frontier* is the level where alternative roots first become available. Lists and bit counts below run upwards. A bit count \(b\) means the children must agree in bits `[32,32+b)` of their low word.

| Tree | List lengths, frontier through root | Match bits at successive merges | Maximum blocks per attempt |
|---|---|---|---:|
| Each XMSS | `2,4,16,192,256,256,256,1` | `0,0,0,6,7,7,11` | 7,681 |
| BGS top | `4,16,96,160,320,1` | `0,0,4,5,12` | 2,433 |

**CONJECTURE: deterministic algorithm.** Try epochs 0 through 7. In XMSS the frontier is at height \(h-7\): hash its two ordinary children with frontier choice 0 or 1. In BGS keep the ordinary first merge of two subtree roots; wrap its resulting Merkle value with choice 0 through 3. At each parent take the lexicographically first required number of matching pairs of child-list indices and hash them. Retain parent pointers. Abandon the epoch if there are too few pairs or **two emitted projected labels at the same address are equal**. Compute the exported root only for a successful epoch. Use the first success; otherwise fail. Each subtree has one canonical tree for all messages.

**CONJECTURE: frames and keys.** Words are little-endian `u64`; unused words are zero. Keep the board’s BGS, chain-step, six-block WOTS leaf, digest, salt and ordinary-merge frames. Their actual layouts are at `leader-2854-accepted/submission/ShrincsGolfCandidate/F5_2871/Requests.lean:488` and `:557`. Keep its low/high 128-bit secret-key split for tree generation/message salt (`leader-2854-accepted/submission/ShrincsGolfCandidate/F5_2871/Spec.lean:63`).

- **CONJECTURE: list frames:** one block `[header,tree,L0,L1,R0,R1,epoch,choice]`, using the board’s two-word Merkle packing. `header=op+(layer<<8)+(level<<16)+(index<<24)`, `layer=4` for BGS, levels relative to the frontier. Opcodes `0x70,0x74,0x78,0x7c` mean XMSS frontier, BGS wrapper, internal merge, export. The wrapper has `R=0`; nonfrontier choices are zero. Use `loNodeM` internally. Export all 256 bits to the next WOTS; the public key is the top export projected and packed into 16 bytes. The epoch is bound even at the export.
- **CONJECTURE: WOTS start frames:** `[0x71+(layer<<8)+(leaf<<12),tree,skLo,skHi,chunk,0,0,0]`. Concatenate the first `ceil(126L/256)` answers and take disjoint 126-bit lows. Use one further answer \(y\) for the quints: reject if \(y\ge\lfloor2^{256}/5^L\rfloor5^L\); otherwise use the \(L\) base-five digits of \(y\bmod5^L\). Conditional on success these are **independent uniform starts**, not two biased 128-bit halves passed off as wider nodes. Costs are `12,12,12,11` calls per leaf.
- **CONJECTURE: digest:** set \(M=5·2^{125}\), \(X=H(\text{address, full child root, counter})\bmod M\). Let \(C_l=[x^{s_l}](1+\cdots+x^{w_l-1})^{L_l}\). Accept `1 ≤ X ≤ T_l C_l`; label and tuple rank are the remainder and quotient of `X−1` by \(T_l\). Use the split-sum rank order from `pending 2,852-byte dense-label claim:65`. The label must equal the first ordinary sibling’s 125-bit binary part modulo \(T_l\). Sign with the first matching counter. Keep the top gate’s 16-bit carry; it is disjoint from the match bits.

**CHECKED: wire, to the bit.** Use the 135 chain slots, then 42 Merkle slots, in the accepted codec’s order (`leader-2854-accepted/submission/ShrincsGolfCandidate/F5_2871/Wire.lean:6`). Each node has a binary part and one quint. Form a low-bit-first stream \(B_0\):

1. Append all chain binary parts, 126 bits each. Append Merkle binary parts, 125 bits each, in slot order, **excluding** the four `auth[l][0]` parts. Delete the 16 gate bits and the specified match bits from the transmitted siblings; retain all other bits in increasing bit order.
2. Append the 129-bit salt; then, for XMSS layers 0 through 3, a 3-bit epoch and 1-bit active frontier choice; finally a 3-bit BGS epoch and 2-bit choice. This is \(135·126+38·125-16-4·31-21+129+16+5=\mathbf{21,749}\) bits.
3. Form a mixed-radix integer \(A_0\), least significant digit first: 177 quints; four counters in their tabulated radices; four quotients \(\lfloor\text{authBinary}_l/T_l\rfloor\) in radices \(D_l=\lceil2^{125}/T_l\rceil\). Its range has size \(R=5^{177}\prod_l\text{cap}_lD_l\); `(R−1).bit_length() = 939`.
4. Send \(B_0+2^{21749}A_0\) as **2,836 little-endian bytes**. Reject \(A_0\ge R\) and any reconstructed `quotient·T+label ≥ 2^125`. Reinsert match bits from the active child as it is computed. There is no trial decoding and no ignored padding.

**CHECKED: list failure arithmetic.** At a parent with two lists of \(n\) fresh outputs, let \(Z\) count pairs matching in \(b\) bits and require \(Z\ge m\). The bits being matched are uniform even though the separate quint projection has a slight bias. The numerical result comes from evaluating the following bound. Put \(d=2^b,\lambda=n/d\). For \(0<z<1\),

\[
 \Pr[Z<m]\le
 \frac{z^{1-m}
 \left(\sum_{i,j=0}^{n}\lambda^{i+j}z^{ij}/(i!j!)\right)^d}
 {\left(\sum_{t=0}^{n}n^t/t!\right)^2}.
\]

**CHECKED: why it works.** The powers enumerate the two bucket populations. Restricting their two totals to at most \(n\) gives the denominator; fewer draws on either side can only increase the probability of too few matches. For \(m=1\) use \(z=0\), counting only empty cross-products. For the nonzero-width levels the calculation used `z=(.852,.836,.836,0)` in XMSS and `(.846,.884,0)` in BGS. Python finite sums with outward rounding, summed over all parents, gave \(2.458·10^{-7}\) and \(4.518·10^{-9}\) as upper bounds. Add less than \(6·10^{-33}\) for duplicate complete labels per attempt. Use conservative failure rates \(r_X=2^{-21}\), \(r_F=2^{-27}\). Distinct child pairs must have distinct input frames **before** taking a fresh-output bound; duplicate detection is part of the algorithm.

**CHECKED: compression budgets.** For a success probability \(p\), trial cost \(d\), budget \(B\), put \(a=2^{16d/B}\) and \(G_B(p,d)=pa/[1-(1-p)a]\). This bounds the truncated geometric moment, including the work of the last failed trial. The message gate has \(p_0=1.4296749424·10^{-5}\). For a fixed layer label use \(p_l=C_l\lfloor2^{256}/M\rfloor/2^{256}\); conservative values in units of \(10^{-5}\) are `1.9835209, 1.9559189, 2.2422333, 2.6534393`.

- **CHECKED: keygen:** fixed part `355071−256·9−255 = 352512`; multiply its moment by \(G_K(1-r_X,7681)\). Equivalent cost **360,193.01**, moment **<24,499**, limit 65,536.
- **CHECKED: sign:** fixed part `3462630−27401−4·255−31 = 3434178`. The 27,401 are saved start calls including the repeated active top leaf; 255 is the number of replaced ordinary XMSS merges including the frontier; 31 are replaced BGS merges. Multiply by \(G_B(1-r_X,7681)^4G_B(1-r_F,2433)G_B(p_0,1)\prod_lG_B(p_l,1)\). Equivalent cost **3,743,543.70**, moment **<65,255**. The source decomposition is at `leader-2854-accepted/submission/ShrincsGolfCandidate/F5_2871/Spec.lean:1573`. The product requires conditional bounds: build the top table before routing, fix each subtree’s ordinary frontier before its list trials, and use separate digest domains.
- **CHECKED: completeness arithmetic for all messages:** fewer than \(2^{28}\) XMSS subtrees, \(2^{37}\) forest positions and \(2^{38}\) WOTS leaves. The list failure terms are at most \(2^{28-168}+2^{37-216}\); the seed rejection term is below \(2^{38}5^{22}/2^{256}\). The counter failure exponents are at least `171,161,151,142` against `37,27,17,8` position bits. The salt failure exponent is at least 692 against 256 message bits. Their sum is below \(1.85·10^{-40}<2^{-128}\). This uses the contract’s **one oracle for every message**, `leader-2854-accepted/ShrincsGolf/Programs.lean:105`.
- **CHECKED: verify:** `1 Hmsg + 446 forest + (431+430+481+537) XMSS = 2326`. Each layer costs its chain steps plus one digest, six leaf blocks and its height. The BGS wrapper adds one block; the XMSS frontier hash replaces a merge. Invalid digits, tails or ranges reject before longer work. Hashing uses **302,380** of **567,200** cycles.
- **CONJECTURE: machine budget, not a measured cycle claim:** a verifier allocation is 65,000 cycles for wire decoding, 6,500 for routing, 90,000 for BGS, and `1814·164 + 85·63 + 4·7500 + 65·260 + 10000` for XMSS and control: **521,251** total. The chain-loop basis is `leader-2854-accepted/submission/ShrincsGolfCandidate/F5_2871/Machine/HtVerifyProof.lean:965`; compare the ranked decoder at `pending 2,852-byte dense-label claim:100`. For termination, 53,612,977 maximum digest trials and 265,256 maximum menu records give a signer allocation of `600·trials + 1000·3434178 + 40000·records + 2^29 = 46,749,075,112 < 2^36`. Only winners need tuple unranking. Store parent pointers, reuse failed-epoch storage, and use offsets `(message,sk,pk,sig)=(48,0,32,80)`. Exact images, cycle bounds and admission are **OPEN**.

**CONJECTURE: security argument.** Disclose the public Merkle commitments below the XMSS frontiers, the BGS height-one commitments, the public list computations, and the two top gate targets. Do **not** disclose the BGS subtree-root preimages, its edge or guard secrets, or unreleased WOTS predecessors. Signing releases the original forest capabilities and one constant-sum WOTS vector per addressed child. The lists decide which public commitments are combined; they grant no extra private chain steps.

**CONJECTURE: charge.** Trace an accepting signature down from the public key. The export binds the epoch. Within that epoch, a previously computed different pair cannot have the selected output at that address: the builder checked this, and it never exported a failed epoch. A fresh alternative frame must hit **one complete selected node**, including the bits absent from the wire. Charge its raw projection to \(r_H\), not \(2^{-(127-b)}\). For old chain frames retain the hidden-input plus output charge; for packed seed frames charge a guess of the master half-key, not one guess per output slot. An alternate WOTS receipt without an earlier chain disclosure must reproduce one rank **and** label. Canonical decoding then rules out a byte change that leaves every authenticated field unchanged.

**OPEN: decisive lemma.** Couple that disclosure to the real adaptive game, including failed epochs, failed signing requests, prequeried digest frames and repeated messages. In particular, prove that publishing *losing* list entries does not turn a later residual query into a test against a whole list, and that the BGS frontier disclosure leaves the board’s guard/edge exposure predicate intact. Only then does `OccComplete.f5_coverage_gate_le` pay \(Qr_L\), and the binding ledger pay \(Qr_H\), for **all** calls. The existing one-planted-output monitor does not establish this automatically: `leader-2854-accepted/submission/ShrincsGolfCandidate/F5_2871/SecBlindGame.lean:210`; `leader-2854-accepted/submission/ShrincsGolfCandidate/F5_2871/OccComplete.lean:2271`.

## 4. BUILD COST

- **CHECKED: reusable mathematical core:** `BgsCode`, `BgsCover`, `OccDP`, `OccFirewall`, `OccCert*`, `OccReplay*`, `OccComplete`, `Rates`, the folded-salt combinatorics in `SaltLedger`, `SaltPrefix`, `SaltCharge`, `FoldScan`, and the symbolic executors `Machine/Rv`, `RvPath`, `RvTactic`. The twelve-round distribution, lifetime, alphabet masses and gate are unchanged. Reuse the rank/unrank mathematics in `dense-labels/F5d/DenseRank.lean`; regenerate its tables. `leader-2854-accepted/submission/ShrincsGolfCandidate/F5_2871/OccComplete.lean:6`; `leader-2854-accepted/submission/ShrincsGolfCandidate/F5_2871/FoldScan.lean:5`; `pending 2,852-byte dense-label claim:124`.
- **CONJECTURE: rewrite or reinstantiate:** `Requests`, `Spec`, `Wire`, `DigitsCarry`, `Completeness`, `Budgets`, the gate-target and seeded-table bridges, `Extraction`, `SecBlindGame`, `SecPlantedTransfer`, `SecFinish*`, `Certificate`; machine `Images`, pack/unpack, BGS top, HT tree, keygen/sign/verify and their resource proofs. The old *round loops* and chain-step helpers remain useful. The old whole-program theorems do not carry over. `leader-2854-accepted/submission/ShrincsGolfCandidate/F5_2871/Extraction.lean:6`; `leader-2854-accepted/submission/ShrincsGolfCandidate/F5_2871/Certificate.lean:9`.
- **OPEN: new modules:** packed uniform seed expansion; list construction and reconstruction; bucket-count tail certificate; conditional epoch moments; disclosure of multiple precomputed answers per address; RV64 list builder and mixed-radix codec. **Prove the disclosure lemma first.** It determines whether the 2,836-byte figure is a security result or just a working codec. The trusted template requires the exact images and certificate, `leader-2854-accepted/verifier/Challenge.lean.in:13`.

## 5. LIMIT

**CHECKED: this design still needs 836 bytes and 686 verifier blocks removed to reach 2,000.** Its four WOTS suffix walks alone cost **1,814**, already 174 over the entire target allowance. List matching saves bits of *public siblings*; applying the same argument to a hidden chain predecessor is unsound, because its matching bits can make the predecessor easier to guess. Deleting the few-time protection instead gives row D’s explicit \(2^{-36}\) forgery.

**OPEN: The analysis gives no contract-wide 2,000-byte lower bound.** What is justified here is narrower: **2,836 bytes with checked arithmetic and a named, unproved security lemma**; **2,853 bytes** remains the smallest accepted result identified in the export (`accepted 2,853-byte entry:19`). A larger improvement needs to replace a receipt or a set of private openings while preserving both the one-target binding charge and the \(2^{40}\)-request coverage bound.
