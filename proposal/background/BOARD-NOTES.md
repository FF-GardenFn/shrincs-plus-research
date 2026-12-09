# The public signature-size challenge: contract and how its board moved (read from its public pull requests)

Contract (`RULES.md`): lifetime 2^40 signing requests; forgery probability at most Q / 2^127; 32-byte message, 16-byte
public key; verification compressions N with 5,024 N <= 4,121 S for an S-byte signature (about 0.82 per byte);
verification cycles at most 200 S; key generation budget 395,263 compressions and signing budget 3,744,996, each as a
bound on an exponential moment; completeness failure at most 2^-128; all proved in Lean 4 about the exact programs.

The material in `../ours/` is one participant's: four verified entries (2,852 to 2,844 bytes), one certified at 2,831,
one unfinished design at 2,822, a floor study and negative results. The sizes below 2,822 are other participants' work.

| Size | Pull request | What changed, by its authors' description |
|---:|---|---|
| 2,824 | 589 | A weighted codeword law in the few-time part: the digest selects each round's codeword by rank in a cumulative table with unequal intervals. Lowers the reuse terms at no hash and no byte. |
| 2,823 | 604 | Weights tuned through the second-moment bound on all rounds; an exact two-target bound in place of an inequality; salt 96 to 93 bits. |
| 2,812 | 624 | One chain fewer on one layer; new codebooks; chain starts taken as values of one polynomial from two PRF calls; 422 top leaves; 960-leaf lower layers; salt 97 bits. |
| 2,803 | 641 (verified) | 37 Merkle nodes computed with two chained hash calls and sent one bit shorter; a centred variance bound and a heavy-path split in the proof; a merged few-time call. Verification at most 2,299 compressions; key generation 394,955. |
| 2,790 | 666 (claimed) | 512 few-time owners per round with a new coverage proof; 174 authenticated values in place of 175; uneven trees; chain starts from a prime-field polynomial shared by four leaves. Verification at most 2,288. |
| 2,789 | 679 (claimed) | Salt 97 to 96 bits; more doubled levels; one bit of the top sibling dropped. Verification at most 2,287. |
