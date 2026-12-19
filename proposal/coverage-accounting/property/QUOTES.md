# Source passages

These passages document the definitions, proof steps and coverage formulas in the
[comparison](README.md). Each excerpt is continuous on the named PDF page. Page
extraction can displace mathematical signs or flatten indices. The signs
`␁`, `␂` and `␃` display the nonprinting characters U+0001 through U+0003 in the extracts. The comparison
typesets the formulas and explains the notation. The links here go to the original pages.

## The ITSR definition

In [Hülsing and Kudinov, ePrint 2022/346](https://eprint.iacr.org/2022/346.pdf), interleaved target
subset resilience (ITSR) concerns the leaves selected by a message. The oracle sentence specifies
what the adversary receives.

**CITED** [Appendix A, PDF p. 30, Definition 11](https://eprint.iacr.org/2022/346.pdf#page=30)

```text
ePrint 2022-346, PDF page 30
Definition 11 (ITSR [BHK+ 19]). Let H : K × {0, 1}α → {0, 1}m be a keyed hash function. Also
consider a mapping function MAPh,k,t : {0, 1}m → {0, 1}h × [0, t − 1]k which maps an m-bit string
to a set of k indexes. We denote those indexes as ((I, 1, J1 ), . . . , (I, k, Jk )), where I is chosen from
[0, 2h − 1] and each Ji is chosen from [0, t − 1].
     The success probability of an adversary A against ITSR of H is defined as follows. Let G =
MAPh,k,t ◦ H. Let O(·) be an oracle which on input of an α-bit message Mi samples a key Ki ←$ K
and returns G(Ki , Mi ). The adversary A is allowed to query the oracle with messages of its choice.
Denote the number of queries with q. Then,
                                               O(·) n
                   Succitsr
                       H,q (A) = Pr[(R, M ) ← A    (1 )
                                          q
                                          [
                        s.t. G(K, M ) ⊆                               / {(Kj , Mj )}qj=1 ],
                                                G(Kj , Mj ) ∧ (K, M ) ∈
                                          j=1


where {(Kj , Mj )}qj=1 represent the responses of the oracle O(·).
```

**CITED** [§7.1, PDF p. 19, Trees and leaves](https://eprint.iacr.org/2022/346.pdf#page=19)

```text
ePrint 2022-346, PDF page 19
on the lowest level are used to sign the public key of a FORS (Forest of Random Subsets) few-time
signature scheme instance. FORS is defined with the following parameters: k ∈ N, t = 2a . This
algorithm can sign message digests of length ka-bits.
```

**CITED** [§7.1, PDF p. 19, Signature](https://eprint.iacr.org/2022/346.pdf#page=19)

```text
ePrint 2022-346, PDF page 19
FORS Signature. A message of ka bits is divided into k lines of a bits. Each of these lines is
interpreted as a leaf index corresponding to one of the k trees. The signature consists of these leaves
and their authentication paths.
```

**CITED** [§7.1, PDF p. 19, Message randomization](https://eprint.iacr.org/2022/346.pdf#page=19)

```text
ePrint 2022-346, PDF page 19
First, a pseudorandom
value R is prepared as R = PRFmsg (SKprf , OptRand, M ) using a dedicated secret key element
SK.prf and the message. This function can be made non-deterministic initializing the value OptRand
with randomness. The R value is part of the signature. Using R, we calculate the index of the
FORS key pair with which the message will be signed and the message digest itself: (MD||idx) =
Hmsg (R, PK.seed, PK.root, M ).
```

## Game hops

The proof of Theorem 3 separates the two replacements of pseudorandom functions
from the loss due to coverage. The insecurity terms refer to a time budget.

**CITED** [§2.1, PDF p. 4, Insecurity](https://eprint.iacr.org/2022/346.pdf#page=4)

```text
ePrint 2022-346, PDF page 4
Here we define the insecurity of a property Prop for parameter p (which
usually denotes the number of targets) of (tweakable) hash function F against time-ξ adversaries as
the maximum success probability for finding games or maximum advantage for distinguishing games
of any such adversary:
```

**CITED** [§3, PDF p. 7, Winternitz variant](https://eprint.iacr.org/2022/346.pdf#page=7)

```text
ePrint 2022-346, PDF page 7
SPHINCS+ [BHK+ 19] developed its own variant of the Winternitz OTS. However, the authors
never explicitly defined that variant. Since the flaw in the SPHINCS+ security proof was in the
proof for their WOTS scheme, we give a separate description of the scheme in this section. As the
distinguishing feature of this variant is the use of tweakable hash functions, we call it WOTS-TW.
```

**CITED** [§7.2, PDF p. 20, Theorem 3, games](https://eprint.iacr.org/2022/346.pdf#page=20)

```text
ePrint 2022-346, PDF page 20
We start with GAME.0 which
is the EU-CMA experiment for SPHINCS+ . Now consider a GAME.1 which is GAME.0 but the
experiment makes use of a SPHINCS+ version where all the outputs of PRF, i.e., the WOTS-TW
and FORS secret-key elements, get replaced by truly random values.
    Next, consider a game GAME.2, which is the same as GAME.1 but in the signing oracle
PRFmsg (SK.prf, ·) is replaced by a truly random function.
    Afterwards, we consider GAME.3, which differs from GAME.2 in that we are considering the
game lost if an adversary outputs a valid forgery (M, SIG) where the FORS signature part of SIG
contains only secret values which were contained in previous signatures with that FORS key pair
obtained by A via the signing oracle.
```

**CITED** [§7.2, PDF p. 20, Theorem 3, inequalities (4)–(6)](https://eprint.iacr.org/2022/346.pdf#page=20)

```text
ePrint 2022-346, PDF page 20
The bound for these games are
                            GAME.0       GAME.1
                       |SuccA      − SuccA      | ≤ InSecprf (PRF, ξ, q1 ),                     (4)
                            GAME.1        GAME.2
                       |SuccA       − SuccA      | ≤ InSecprf (PRFmsg , ξ, qs ),                (5)
                       |SuccGAM
                            A
                                E.2
                                    − SuccGAM
                                          A
                                              E.3
                                                   | ≤ InSecitsr (Hmsg , ξ, qs ),               (6)

     where q1 < 2h+1 (kt + l) and qs is the number of signing queries made by A.
```

## Generic security

Table 1 supplies the query conventions, the factor in the ITSR row and its status.
The subsequent discussion distinguishes estimates from the properties treated by the proofs.

**CITED** [§8, PDF p. 22, Table 1, caption and definition of X](https://eprint.iacr.org/2022/346.pdf#page=22)

```text
ePrint 2022-346, PDF page 22
Table 1: Success probability of generic attacks – In the “Success probability” column we give the
bound for a quantum adversary A that makes q quantum queries to the function and p classical
queries to the challenge oracle. The security parameter n is the output length of Th. We use X =
               1 γ k p
                                  ␁p−γ 1
                          1 − 21h
P               ␁ ␁     ␁
  γ 1− 1− t           γ               2hγ
                                          .
```

**CITED** [§8, PDF p. 22, Table 1, ITSR row](https://eprint.iacr.org/2022/346.pdf#page=22)

```text
ePrint 2022-346, PDF page 22
ITSR             Θ((q + 1)2 · X)                  conjectured ( [BHK+ 19])
```

**CITED** [§8, PDF p. 22, Scope](https://eprint.iacr.org/2022/346.pdf#page=22)

```text
ePrint 2022-346, PDF page 22
In this section we collect bounds on the complexity of generic attacks against the properties discussed
so far for THFs and KHFs. For definitions of the properties for KHFs see Appendix C. A hash function
Th is commonly considered a good function if there are no attacks known for any security property
that perform better against Th than a generic attack against a random function. First we discuss
the current situation which is summarized in Table 1.
```

**CITED** [§8.1, PDF p. 23, Collections](https://eprint.iacr.org/2022/346.pdf#page=23)

```text
ePrint 2022-346, PDF page 23
For all notions we conjecture that the bounds are exactly the same for the case of collections. The
reason is that for a random tweakable function, every tweak is related to an independent random
function. Hence, giving access to those does not give any information about the targets to the
adversary.
```

**CITED** [§8.1, PDF p. 23, Proofs](https://eprint.iacr.org/2022/346.pdf#page=23)

```text
ePrint 2022-346, PDF page 23
In the following subsections we
give proofs for the SM-TCR and SM-UD properties.
```

**CITED** [§8.2, PDF p. 24, Use of average search](https://eprint.iacr.org/2022/346.pdf#page=24)

```text
ePrint 2022-346, PDF page 24
Avg − Searchλ will be used to prove SM-TCR in Appendix E and SM-UD will be bounded by
AdvqS0 ,S1 (A).
```

**CITED** [§9, PDF p. 25, Start of the next section](https://eprint.iacr.org/2022/346.pdf#page=25)

```text
ePrint 2022-346, PDF page 25
9     Constructions of tweakable hash functions
In the Section 8 we saw bounds for the security of random THFs for the different security properties.
```

**CITED** [References, PDF p. 29, Citation in Table 1](https://eprint.iacr.org/2022/346.pdf#page=29)

```text
ePrint 2022-346, PDF page 29
BHK+ 19. Daniel J. Bernstein, Andreas Hülsing, Stefan Kölbl, Ruben Niederhagen, Joost Rijneveld, and
         Peter Schwabe. The SPHINCS+ signature framework.
```

## ITSR

The formal proof gives the game, the oracle interface and the mapping for the forest of random subsets (FORS).

**CITED** Barbosa et al., [ePrint 2024/910](https://eprint.iacr.org/2024/910.pdf).

**CITED** [Abstract, PDF p. 1, Relation to the earlier proof](https://eprint.iacr.org/2024/910.pdf#page=1)

```text
ePrint 2024-910, PDF page 1
To this end, we reconstruct the
        tight security proof presented by Hülsing and Kudinov (in 2022) in a
        modular way.
```

**CITED** [§2, PDF p. 4](https://eprint.iacr.org/2024/910.pdf#page=4)

```text
ePrint 2024-910, PDF page 4
A Keyed Hash Function (KHF) is a function KHF : K×M → Y where key space K, message
space M, and digest space Y respectively denote sets of keys, messages, and
digests.
```

**CITED** [§2, PDF p. 4](https://eprint.iacr.org/2024/910.pdf#page=4)

```text
ePrint 2024-910, PDF page 4
For KHFs, we consider the Interleaved Target Subset Resilience (ITSR) and
Pseudo-Random Function family (PRF) properties.
```

**CITED** [§2, PDF p. 5, Figures 1 and 2](https://eprint.iacr.org/2024/910.pdf#page=5)

```text
ePrint 2024-910, PDF page 5
                                                          OITSR
                                                          vars T
GameITSR
    A,KHF,MAP                                             Init()
 1:   OITSRKHF .Init()                                     1:      T←[]
 2:   (k, x) ← AOITSR.Query .Find()                       Query(x)
 3:   return IBMAP
               KHF (k, x, OITSRKHF .T)                     1:      k ←$ U(K)
                                                           2:      T ← T || (k, x)
                                                           3:      return k
```

**CITED** [§2, PDF p. 5, Predicate and advantage](https://eprint.iacr.org/2024/910.pdf#page=5)

```text
ePrint 2024-910, PDF page 5
                                                      S|T|−1
  KHF (k, x, T) = (k, x) ̸∈ T ∧ MAP(KHF(k, x)) ∈
IBMAP                                                   i=0        MAP(KHF(T[i][0], T[i][1]))

Then, the advantage of any adversary A against ITSR is defined as given below.
                                      h                   i
                 AdvITSR                    ITSR
                     KHF,MAP (A) = Pr GameA,KHF,MAP = 1
```

**CITED** [§4, PDF p. 15, The image under CM](https://eprint.iacr.org/2024/910.pdf#page=15)

```text
ePrint 2024-910, PDF page 15
S = {(i, j, toint(mc [j · a : (j + 1) · a])) | 0 ≤ j < k}. Intuitively, a tuple
(x, y, z) from this set can be interpreted as an index pointing to the z-th leaf
of the y-th Merkle tree in the x-th FORS$ instance.
```

## The M-FORS reduction

The multi-instance version of FORS uses message keys in the signing simulation.
The two theorems locate the covered case among the other forgery events.

**CITED** [§2, PDF p. 6, Hash properties](https://eprint.iacr.org/2024/910.pdf#page=6)

```text
ePrint 2024-910, PDF page 6
For THFs, the properties we are concerned with in this work are the Single-
function, Multi-target, Distinct-Tweak variants of Target-Collision Resistance
(SM-DT-TCR), Decisional Second-Preimage Resistance (SM-DT-DSPR), and
Opening-Preimage Resistance (SM-DT-OpenPRE). Additionally, we consider an
extension of SM-DT-TCR, denoted by SM-DT-TCR-C, that takes the relevant
THF collection into account.
```

**CITED** [§4, PDF p. 11](https://eprint.iacr.org/2024/910.pdf#page=11)

```text
ePrint 2024-910, PDF page 11
In fact, it turns out that considering a multi-instance variant of FORS$ , M-FORS$
, is convenient for the proof as SPHINCS+ and the ITSR property (inherently)
consider multiple instances of FORS$ .
```

**CITED** [§4, PDF p. 12](https://eprint.iacr.org/2024/910.pdf#page=12)

```text
ePrint 2024-910, PDF page 12
Moreover, it uses a random function MKG$ to generate a fresh indexing key for each
message compression.
```

**CITED** [§4, PDF p. 14, Listing 3](https://eprint.iacr.org/2024/910.pdf#page=14)

```text
ePrint 2024-910, PDF page 14
 8: proc M-FORS$ .Sign(sk := (skMF, ps, ad), m)
 9:    mk ← MKG$ (m)
10:    mc , i ← MCO(mk, m)
11:    ad.xtri, ad.kpi ← ⌊i/l′ ⌋, i mod l′
12:    sigF ← FORS$ .Sign((skMF[i], ps, ad), mc )
13:    return mk, sigF
```

**CITED** [§4, PDF p. 15, Theorem 1, quantifiers](https://eprint.iacr.org/2024/910.pdf#page=15)

```text
ePrint 2024-910, PDF page 15
Theorem 1 (EUF-CMA for M-FORS$ ). For any adversary A, there exist adversaries B0
, B1 , B2 , and B3
```

**CITED** [§4, PDF p. 15, Theorem 1 on EUF-CMA for M-FORS](https://eprint.iacr.org/2024/910.pdf#page=15)

```text
ePrint 2024-910, PDF page 15
                                      SM-DT-OpenPRE
AdvEUF-CMA          ITSR
   M-FORS$ (A) ≤ AdvMCO,CM (B0 ) + AdvF,tf          (B1 )
                                        + AdvSM-DT-TCR-C
                                             TRH,THFC,ttrh (B2 )

                                        + AdvSM-DT-TCR-C
                                             TRCO,THFC,ttrco (B3 )
```

**CITED** [§4, PDF p. 17, The reduction for the covered case](https://eprint.iacr.org/2024/910.pdf#page=17)

```text
ePrint 2024-910, PDF page 17
we construct a reduction adversary RA playing in GameITSR A,MCO,CM that
straightforwardly simulates an execution of GameEUF-CMA A,M-FORS $ but, instead of
sampling, uses OITSR to obtain message keys for the compression of messages
contained in queries by A.
```

**CITED** [§4, PDF p. 16, Matching leaf](https://eprint.iacr.org/2024/910.pdf#page=16)

```text
ePrint 2024-910, PDF page 16
In this case, skele′ is a preimage of lf under F and, hence, can be used to break
SM-DT-OpenPRE (for F).
```

**CITED** [§4, PDF p. 16, Matching root](https://eprint.iacr.org/2024/910.pdf#page=16)

```text
ePrint 2024-910, PDF page 16
These inputs form a collision for TRH and, thus, can be used to break SM-DT-TCR-C
(for TRH).
```

**CITED** [§4, PDF p. 17, Root compression](https://eprint.iacr.org/2024/910.pdf#page=17)

```text
ePrint 2024-910, PDF page 17
Merkle tree roots used to compute pkF′ and pkF form a collision for TRCO and can
be used to break SM-DT-TCR-C (for TRCO).
```

**CITED** [§4, PDF p. 17, Output of the reduction](https://eprint.iacr.org/2024/910.pdf#page=17)

```text
ePrint 2024-910, PDF page 17
Upon receiving the forgery from A, RA directly ex-
tracts
   ␂ ⊤and returns     (mk′ , m′ ), winning its own game. As a result, we can bound
Pr GA ∧ EM by AdvITSR                  A
               ␃
                        MCO,CM (R ).
```

**CITED** [§5, PDF p. 23, Hypertree security](https://eprint.iacr.org/2024/910.pdf#page=23)

```text
ePrint 2024-910, PDF page 23
Here, “non-adaptive” refers to the fact that the selection of messages for which
the adversary receives signatures must happen at once; “generic” refers to the
fact that this selection happens without knowledge of the considered public key.
```

**CITED** [§6, PDF p. 28, Theorem 4, quantifiers](https://eprint.iacr.org/2024/910.pdf#page=28)

```text
ePrint 2024-910, PDF page 28
Theorem 4 (EUF-CMA for SPHINCS+ ). For any adversary A, there exist adversaries B0
, B1 , B2 , and B3
```

**CITED** [§6, PDF p. 28, Theorem 4 on EUF-CMA for SPHINCS+](https://eprint.iacr.org/2024/910.pdf#page=28)

```text
ePrint 2024-910, PDF page 28
AdvEUF-CMA           PRF            PRF            EUF-CMA
   SPHINCS+ (A) ≤ AdvSKG (B0 ) + AdvMKG (B1 ) + AdvM-FORS$ (B2 )

                                   + AdvEUF-NAGCMA
                                        FL-SL-XMSSMT$ ,THFC (B3 )
```

**CITED** [§6, PDF p. 28](https://eprint.iacr.org/2024/910.pdf#page=28)

```text
ePrint 2024-910, PDF page 28
the transition from the former to the
latter basically comes down to replacing SKG and MKG by actual random func-
tions with the appropriate domain and range
```

**CITED** [§6, PDF p. 29, The two branches](https://eprint.iacr.org/2024/910.pdf#page=29)

```text
ePrint 2024-910, PDF page 29
Otherwise, by definition, (mk′ , sigF′ ) is a valid M-FORS$ signature on
m′ , where m′ is fresh. Indeed, the former case allows for the extraction of an
EUF-NAGCMA forgery for FL-SL-XMSSMT$ ; the latter case allows for the ex-
traction of an EUF-CMA forgery for M-FORS$ . In the imminent, EX and RA X
denote the event and reduction adversary for the former case; RA M denotes the
reduction adversary for the latter case (¬EX suffices to capture the latter case).
```

## Global pruning

A single budget covers the outer paths and all selected subsets. The paper bounds
coverage by discarding the target budget test.

**CITED** Ren, Zhang and Yu, [ePrint 2026/1328](https://eprint.iacr.org/2026/1328.pdf).

**CITED** [§1.1, PDF p. 3, The budget](https://eprint.iacr.org/2026/1328.pdf#page=3)

```text
ePrint 2026-1328, PDF page 3
BPORS+FP also uses a global size forced-pruning threshold. In PORS+FP,
the signer repeatedly hashes the message digest with a counter until the se-
lected PORS subset has Octopus authentication size below a fixed threshold; in
BPORS+FP, the signer repeats the encoding hash until the total authentication-
node count across all selected children, plus the KB outer authentication nodes,
is at most mmax .
```

**CITED** [§3.1, PDF p. 9, Subset openings](https://eprint.iacr.org/2026/1328.pdf#page=9)

```text
ePrint 2026-1328, PDF page 9
PORS [3,4] keeps a single Merkle tree but changes the encoding space. Instead
of mapping     the digest to a length-k sequence, it maps the digest to a subset
I ∈ [t]
         ␁
       k   . Thus each signature reveals k distinct leaf secrets.
```

**CITED** [§2.3, PDF p. 7](https://eprint.iacr.org/2026/1328.pdf#page=7)

```text
ePrint 2026-1328, PDF page 7
For an input X, write Haddr (X) = (j, u). The address j ∈ [2h ] selects one bottom
few-time public key. The value u ∈ U is the few-time input signed under that
selected key. When the bottom address is fixed, we suppress j and write H2 : {0,
1}∗ → U .
```

**CITED** [§2.4, PDF p. 7, Definition 1](https://eprint.iacr.org/2026/1328.pdf#page=7)

```text
ePrint 2026-1328, PDF page 7
Definition 1 (Concrete security). A signature scheme has b-bit security for qS
signatures if every probabilistic polynomial-time adversary making at most qS
signing queries and a total of qH hash queries forges with probability at most (qH
+ 1)2−b .
```

**CITED** [§2.4, PDF p. 8](https://eprint.iacr.org/2026/1328.pdf#page=8)

```text
ePrint 2026-1328, PDF page 8
The distribution of Iq includes any conditioning introduced by the acceptance
predicate. A fresh encoding J ← U is covered if Acc(J) holds and Leaf(J) ⊆ Iq .
```

**CITED** [§2.4, PDF p. 8, Address average](https://eprint.iacr.org/2026/1328.pdf#page=8)

```text
ePrint 2026-1328, PDF page 8
pSPX (Q, h) := Eq0 ←Bin(Q,2−h ) pFTS (q0 ) .
```

**CITED** [§2.4, PDF p. 8, Contribution per query budget](https://eprint.iacr.org/2026/1328.pdf#page=8)

```text
ePrint 2026-1328, PDF page 8
The quantity pSPX (Q, h) is the cover term seen by one adversarial query to the
addressed hash Haddr . The few-time contribution to the full forgery bound is
qHaddr · pSPX (Q, h), and the security bit is b = − log pSPX (Q, h).
```

**CITED** [§3.3, PDF p. 10](https://eprint.iacr.org/2026/1328.pdf#page=10)

```text
ePrint 2026-1328, PDF page 10
Each selected child key opens k leaves. The parameter mmax is the global
authentication-node budget. It counts the KB outer authentication nodes and all
child Octopus authentication nodes across the K selected children.
```

**CITED** [§3.3, PDF p. 11, Verification](https://eprint.iacr.org/2026/1328.pdf#page=11)

```text
ePrint 2026-1328, PDF page 11
Verification recomputes the same bucket labels and child subsets from the di-
gest and counter. It first checks that the candidate satisfies the global threshold.
```

**CITED** [§3.3, PDF p. 12, Algorithm 2](https://eprint.iacr.org/2026/1328.pdf#page=12)

```text
ePrint 2026-1328, PDF page 12
1: ctr ← −1.
2: repeat
3:     ctr ← ctr + 1.
4:     Parse H2 (M ′ ∥ctr) as ((j0 , I0 ), . . . , (jK−1 , IK−1 )).
5:     for c ∈ [K] do
6:         Ac ← Oct(Ic ).
7:     end for
8:     Atot ← KB + K−1
                      P
                         c=0 |Ac |.
9: until Atot ≤ mmax
```

**CITED** [§4.2, PDF p. 14](https://eprint.iacr.org/2026/1328.pdf#page=14)

```text
ePrint 2026-1328, PDF page 14
Let Cover(X) be the event that all child
secrets required by X have already appeared in the previous q0 signatures. For
one fresh encoding query,
         pBPORS+FP
          FTS      (q0 ) := Pr [Acc(X) ∧ Cover(X)] ≤ Pr [Cover(X)].
                                 X←Ω                                   X←Ω
```

**CITED** [§4.2, PDF p. 14, Matching buckets](https://eprint.iacr.org/2026/1328.pdf#page=14)

```text
ePrint 2026-1328, PDF page 14
The acceptance predicate depends on the child subsets but not on the bucket
labels. Therefore the number of previous signatures hitting the target bucket is R
| q0 ∼ Bin(q0 , 2−B ).
```

**CITED** [§4.2, PDF p. 14, Coordinate bound](https://eprint.iacr.org/2026/1328.pdf#page=14)

```text
ePrint 2026-1328, PDF page 14
If R = r, then at most kr child
                             ␁ leaves have been revealed in the target child key.
A fresh child subset J ← [t]
                           k is covered with probability at most

                                            min{kr,t}
                                                      ␁
                                                          k␁
                                 αPORS (r; k, t) :=       t        ,
                                                          k
         a
             ␁
where    k       = 0 for a < k. Define the one-coordinate bucket-thinned child term
                    βPORS (q0 ; B, k, t) := ER←Bin(q0 ,2−B ) [αPORS (R; k, t)].
```

**CITED** [§4.2, PDF p. 15, Theorem 1](https://eprint.iacr.org/2026/1328.pdf#page=15)

```text
ePrint 2026-1328, PDF page 15
Theorem 1 (BPORS+FP cover bound). After q0 accepted signatures under
one fixed BPORS+FP public key,

                      pBPORS+FP
                       FTS      (q0 ) ≤ βPORS (q0 ; B, k, t)K .

If BPORS+FP is used at the bottom of a SPHINCS+ -style hypertree with global
signing quota Q and hypertree height h, then

            pBPORS+FP (Q, h) ≤ Eq0 ←Bin(Q,2−h ) βPORS (q0 ; B, k, t)K .
```

**CITED** [§4.2, PDF p. 15](https://eprint.iacr.org/2026/1328.pdf#page=15)

```text
ePrint 2026-1328, PDF page 15
Conditioned on R = r, at most kr child leaves have been revealed in the target
child key, so a fresh k-subset is covered with probability at most αPORS (r; k,
t). Averaging over R gives βPORS (q0 ; B, k, t) for one coordinate.
```

## Blockwise pruning

The depth of an earlier chain opening determines what it supplies. Only the exact
block calculation below retains the acceptance event throughout.

**CITED** Wang et al., [ePrint 2026/2374](https://eprint.iacr.org/2026/2374.pdf).

**CITED** [§1.1, PDF p. 3, Chain openings](https://eprint.iacr.org/2026/2374.pdf#page=3)

```text
ePrint 2026-2374, PDF page 3
We introduce BPORS-C+BFP, which extends BPORS+FP [19] with hash-chain
openings and blockwise forced pruning (BFP). Within each child key, a short
hash chain replaces each leaf secret, and its endpoint is authenticated by the
child Merkle tree, as illustrated in Figure 1. Following the constant-sum encoding
approach of [22], we sample the opening depths uniformly subject to a fixed-sum
constraint.
```

**CITED** [§3.2, PDF p. 10](https://eprint.iacr.org/2026/2374.pdf#page=10)

```text
ePrint 2026-2374, PDF page 10
In coordinate a, the label ja ∈ [B] selects a bucket, Sa ∈ [t] (︁ )︁ k selects k
chains in its PORS tree, and ea ∈ Lk,c,E specifies their opening depths, where 1 ≤
k ≤ t and 0 ≤ E ≤ kc.
```

**CITED** [§3.2, PDF p. 11, Equation (5)](https://eprint.iacr.org/2026/2374.pdf#page=11)

```text
ePrint 2026-2374, PDF page 11
Let G1 , . . . , Gg partition
[K] into nonempty blocks, let si = |Gi |, and assign each block a public budget
Li . A candidate is accepted exactly when every block meets its budget:

                            ∑︂                                 g
                                                              ⋀︂
          Acci (y)   ⇐⇒            m(Sa ) ≤ Li ,   Acc(y) =         Acci (y).   (5)
                            a∈Gi                              i=1
```

**CITED** [§3.3, PDF p. 12](https://eprint.iacr.org/2026/2374.pdf#page=12)

```text
ePrint 2026-2374, PDF page 12
Verification does not require the supplied counter to be the first one that passes
the budget test.
```

**CITED** [§3.5, PDF p. 15](https://eprint.iacr.org/2026/2374.pdf#page=15)

```text
ePrint 2026-2374, PDF page 15
This digest remains fixed throughout the counter search. For z = 0, . . . , R − 1,
the signer computes

                       (Iz , Yz ) = Haddr (M ′ ∥ z) ∈ [2h ] × Ω

and stops at the first z for which Acc(Yz ) holds. If no candidate passes pruning,
signing returns ⊥.
```

**CITED** [§4.1, PDF p. 16](https://eprint.iacr.org/2026/2374.pdf#page=16)

```text
ePrint 2026-2374, PDF page 16
Conditional on returning an encoding, rejection sampling from independent uniform
candidates produces an encoding distributed according to Dacc . The pruning tests
depend only on the supports, so the bucket indices and depth tuples remain
mutually independent and uniformly distributed, even conditioned on the accepted
supports.
```

**CITED** [§4.1, PDF p. 16, Equation (10)](https://eprint.iacr.org/2026/2374.pdf#page=16)

```text
ePrint 2026-2374, PDF page 16
Let H = (X1 , . . . , Xq ) consist of q independent encodings sampled from Dacc ,
representing the previous accepted signatures. Let the target encoding Y be
sampled independently from Draw . We define Γq := Pr[Acc(Y ) ∧ Cov(H; Y )]. (10)
```

**CITED** [§4.2, PDF p. 16](https://eprint.iacr.org/2026/2374.pdf#page=16)

```text
ePrint 2026-2374, PDF page 16
An opening at depth d reveals the chain value at position c − d. From this value,
the adversary can compute every opening on the same chain with depth less than d
by forward hashing.
```

**CITED** [§4.2, PDF p. 17, Equation (12)](https://eprint.iacr.org/2026/2374.pdf#page=17)

```text
ePrint 2026-2374, PDF page 17
Cov(h; y) ⇐⇒ e′ℓ ≤ Dh (u′ℓ ) for every 1 ≤ ℓ ≤ k. (12) Coverage alone does not
require the target to satisfy the authentication budgets.
```

**CITED** [§4.3, PDF p. 19, Equation (18)](https://eprint.iacr.org/2026/2374.pdf#page=19)

```text
ePrint 2026-2374, PDF page 19
Thus, the number r of signatures selecting bucket ja in coordinate a
follows Bin(q, 1/B). Applying the coverage bound for the associated child key
from Theorem 1 and averaging over r gives the coordinate coverage bound
                              q (︃ )︃
                             ∑︂   q
                    βC (q) =         B −r (1 − B −1 )q−r αC (r).              (18)
                             r=0
                                  r
```

**CITED** [§4.3, PDF p. 20, Equation (19)](https://eprint.iacr.org/2026/2374.pdf#page=20)

```text
ePrint 2026-2374, PDF page 20
Γq ≤ praw (q) ≤ βC (q)K . (19) The bound accounts for the constraints on opening
depths but ignores overlap among historical supports.
```

**CITED** [§4.4, PDF p. 21, Equation (20)](https://eprint.iacr.org/2026/2374.pdf#page=21)

```text
ePrint 2026-2374, PDF page 21
Let Draw be uniform on Ωs , and let Dacc be uniform on the encodings satisfying
the block budget. For q independent historical encodings H = (X1 , . . . , Xq )
             (s,L)                                            (s)
drawn from Dacc and an independent target Y drawn from Draw , define

                         γs,L (q) = Pr[Acc(Y ) ∧ Cov(H; Y )].                        (20)
```

**CITED** [§4.4, PDF p. 21, Equation (21)](https://eprint.iacr.org/2026/2374.pdf#page=21)

```text
ePrint 2026-2374, PDF page 21
A historical encoding supplies a requirement (a, ja , u, d) if, in coordinate a, it
selects bucket ja and opens chain u at depth at least d. For each ξ ∈ U ∗ (y), let
Eξ be the event that none of the q historical encodings supplies ξ. Coverage fails
exactly when at least one such event occurs, so
                                              ⎡          ⎤
                                                 ⋃︂
                      Pr[Cov(H; y)] = 1 − Pr⎣         Eξ ⎦ .                  (21)
                                                          ξ∈U ∗ (y)
```

**CITED** [§4.4, PDF p. 26, Equation (32)](https://eprint.iacr.org/2026/2374.pdf#page=26)

```text
ePrint 2026-2374, PDF page 26
Combining pruning blocks. Raw encodings are independent across blocks. Since
each pruning test depends only on its own block, conditioning on acceptance
preserves this independence. For q independent accepted historical encodings and
an independent raw target, the probability that the target passes pruning and is
covered is
                                      g
                                     ∏︂
                               Γq =     γsi ,Li (q).                         (32)
                                         i=1
```

**CITED** [§4.5, PDF p. 26](https://eprint.iacr.org/2026/2374.pdf#page=26)

```text
ePrint 2026-2374, PDF page 26
For the coverage calculation, we consider Q signing operations with fresh,
distinct inputs to Haddr and condition on every operation returning a signature.
```

**CITED** [§4.5, PDF p. 26, Equation (33)](https://eprint.iacr.org/2026/2374.pdf#page=26)

```text
ePrint 2026-2374, PDF page 26
A fresh encoding query selects a
uniform bottom address and an independent raw FTS encoding. Its probability
of passing pruning and being covered by the history at that address is
                                 Q (︃ )︃
                                ∑︂   Q −hq
                            h
                     γ(Q, 2 ) =         2  (1 − 2−h )Q−q Γq ,                        (33)
                                q=0
                                     q
```

**CITED** [§4.5, PDF p. 26](https://eprint.iacr.org/2026/2374.pdf#page=26)

```text
ePrint 2026-2374, PDF page 26
Counter exhaustion is bounded separately by Q(1−τg )R over Q signing operations.
```

**CITED** [§4.5, PDF p. 27](https://eprint.iacr.org/2026/2374.pdf#page=27)

```text
ePrint 2026-2374, PDF page 27
The PRF distinguishing advantage and the probabilities of recovering undisclosed
chain values or breaking Merkle authentication are separate primitive-security
contributions to a complete security bound. These contributions are outside the
coverage term analyzed here.
```

## Guarded sharing

The graph rule permits a computation to use inputs from different signatures.
The encoder theorem counts target acceptance once.

**CITED** Ren and Yu, [ePrint 2026/2502](https://eprint.iacr.org/2026/2502.pdf).

**CITED** [§1, PDF p. 3, Components](https://eprint.iacr.org/2026/2502.pdf#page=3)

```text
ePrint 2026-2502, PDF page 3
Our main construction, BGS-CC, combines bucket thinning (B),
guarded sharing (GS), chain encoding (the first C), and compression through
rejection sampling following FORS+C (the second C) [16].
```

**CITED** [§2.3, PDF p. 6, Equation (1)](https://eprint.iacr.org/2026/2502.pdf#page=6)

```text
ePrint 2026-2502, PDF page 6
For one bottom key, take a history H = (X1 , . . . , Xq ) of independent Xi ← Dacc
and an independent target Y ← Draw . Write Cov(H; Y ) when all openings required
by Y can be computed from the historical disclosures and public values using the
allowed forward hash operations. The coverage probability is Γq = Pr[Acc(Y ) ∧
Cov(H; Y )]. (1) Repeated historical encodings are allowed. The target’s
acceptance is part of this probability; the target is not sampled from Dacc .
```

**CITED** [§2.3, PDF p. 6](https://eprint.iacr.org/2026/2502.pdf#page=6)

```text
ePrint 2026-2502, PDF page 6
Under the independent uniform bottom-address model, acceptance must leave the
address uniform and independent of the accepted FTS encoding. The number of
histories at an independent target address is then Nh ∼ Bin(Q, 2−h ), and the
workload coverage is ρ = E[ΓNh ].
```

**CITED** [§2.3, PDF p. 6](https://eprint.iacr.org/2026/2502.pdf#page=6)

```text
ePrint 2026-2502, PDF page 6
The reduction must handle every signature accepted by the verifier, including
those the honest signer would not produce [12].
```

**CITED** [§2.4, PDF p. 7](https://eprint.iacr.org/2026/2502.pdf#page=7)

```text
ePrint 2026-2502, PDF page 7
For a known set A ⊆ V , its forward closure ClG (A) consists of A and ev-
ery value obtained by repeatedly evaluating an operation whose inputs are all
available. This rule neither creates secret sources nor inverts hashes.
```

**CITED** [§3.5, PDF p. 12](https://eprint.iacr.org/2026/2502.pdf#page=12)

```text
ePrint 2026-2502, PDF page 12
In the ideal forward-computation DAG, the selected private guard is therefore
available only after a history has selected its exact layer, owner and slot. Such
a history also supplies the authentication of that slot within its owner. Sharing
a root does not create the guard capability at another owner.
```

**CITED** [§3.6, PDF p. 13](https://eprint.iacr.org/2026/2502.pdf#page=13)

```text
ePrint 2026-2502, PDF page 13
The encoding space has size Otr and can be sampled without rejection because O and
t are powers of two.
```

**CITED** [§4.2, PDF p. 14](https://eprint.iacr.org/2026/2502.pdf#page=14)

```text
ePrint 2026-2502, PDF page 14
For the sibling, the encoding chooses a depth 0 ≤ ed ≤ cd : the signature supplies
the value at position cd −ed , leaving ed hashes to reach the endpoint. Both
endpoints are then hashed together. A guard opening similarly leaves eL steps
before the guard is used in its leaf.
```

**CITED** [§4.3, PDF p. 15](https://eprint.iacr.org/2026/2502.pdf#page=15)

```text
ePrint 2026-2502, PDF page 15
A candidate encoding independently chooses one child bucket and one route/code
sequence in every coordinate
```

**CITED** [§4.4, PDF p. 16, Equation (13)](https://eprint.iacr.org/2026/2502.pdf#page=16)

```text
ePrint 2026-2502, PDF page 16
Let ℓ = ⌈log2 U ⌉. The public context ctx contains the suite identifier, param-
eters and public seed. Given a pre-address message representative M ∈ {0, 1}∗
and counter κ, the encoder produces

              Wα = Henc (ctx, M, κ, α) ∈ {0, 1}8n ,       α = 0, 1, . . . .

Tuple encodings are unambiguous, and integer fields use the suite’s fixed-width
big-endian encoding. In the coverage experiment, outputs at distinct encoder
inputs are independent uniform blocks. Parse W0 ∥W1 ∥ · · · as a 32-bit rejection-
sampling value y, an h-bit bottom address I, and an ℓ-bit rank z; ignore any
remaining bits. Accept precisely when

                      y < ∆,       z < U,      1 ≤ ∆ ≤ 232 .                   (13)
```

**CITED** [§4.4, PDF p. 16](https://eprint.iacr.org/2026/2502.pdf#page=16)

```text
ePrint 2026-2502, PDF page 16
The signer tries successive counter values until both tests pass; the verifier
checks only the supplied counter.
```

**CITED** [§4.4, PDF p. 16, One trial](https://eprint.iacr.org/2026/2502.pdf#page=16)

```text
ePrint 2026-2502, PDF page 16
p = ∆/232 , η = U/2ℓ , τ = pη
```

**CITED** [§4.4, PDF p. 16](https://eprint.iacr.org/2026/2502.pdf#page=16)

```text
ePrint 2026-2502, PDF page 16
Conditional on acceptance, I is uniform and independent of the uniform rank
z ∈ [U ]. Canonical mixed-radix unranking of (12), with lexicographic unrank-
ing of (11), gives the independently uniform coordinates.
```

**CITED** [§4.5, PDF p. 17](https://eprint.iacr.org/2026/2502.pdf#page=17)

```text
ePrint 2026-2502, PDF page 17
Thus every encoding has the same signature length, leaving no shorter candidates
for proof-size pruning to select. We therefore omit forced pruning.
```

**CITED** [§5.2, PDF p. 20, Equation (20)](https://eprint.iacr.org/2026/2502.pdf#page=20)

```text
ePrint 2026-2502, PDF page 20
Pr[at least one signing failure] ≤ Q(1 − τ )R . (20) We assess this probability
separately from the coverage requirement.
```

**CITED** [§5.3, PDF p. 20, Opening requirements](https://eprint.iacr.org/2026/2502.pdf#page=20)

```text
ePrint 2026-2502, PDF page 20
We use the coverage experiment of Section 2.3 with the DAG computability rule
of Section 2.4, pooling all transmitted values before closure. Histories follow the
accepted law, and the independent target follows the raw law. The new steps are
to account for the guard and internal-edge openings and to preserve dependence
along a route.
```

**CITED** [§5.3, PDF p. 22, Corollary 1, assumptions for equation (28)](https://eprint.iacr.org/2026/2502.pdf#page=22)

```text
ePrint 2026-2502, PDF page 22
Corollary 1 (Bucket thinning of GS-C). For BGS-CC with the sampler of Section 4.4,
independent accepted histories, and an independent raw target in the forward-DAG
experiment,
```

**CITED** [§5.3, PDF p. 23](https://eprint.iacr.org/2026/2502.pdf#page=23)

```text
ePrint 2026-2502, PDF page 23
Proof. Conditioned on acceptance, the sampler is uniform on the product space in
(12). At a fixed bottom-key count q, each coordinate therefore has Bin(q, 1/B)
matching-bucket histories, and its coverage probability is DB (q). Coordinate
independence gives DB (q)K . The raw target passes both rejection-sampling tests
with probability τ ; conditioned on passing, it has the same uniform product law.
Multiplying by τ and averaging over q ∼ Bin(Q, 2−h ) proves the claim.
```

**CITED** [§5.3, PDF p. 23, Order of operations](https://eprint.iacr.org/2026/2502.pdf#page=23)

```text
ePrint 2026-2502, PDF page 23
The power is taken before averaging over the common history count, and target
acceptance is counted once.
```
