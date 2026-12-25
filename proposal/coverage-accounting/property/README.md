# What must the message hash guarantee after selection?

What must a security proof count when a signer tries several message digests
before choosing one? Each digest selects a few-time key and asks for certain
values, called openings, under that key. If earlier signatures already supply
every opening a fresh target needs, a valid signature may use only known values.

Prefix sharing and forced pruning change signing in the same way. The signer keeps the
first trial that passes a test. One test reads the address and requires a shared prefix.
The other reads the few-time encoding and limits the size of its authentication data.
A target still starts as a raw digest. It must pass the verifier's test and all its
openings must be available.

Two parameters describe this change to the message-hash game. A selector generates
the signing history. A rule decides which targets pass and what that history supplies.
Suppose signing finishes first and the output must use an input untouched before
search. Then $q$ classical queries and a final guess succeed with probability at
most $(q+1)$ times the mean coverage probability of one raw digest. Interleaving
needs extra independence. The quantum estimate for the original subset property
remains conjectural.

## The original subset test

A digest determines both the few-time key used at the bottom of a signature tree
and the openings requested from that key. Keeping the address in every opening
prevents a disclosure at one key from counting at another.

**CITED** [Hülsing and Kudinov, *Recovering the tight security proof of SPHINCS+*,
2022/346, Appendix A, Definition 11, PDF p. 30](QUOTES.md#the-itsr-definition)
define **interleaved target subset resilience** (ITSR). For the forest of random
subsets (FORS), an $h$-bit address $I$ selects an instance.
Each of its $k$ trees has $t=2^a$ leaves, so an $a$-bit field specifies a leaf
([§7.1, PDF p. 19](QUOTES.md#the-itsr-definition)).

Write $H$ for the keyed hash, $u$ for a key in the key space $\mathcal K$ and $x$
for a message. The digest map $`\mathrm{MAP}_{h,k,t}`$ produces a set of triples,
one per tree, giving the address, tree number and leaf number. Write
$`G=\mathrm{MAP}_{h,k,t}\circ H`$. Definition 11 says that the oracle $O$ samples
a key for each message queried by adversary $A$. On our reading, a repeated
message gets a fresh, independent uniform draw. The paper writes $M_i$ for the
queried $\alpha$-bit message and $K_i$ for the draw.

```text
ePrint 2022-346, PDF page 30
Let O(·) be an oracle which on input of an α-bit message Mi samples a key Ki ←$ K
and returns G(Ki , Mi ). The adversary A is allowed to query the oracle with messages of its choice.
```

Let $\mathcal T$ list the $p$ sampled pairs $(u_i,x_i)$ in order. We use the
paper's $p$ from the caption of Table 1 for the signing query count called $q$
in Definition 11. Elsewhere in this repository, $N$ counts signatures and
$p=2^{-h}$ is the probability that a uniform address matches a fixed target.
We write $u$ consistently for the output key ($R$ in the output pair and $K$
in the test). Success is the event that the output $(u,x)$ satisfies

$$
(u,x)\notin\mathcal T
\quad\land\quad
G(u,x)\subseteq\bigcup_{i=1}^{p}G(u_i,x_i).
$$

A new message suffices for pair freshness. Even on a previously queried message,
a key never sampled for that message gives a fresh pair.

**CITED** [Barbosa et al., 2024/910, abstract, PDF p. 1, and §2, Figures 1–2,
PDF pp. 4–5](QUOTES.md#itsr) give the same property in game form in their formal
reconstruction of the proof. Their keyed hash function
$\mathrm{KHF}:\mathcal K\times\mathcal M\to\mathcal Y$ uses a message space
$\mathcal M$ and digest space $\mathcal Y$. They allow a general set map
$\mathrm{MAP}$ on digests. Here is the game with $H=\mathrm{KHF}$ and
$G=\mathrm{MAP}\circ H$. We use $u$ for their key $k$ to keep $k$ for the
tree count. The advantage of $A$ is the probability that the game returns true.

```
ITSR(A)                                Query(x)
    T ← []                                 u ← uniform key in 𝒦
    (u,x) ← A with access to Query         append (u,x) to T
    return (u,x) ∉ T and                   return u
           G(u,x) ⊆ ⋃ over (uᵢ,xᵢ) in T of G(uᵢ,xᵢ)
```

The predicate is read as inclusion, as Definition 11 states it and as the
[proof in §4, PDF p. 16](https://eprint.iacr.org/2024/910.pdf#page=16) uses it.
The oracle interfaces differ. Definition 11 says to return the mapped value.
Figure 2 returns only the key, from which the mapped value is publicly computable.
We use this latter interface for signing simulations. We do not assume equal
advantages for the two interfaces.

## Where selection changes the proof

The proof first removes pseudorandomness. It then needs a simulation of the
randomizers that actually appear in signatures. This second step depends on selection.

**CITED** [2022/346, §7.2, Theorem 3, PDF p. 20](QUOTES.md#game-hops) gives the
following three inequalities. Write $S_j$ for the success probability of adversary
$A$ in game $j$, starting with existential forgery under chosen-message attack in
game zero. A pseudorandom function (PRF) should be indistinguishable from a random
function. $\mathrm{InSec}$ is the maximum advantage or success probability for
the indicated property and time budget $\xi$ ([§2.1, PDF p. 4](QUOTES.md#game-hops)).
The paper uses $q_1$ for the secret-generation query budget and $q_s$ for the
number of signing queries, here $p$.

```math
\begin{aligned}
|S_0-S_1|&\le \mathrm{InSec}^{\mathrm{prf}}(\mathrm{PRF},\xi,q_1) &&\text{(4)}\\%
|S_1-S_2|&\le \mathrm{InSec}^{\mathrm{prf}}(\mathrm{PRF}_{\rm msg},\xi,q_s) &&\text{(5)}\\%
|S_2-S_3|&\le \mathrm{InSec}^{\mathrm{itsr}}(H_{\rm msg},\xi,q_s) &&\text{(6)}.
\end{aligned}
```

- **(4)** Random values replace the PRF outputs that supply the secret-key elements
  of the tweakable Winternitz one-time signature scheme (WOTS-TW) and FORS
  ([§3, PDF p. 7](QUOTES.md#game-hops)).
- **(5)** A random function replaces the signing oracle's message randomizer
  generator $`\mathrm{PRF}_{\rm msg}`$. The message hash $`H_{\rm msg}`$ takes the
  randomizer, the public seed and root, and the message to the digest and address
  ([§7.1, PDF p. 19](QUOTES.md#the-itsr-definition)).
- **(6)** The adversary now loses on a valid forgery whose FORS secrets have all
  appeared in earlier signatures under that same FORS key. This is the ITSR hop.

**DESIGN** For a signer that tries several randomizers, the switch in (5) must
cover every trial. At distinct generator inputs the trial randomizers are then
independent and uniform. Reusing an input repeats its value. The signer still keeps
the first trial whose digest passes. At (6) the simulation must reproduce this
selected law. A reduction must also count the trial calls in its PRF budget.

**CITED** The formal proof identifies the covered case by the positions requested
by the forgery. In
[2024/910, §4, Listing 3, PDF p. 14](QUOTES.md#the-m-fors-reduction),
message compression $\mathrm{MCO}(u,x)=(v,I)$ returns compressed bits $v$ and the
instance index. The paper's set map $\mathrm{CM}$ reads the bits of each slice
as an integer, using zero-based tree numbers and an exclusive right endpoint
([§4, PDF p. 15](QUOTES.md#itsr)).

```math
\mathrm{CM}(v,I)=
\{(I,j,\mathrm{toint}(v[ja:(j+1)a])):0\le j<k\}.
```

```text
ePrint 2024-910, PDF page 16
Alternatively stated, the set CM(m′c , i′ ) is contained in the union of the analogous
sets for the key/message pairs corresponding to the issued signature queries. As
m′ is fresh, it follows that the pair (mk′ , m′ ) can be used to break ITSR.
```

The symbols $m'_c,i',mk',m'$ in the quotation denote the forged compression,
index, key and message.

**CITED** [Theorem 1, §4, PDF pp. 15–18](QUOTES.md#the-m-fors-reduction)
concerns `M-FORS$`, the randomized multi-instance version of FORS. It bounds
the probability of forgery in the game for existential unforgeability under
chosen-message attack (EUF-CMA) by four advantages. Its first case is
$G_A^\top\land E_M$, where
$G_A^\top$ means a valid fresh forgery and $E_M$ means all selected secrets were
revealed. The reduction $R^A$ gets message keys from the ITSR oracle and returns
$(mk',m')$. The probability of this case is at most
$\mathrm{Adv}^{\mathrm{ITSR}}_{\mathrm{MCO},\mathrm{CM}}(R^A)$, its winning
probability ([§4, PDF pp. 16–17](QUOTES.md#the-m-fors-reduction)).

The other three terms cover a previously undisclosed opening that gives the same
leaf under the leaf hash $F$, a collision in tree hashing (TRH), and a collision
in tree-root compression (TRCO). The first uses opening-preimage resistance
(SM-DT-OpenPRE). The latter two use target-collision resistance with a hash collection
(SM-DT-TCR-C). Both are single-function, multi-target, distinct-tweak properties
([§2, PDF p. 6, and §4, PDF pp. 15–18](QUOTES.md#the-m-fors-reduction)).

**CITED** [Theorem 4, §6, PDF pp. 28–29](QUOTES.md#the-m-fors-reduction) first
replaces the secret-key generator (SKG) and message-key generator (MKG) by random
functions at the cost of their PRF terms. If the reconstructed FORS public key
changes (event $E_X$), the forgery goes to the hypertree. Its EUF-NAGCMA term
is the non-adaptive, generic chosen-message variant of unforgeability, with messages
chosen together before seeing the public key ([§5, PDF p. 23](QUOTES.md#the-m-fors-reduction)).
For an unchanged key ($\neg E_X$), the forgery goes to `M-FORS$` and Theorem 1.

**DESIGN** Containment and freshness imply a win whatever the distribution
of keys. Simulating the signing oracle requires matching that distribution.
The signer uses the random function `MKG$(x)`
([§4, PDF pp. 12, 14](QUOTES.md#the-m-fors-reduction)), while Figure 2 samples
on every call. On new messages they agree. To simulate a random function, ask
once per message and cache the key. Repeating a pair changes neither the union
nor pair freshness.

The [prose sketch of the simulation, §4, PDF p. 17](QUOTES.md#the-m-fors-reduction)
does not say how a repeated message is handled. The mechanized proof must
account for this case. We did not read the mechanized proof here.
A simulation for a selected signer must match its actual rule for repeats.

## A game with two parameters

The signing test controls what gets disclosed. The verification test controls
which targets can count. For example, the verifier may check a supplied counter
without checking whether an earlier counter would have passed.

**DESIGN** Fix the public parameters and the hash $H$ with finite raw digest space
$\mathcal Y$. Write $D(\mathcal T)$ for the ordered list of $H(u_i,x_i)$ in the
transcript. The game has exactly two parameters beyond this fixed setting.

1. The possibly randomized selector $\mathrm{Sel}^H(x,\mathcal T)$ supplies the
   message-hash key for this query or reports failure. It can consult the history
   and test private trial digests.
2. The coverage rule $(\mathrm{Acc},\mathrm{Cov})$ reads the public parameters and
   digests deterministically. $\mathrm{Acc}(y)$ checks the target encoding.
   $\mathrm{Cov}(D(\mathcal T),y)$ tests whether the addressed disclosures supply
   its requirements. Check acceptance first so an invalid rank is never decoded.

```
Game(A)                                 Query(x)
    T ← []                                  u ← Sel^H(x,T)
    (u,x) ← A with access to Query          if failure, end game with loss
    if (u,x) ∈ T, return false              append (u,x) to T
    y ← H(u,x)                              return u
    if not Acc(y), return false
    return Cov(D(T),y)
```

The advantage is the probability of returning true. Only selected pairs enter
the transcript. The adversary chooses its output key freely within the key space.
In a counter loop we model the fixed pre-address message representative as $x$,
the counter as $u$, and one complete encoder trial as one digest. A concrete
reduction must account for any finer access to the encoder.

**DESIGN** With uniform keys on every call, unconditional acceptance and
$\mathrm{MAP}(y)\subseteq\bigcup_{y_i\in D(\mathcal T)}\mathrm{MAP}(y_i)$, the game
specializes to the key-returning ITSR game. For [fixed groups](../../shared-certificate/second-difference/),
commit the group sizes and order before signing. The first uniform trial in each
group sets its $b$-bit address prefix. For followers, try uniform randomizers in
private until the prefix matches. Keep FORS inclusion and unconditional target
acceptance. A target need not share the prefix of any prescribed group.

## The factor in the quantum estimate

A single probability connects the literature's estimate to routing. It is the
chance that a fresh uniform digest passes and is covered, averaged over histories.

**CITED** [2022/346, §8, Table 1, PDF p. 22](QUOTES.md#generic-security) reports
an estimate for generic search against ITSR with $q$ quantum queries to the
function and $p$ classical challenge queries, here signing queries. The following
row and definition of $X$ reproduce the table and its caption, with the sum
indexed by the possible numbers $\gamma$ of visits to the target address.

| Property | Success probability | Status |
|---|---|---|
| ITSR | $\Theta((q+1)^2\cdot X)$ | conjectured ( [BHK+ 19]) |

$$
X=\sum_{\gamma=0}^{p}
\left(1-\left(1-\frac1t\right)^\gamma\right)^k
\binom p\gamma \left(1-\frac1{2^h}\right)^{p-\gamma}\frac1{2^{h\gamma}}.
$$

The bracketed reference points to the [SPHINCS+ framework paper in the
bibliography, PDF p. 29](QUOTES.md#generic-security).
The authors also discuss collections and identify the properties they prove
([§8.1, PDF p. 23](QUOTES.md#generic-security)). SM-TCR and SM-UD are the
single-function, multi-target versions of target-collision resistance and
undetectability for tweakable hashes.

```text
ePrint 2022-346, PDF page 23
For all notions we conjecture that the bounds are exactly the same for the case of collections.
```

```text
ePrint 2022-346, PDF page 23
In the following subsections we
give proofs for the SM-TCR and SM-UD properties.
```

The average-search result is used for target-collision resistance
([§8.2, PDF p. 24](QUOTES.md#generic-security)). We found no further ITSR-specific
estimate or proof in [Section 8, PDF pp. 22–25](QUOTES.md#generic-security).
Section 9 starts on [PDF p. 25](QUOTES.md#generic-security).

**PROVED** In the independent uniform FORS experiment, $X$ is exactly
$\sigma_i$ of the [note, §§1, 4](../../shared-certificate/second-difference/).
Let $R$ count earlier visits to an independent uniform target address. Given the
address, each of the $p$ independent routes hits it with probability $2^{-h}$.
Thus $R\sim\mathrm{Bin}(p,2^{-h})$, the binomial law for that many independent
trials. Let $C(r)$ be the probability of covering the target given $r$ visits.
Given $R=r$ and the target leaves, each tree misses its leaf on all visits
with probability $(1-1/t)^r$. The leaf fields are independent across visits and
trees and independent of the routes. Taking the complement in each tree, multiplying,
and averaging over $R$ gives

$$
C(r)=\big[1-(1-1/t)^r\big]^k,\qquad
\sigma_i=\mathbb E[C(R)]=X.
$$

**PROVED** For a signing policy $\pi$, let $\sigma_\pi$ be the probability
that an independent raw target passes and is covered. With $C(r)$ now counting
both acceptance and coverage conditional on $r$ visits, total probability gives

```math
\sigma_\pi=\sum_{\gamma=0}^p\Pr_\pi[R=\gamma]\,C(\gamma).
```

For a curve common to different routing policies, assume a fixed number of slots
and independent uniform trials on distinct inputs. Address and encoding occupy
disjoint fields. Before each slot, fix its address test using only earlier routes
and independent coins. Apply the same few-time test to the encoding in every slot.
Repeat until both pass, with positive probability per trial. At every address use
the same target test on the encoding and the same coverage rule on local disclosures.

Condition on the earlier history, the slot's address test and the number of the
first passing trial. Earlier failures involve other independent trials. The two
fields of the passing trial are conditioned on separate events, so their law
factors into the selected address law and the accepted encoding law. Neither factor
depends on the trial number. Multiplying these conditional laws over slots leaves
independent accepted encodings even given all routes. Thus at $r$ visits one can
compute $C(r)$ from $r$ such encodings and a raw target, independently of the
routing policy. Openings within an encoding may be correlated.

For fixed groups, the suffix and the few-time fields therefore stay uniform under
prefix selection alone, giving $\sigma_\pi=\sigma_g=\mathbb E_g[C(R)]$.
The [note, §§3, 5](../../shared-certificate/second-difference/) computes the effect
of changing the visit law at fixed curve and gives a second term when the curve
also changes. The [scheme pages](../curves/) supply the curves. A pointwise
bound curve yields an upper bound on the average.

**OPEN** The quantum claim for ITSR itself remains a conjecture; bounds with an
added randomizer term are proved elsewhere (see [the folder's page](../README.md)).
The argument
identifies only its one-target factor. The generalized game has no stated
quantum bound.

## Three coverage experiments

All three experiments draw the histories from accepted encodings and the independent
target before filtering. They differ in the test and in what a collection of signatures
can supply.

**DESIGN** Each of $K$ coordinates selects one child key from $B$ buckets. We use
$B$ for the count throughout, so the bucket bit length called $B$ in the first paper
becomes $\log_2 B$. The subset size called $k$ in the pruning papers becomes $w$,
leaving $k$ for FORS trees. Write $m(\mathcal S)$ for the number of child
authentication nodes needed for positions $\mathcal S$. The papers' total signing
quota $Q$ is our $p$.

**CITED** [Ren, Zhang and Yu, 2026/1328, §§3.1, 3.3, PDF pp. 9–12](QUOTES.md#global-pruning)
use PORS, a scheme that opens a subset of distinct leaves in one tree.
BPORS+FP adds bucket thinning and global forced pruning. If $\mathcal S_c$ is the selected
$w$-subset of $t$ leaves in coordinate $c$, the outer paths and child proofs must
fit the single budget $K\log_2 B+\sum_c m(\mathcal S_c)\le m_{\max}$.

**CITED** [Wang et al., 2026/2374, §§3.2, 4.1–4.2, PDF pp. 10–11, 16–17](QUOTES.md#blockwise-pruning)
add chains and blockwise forced pruning in BPORS-C+BFP. Now $\mathcal S_c$ selects $w$
chains. Each block $G_i$ of $s_i$ coordinates has its own limit
$\sum_{c\in G_i}m(\mathcal S_c)\le L_i$. The tests leave bucket labels and constant-sum
tuples of opening depths independent and uniform given the selected supports.

**CITED** [Ren and Yu, 2026/2502, §1, PDF p. 3, §§4.2–4.5, PDF pp. 14–17](QUOTES.md#guarded-sharing)
combine bucket thinning, guarded sharing, chain encoding and compression by rejection
sampling in BGS-CC. A route through shared trees needs private values called guards
and openings on sibling edges. Every proof has the same length, so the signer tests
a threshold and an encoding rank and omits forced pruning.

**CITED** At $r$ visits, $p_{\rm FTS}(r)$ and $\Gamma_r$ denote the respective
fixed-key probabilities of passing and being covered. The subscript FTS refers to
the few-time signature. The final column gives the corresponding probabilities
$p_{\rm SPX}$, $\bar\gamma$ and $\rho$ for the full SPHINCS+-style address space.
Each averages over the common $R\sim\mathrm{Bin}(p,2^{-h})$ for independent
uniform routes.

The first row uses the per-coordinate bound $\beta_{\rm PORS}$. The second
uses an exact probability $\gamma_{s_i,L_i}$ for each block. The third uses
the raw acceptance probability $\tau$ and the conditional probability $D_B$
of covering a coordinate given acceptance.

| Scheme | Accepted histories | Raw target must pass and obtain | At one address | Across addresses |
|---|---|---|---|---|
| [BPORS+FP](QUOTES.md#global-pruning) | Global budget | All selected secrets | $p_{\rm FTS}(r)\le\beta_{\rm PORS}(r)^K$ | $p_{\rm SPX}(p,h)=\mathbb E[p_{\rm FTS}(R)]\le\mathbb E[\beta_{\rm PORS}(R)^K]$ |
| [BPORS-C+BFP](QUOTES.md#blockwise-pruning) | Every block budget | All required chain depths | $\Gamma_r=\prod_i\gamma_{s_i,L_i}(r)$ | $\bar\gamma(p,2^h)=\mathbb E[\Gamma_R]$ |
| [BGS-CC](QUOTES.md#guarded-sharing) | Threshold and rank | Guards and sibling edges | $\Gamma_r=\tau D_B(r)^K$ | $\rho=\tau\mathbb E[D_B(R)^K]$ |

- **CITED** **Leaf union.** A secret must occur in the same coordinate and bucket.
  For $V\sim\mathrm{Bin}(r,1/B)$ matching visits there are at most $\min(wV,t)$
  disclosed leaves. [2026/1328, §2.4, PDF p. 8, §4.2, Theorem 1, PDF pp. 14–15](QUOTES.md#global-pruning)
  gives $\beta_{\rm PORS}(r)=\mathbb E[\binom{\min(wV,t)}{w}/\binom{t}{w}]$.
  Its bound $p_{\rm FTS}(r)\le\Pr[\mathrm{Cover}]\le\beta_{\rm PORS}(r)^K$
  drops the target budget test. Here $\mathrm{Cover}$ means that the secrets alone
  are available.

```text
ePrint 2026-1328, PDF page 14
This step deliberately discards the acceptance event and does not use rejection
sampling as an independent security gain.
```

- **CITED** **Chain depths.** A prior depth at least as large on the same chain,
  coordinate and bucket suffices by forward hashing. The exact block probability
  $\gamma_{s,L}(r)$ retains the budget $L$ on $s$ coordinates. For a fixed target
  $y$, coverage has probability $`1-\Pr[\bigcup_{\omega\in U^*(y)}E_\omega]`$,
  where $`U^*(y)`$ lists requirements and $E_\omega$ means that all histories miss
  requirement $\omega$. Separate blocks remain independent at fixed $r$
  ([2026/2374, §4.4, (20)–(21), (32), PDF pp. 21, 26](QUOTES.md#blockwise-pruning)).
  The separate bound $\Gamma_r\le p_{\rm raw}(r)\le\beta_C(r)^K$ drops target pruning
  in $p_{\rm raw}$ and averages a depth-sensitive child bound over $V$ for $\beta_C$
  ([§4.3, (18)–(19), PDF pp. 19–20](QUOTES.md#blockwise-pruning)).

```text
ePrint 2026-2374, PDF page 21
The histories are conditioned on acceptance. The target is drawn before pruning,
and its acceptance remains part of the event in (20).
```

- **CITED** **Forward closure.** In the directed acyclic graph (DAG), pool
  disclosures, authentication nodes and public values. Repeatedly add the output of
  each operation whose inputs are available ([2026/2502, §2.4, PDF p. 7, §5.3,
  PDF pp. 20–21](QUOTES.md#guarded-sharing)). Independent accepted draws can repeat.
  Given acceptance, bucket, route and depth-code choices are uniform and independent
  of the address. $D_B(r)$ averages child coverage over $V$ matching visits.
  Raise it to the power $K$ before averaging over $R$, counting the raw trial
  acceptance probability $\tau$ once ([§2.3, PDF p. 6, §5.3, Corollary 1,
  PDF pp. 22–23](QUOTES.md#guarded-sharing)).

```text
ePrint 2026-2502, PDF page 7
For few-time use, we first pool all values disclosed by the historical signatures,
including authentication nodes, and then take their closure together with the
public values. Two signatures may supply different inputs to the same join, so this
can reveal more than closing each signature separately.
```

**DESIGN** For either pruning scheme, select the first counter meeting the relevant
budgets. Apply those budgets to the supplied target counter without requiring it to
be first. In plain guarded sharing, use a uniform key and route encoder, always
accept and require the private guard at each exact layer, owner and slot
([2026/2502, §§3.5–3.6, PDF pp. 12–13](QUOTES.md#guarded-sharing)).
For BGS-CC select the first counter passing both tests and require both tests
and DAG coverage at the target.

**CITED** [2026/1328, §§2.3, 3.3, PDF pp. 7, 11–12](QUOTES.md#global-pruning)
gives a fixed-key counter loop and an addressed abstraction.
[2026/2374, §§3.3, 3.5, 4.5, PDF pp. 12, 15, 26–27](QUOTES.md#blockwise-pruning)
explicitly redraws the address and encoding together, assumes fresh distinct inputs
and conditions on all signing operations succeeding. It treats counter exhaustion
separately.

**CITED** [2026/2502, §4.4, PDF p. 16](QUOTES.md#guarded-sharing) uses a 32-bit
field $f$ and an $\ell$-bit rank $z$, where $\ell=\lceil\log_2 U\rceil$ for $U$
valid encodings. For threshold $\Delta$, the tests are $f<\Delta$ and $z<U$,
giving $\tau=(\Delta/2^{32})(U/2^\ell)$. The verifier checks only the supplied
counter. [§5.2, PDF p. 20](QUOTES.md#guarded-sharing) accounts separately for
counter exhaustion.

## A classical counting bound

A particular signing history may be easier to cover than the average history.
Conditioning on it gives a bound that can be averaged without charging every
signer for the worst possible history.

**DESIGN** Fix a quota and a class of signing policies, including what each policy
can see and which trials it must pay for. For a realized digest history $d$ and
an independent uniform raw digest $Y$ including its address, put

$$
s(d)=\Pr_Y[\mathrm{Acc}(Y)\land\mathrm{Cov}(d,Y)].
$$

For the full random history $\mathcal D=D(\mathcal T)$, distinguish the policy average,
the largest such average (as a supremum), and the worst allowed history.

$$
\sigma_\pi=\mathbb E_\pi[s(\mathcal D)\mid\mathrm{signing\ succeeds}],\qquad
\sigma_*=\sup_\pi\sigma_\pi,\qquad
\sigma_{\max}=\sup_{d\ \mathrm{allowed}}s(d).
$$

In the bound, $\sigma_\pi$ is the mean of $s(d)$ over the actual signing execution
under policy $\pi$, conditional on success. The visit law $\Pr_\pi$ uses the same
conditioning. We write this mean as $`\sum_r\Pr_\pi[R=r]\,C(r)`$ with a
policy-independent $C$ only under the [common-curve conditions](#the-factor-in-the-quantum-estimate),
including a fixed number of slots, each slot's address test fixed before its
trials using only earlier routes and independent coins, the same encoding test
in every slot and disjoint address and encoding fields of independent uniform
trials on distinct inputs.

A policy must produce its history through the allowed experiment. Taking the
supremum of its average need not give it the ability to choose the history.

**DESIGN** The following hypotheses specify two search experiments. Both use
hypotheses 1–4. The signing-first experiment also uses hypothesis 5.
The interleaved experiment uses hypotheses 6 and 7 in its place.

In the signing-first experiment an input is **eligible** exactly when nobody
evaluated it before search. This excludes rejected trials and prior public
evaluations as well as selected signing inputs. In the interleaved experiment
an input is **eligible** exactly when it belongs to the separate search domain.

1. **Oracle.** One classical random-oracle input specifies a complete raw digest.
   Different inputs have independent uniform values. Parameters are fixed in advance.
   Initial data and private coins are independent of the oracle. Algorithms
   learn oracle values only by the calls and disclosures specified here.
2. **Budget and success.** There are at most $q$ adaptive public digest queries and
   one final output. The budget $q$ includes public queries made before search.
   A win requires an eligible fresh pair whose digest passes
   and is covered by the disclosed history. The deterministic rule uses no extra
   oracle information. No other access reveals eligible values.
3. **Signing choices.** Fix an allowed policy $\pi$, including its rule for
   choosing signing inputs, before any evaluations. Signing inputs and policy
   choices are fixed in advance or depend only on the signing transcript so far
   and independent coins. Here the signing transcript consists of the feedback
   the policy may see, including private trial results where permitted.
   Neither the inputs nor the choices may depend on answers to public queries.
4. **Conditioning.** Signing succeeds with positive probability under each
   allowed policy. Condition on signing success as determined by the signing
   execution alone.
5. **Signing first.** Finish signing before search. Its success, full transcript
   and all evaluations so far are determined before search. Search queries to
   inputs evaluated before search cannot win.
6. **Independent disclosures.** Pre-sample the complete disclosure history and
   all associated signing data from the conditional law of hypothesis 4,
   independently of the search oracle. Reveal entries from this history
   using only those data, independent coins and already public answers. The schedule
   may stop early. Neither the full history nor the conditioning on signing success
   may be chosen using search answers.
7. **Monotonicity.** A passing target covered by the revealed entries remains
   covered by the complete history. Its acceptance test is fixed.

**PROVED** Under hypotheses 1–5, conditional on successful signing, the win
probability is at most $(q+1)\sigma_\pi$. Fix the entire execution up to search,
including private trial evaluations, with digest history $d$. This fixes only
examined coordinates of the random function. Indeed, changing unexamined
values cannot change any step of that execution or its success. The remaining
values are still independent and uniform. The same reasoning holds after
any search transcript. Hypothesis 2 leaves at most $q$ queries for search.
At each query position, condition on the past and the choice of input.
A query to an input evaluated before search contributes zero by hypothesis 5.
If the input is new, its chance to pass and be covered is
$s(d)$. A repeat adds no new event. An unused position contributes zero.
A final output at an unseen input adds at most $s(d)$, and a winning output at
a queried input was already counted at its first query. A union bound therefore
gives $(q+1)s(d)$. Averaging over the successful signing execution gives

$$
\Pr[\mathrm{win}\mid\mathrm{signing\ succeeds}]
\le(q+1)\sigma_\pi\le(q+1)\sigma_*\le(q+1)\sigma_{\max}.
$$

The last inequalities follow because each policy is in the allowed class and
an average of $s(d)$ cannot exceed its worst allowed value.

**PROVED** Under hypotheses 1–4, 6 and 7, the same bound holds for interleaved
search and disclosures, using the **complete** history in $\sigma_\pi$.
Fix the pre-sampled data with complete history $d$. The search oracle retains
its original law by independence. After any public transcript, the next disclosure
uses no unseen answer, so unexamined search inputs remain independent and uniform.
Test each new answer against $d$ even if some entries have yet to be revealed.
By monotonicity every eventual win passes that test, including a query covered
only after a later disclosure. The argument for first queries and the final output gives
$(q+1)s(d)$ again. Average over the pre-sampled data, without conditioning on
which entries were revealed or when the search stopped.

## When the hypotheses hold

The experiment must enforce the oracle and budget restrictions separately
from the selector. In particular, freshness of the output pair in the game
does not exclude a previously rejected trial.

**DESIGN** In each row, hypotheses 1 and 2 require an ideal hash, a budget for
all public queries and the stated success test. Each row also assumes the signing
and conditioning rules of hypotheses 3 and 4. Hypothesis 5 holds if all signing and
other preliminary evaluations finish first and their inputs are excluded.
The last column gives a sufficient setting for hypothesis 6 and explains
why hypothesis 7 holds.

| Signing policy | Signing first | Interleaved disclosures with a separate search oracle |
|---|---|---|
| Uniform | The bound uses the actual history, including any repeated inputs. Fresh signing inputs give the independent FORS law. | Pre-sample uniform keys and digests for independent slots. Leaf unions only grow. |
| Fixed groups | Exclude all prefix trials. Fresh trials with committed groups give the grouped law. | Pre-sample the committed groups, prefixes and private trials. Revealing entries only adds triples. |
| Forced pruning | Exclude every tested representative-counter pair. Condition on completing the quota. Fresh trials give accepted histories. | Pre-sample counter trials for fixed distinct representatives and condition on success. Leaf unions and maximum disclosed chain depths only grow. |

For the middle column the two phases can share an oracle. For the last column,
the pre-sampling must also reproduce any message or key repetitions and the
available feedback. The examples use fixed signing inputs or slots with the
stated independent law. A shared public counter space, an allocation depending
on search answers or an adaptive choice of which history counts can defeat
hypothesis 6. Thus unrestricted ITSR queries, fixed groups and pruning on a
common public oracle do not automatically satisfy either experiment.

**DESIGN** For adaptive allocation, use $\sigma_*$ over policies with the
specified cap, charges and feedback. The [grouping study](../../shared-certificate/adaptive-grouping/)
bounds averages for fresh targets with paid prefix-only or full-signature feedback.
A known target prefix changes the information, and free previews change the charges.

**CITED** [2026/1328, §2.4, Definition 1, PDF pp. 7–8](QUOTES.md#global-pruning)
sets the concrete security criterion at $(q_H+1)2^{-\lambda}$ for $q_H$ hash
queries and $\lambda$ security bits (the paper's $b$). It separately charges
$q_{H_{\rm addr}}p_{\rm SPX}(p,h)$ for $q_{H_{\rm addr}}$ queries to the addressed
hash $H_{\rm addr}$. Those are the paper's accounting conventions.

## A four-leaf check

Two disclosures can repeat the same leaf. That makes the average history less
favorable for coverage than a history that always discloses distinct leaves.

**CHECKED** In one tree with four equiprobable leaves, draw two independent
disclosures, one query and an independent final guess. Use the query if it hits
and the guess otherwise. [The enumeration](experiments.py) counts all ordered
outcomes, including repetitions. Of the 256 outcomes, the query hits in 112 and
at least one of the two tries hits in 172. Distinct disclosures give the
worst history because they cover two of the four leaves.

| Quantity | Exact value |
|---|---:|
| Mean one-draw coverage $\sigma_\pi$ | $7/16$ |
| Worst-history coverage $\sigma_{\max}$ | $1/2$ |
| Success with one query and a fresh guess after a miss | $43/64$ |
| Union bound $2\sigma_\pi$ | $7/8$ |

## What remains open

The counting argument controls one event in a restricted experiment. A complete
signature reduction still has to address the following points.

Three further pages take up the first three points. Each is a draft proof: written in
full, read line by line by a second pass that did not write it, not machine-checked and
unread outside. The points below are kept as they stood before those pages.

- [reduction/](reduction/) takes up point 1 for a forest of random subsets with prefix
  sharing in fixed groups.
- [one-oracle/](one-oracle/) takes up point 2 for private trials and for public counters.
- [quantum/](quantum/) takes up point 3 for uniform signing, and for selection with
  private trials.

1. **OPEN** Rebuild the MKG switch and the $E_M$ simulation for selection. Account
   for missing openings and collisions for every signature the verifier accepts,
   including ones the signer would never produce ([2024/910, §§4, 6, PDF pp. 16–18,
   28–29](QUOTES.md#the-m-fors-reduction), [2026/2502, §2.3, PDF p. 6](QUOTES.md#guarded-sharing)).
2. **OPEN** Bound arbitrary interleaving on one oracle, including reusable rejected
   inputs. Later disclosures can depend on earlier public answers. The
   [pair test, 2024/910, §2, PDF p. 5](QUOTES.md#itsr) allows earlier hash evaluations.
3. **OPEN** Bound quantum queries with classical selection calls. ITSR remains an
   advantage term in [2024/910, §4, Theorem 1, PDF p. 15](QUOTES.md#the-m-fors-reduction).
4. **OPEN** Track multiple public keys, shared primitives, address separation,
   all bottom instances and the corresponding query budgets.
   [2024/910, §4, PDF pp. 11–15](QUOTES.md#the-m-fors-reduction) already handles
   multiple FORS instances under one key.
5. **OPEN** Obtain exact joint curves or certified intervals where only bounds
   were evaluated. Preserve acceptance correlations when comparing the
   [2026/1328 bound, §4.2, PDF pp. 14–15](QUOTES.md#global-pruning),
   [2026/2374, §4.4, PDF pp. 21–26](QUOTES.md#blockwise-pruning)
   and the [note, §4](../../shared-certificate/second-difference/).
6. **OPEN** Justify private trials and enforce charges across cancellations and
   restores. Optimize both [paid append policies](../../shared-certificate/adaptive-grouping/).
   Feedback can change disclosures at a fixed visit count
   ([note, §5](../../shared-certificate/second-difference/)).

## How to check

Run `python3 -B check.py` to print the [record](selfcheck.out). Run
`python3 -B check.py --verify` to recompute it and compare the record, the quoted
lines on this page and the listed statements and table rows. Assertions must be enabled.

**CHECKED** The [finite experiments](experiments.py) also compare direct counting
with the visit-count average for independent and grouped routes, including a test
on the encoding. Small examples check the global pruning bound, chain-depth
coverage, the block product, and how threshold, rank and bucket probabilities
combine. These are checks on finite examples only.

**DESIGN** Add `--papers DIR` to check the [source passages](QUOTES.md) and
the quotations on this page against the page-marked text files `2022-346.txt`,
`2024-910.txt`, `2026-1328.txt`, `2026-2374.txt` and `2026-2502.txt` in `DIR`.
The comparison folds whitespace within a single PDF page. Without that option,
the checks use the saved passages and their recorded fingerprints. The papers
are not redistributed. Checking the extracted text cannot establish the meaning
of a typeset formula or prove a security claim.
