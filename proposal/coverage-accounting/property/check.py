"""Rerun the finite examples and catalogue the quotations. Use --papers DIR
to match the five page-marked texts and --verify to check the saved run.
"""
import argparse
from difflib import unified_diff
from pathlib import Path
import re
import sys

if not __debug__:
    raise SystemExit("Assertions must be enabled")

sys.dont_write_bytecode = True
import experiments
from passages import blocks, check_links, inventory, normalize, read_pages

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from page_markup import page_text

HERE = Path(__file__).resolve().parent
# Each number is one continuous passage, in order within its document and paper.
# The record also fingerprints the content, distinguishing excerpts on the same page.
PASSAGES = {
    "README.md": {
        "2022-346": [30, 23, 23],
        "2024-910": [16],
        "2026-1328": [14],
        "2026-2374": [21],
        "2026-2502": [7],
    },
    "QUOTES.md": {
        "2022-346": [30, 19, 19, 19, 4, 7, 20, 20, 22, 22, 22, 23, 23, 24, 25, 29],
        "2024-910": [1, 4, 4, 5, 5, 15, 6, 11, 12, 14, 15, 15, 17, 16, 16, 17, 17, 23,
                     28, 28, 28, 29],
        "2026-1328": [3, 9, 7, 7, 8, 8, 8, 10, 11, 12, 14, 14, 14, 15, 15],
        "2026-2374": [3, 10, 11, 12, 15, 16, 16, 16, 17, 19, 20, 21, 21, 26, 26, 26, 26, 27],
        "2026-2502": [3, 6, 6, 6, 7, 12, 13, 14, 15, 16, 16, 16, 16, 17, 20, 20, 22, 23, 23],
    },
}
PAPERS = tuple(PASSAGES["QUOTES.md"])


def statements(counts, width):
    """Compare the enumeration and cited field width in the sentences and rows
    that state them. The remaining entries pin the mathematical transcriptions.
    """
    total, first, either, mean, worst, success, bound = counts
    return [
        r"Then $q$ classical queries and a final guess succeed with probability at "
        r"most $(q+1)$ times the mean coverage probability of one raw digest.",
        r"**CHECKED** In one tree with four equiprobable leaves, draw two independent "
        r"disclosures, one query and an independent final guess.",
        f"Of the {total} outcomes, the query hits in {first} and at least one of the two tries hits in {either}.",
        r"Distinct disclosures give the worst history because they cover two of the four leaves.",
        rf"| Mean one-draw coverage $\sigma_\pi$ | ${mean}$ |",
        rf"| Worst-history coverage $\sigma_{{\max}}$ | ${worst}$ |",
        f"| Success with one query and a fresh guess after a miss | ${success}$ |",
        rf"| Union bound $2\sigma_\pi$ | ${bound}$ |",
        rf"uses a {width}-bit field $f$ and an $\ell$-bit rank $z$, where $\ell=\lceil\log_2 U\rceil$ "
        r"for $U$ valid encodings.",
        r"For threshold $\Delta$, the tests are $f<\Delta$ and $z<U$, "
        rf"giving $\tau=(\Delta/2^{{{width}}})(U/2^\ell)$.",
        r"Each of its $k$ trees has $t=2^a$ leaves, so an $a$-bit field specifies a leaf",
        r"Definition 11 says that the oracle $O$ samples a key for each message queried by adversary $A$. "
        r"On our reading, a repeated message gets a fresh, independent uniform draw.",
        r"We use the paper's $p$ from the caption of Table 1 for the signing query count called $q$ "
        r"in Definition 11.",
        r"Elsewhere in this repository, $N$ counts signatures and $p=2^{-h}$ is the probability "
        r"that a uniform address matches a fixed target.",
        r"(u,x)\notin\mathcal T \quad\land\quad G(u,x)\subseteq\bigcup_{i=1}^{p}G(u_i,x_i).",
        r"Figure 2 returns only the key, from which the mapped value is publicly computable.",
        r"The paper uses $q_1$ for the secret-generation query budget and $q_s$ for the "
        r"number of signing queries, here $p$.",
        r"|S_0-S_1|&\le \mathrm{InSec}^{\mathrm{prf}}(\mathrm{PRF},\xi,q_1) &&\text{(4)}\\",
        r"|S_1-S_2|&\le \mathrm{InSec}^{\mathrm{prf}}(\mathrm{PRF}_{\rm msg},\xi,q_s) &&\text{(5)}\\",
        r"|S_2-S_3|&\le \mathrm{InSec}^{\mathrm{itsr}}(H_{\rm msg},\xi,q_s) &&\text{(6)}.",
        r"For a signer that tries several randomizers, the switch in (5) must cover every trial.",
        r"At (6) the simulation must reproduce this selected law.",
        r"\mathrm{CM}(v,I)= \{(I,j,\mathrm{toint}(v[ja:(j+1)a])):0\le j<k\}.",
        r"The [prose sketch of the simulation, §4, PDF p. 17](QUOTES.md#the-m-fors-reduction) "
        r"does not say how a repeated message is handled. The mechanized proof must account for this case. "
        r"We did not read the mechanized proof here.",
        r"| ITSR | $\Theta((q+1)^2\cdot X)$ | conjectured ( [BHK+ 19]) |",
        r"X=\sum_{\gamma=0}^{p} \left(1-\left(1-\frac1t\right)^\gamma\right)^k "
        r"\binom p\gamma \left(1-\frac1{2^h}\right)^{p-\gamma}\frac1{2^{h\gamma}}.",
        r"We found no further ITSR-specific estimate or proof in [Section 8, PDF pp. 22–25]"
        r"(QUOTES.md#generic-security).",
        r"each of the $p$ independent routes hits it with probability $2^{-h}$.",
        r"Thus $R\sim\mathrm{Bin}(p,2^{-h})$",
        r"each tree misses its leaf on all visits with probability $(1-1/t)^r$.",
        r"C(r)=\big[1-(1-1/t)^r\big]^k,\qquad \sigma_i=\mathbb E[C(R)]=X.",
        r"\sigma_\pi=\sum_{\gamma=0}^p\Pr_\pi[R=\gamma]\,C(\gamma).",
        r"prefix selection alone, giving $\sigma_\pi=\sigma_g=\mathbb E_g[C(R)]$.",
        r"the bucket bit length called $B$ in the first paper becomes $\log_2 B$.",
        r"fit the single budget $K\log_2 B+\sum_c m(\mathcal S_c)\le m_{\max}$.",
        r"Each block $G_i$ of $s_i$ coordinates has its own limit $\sum_{c\in G_i}m(\mathcal S_c)\le L_i$.",
        r"the common $R\sim\mathrm{Bin}(p,2^{-h})$ for independent uniform routes.",
        r"| [BPORS+FP](QUOTES.md#global-pruning) | Global budget | All selected secrets | "
        r"$p_{\rm FTS}(r)\le\beta_{\rm PORS}(r)^K$ | "
        r"$p_{\rm SPX}(p,h)=\mathbb E[p_{\rm FTS}(R)]\le\mathbb E[\beta_{\rm PORS}(R)^K]$ |",
        r"| [BPORS-C+BFP](QUOTES.md#blockwise-pruning) | Every block budget | All required chain depths | "
        r"$\Gamma_r=\prod_i\gamma_{s_i,L_i}(r)$ | $\bar\gamma(p,2^h)=\mathbb E[\Gamma_R]$ |",
        r"| [BGS-CC](QUOTES.md#guarded-sharing) | Threshold and rank | Guards and sibling edges | "
        r"$\Gamma_r=\tau D_B(r)^K$ | $\rho=\tau\mathbb E[D_B(R)^K]$ |",
        r"For $V\sim\mathrm{Bin}(r,1/B)$ matching visits there are at most $\min(wV,t)$ disclosed leaves.",
        r"gives $\beta_{\rm PORS}(r)=\mathbb E[\binom{\min(wV,t)}{w}/\binom{t}{w}]$.",
        r"Its bound $p_{\rm FTS}(r)\le\Pr[\mathrm{Cover}]\le\beta_{\rm PORS}(r)^K$",
        r"coverage has probability $1-\Pr[\bigcup_{\omega\in U^*(y)}E_\omega]$",
        r"The separate bound $\Gamma_r\le p_{\rm raw}(r)\le\beta_C(r)^K$",
        r"s(d)=\Pr_Y[\mathrm{Acc}(Y)\land\mathrm{Cov}(d,Y)].",
        r"\sigma_\pi=\mathbb E_\pi[s(\mathcal D)\mid\mathrm{signing\ succeeds}],\qquad "
        r"\sigma_*=\sup_\pi\sigma_\pi,\qquad "
        r"\sigma_{\max}=\sup_{d\ \mathrm{allowed}}s(d).",
        r"In the bound, $\sigma_\pi$ is the mean of $s(d)$ over the actual signing execution under "
        r"policy $\pi$, conditional on success. The visit law $\Pr_\pi$ uses the same conditioning.",
        r"We write this mean as $\sum_r\Pr_\pi[R=r]\,C(r)$ with a policy-independent $C$ only under "
        r"the [common-curve conditions](#the-factor-in-the-quantum-estimate), including a fixed number of slots, "
        r"each slot's address test fixed before its trials using only earlier routes and independent coins, "
        r"the same encoding test in every slot and disjoint address and encoding fields of independent uniform "
        r"trials on distinct inputs.",
        r"Both use hypotheses 1–4. The signing-first experiment also uses hypothesis 5. "
        r"The interleaved experiment uses hypotheses 6 and 7 in its place.",
        r"In the signing-first experiment an input is **eligible** exactly when nobody evaluated it before search. "
        r"This excludes rejected trials and prior public evaluations as well as selected signing inputs. "
        r"In the interleaved experiment an input is **eligible** exactly when it belongs to the separate search domain.",
        r"1. **Oracle.** One classical random-oracle input specifies a complete raw digest.",
        r"2. **Budget and success.** There are at most $q$ adaptive public digest queries and one final output. "
        r"The budget $q$ includes public queries made before search.",
        r"3. **Signing choices.** Fix an allowed policy $\pi$, including its rule for choosing signing inputs, "
        r"before any evaluations. Signing inputs and policy choices are fixed in advance or depend only on "
        r"the signing transcript so far and independent coins.",
        r"Neither the inputs nor the choices may depend on answers to public queries.",
        r"4. **Conditioning.** Signing succeeds with positive probability under each allowed policy. "
        r"Condition on signing success as determined by the signing execution alone.",
        r"5. **Signing first.** Finish signing before search. Its success, full transcript and all evaluations "
        r"so far are determined before search. Search queries to inputs evaluated before search cannot win.",
        r"6. **Independent disclosures.** Pre-sample the complete disclosure history and all associated signing "
        r"data from the conditional law of hypothesis 4, independently of the search oracle.",
        r"7. **Monotonicity.** A passing target covered by the revealed entries remains covered by the complete history.",
        r"Under hypotheses 1–5, conditional on successful signing, the win probability is at most $(q+1)\sigma_\pi$.",
        r"Hypothesis 2 leaves at most $q$ queries for search.",
        r"A query to an input evaluated before search contributes zero by hypothesis 5.",
        r"A union bound therefore gives $(q+1)s(d)$.",
        r"\Pr[\mathrm{win}\mid\mathrm{signing\ succeeds}] "
        r"\le(q+1)\sigma_\pi\le(q+1)\sigma_*\le(q+1)\sigma_{\max}.",
        r"Under hypotheses 1–4, 6 and 7, the same bound holds for interleaved search and disclosures, "
        r"using the **complete** history in $\sigma_\pi$.",
        r"gives $(q+1)s(d)$ again.",
        r"In each row, hypotheses 1 and 2 require an ideal hash, a budget for all public queries "
        r"and the stated success test.",
        r"Each row also assumes the signing and conditioning rules of hypotheses 3 and 4.",
        r"Hypothesis 5 holds if all signing and other preliminary evaluations finish first and "
        r"their inputs are excluded.",
        r"The last column gives a sufficient setting for hypothesis 6 and explains why hypothesis 7 holds.",
        r"A shared public counter space, an allocation depending on search answers or an adaptive choice "
        r"of which history counts can defeat hypothesis 6.",
        r"sets the concrete security criterion at $(q_H+1)2^{-\lambda}$ for $q_H$ hash queries "
        r"and $\lambda$ security bits (the paper's $b$).",
        r"It separately charges $q_{H_{\rm addr}}p_{\rm SPX}(p,h)$ for $q_{H_{\rm addr}}$ queries "
        r"to the addressed hash $H_{\rm addr}$.",
    ]


# Preserve the line breaks used for the quotations on the page.
PAGE_LINES = """\
ePrint 2022-346, PDF page 30
Let O(·) be an oracle which on input of an α-bit message Mi samples a key Ki ←$ K
and returns G(Ki , Mi ). The adversary A is allowed to query the oracle with messages of its choice.
ePrint 2024-910, PDF page 16
Alternatively stated, the set CM(m′c , i′ ) is contained in the union of the analogous
sets for the key/message pairs corresponding to the issued signature queries. As
m′ is fresh, it follows that the pair (mk′ , m′ ) can be used to break ITSR.
ePrint 2022-346, PDF page 23
For all notions we conjecture that the bounds are exactly the same for the case of collections.
ePrint 2022-346, PDF page 23
In the following subsections we
give proofs for the SM-TCR and SM-UD properties.
ePrint 2026-1328, PDF page 14
This step deliberately discards the acceptance event and does not use rejection
sampling as an independent security gain.
ePrint 2026-2374, PDF page 21
The histories are conditioned on acceptance. The target is drawn before pruning,
and its acceptance remains part of the event in (20).
ePrint 2026-2502, PDF page 7
For few-time use, we first pool all values disclosed by the historical signatures,
including authentication nodes, and then take their closure together with the
public values. Two signatures may supply different inputs to the same join, so this
can reveal more than closing each signature separately.
""".splitlines()


def run(files, papers):
    catalogue, excerpts = inventory(files, PASSAGES, papers)
    check_links(files)
    field = re.search(r"as a (\d+)-bit rejection-", " ".join(excerpts["2026-2502", 16]))
    if not field:
        raise ValueError("Missing rejection field on PDF page 16 of 2026/2502")
    width = int(field[1])
    counts = experiments.leaf_example()
    total, first, either, mean, worst, success, bound = counts
    plain, group, filtered, both = experiments.fors_and_selection()
    joint, cover, size, upper = experiments.pruning()
    chains = experiments.chains()
    rank, buckets = experiments.rank_and_buckets()
    lines = [
        f"LEAVES {total} words, {first} query hits, {either} hits with a fallback",
        f"LEAVES mean {mean}, worst {worst}, one query and fallback {success}, bound {bound}",
        f"FORS two slots, four addresses, two binary trees: X {plain}, shared prefix {group}",
        f"SELECTION same toy law with equal-leaf test: independent {filtered}, shared prefix {both}",
        f"PRUNING joint {joint}/{size}, ignoring acceptance {cover}/{size}, bound {upper}",
        f"CHAINS two independent toy blocks: joint {chains}",
        f"ENCODER cited width {width}, reduced-width test {rank}, bucket example {buckets}",
        "== Source passages, by document and PDF page ==",
        *catalogue,
        "== Lines quoted on the page ==",
        *PAGE_LINES,
    ]
    return lines, statements(counts, width)


def verify(lines, required, page):
    saved = (HERE / "selfcheck.out").read_text(encoding="utf-8")
    record = "\n".join(lines) + "\n"
    failed = saved != record
    if failed:
        sys.stderr.writelines(unified_diff(saved.splitlines(True), record.splitlines(True),
                                           "selfcheck.out", "run"))
    for block in blocks(page):
        for line in block.splitlines():
            if line not in lines:
                print(f"README.md quotes a line absent from the run: {line}", file=sys.stderr)
                failed = True
    prose = normalize(page)
    for sentence in required:
        if sentence not in prose:
            print(f"README.md is missing the expected statement:\n{sentence}", file=sys.stderr)
            failed = True
    return not failed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--papers", type=Path, metavar="DIR", help="also match all five source texts")
    parser.add_argument("--verify", action="store_true", help="compare selfcheck.out and README.md")
    args = parser.parse_args()
    papers = None
    if args.papers is not None:
        papers = {pid: read_pages(args.papers, pid) for pid in PAPERS}
    files = {name: page_text((HERE / name).read_text(encoding="utf-8")) for name in PASSAGES}
    lines, required = run(files, papers)
    if args.verify:
        if not verify(lines, required, files["README.md"]):
            return 1
        print("OK. The record and the page match the run.")
    else:
        print("\n".join(lines))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError) as error:
        sys.exit(str(error))
