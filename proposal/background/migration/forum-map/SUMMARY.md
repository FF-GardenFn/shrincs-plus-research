# Reading record

The index covers 72 topics and 816 post records as of 12 December 2026. We grouped the discussion into 17 questions. The inventory contains 215 proposals and variants. Its entries include alternatives that a post considers and then rejects.

## How to read MECHANISMS.tsv

Each row describes a proposed rule, construction or wallet practice, including variants that change what the holder or a validator must do. The first link is the earliest proposal or description I could identify in this selection for that version. Its date is the post date. It does not establish invention or the date of an edit. In particular the first mention of Tripwire predates the fuller account [conduition 2603/28](https://delvingbitcoin.org/t/public-key-recovery-for-ec-leaves-in-p2mr-bip-360/2603/28) [sipa 2749/1](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/1). For prior work described by a forum participant, the entry points to the post giving the original authorship. The reporting handle and the author of the proposal can differ.

Rows are sorted by the date of the first linked post. Separate rows distinguish competing rules and variants with different obligations. Some arguments are sketches, tests, alternatives later qualified or references to work elsewhere. I used a descriptive label for untitled ideas. A row for a policy comparison or an idea attributed to an earlier author does not imply the poster favored it. The last field includes self-identified limits and relevant cross-thread objections. It does not imply that someone replied directly.

I use the following cases. They overlap.

| Group | Relevant case |
|---|---|
| A1 | Signing possible before the deadline |
| A2 | Signed instructions available for later delivery |
| A3 | Commitment opening available |
| B | Independent derivation secret |
| C | Key or script still hidden |
| D | Exposed key alone |
| E | Shared signing or custody |
| F | Spending after the tripwire |

A group identifies the case the rule could serve or govern. A row without a group falls outside these cases. In particular a D entry can limit movement or expose a loss without distinguishing signers. An infrastructure entry identifies a potential user of the rule. No group assignment estimates adoption.

## Limits

- I did not follow external links or reconstruct missing posts. The numbering gaps and the deletion notice are in the scope section. A post can consist solely of an external reference. [JeremyRubin 2419/5](https://delvingbitcoin.org/t/commit-reveal-for-pq-migration/2419/5) [Specter1 3485/60](https://delvingbitcoin.org/t/the-need-for-an-expectation-of-ecc-disabling-in-new-output-types/3485/60)
- I separated a proposal from reactions to it. A thread can span multiple revisions. For example the proposal records an edit on 8 December and the explanation is dated 9 December. [AntoineP 3338/1](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/1) [AntoineP 3338/65](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/65)
- The stance tables count explicit arguments in their linked sets. Some are conditional and the same handle can appear in several rows. Broad direction, personal choices and doubts about implementation can coexist. [reardencode 3338/37](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/37) [reardencode 3338/62](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/62) [Jonny1000 3485/50](https://delvingbitcoin.org/t/the-need-for-an-expectation-of-ecc-disabling-in-new-output-types/3485/50)
- I could not establish the cost or date of a practical break, a shared trigger for changing old rules, eligibility for a universal rescue, or how many holders can restore an independent secret. [RobinLinus 3338/8](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/8) [sipa 3485/20](https://delvingbitcoin.org/t/the-need-for-an-expectation-of-ecc-disabling-in-new-output-types/3485/20) [Vincent 3122/4](https://delvingbitcoin.org/t/a-bitcoin-quantum-roadmap-combining-bip-361-and-pacts-to-preserve-ownership-rights/3122/4) [duncan0k 3099/2](https://delvingbitcoin.org/t/post-quantum-recovery-framework/3099/2)
- The balances and benchmarks are reported results. I did not rerun chain scans, inspect external code, or infer who controls coins. The measurement section distinguishes an explicit correction, an unexplained residual and an unresolved challenge. [ahmedraza 2645/4](https://delvingbitcoin.org/t/quantum-sunset-economics-a-working-paper-analyzing-pact-adoption/2645/4) [sorukumar 3088/5](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/5) [shridlock 3255/12](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/12)
- The link check compares exact local Link lines, heading metadata, the register and quotations against post bodies with whitespace normalized. It checks the twenty-word ceiling, recounts distinct handles per stance and checks the most-liked posts within each question. It cannot decide whether an interpretation is fair.

## Local verification

The link check compares the map with the local export. The separate attribution table records what the posts say, including the changes made where the original reading went too far.
