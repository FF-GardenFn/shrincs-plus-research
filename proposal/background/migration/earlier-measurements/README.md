# Earlier measurements of exposure

**Question.** We wanted to know how much unspent value has a key or script already in public, and what
each count took as evidence.

**Result.** At the same height, [sorukumar, 2026-12-10](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/5) finds the same unspent total as duncan0k and 630.07 BTC
less exposure. The post traces most of the difference to which public keys and scripts enter the index.
Counting only spends from the same address answers a narrower question.

**Reading the counts.** We read the posts themselves. A date on a link is the date of the post. A block in the
text is the observation height. Updates in the same post can give more than one height. We keep the precision
of each source. M means million and K means thousand. The links give the methods and the qualifications in
the authors' own words. We have not rerun the studies behind those posts.

A coin here is one unspent output. Several coins can pay one script. The same public key can appear in more
than one script. Counts of scripts, keys, coins and uses of keys answer different questions. None gives a
count of people.

## What counts as exposed

[ClaraShk, 2025-05-28](https://delvingbitcoin.org/t/bitcoin-and-quantum-computing/1730/1) with deadmanoz estimates **20-50%** of circulating bitcoin, **4-10 million BTC**, potentially
vulnerable. P2PK, bare multisig and P2TR publish keys by construction. Reuse can publish one too. A key
first disclosed while spending has a shorter exposure window. [AdamISZ, 2025-05-29](https://delvingbitcoin.org/t/bitcoin-and-quantum-computing/1730/3) includes avoiding address
reuse and extended-key disclosure among the conditions for short exposure alone.

[EthanHeilman, 2025-07-07](https://delvingbitcoin.org/t/changes-to-bip-360-pay-to-quantum-resistant-hash-p2qrh/1811/1) describes the removal of the key path in BIP-360. A script commitment hides a key until disclosure.
A spend can still reveal it before confirmation. The two windows matter under a break of the elliptic-curve
signatures. [EthanHeilman, 2025-07-28](https://delvingbitcoin.org/t/changes-to-bip-360-pay-to-quantum-resistant-hash-p2qrh/1811/29) illustrates the distinction with hypothetical times of 1 week and 1 second per key.
Neither is a measured capability. [conduition, 2025-07-18](https://delvingbitcoin.org/t/changes-to-bip-360-pay-to-quantum-resistant-hash-p2qrh/1811/19) discusses an additional endorsement on a spending path.
[EthanHeilman, 2025-07-21](https://delvingbitcoin.org/t/changes-to-bip-360-pay-to-quantum-resistant-hash-p2qrh/1811/23) distinguishes revealing a reused key from also revealing a separate preimage required by a leaf.

[besiktaspokemon, 2026-12-07](https://delvingbitcoin.org/t/pqop-preserving-historical-bitcoin-ownership-through-confidential-pre-quantum-commitments/3306/1) links [BIP 360 by Hunter Beast, Ethan Heilman and Isabel Foxen Duke](https://github.com/bitcoin/bips/blob/8a959f1c18583398b56f5e727c26ce2d2619020e/bip-0360.mediawiki).
[hellostranger, 2026-12-06](https://delvingbitcoin.org/t/post-quantum-succession-for-outputs-that-cannot-migrate-heirs-delegates-and-the-bip-361-cutoff/3261/1) gives the authors of the proposal.

[show1225, 2025-11-17](https://delvingbitcoin.org/t/thoughts-on-a-network-policy-for-quantum-vulnerable-utxos-long-exposure-quantum-attacks/2111/1) separates `Address type vulnerability` (P2PK, P2TR) from `Address re-use vulnerability`.
[MartinS84, 2026-07-16](https://delvingbitcoin.org/t/thoughts-on-a-network-policy-for-quantum-vulnerable-utxos-long-exposure-quantum-attacks/2111/2) points out that the public key is visible in both cases.

[sipa, 2026-07-02](https://delvingbitcoin.org/t/public-key-recovery-for-ec-leaves-in-p2mr-bip-360/2603/22) distinguishes publication at deposit, publication while spending and a key hidden in both stages.
[sipa, 2026-07-27](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/1) compares proposed designs at deposit and on each spend path. P2TRv2 shows the output point from
deposit. P2TRH commits to a hash but can disclose the point on either spend path. P2MR and its key recovery
variant keep the key hidden on the post-quantum signature path and disclose it on the elliptic-curve path. P2QR removes
the latter path. The distinction depends on no prior sharing or reuse. For the hashed point see [ajtowns, 2026-06-18](https://delvingbitcoin.org/t/public-key-recovery-for-ec-leaves-in-p2mr-bip-360/2603/17).

[conduition, 2026-09-14](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/27) puts structural exposure at 100% of P2TRv2 elliptic-curve keys. [conduition, 2026-09-18](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/36) calls the protected
fraction under P2MR unknown. [sipa, 2026-09-21](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/37) points out that sharing an extended public key can expose
unhardened descendants even without address reuse. These are comparisons of designs.

[duncan0k, 2026-09-03](https://delvingbitcoin.org/t/standardizing-an-exposure-classification-for-existing-outputs-pre-bip/2866/1) cites estimates from about 25% to over 34% and proposes four levels. They are `EXPOSED_AT_REST`,
`EXPOSED_ON_SPEND`, `NOT_EXPOSED` and `UNDETERMINED`. If available evidence cannot distinguish two levels, the draft takes the more exposed one.
It puts spent-from P2PKH with a remaining
balance alongside P2PK. P2TR counts even with an internal key of unknown discrete logarithm. [duncan0k, 2026-09-17](https://delvingbitcoin.org/t/standardizing-an-exposure-classification-for-existing-outputs-pre-bip/2866/8)
identifies three choices behind the spread, namely the Taproot key being asked about, reuse and how to treat
unseen scripts or disclosures outside the chain. In particular the internal key can stay hidden
when the output key is public.

[Anzus_GemWallet, 2026-09-06](https://delvingbitcoin.org/t/standardizing-an-exposure-classification-for-existing-outputs-pre-bip/2866/2) asks for guidance by level. [duncan0k, 2026-09-11](https://delvingbitcoin.org/t/standardizing-an-exposure-classification-for-existing-outputs-pre-bip/2866/3) separates the classification from risk scoring. [duncan0k, 2026-09-14](https://delvingbitcoin.org/t/standardizing-an-exposure-classification-for-existing-outputs-pre-bip/2866/6)
gives the four action labels in v0.4.0, `MIGRATE`, `SWEEP_WHEN_SPENDING`, `NONE` and `TREAT_AS_MIGRATE`.

[murch, 2026-09-17](https://delvingbitcoin.org/t/standardizing-an-exposure-classification-for-existing-outputs-pre-bip/2866/9) points to the existing long and short exposure distinction. [duncan0k, 2026-09-18](https://delvingbitcoin.org/t/standardizing-an-exposure-classification-for-existing-outputs-pre-bip/2866/10) maps the first two levels to
BIP 360 and discusses the threshold for multisig and a complete spending path for trees. [duncan0k, 2026-09-18](https://delvingbitcoin.org/t/standardizing-an-exposure-classification-for-existing-outputs-pre-bip/2866/11) moves
P2MR to exposure on spend in v0.5.1, excludes the pre-activation case and reports 25 vectors.
[duncan0k, 2026-09-26](https://delvingbitcoin.org/t/standardizing-an-exposure-classification-for-existing-outputs-pre-bip/2866/14) gives every output paying a script the same window in v0.6.0, from broadcast of a spend until the
last spend is confirmed and buried. [hellostranger, 2026-12-06](https://delvingbitcoin.org/t/post-quantum-succession-for-outputs-that-cannot-migrate-heirs-delegates-and-the-bip-361-cutoff/3261/1) identifies this as duncan0k's BIP-362 draft.

[AntPower, 2026-12-09](https://delvingbitcoin.org/t/empirical-block-space-latency-benchmarks-for-post-quantum-signatures-under-bip-360-depth-1-p2mr-reproducible-offline-rust-cli/3446/1) classifies the four hash types as `UNDETERMINED` with unknown history and P2MR as
`EXPOSED_ON_SPEND` pending new leaf opcodes. [Anzus_GemWallet, 2026-12-05](https://delvingbitcoin.org/t/after-the-joint-statement-what-wallets-should-tell-everyday-users-about-quantum-exposure-right-now/3197/1) distinguishes fresh P2WPKH from a spent-from
address and P2TR. [liamjackson, 2026-12-05](https://delvingbitcoin.org/t/after-the-joint-statement-what-wallets-should-tell-everyday-users-about-quantum-exposure-right-now/3197/4) points out that fresh change still leaves later payments to a spent receive
address exposed.

[hellostranger, 2026-12-07](https://delvingbitcoin.org/t/after-the-joint-statement-what-wallets-should-tell-everyday-users-about-quantum-exposure-right-now/3197/7) reports 145 reference vectors, `142 match, 0 mismatch, 3 not comparable`. One disclosure can
affect several outputs. The suggestion is to report per key. [hellostranger, 2026-12-07](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/49) credits Zeeshan Ali Khan's proposal
for wallet records of disclosures outside the chain, treating an exported extended public key as a
disclosure of the subtree. [AdamISZ, 2026-06-24](https://delvingbitcoin.org/t/quantum-sunset-economics-a-working-paper-analyzing-pact-adoption/2645/3) also gives this reason a never-spent address can be exposed.

[hellostranger, 2026-12-07](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/6) suggests mapping a missing list entry to the nearest negative label. [shridlock, 2026-12-07](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/8) explains why
the list cannot establish a negative. In draft version 0.8.0, `NOT_EXPOSED` requires a post-quantum signature
on every path. No deployed type qualifies. The list can miss history and also omits unfunded addresses.
A missing entry is `UNDETERMINED`. A confirmed Bitcoin disclosure counts at rest. Publication on a different
chain is a separate signal even though the page gives the same answer for both. [hellostranger, 2026-12-08](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/9) accepts that
distinction. [shridlock, 2026-12-08](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/10) explains the limits of assigning one level to the combined answer.

## Estimates and revisions

[sipa, 2025-07-19](https://delvingbitcoin.org/t/changes-to-bip-360-pay-to-quantum-resistant-hash-p2qrh/1811/20) describes millions of BTC behind visible keys and additional disclosures through payment and
wallet infrastructure. [cryptoquick, 2025-07-24](https://delvingbitcoin.org/t/changes-to-bip-360-pay-to-quantum-resistant-hash-p2qrh/1811/26) compares P2TR with P2PK or reused addresses, `150K vs. 1.7M`.
The post gives neither a height nor a split of the second figure.

[ahmedraza, 2026-06-24](https://delvingbitcoin.org/t/quantum-sunset-economics-a-working-paper-analyzing-pact-adoption/2645/1) (Ahmed Raza) initially estimates about 25% of circulation, `around five million coins`,
including a 1.1M cluster. [AdamISZ, 2026-06-24](https://delvingbitcoin.org/t/quantum-sunset-economics-a-working-paper-analyzing-pact-adoption/2645/2) quotes the first estimate of 5.018 million BTC against 19.83 million.
The table came to 20.04 million BTC. The first rule counted a spend from the same key-hash address and
left script hashes out. AdamISZ asks about both that exclusion and multisig address expansion.

[ahmedraza, 2026-06-27](https://delvingbitcoin.org/t/quantum-sunset-economics-a-working-paper-analyzing-pact-adoption/2645/4) counts outgoing spends revealing P2SH and P2WSH scripts as well. The additions are roughly
1.3 million and 685,000 BTC, together 1.99 million BTC. The estimate moves from 25.30 percent to
35.30 percent. Counting P2TR only after a spend instead gives 6,854,421 BTC, 34.57 percent.
The author reports that expansion by constituent address adds about 210,000 BTC to the script-hash
rows without changing the headline.

[ahmedraza, 2026-06-27](https://delvingbitcoin.org/t/quantum-sunset-economics-a-working-paper-analyzing-pact-adoption/2645/4) uses the required-signatures field as a proxy in the absence of witnesses. P2SH splits
73.4 percent multisig or other (955,000 BTC) and 26.6 percent single key (345,000 BTC). For P2WSH
the split is 99.5 and 0.5 percent on about 687,000 BTC in this part of the post. Together the split
is 82.4 and 17.6 percent, about 1.64 million and 350,000 BTC. The first part is estimated at 8.3 percent of
supply. The proxy cannot establish a signing threshold.

[laudzakusuma, 2026-11-24](https://delvingbitcoin.org/t/676-byte-knowledge-asymmetry-utxo-rescue-and-stateless-lattice-pq-mpc-for-legacy-supply-migration/3116/1) gives roughly 34% of supply in legacy outputs exposed or facing a freeze. [seed-cat, 2026-11-26](https://delvingbitcoin.org/t/676-byte-knowledge-asymmetry-utxo-rescue-and-stateless-lattice-pq-mpc-for-legacy-supply-migration/3116/2) asks
how much predates BIP32. [DeepakGhengat, 2026-12-06](https://delvingbitcoin.org/t/making-bitcoin-and-elliptic-curve-assets-quantum-safe-a-comprehensive-migration-roadmap/3266/1) gives about 7.16 million BTC, 35.6%, with keys already on chain.
[burmese, 2026-12-06](https://delvingbitcoin.org/t/discussion-a-pre-announced-opt-in-chain-split-as-the-endgame-for-quantum-vulnerable-legacy-outputs/3265/1) gives roughly 1.7M BTC in P2PK plus several million BTC through address reuse or Taproot
key paths. The posts give no height for those estimates or basis for treating them as independent passes.

## Matching keys and scripts to unspent outputs

[duncan0k, 2026-11-18](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1) at block 975,019 matches a key-hash index for P2PKH and P2WPKH. P2SH admits either the key index or the
script index, including nested P2WPKH. P2WSH needs the long script hash. P2TR, P2PK and bare
multisig count by type. The total is **7,164,754.12 BTC** of 20,109,207.36 BTC, or 35.6%.
Of this, 1,937,232.46 BTC is visible by type and 5,227,521.66 BTC (about 73%) is matched.
The counts can differ from the draft in both directions. Some matches need no valid key.
Some outputs without a match are undetermined.

| Source | Class | Unspent BTC | Public BTC | Share of class |
|---|---|---|---|---|
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1) | P2PKH | 4,502,293.81 | 1,162,510.91 | 25.8% |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1) | P2WPKH | 8,310,066.71 | 2,137,831.72 | 25.7% |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1) | P2SH | 3,678,167.10 | 1,177,704.69 | 32.0% |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1) | P2WSH | 1,678,829.15 | 749,474.34 | 44.6% |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1) | P2TR | 222,545.28 | 222,545.28 | 100% |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1) | P2PK | 1,714,618.81 | 1,714,618.81 | 100% |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1) | Bare multisig | 68.36 | 68.36 | 100% |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1) | Other | 2,618.15 | 0 | 0% |

[duncan0k, 2026-11-18](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1) also counts keys through 975,019 once per x-coordinate across six encodings, including payments
already spent. P2PK and P2PKH share 40,385 keys, P2PKH and P2WPKH share 189,857. Both compressed and
uncompressed key hashes occur for 5,011 keys. Among unspent outputs alone, 6,927 hashes in both key-hash
types account for 93,972.89 BTC already in the table. Of these, 3,301 with 49,154.61 BTC have no
match. A sample of 250 unmatched outputs per hash type finds no same-script spend, with a one-sided
95% upper bound of 1.19% per type.

[adiabat, 2026-11-20](https://delvingbitcoin.org/t/post-quantum-recovery-framework/3099/1) distinguishes `Accidental Secrets` such as unrevealed scripts from `Essential Secrets` such
as a seed, and prepared from unprepared recovery. An internal Taproot key or a script tree can remain undisclosed even with a public
output key. Sharing a multisig script can disclose it outside the chain.
[shinobi, 2026-07-14](https://delvingbitcoin.org/t/post-quantum-recovery-of-hashed-addresses-with-no-confiscatory-risk/2714/1) separates hashed from bare outputs for recovery. [shinobi, 2026-07-24](https://delvingbitcoin.org/t/post-quantum-recovery-of-hashed-addresses-with-no-confiscatory-risk/2714/2) discusses the internal Taproot key
and conjectures 100% coverage except P2PK and custom bare scripts under extra secrecy assumptions.
This is a conditional recovery argument.

[duncan0k, 2026-11-24](https://delvingbitcoin.org/t/post-quantum-recovery-framework/3099/2) sets P2TR apart. At 975,019 the lower bound for the group without an accidental secret is
47,351,492 outputs, 6,942,209 BTC (34.5%). It comprises 44,688,046 matched hashed outputs with
5,227,522 BTC, 44,972 P2PK with 1,714,619 BTC and 2,618,474 bare multisig with 68 BTC. Unmatched
hashes give an upper bound of 63,173,680 outputs with 12,941,835 BTC (64.4%) for a remaining secret.
P2TR has 53,016,095 outputs with 222,545 BTC. Other forms have 117,480 with 2,618 BTC.
There are 163,658,747 outputs in all. Revealed P2WSH accounts for 749,474 BTC and P2SH matching
a revealed script but no nested key wrapper for 371,870 BTC. Neither row is a count of multisig.

[Vincent, 2026-12-06](https://delvingbitcoin.org/t/post-quantum-recovery-framework/3099/3) counts the Taproot output key as visible and leaves the availability of a recovery proof unknown.
[Vincent, 2026-12-05](https://delvingbitcoin.org/t/missing-a-migration-deadline-should-not-cost-you-your-bitcoin/3225/1) tests the same signed payment with and without a matching proof on a private chain. The ordinary
rules accept both blocks. The modified rules accept only the one carrying the proof. [Vincent, 2026-12-06](https://delvingbitcoin.org/t/missing-a-migration-deadline-should-not-cost-you-your-bitcoin/3225/2) changes the destination.
The modified rules reject the first proof on the second payment and accept a fresh proof.
[Vincent, 2026-12-06](https://delvingbitcoin.org/t/676-byte-knowledge-asymmetry-utxo-rescue-and-stateless-lattice-pq-mpc-for-legacy-supply-migration/3116/3) separately asks what the disclosure of an account extended key would leave provable.
[Teneti, 2026-12-04](https://delvingbitcoin.org/t/ownership-continuity-attestations-for-post-quantum-migration-hash-based-no-consensus-changes/3173/1) distinguishes a prior commitment from a new spending rule and treats early P2PK and
reused addresses as cases with public keys.

[sorukumar, 2026-12-10](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/5) finds 163,658,747 outputs and 20,109,207.36373994 BTC at 975,019. The exposed amount is
7,164,124.05 BTC. The classification moves 21 outputs with 68,874 sats from nonstandard to bare multisig.
The post also sizes two choices in script extraction. Extra script forms add 1 P2SH output of 5,500 sats
and no P2WSH. Counting every push of key length in the specified tapscripts adds 18 outputs of
0.0049 BTC compared with the author's signature-opcode rule.

## Spending from the same address

[shridlock, 2026-12-05](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/2) at block 978,760 counts a hash address once an input has spent from that address. The source is public history
through October and a node for later blocks. No key matching across types enters this first count.
Including the visible types gives **7,273,447 BTC**, 36.1% of 20,120,897.97 BTC, before filling a gap
in the history. The four spent-from rows follow.

| Source | Class | BTC | Share of class |
|---|---|---|---|
| [shridlock](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/2) | P2PKH | 1,160,338 | 25.9% |
| [shridlock](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/2) | P2WPKH | 2,245,781 | 27.0% |
| [shridlock](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/2) | P2SH | 1,153,754 | 31.6% |
| [shridlock](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/2) | P2WSH | 798,011 | 45.6% |

[shridlock, 2026-12-05](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/2) also gives 205,975.95 BTC in P2TR, 1,709,518.79 in P2PK, 67.48 in bare multisig and
2,618.15 outside the count. Over 3,741 blocks the unspent total rose 11,690.61 BTC against 11,690.63
in subsidy. The reported changes include a fall of 16,569 BTC in P2TR and a rise of about 108,000 BTC
in the P2WPKH comparison. The two P2WPKH columns use different rules.

[shridlock, 2026-12-05](https://delvingbitcoin.org/t/after-the-joint-statement-what-wallets-should-tell-everyday-users-about-quantum-exposure-right-now/3197/2) puts 5.36M BTC on 8.9M spent-from hash addresses and 0.21M in Taproot. History for addresses
empty on 24 October was limited to spends since 22 January, leaving 0.77M BTC in question, hence
5.36M to 6.13M. For P2WPKH outputs created in the last year, 1.66M of 3.35M BTC was on spent-from
addresses. Of the spent-from hash balance, 624 addresses accounted for 3.55M BTC, including 62 with
2.24M. The remainder was 1.81M BTC.

[shridlock, 2026-12-06](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/1) checks the past of 1,779,675 addresses and finds prior spends for 16,182 with 4,029 BTC.
The rounded figure stays 5.36M. At 978,760, of 51,965,403 funded hash addresses, the first list of
9,062,350 consists of 8,920,673 spent from, 37,856 shown only elsewhere on Bitcoin and 103,821
matched only on Bitcoin Cash. The page handles Taproot separately. [sorukumar, 2026-12-10](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/5) gets the same 8,920,673
at 978,760 and gives **5,361,749 BTC**.

[shridlock, 2026-12-06](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/1) compares 257,468 addresses from the node with 257,448 found in the older data.
The remaining 20 were disclosures through another form. All 359,918 pre-split addresses tested were
in the Bitcoin Cash data. The page test covered 1,405 addresses. The post estimates about 3 false
matches per 100 million queries from the use of 6 bytes of a hash.

## Output age, concentration and repeat use

[conduition, 2026-09-30](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/38) estimates roughly `2/3 of the coin supply protected by a hash`. [conduition, 2026-10-02](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/40) allows for
disclosure outside the chain. [shridlock, 2026-12-07](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/48) gets 12.84M of 20.12M BTC (64%) on hash addresses never spent
from at 978,760. About three quarters of that balance is over a year old. [gepittman, 2026-12-09](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/52) discusses the
same 64% when comparing designs.

| Source | Age of the unspent output | Hashed BTC | Of which spent from, BTC | Share |
|---|---|---|---|---|
| [shridlock](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/48) | Under 1 year | 6.34M | 2.97M | 47% |
| [shridlock](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/48) | 1 to 3 years | 5.14M | 1.03M | 20% |
| [shridlock](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/48) | Over 3 years | 6.73M | 1.36M | 20% |

[shridlock, 2026-12-07](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/48) restricts the first two bands to outputs below 1 BTC and gets 20% and 14% by value.
By count, 41% of hash outputs under 1 BTC are on spent-from addresses. By address balance the value
shares are 17% below 1,000 BTC, 49% at 1,000 or above and 72% at 10,000 or above. The post gives
the 1,000 BTC threshold for the 624 addresses with 3.55M. Of the 62 with 2.24M, a separately labelled
subset of 22 accounts for 1.23M. In the next 343 blocks a net 296,000 BTC (13%) left the 62,
including 248,598 BTC from one. The post reports six previously unspent destinations in blocks
979,022 to 979,037. Labels are outside our measurement.

[shridlock, 2026-12-07](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/48) counts 10.7M new P2WPKH outputs in blocks 976,881 to 978,896. Of these, 42% pay an
address spent from in the same transaction, called change in the post. Another reported share is
20% to addresses spent from earlier, a floor with only three weeks of history. Of transactions with
that change, 86% involve 1,998 addresses each spent from more than 50 times. Another 351,604
addresses with 1 to 5 spends received more payments. Across 45,404 blocks from 23 January to
5 December, 90% of spent-from single-key addresses (P2PKH, P2WPKH, P2TR, P2PK) were spent from
once and supplied 24% of inputs. A share of 0.01% supplied 41%.

[shridlock, 2026-12-08](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/32) counts each key once per transaction in P2PKH and P2WPKH spends including nested forms,
blocks 933,846 to 978,911. Of keys, 91% signed once. Of signings, 68.5% repeated an earlier
disclosure in the window. The busiest 10 keys account for 18% of signings, the busiest 100 for
31.5%, each with over 100,000 transactions. Removing the latter gives 54% repeat use. In 60 sampled blocks, the busiest ten had 61,925
transactions with a data output. Already public keys signed for 92% of value, 69% for spends below
10 BTC. Ten keys moved half of the sampled value. The whole-history estimate at 978,760 is 27 to 30% of the unspent key-hash value.

## P2PK stock and flow

[shridlock, 2026-12-05](https://delvingbitcoin.org/t/2009-a-5-year-exit-for-the-early-p2pk-coins-instead-of-a-freeze-and-p2pk-spend-stats-2018-2026/3199/1) finds 1,709,518.79 BTC, 44,439 outputs and 37,517 distinct keys at 978,760, about
8.5% of all unspent value. The largest output is about 3,233 BTC. The large inputs are at least 50 BTC. For the flow the post sums
inputs spending P2PK by date and checks against node history from 975,020. Its monthly series and
query are in the same post.

| Source | Period | BTC spent | From large inputs, BTC |
|---|---|---|---|
| [shridlock](https://delvingbitcoin.org/t/2009-a-5-year-exit-for-the-early-p2pk-coins-instead-of-a-freeze-and-p2pk-spend-stats-2018-2026/3199/1) | 2018 | 8,029 | 7,751 |
| [shridlock](https://delvingbitcoin.org/t/2009-a-5-year-exit-for-the-early-p2pk-coins-instead-of-a-freeze-and-p2pk-spend-stats-2018-2026/3199/1) | 2019 | 4,500 | 4,301 |
| [shridlock](https://delvingbitcoin.org/t/2009-a-5-year-exit-for-the-early-p2pk-coins-instead-of-a-freeze-and-p2pk-spend-stats-2018-2026/3199/1) | 2020 | 6,795 | 6,697 |
| [shridlock](https://delvingbitcoin.org/t/2009-a-5-year-exit-for-the-early-p2pk-coins-instead-of-a-freeze-and-p2pk-spend-stats-2018-2026/3199/1) | 2021 | 11,824 | 11,254 |
| [shridlock](https://delvingbitcoin.org/t/2009-a-5-year-exit-for-the-early-p2pk-coins-instead-of-a-freeze-and-p2pk-spend-stats-2018-2026/3199/1) | 2022 | 1,448 | 1,400 |
| [shridlock](https://delvingbitcoin.org/t/2009-a-5-year-exit-for-the-early-p2pk-coins-instead-of-a-freeze-and-p2pk-spend-stats-2018-2026/3199/1) | 2023 | 1,851 | 1,650 |
| [shridlock](https://delvingbitcoin.org/t/2009-a-5-year-exit-for-the-early-p2pk-coins-instead-of-a-freeze-and-p2pk-spend-stats-2018-2026/3199/1) | 2024 | 11,725 | 10,200 |
| [shridlock](https://delvingbitcoin.org/t/2009-a-5-year-exit-for-the-early-p2pk-coins-instead-of-a-freeze-and-p2pk-spend-stats-2018-2026/3199/1) | 2025 | 2,378 | 500 |
| [shridlock](https://delvingbitcoin.org/t/2009-a-5-year-exit-for-the-early-p2pk-coins-instead-of-a-freeze-and-p2pk-spend-stats-2018-2026/3199/1) | 2026 through 2 December | 3,801 | 2,900 |
| [shridlock](https://delvingbitcoin.org/t/2009-a-5-year-exit-for-the-early-p2pk-coins-instead-of-a-freeze-and-p2pk-spend-stats-2018-2026/3199/1) | 3 to 4 December 2026 through 978,806 | 6,500 | 6,500 |

[shridlock, 2026-12-05](https://delvingbitcoin.org/t/2009-a-5-year-exit-for-the-early-p2pk-coins-instead-of-a-freeze-and-p2pk-spend-stats-2018-2026/3199/1) reports 52,351 BTC from 2018 through 2 December 2026, 5,869 per year or 0.11 per block.
From 978,573 through 978,806 the count is 130 rewards of 50 BTC each, on distinct keys, including
125 from 15 December 2009 to 10 January 2010. [shridlock, 2026-12-05](https://delvingbitcoin.org/t/2009-a-5-year-exit-for-the-early-p2pk-coins-instead-of-a-freeze-and-p2pk-spend-stats-2018-2026/3199/3) rounds the flow from 2018 through 978,806
to about 58,850 BTC, about 3%.

[shridlock, 2026-12-07](https://delvingbitcoin.org/t/2009-a-5-year-exit-for-the-early-p2pk-coins-instead-of-a-freeze-and-p2pk-spend-stats-2018-2026/3199/8) splits rewards unspent on Bitcoin at 978,760 and checks copies on Bitcoin Cash through
6 December 2026. Of 1,087 rewards of 2011 and 2012, copies of 23 worth 1,153.54 BTC were spent
there in 2020. The 32,845 rewards of 2009 and 2010 are on as many keys and total 1,642,150 BTC.
The post reports 21,923 on an earlier list covering the first 50,000 blocks. No spend of those
early rewards or other use of those keys was found on Bitcoin Cash. On Bitcoin, 211 of those
rewards worth 10,550 BTC moved by 979,094.

## Keys found only on other chains

[shridlock, 2026-12-06](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/1) finds 103,821 addresses with 129,973 BTC at 978,760 using Bitcoin Cash through May 2024.
The subset from 100 BTC upwards is 206 addresses with 84,714 BTC.

[shridlock, 2026-12-06](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/3) splits that count. Of the addresses, 63,942 still have a pre-split coin and account for
123,161 BTC. Of those, 60,040 spent once on Bitcoin Cash through 13 May 2024, including 38,663
in 2017. Both vintages of coins occur on 1,569 addresses with 95,155 BTC. Of the other 39,879
addresses, 10,078 saw their last Bitcoin Cash spend in 2022 or later. For 69% the first Bitcoin
payment and first Bitcoin Cash spend are in the same year, against 14% for random pairs.

[shridlock, 2026-12-07](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/5) extends Bitcoin Cash through 980,570. In the overlap the node finds all 10,000,006 script
addresses and 55,685,060 of 55,907,646 key addresses. The 222,586 others include 222,585 bare
multisig cases and one P2PK case. The key is in the previous output. All were also visible on Bitcoin.
The post notes 563 more script addresses with different representations.

| Source | Bitcoin block | Coverage for matches absent on Bitcoin | Addresses | BTC |
|---|---|---|---|---|
| [shridlock](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/1) | 978,760 | Bitcoin Cash through May 2024 | 103,821 | 129,973 |
| [shridlock](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/5) | 979,074 | Same cutoff | 103,660 | 128,941 |
| [shridlock](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/5) | 979,074 | Bitcoin Cash through 6 December 2026 | 108,251 | 129,583 |
| [shridlock](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/5) | 979,074 | Also Litecoin, Dogecoin, Dash and Zcash | 111,780 | 129,713 |
| [shridlock](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/8) | 979,107 | Before expanding Bitcoin matches | 111,779 | 129,693 |
| [shridlock](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/8) | 979,179 | Expanded Bitcoin matches | 111,631 | 129,653 |

[shridlock, 2026-12-07](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/5) reports a net movement of 1,033 BTC between the first two snapshots. At 979,074 the
extension adds 4,591 addresses with 642 BTC. The four other chains add 3,529 with 130 BTC,
each through its own cutoff. Grouping addresses used together as inputs yields at most about
71,000 groups in the Bitcoin Cash count, 33 accounting for half the value and 24 for at least
1,000 BTC each. Common inputs do not establish common control.

## Lists at nearby heights

[shridlock, 2026-12-07](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/8) counts funded scriptPubKeys. At 979,107 there are 8,953,061 Bitcoin matches with
4,989,525 BTC, split into 3,865,678 P2PKH, 1,042,848 P2SH, 3,948,349 P2WPKH and 96,186 P2WSH.
The original list uses the published encoding, omits x-only matches and misses some keys in
older scripts. The combined list has 9,064,840 entries. Without a file carried over from earlier lists,
2,468 are missing. Of those labelled other-chain only, 140 with 29 BTC also have a Bitcoin spend
in another form.

[shridlock, 2026-12-07](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/8) then matches across script forms (144 P2WSH addresses with 2,979 BTC) and between key hashes
(6,391 with 552 BTC), adding 6,535 addresses with 3,531 BTC. Including keys spent through wrappers
adds another 1,334 with 287 BTC. Applied at 979,107 the expansion adds **7,869 with 3,818 BTC**.
At 979,179 it brings in 7,862 addresses, making 9,075,386 entries across chains. The reverse direction
from a public key to its never-spent wrapper remains open in the list.

[sorukumar, 2026-12-10](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/13) reads full Bitcoin history at 979,107 and matches input keys as published. The result is
**8,971,692 addresses with 4,994,094.21 BTC**. This includes 96,328 P2WSH and 7,828,179 key-hash
addresses. The post gives 1,042,848 P2SH spent from and another 4,337 P2SH matches.

[LearnBitcoin.com, 2026-12-08](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/11) compares a Bitcoin spend index at 978,978 with the list fingerprints at 979,179.
Of 52,005,813 funded hash addresses, 8,864,921 with 5,262,279 BTC occur in both. The post attributes
61,435 with 90,982 BTC to the 201 blocks between them, 155,995 with 130,640 BTC to matches without
an own spend, and 3,283 with 3,036 BTC to a script filter requiring a key and CHECKSIG.

## Later receipts and the same-block comparison

[LearnBitcoin.com, 2026-12-11](https://delvingbitcoin.org/t/after-the-joint-statement-what-wallets-should-tell-everyday-users-about-quantum-exposure-right-now/3197/10) reports 0.01 BTC received at 979,638 and spent at 979,640 before 105,901.64 BTC arrived
at 979,677. The post classifies that destination at rest and a second destination with 80,000 BTC
and no spend as exposed on spend. This example postdates our snapshot.

[benedikt, 2026-12-09](https://delvingbitcoin.org/t/practical-quantum-safe-bitcoin/3228/3) discusses reuse of one-time locks. [sorukumar, 2026-12-09](https://delvingbitcoin.org/t/practical-quantum-safe-bitcoin/3228/4) counts 4,371 PQSB spends from 4,368 locks
in blocks 978,000 to 979,429, spending 0.136 BTC. The median input was 1,500 sat and the largest
430,004 sat. The post gives 4,351 uses of the 1,985 byte form, 1 of the 2,526 byte form, 11 of
the 2,686 byte form and 1 of the 2,848 byte form. Three locks were used twice, exposing 15 to 18
openings of 79. On 4 spent locks, 110 of 122 outstanding payments (306,726 sat in all) came after
first use. One lock accounts for 110 outputs of 330 sat, 100 paid later. The 2,205 byte lock received
9 later payments. This is a count of that construction alone.

[vnprc, 2026-12-10](https://delvingbitcoin.org/t/covenants-can-smooth-a-pq-migration-but-cannot-make-it-cheap/3489/1) takes the public output-type snapshot at 978,959 and models 161.66 million outputs.
Of these 54.74 million P2PK, P2TR and bare multisig outputs show keys by type. This is a floor
by output count. The type table does not measure reuse.

**Other denominators.** [zkchesterton, 2026-12-08](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/50) uses about 170M outputs to estimate migration time.
[EthanHeilman, 2026-12-08](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/53) cites about 90% of outputs below 0.01 BTC and 49.1% below 1000 satoshis.
[reiartur, 2026-12-10](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/129) puts 121 million outputs below 0.001 BTC at 0.05% of supply.
[Specter1, 2026-12-11](https://delvingbitcoin.org/t/the-need-for-an-expectation-of-ecc-disabling-in-new-output-types/3485/57) puts Taproot below 10% of spent inputs. These figures concern size or use.
None measures the share of unspent value with a published key.

## Where counts differ

- [ahmedraza, 2026-06-27](https://delvingbitcoin.org/t/quantum-sunset-economics-a-working-paper-analyzing-pact-adoption/2645/4) changes the rule for both script hashes. That revision accounts for the change from
  25.30 to 35.30 percent within the study. The separate P2TR sensitivity changes the question again.
  The address expansion and the two rounded P2WSH amounts are kept as reported.
- [sorukumar, 2026-12-10](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/5) measures a gap of 630.07 BTC below duncan0k at the same height. The key-hash types and P2SH
  are 739.58 lower with fewer push positions and only the published encoding. The script-only P2SH gap
  is 2 outputs with 15,500 sats. P2WSH is 109.51 higher. A control-block filter appears to miss
  12 native scripts with 308 outputs and 109.54 BTC. The opposing net 0.03 BTC in 8 outputs is not
  reconciled.
- [duncan0k, 2026-12-05](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/3) counts 207 P2PK spends from 975,020 to 978,760. Of these, 101 were created within the
  interval. Of the other 106, three were created after the list used for the first count.
  [shridlock, 2026-12-05](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/4) confirms the earlier list stopped at 972,967. Its 103 spends moved 5,100.02005 BTC.
  The three add 17,465 sat and the 101 add 812,803 sat. All 207 spent 5,100.02835268 BTC.
  Subtracting 5,100.02022465 BTC for the 106 and adding 31,300 sat in 40 new unspent outputs
  reproduces 1,709,518.79 BTC to cents. From the earlier list to 978,760 the post also counts 148
  new P2PK outputs totalling 0.012 BTC, of which 44 remained unspent.
- [shridlock, 2026-12-06](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/1) fills a history gap for spends from the same address. This leaves other-address matches
  and other-chain matches separate. [shridlock, 2026-12-07](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/8) expands which forms count on Bitcoin. A higher Bitcoin
  count can therefore reduce the other-chain-only count even with unchanged balances.
- [shridlock, 2026-12-08](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/12) puts 129,503 BTC of the 130,640 BTC at the earlier height on addresses matched only
  on other chains, about 129,500 BTC. The same set has 129,653 BTC later. About 1,100 BTC belongs
  to Bitcoin matches across forms. The reply asks whether two never-spent P2WSH addresses worth
  2,976 BTC, with scripts seen as multisig through another form, are in the 3,036 BTC row.
  The classification is not reconciled.
- [sorukumar, 2026-12-10](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/13) puts the excess over the expanded list at about 752 BTC at 979,107, about 724 explained.
  The P2SH difference comprises 4,126 wrapped keys worth 546.10 BTC and 211 scripts worth 1.57 BTC.
  Of the former, 3,936 with 530.87 BTC have a key-hash spend. P2WSH is 96,328 against 96,330.
  Key-hash addresses are 6,427 higher than 7,821,752. At most 5,480 addresses with 173.49 BTC
  come from older scripts first seen before 933,344. Another 966 with 2.40 BTC match x-only keys.
  The upper bound may include later disclosures. The remainder is not reconciled.

## Beside our snapshot

The column headed Here uses [our measurement](../exposure-census/) at block 978,959. Previous amounts
are as printed. We compare confirmed Bitcoin publications with publications, and a spend from the same
address with our inference from the shape of an input. A difference between heights is not a flow.
An intersection cannot be recovered from either set of totals alone.

| Post and block or date | Measure | Earlier | Here | Scope of the comparison |
|---|---|---|---|---|
| [ClaraShk](https://delvingbitcoin.org/t/bitcoin-and-quantum-computing/1730/1), 2025-05-28 | Potential share and BTC | 20-50%, 4-10 million | 35.73% / 7,189,753.43 | Range for circulation. Our denominator is unspent value. |
| [cryptoquick](https://delvingbitcoin.org/t/changes-to-bip-360-pay-to-quantum-resistant-hash-p2qrh/1811/26), 2025-07-24 | P2TR versus P2PK or reuse, BTC | 150K vs. 1.7M | 201,437.05 / 1,702,868.79 | We give P2PK alone in the second position. Earlier split and block unspecified. |
| [ahmedraza](https://delvingbitcoin.org/t/quantum-sunset-economics-a-working-paper-analyzing-pact-adoption/2645/4), 2026-06-27 | Initial and revised shares | 25.30 and 35.30 percent | 35.73% | Script hashes added after use. Our match can come from another script. |
| [ahmedraza](https://delvingbitcoin.org/t/quantum-sunset-economics-a-working-paper-analyzing-pact-adoption/2645/4), 2026-06-27 | P2SH and P2WSH added, BTC | 1.3 million and 685,000 | 1,201,703.17 / 774,282.60 | Same-address comparison by input shape. The datasets differ. |
| [ahmedraza](https://delvingbitcoin.org/t/quantum-sunset-economics-a-working-paper-analyzing-pact-adoption/2645/4), 2026-06-27 | P2SH, single key share | 26.6 percent | 73.03% | Our numerator is the wrapped key program. The proxy is different. |
| [ahmedraza](https://delvingbitcoin.org/t/quantum-sunset-economics-a-working-paper-analyzing-pact-adoption/2645/4), 2026-06-27 | Both script hashes, multisig or other | 82.4 percent | 55.58% | Our remainder includes unopened wrappers. Different proxy, not reconciled. |
| [ahmedraza](https://delvingbitcoin.org/t/quantum-sunset-economics-a-working-paper-analyzing-pact-adoption/2645/4), 2026-06-27 | P2TR only after spend, BTC and share | 6,854,421, 34.57 percent | No counterpart | We do not count spends from Taproot for this purpose. |
| [duncan0k](https://delvingbitcoin.org/t/standardizing-an-exposure-classification-for-existing-outputs-pre-bip/2866/1), 2026-09-03 | Published range | 25% to over 34% | 35.73% | Multiple rules and dates, not reconciled. |
| [laudzakusuma](https://delvingbitcoin.org/t/676-byte-knowledge-asymmetry-utxo-rescue-and-stateless-lattice-pq-mpc-for-legacy-supply-migration/3116/1), 2026-11-24 | Exposed or facing a freeze | 34% | 35.73% | No freeze assumption here. |
| [DeepakGhengat](https://delvingbitcoin.org/t/making-bitcoin-and-elliptic-curve-assets-quantum-safe-a-comprehensive-migration-roadmap/3266/1), 2026-12-06 | On chain, BTC and share | 7.16 million, 35.6% | 7,189,753.43 / 35.73% | No earlier block or detailed rule, not reconciled. |
| [burmese](https://delvingbitcoin.org/t/discussion-a-pre-announced-opt-in-chain-split-as-the-endgame-for-quantum-vulnerable-legacy-outputs/3265/1), 2026-12-06 | P2PK, BTC | 1.7M | 1,702,868.79 | Same rounded order of magnitude. No height given. |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1), 975,019 | Unspent BTC | 20,109,207.36 | 20,121,519.84 | Different heights. |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1), 975,019 | Exposed BTC and share | 7,164,754.12, 35.6% | 7,189,753.43 / 35.73% | Same broad split. Change not reconciled. |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1), 975,019 | Visible by type, BTC | 1,937,232.46 | 1,904,364.13 | Net balance change across three types. Flows not reconciled. |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1), 975,019 | Matched hashes, BTC | 5,227,521.66 | 5,285,389.29 | Different heights, encodings and script tests. Not reconciled. |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1), 975,019 | P2PKH, matched / total BTC | 1,162,510.91 / 4,502,293.81 | 1,160,050.12 / 4,460,409.19 | Six encodings there. We do not expand compressed keys. |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1), 975,019 | P2WPKH, matched / total BTC | 2,137,831.72 / 8,310,066.71 | 2,148,766.68 / 8,351,812.26 | Same encoding difference. Not reconciled. |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1), 975,019 | P2SH, matched / total BTC | 1,177,704.69 / 3,678,167.10 | 1,202,287.00 / 3,646,770.39 | Wrapper and script matches. Not reconciled. |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1), 975,019 | P2WSH, matched / total BTC | 749,474.34 / 1,678,829.15 | 774,285.49 / 1,755,536.53 | Different treatment of witness tails. Not reconciled. |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1), 975,019 | P2TR / P2PK / bare multisig, BTC | 222,545.28 / 1,714,618.81 / 68.36 | 201,437.05 / 1,702,868.79 / 58.29 | By type. Only part of the P2PK interval is reconciled. |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1), 975,019 | Other BTC | 2,618.15 | 2,627.34 | Outside both exposed totals. |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1), 975,019 | Keys reused across forms or encodings | 40,385 / 189,857 / 5,011 | No counterpart | Our counts are per funded script. No historical key pairs. |
| [duncan0k](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/1), 975,019 | Live shared hashes and BTC | 6,927 / 93,972.89 | No counterpart | We keep the two classes separate. |
| [duncan0k](https://delvingbitcoin.org/t/post-quantum-recovery-framework/3099/2), 975,019 | Exposed except P2TR, outputs / BTC | 47,351,492 / 6,942,209 | 46,453,075 / 6,988,316.37 | Same subtraction, no recovery inference. |
| [duncan0k](https://delvingbitcoin.org/t/post-quantum-recovery-framework/3099/2), 975,019 | Matched / unmatched hashed outputs | 44,688,046 / 63,173,680 | 43,967,636 / 62,945,818 | Different extraction rules and height. |
| [duncan0k](https://delvingbitcoin.org/t/post-quantum-recovery-framework/3099/2), 975,019 | Unmatched BTC and share of all | 12,941,835 / 64.4% | 12,929,139.07 / 64.26% | An undiscovered publication can move value out of this row. |
| [duncan0k](https://delvingbitcoin.org/t/post-quantum-recovery-framework/3099/2), 975,019 | P2SH excluding key wrappers, BTC | 371,870 | 324,235.94 | We classify the earliest match. Not reconciled. |
| [duncan0k](https://delvingbitcoin.org/t/post-quantum-recovery-framework/3099/2), 975,019 | P2PK / P2TR / bare multisig outputs | 44,972 / 53,016,095 / 2,618,474 | 44,331 / 52,258,901 / 2,441,108 | Different heights. |
| [duncan0k](https://delvingbitcoin.org/t/post-quantum-recovery-framework/3099/2), 975,019 | Other / all outputs | 117,480 / 163,658,747 | 246,663 / 161,904,457 | Remainder and snapshot size. |
| [sorukumar](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/5), 975,019 | Exposed BTC | 7,164,124.05 | 7,189,753.43 | The earlier comparison isolates extraction differences at one height. Our gap is not reconciled. |
| [shridlock](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/2), 978,760 | Unspent BTC | 20,120,897.97 | 20,121,519.84 | Different heights. |
| [shridlock](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/2), 978,760 | Initial public BTC and share | 7,273,447 / 36.1% | 7,187,137.76 / 35.72% | Visible plus own spend shape here. Earlier history incomplete. |
| [shridlock](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/2), 978,760 | Spent from, P2PKH / P2WPKH BTC | 1,160,338 / 2,245,781 | 1,158,519.20 / 2,148,268.66 | Initial rows only. Not reconciled. |
| [shridlock](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/2), 978,760 | Spent from, P2SH / P2WSH BTC | 1,153,754 / 798,011 | 1,201,703.17 / 774,282.60 | Initial rows only. Not reconciled. |
| [shridlock](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/2), 978,760 | P2TR / bare multisig / other BTC | 205,975.95 / 67.48 / 2,618.15 | 201,437.05 / 58.29 / 2,627.34 | By type. Later flows not reconciled. |
| [shridlock](https://delvingbitcoin.org/t/after-the-joint-statement-what-wallets-should-tell-everyday-users-about-quantum-exposure-right-now/3197/2), 978,760 | Initial spent-from range, BTC | 5.36M to 6.13M | 5,282,773.63 | Gap in history later filled. Our balance is lower. |
| [shridlock](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/1), 978,760 | Funded / spent-from hash addresses | 51,965,403 / 8,920,673 | 51,990,655 / 8,918,769 | We count scripts and infer the spend. Not reconciled. |
| [sorukumar](https://delvingbitcoin.org/t/how-much-btc-sits-behind-keys-or-scripts-already-on-chain-block-975-019/3088/5), 978,760 | Spent-from addresses and BTC | 8,920,673 / 5,361,749 | 8,918,769 / 5,282,773.63 | Same earlier count as shridlock. Our difference is not reconciled. |
| [shridlock](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/1), 978,760 | Shown elsewhere only on Bitcoin | 37,856 | 57,333 | We test additional positions and forms. Not reconciled. |
| [shridlock](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/1), 978,760 | All entries including other chains | 9,062,350 | No counterpart | Mixed coverage. The last group is outside our scan. |
| [conduition](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/38), 2026-09-30 | Supply behind a hash | 2/3 | 64.26% | Our share requires no matching publication in the positions tested. |
| [shridlock](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/48), 978,760 | Never spent from, BTC and share | 12.84M / 64% | 12,931,754.73 / 64.27% | Our balance includes elsewhere-only matches. |
| [shridlock](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/48), 978,760 | Spent from by output age | 47% / 20% / 20% | No counterpart | Rolling years. We have calendar years and first payment dates. |
| [shridlock](https://delvingbitcoin.org/t/after-the-joint-statement-what-wallets-should-tell-everyday-users-about-quantum-exposure-right-now/3197/2), 978,760 | Recent P2WPKH, spent from / total BTC | 1.66M / 3.35M | No counterpart | The trailing year cannot be recovered from calendar years. |
| [shridlock](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/48), 978,760 | At least 1,000 BTC, addresses and BTC | 624 / 3.55M | 613 / 3,522,080.11 | We include all matched scripts. Not reconciled. |
| [shridlock](https://delvingbitcoin.org/t/after-the-joint-statement-what-wallets-should-tell-everyday-users-about-quantum-exposure-right-now/3197/2), 978,760 | Larger subset, addresses and BTC | 62 / 2.24M | 62 / 2,247,281.02 | We use at least 10,000 BTC. Earlier cutoff for this subset is implicit. |
| [shridlock](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/48), 978,760 | Share below 1,000 BTC | 17% | 16.15% | Spent from there and all matches here. Threshold applies to script balance. |
| [shridlock](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/48), 978,760 | Share from 1,000 BTC / from 10,000 BTC | 49% / 72% | 48.28% / 71.80% | Our shares use matched and unmatched balances in the same bands. |
| [shridlock](https://delvingbitcoin.org/t/2009-a-5-year-exit-for-the-early-p2pk-coins-instead-of-a-freeze-and-p2pk-spend-stats-2018-2026/3199/1), 978,760 | P2PK, outputs / keys / BTC | 44,439 / 37,517 / 1,709,518.79 | 44,331 / 37,399 / 1,702,868.79 | Net decrease. Spends and additions not reconciled. |
| [shridlock](https://delvingbitcoin.org/t/2009-a-5-year-exit-for-the-early-p2pk-coins-instead-of-a-freeze-and-p2pk-spend-stats-2018-2026/3199/1), 978,760 | Largest P2PK output, BTC | 3,233 | 3,233.17 | The largest key balance here consists of one output. |
| [shridlock](https://delvingbitcoin.org/t/2009-a-5-year-exit-for-the-early-p2pk-coins-instead-of-a-freeze-and-p2pk-spend-stats-2018-2026/3199/8), 978,760 | Early rewards, outputs and BTC | 32,845 / 1,642,150 | 32,712 / 1,635,499.91 | First two years by header time here. Not reconciled. |
| [shridlock](https://delvingbitcoin.org/t/2009-a-5-year-exit-for-the-early-p2pk-coins-instead-of-a-freeze-and-p2pk-spend-stats-2018-2026/3199/8), 978,760 | Next two years of rewards, outputs | 1,087 | 1,087 | Equal count. Membership not tested. |
| [shridlock](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/32), 978,760 | Key-hash BTC, spent-from share | 27 to 30% | 25.81% | Our spend route is inferred. Not reconciled. |
| [LearnBitcoin.com](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/11), 978,978 | Funded hash addresses | 52,005,813 | 51,990,655 | Different heights. The reported intersection is a separate quantity. |
| [shridlock](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/8), 979,107 | Bitcoin list, scripts and BTC | 8,953,061 / 4,989,525 | 8,976,102 / 5,285,389.29 | Before the form expansion. Later balances and history gaps, not reconciled. |
| [shridlock](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/8), 979,107 | P2PKH / P2SH / P2WPKH / P2WSH scripts | 3,865,678 / 1,042,848 / 3,948,349 / 96,186 | 3,874,102 / 1,050,918 / 3,954,557 / 96,525 | Same four classes. Rules and height differ. |
| [shridlock](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/8), 979,107 | Added by extending matches, addresses and BTC | 7,869 / 3,818 | No counterpart | An increment at one height, not a new balance. We did not run the narrower rule. |
| [sorukumar](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/13), 979,107 | Full history, addresses and BTC | 8,971,692 / 4,994,094.21 | 8,976,102 / 5,285,389.29 | Includes x-only matches. Different height and encodings, not reconciled. |
| [zkchesterton](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/50), 2026-12-08 | Outputs used for migration timing | 170M | 161,904,457 | Approximate input to a capacity estimate. No height specified. |
| [vnprc](https://delvingbitcoin.org/t/covenants-can-smooth-a-pq-migration-but-cannot-make-it-cheap/3489/1), 978,959 | Modeled / visible outputs | 161.66 million / 54.74 million | 161,657,794 / 54,744,340 | Both agree after rounding. Our exact counts come from the type table. |

## Checking the sources

Rebuild the topic export with [the map's fetch script](../forum-map/fetch_forum.py), then run from this folder.

```
python3 -I -B check_links.py ../forum-map/forum-export
```

[check_links.py](check_links.py) reads the topic index and splits each file at post headers. It checks
the author, date, full post link, numerical quotations and phrases in code type against that post alone.
It checks the proposal link where the post gives it. It also checks the sources of the comparison table.
The check cannot establish that an interpretation is right or that a linked external study is correct.
The [record](check_links.out) gives the posts used.

The export is a separate input. Its tab-separated index gives the topic number, URL and post count
in the `topic`, `url` and `posts` columns. The Markdown file for each topic is named by its number.
Each post starts with its number, author and date in a level-two heading and a `Link` line.
We searched the indexed topics for amounts,
percentages, script types, spending history, repeated keys, reuse, disclosure and exposure levels.
We grouped updates with the original study and kept their heights. Repetition of the same estimate
is not an independent measurement.
