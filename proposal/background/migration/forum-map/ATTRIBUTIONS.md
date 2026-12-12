# Reading the attributions

We checked 173 readings against 160 distinct posts in the 12 December 2026 export. Each row tests one use of one post.
A post can support several points. We read the reply separately from the text it quotes.
We included the dispute about consensus limits and sampled proposals, objections, revisions and examples in every question.

**Result.** 159 confirmed, 12 weak and 2 wrong.

The verdict describes the original reading. Confirmed means the author makes the point or the indicated part of a joint argument.
Weak means the wording needs a qualification or the author only raises a question. Wrong means the post does not support that point.
The last column gives the evidence and the change, where needed. The map uses the corrected readings.

## Coins that never move

| Post | Reading tested | Verdict | Evidence and disposition |
|---|---|---|---|
| [show1225 2111/1](https://delvingbitcoin.org/t/thoughts-on-a-network-policy-for-quantum-vulnerable-utxos-long-exposure-quantum-attacks/2111/1) | Different rules for exposure by construction and reuse | confirmed | Compares a freeze and a limit for visible keys, and separately considers the treatment of reused addresses. |
| [cykros 3514/2](https://delvingbitcoin.org/t/why-users-won-t-migrate-from-secp256k1/3514/2) | Leave the risk with holders or oppose breaking existing uses | confirmed | Rejects freezing, favors giving people a migration option and leaves residual risk with them. |
| [jesseposner 1811/22](https://delvingbitcoin.org/t/changes-to-bip-360-pay-to-quantum-resistant-hash-p2qrh/1811/22) | Oppose burning, question the scale of a sale | confirmed | Questions both an immediate sale of stolen coins and its effect on prices. The view on burning comes in the next citation. |
| [jesseposner 3338/109](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/109) | Oppose burning, question the scale of a sale | confirmed | Opposes burning while favoring an output that encodes a future condition. |
| [statoshi 2524/1](https://delvingbitcoin.org/t/quantum-attack-game-theory/2524/1) | See wider risks or question the economics of replacing blocks | confirmed | Disputes the claim that temporary volatility exhausts the consequences. The argument itself is linked outside the post. |
| [micah541 2524/2](https://delvingbitcoin.org/t/quantum-attack-game-theory/2524/2) | See wider risks or question the economics of replacing blocks | confirmed | Asks whether the opportunity cost includes rewards still earned in a successful reorganization. |
| [micah541 2524/4](https://delvingbitcoin.org/t/quantum-attack-game-theory/2524/4) | See wider risks or question the economics of replacing blocks | confirmed | Counts the rewards lost in a failed race, distinguishing the winning case. |
| [sipa 1811/27](https://delvingbitcoin.org/t/changes-to-bip-360-pay-to-quantum-resistant-hash-p2qrh/1811/27) | Systemic danger, no general freeze prescription here | confirmed | Argues that widespread remaining exposure can affect the value of migrated balances. |
| [shridlock 3225/3](https://delvingbitcoin.org/t/missing-a-migration-deadline-should-not-cost-you-your-bitcoin/3225/3) | Discuss a cap or queue for some or all exposed coins | confirmed | Proposes a capped line for cases with no independent secret. |
| [shridlock 3199/1](https://delvingbitcoin.org/t/2009-a-5-year-exit-for-the-early-p2pk-coins-instead-of-a-freeze-and-p2pk-spend-stats-2018-2026/3199/1) | Discuss a cap or queue for some or all exposed coins | confirmed | The line opens claims under a shared cap. Once open, claims can still be executed together. |
| [Foxhound 3374/1](https://delvingbitcoin.org/t/contested-recovery-protecting-vulnerable-bitcoin-without-freezing-it/3374/1) | Decay or disputed-claim burn | confirmed | Specifies a two-year counterclaim window and a burn less the challenger’s rising bounty. One signer could also produce both claims. |
| [ViniciusCestarii 2970/2](https://delvingbitcoin.org/t/a-novel-post-quantum-approach-proof-of-decay-cryptographic-half-life-for-unmigrated-dormant-utxos/2970/2) | Challenge decay incentives | confirmed | Describes incentives for coordinated extraction after the grace period and a cost to passive balances. |

## Deadlines for old signatures

| Post | Reading tested | Verdict | Evidence and disposition |
|---|---|---|---|
| [EthanHeilman 1811/21](https://delvingbitcoin.org/t/changes-to-bip-360-pay-to-quantum-resistant-hash-p2qrh/1811/21) | Separate a destination from any general sunset | confirmed | Explicitly separates the destination and signature proposal from a decision about freezing. |
| [AntoineP 3338/1](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/1) | Separate a destination from any general sunset | confirmed | The proposal expressly leaves the treatment of old outputs undecided. |
| [pgoorha 3338/91](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/91) | End old authorization but keep claims open | confirmed | Would close the old signature path after wallet support and allow later claims on independent evidence. |
| [SecondOrder 3122/3](https://delvingbitcoin.org/t/a-bitcoin-quantum-roadmap-combining-bip-361-and-pacts-to-preserve-ownership-rights/3122/3) | End old authorization but keep claims open | confirmed | Separates spending and registration deadlines and explicitly allows indefinite recovery for never-exposed keys. |
| [seed-cat 3514/3](https://delvingbitcoin.org/t/why-users-won-t-migrate-from-secp256k1/3514/3) | Require evidence or condition measures on practical cost | confirmed | Distinguishes a fast inexpensive break from one too costly for broad use. |
| [jsalser 2467/1](https://delvingbitcoin.org/t/post-quantum-migrations-via-commit-then-reveal-ala-bip16-an-alternative-to-sunsetting/2467/1) | Avoid a blanket deadline or preserve an exit | confirmed | Makes the commitment optional. In its absence the old rules continue. |
| [hellostranger 3261/2](https://delvingbitcoin.org/t/post-quantum-succession-for-outputs-that-cannot-migrate-heirs-delegates-and-the-bip-361-cutoff/3261/2) | Design for either outcome | confirmed | Describes a revision making the freeze optional while retaining the succession mechanism. |

## Recovery without prior action

| Post | Reading tested | Verdict | Evidence and disposition |
|---|---|---|---|
| [Vincent 3099/3](https://delvingbitcoin.org/t/post-quantum-recovery-framework/3099/3) | What a scan can show about backups | confirmed | Says a visible Taproot output key cannot distinguish two kinds of backups. |
| [Vincent 3225/1](https://delvingbitcoin.org/t/missing-a-migration-deadline-should-not-cost-you-your-bitcoin/3225/1) | Allow a late seed, derivation or independent-secret proof | confirmed | Tests a seed proof bound to one payment on a selected output. Eligibility stays open. |
| [Vincent 3225/2](https://delvingbitcoin.org/t/missing-a-migration-deadline-should-not-cost-you-your-bitcoin/3225/2) | Allow a late seed, derivation or independent-secret proof | confirmed | A fresh proof made with the test seed changes the result. The imported signing key by itself fails. |
| [Vincent 3122/4](https://delvingbitcoin.org/t/a-bitcoin-quantum-roadmap-combining-bip-361-and-pacts-to-preserve-ownership-rights/3122/4) | Allow a late seed, derivation or independent-secret proof | confirmed | Describes a seed test after both deadlines and asks how to select outputs. |
| [SecondOrder 3122/3](https://delvingbitcoin.org/t/a-bitcoin-quantum-roadmap-combining-bip-361-and-pacts-to-preserve-ownership-rights/3122/3) | Layer routes including hidden keys | confirmed | Adds indefinite recovery where the public key stayed hidden. |
| [shinobi 2714/2](https://delvingbitcoin.org/t/post-quantum-recovery-of-hashed-addresses-with-no-confiscatory-risk/2714/2) | Layer routes including hidden keys | confirmed | Allows any one of several routes subject to secrecy assumptions and exceptions for certain outputs. |
| [adiabat 3099/1](https://delvingbitcoin.org/t/post-quantum-recovery-framework/3099/1) | Sequence stronger then weaker evidence | confirmed | Proposes essential evidence first and accidental evidence later, with a fixed interval or a rule based on output age. |
| [seed-cat 3116/2](https://delvingbitcoin.org/t/676-byte-knowledge-asymmetry-utxo-rescue-and-stateless-lattice-pq-mpc-for-legacy-supply-migration/3116/2) | Flag ineligible backups, shared secrets or indistinguishable signers | weak | Asks for a count and a remedy for pre-BIP 32 outputs. The table now records that question separately from claims about backups. |
| [Vincent 3116/3](https://delvingbitcoin.org/t/676-byte-knowledge-asymmetry-utxo-rescue-and-stateless-lattice-pq-mpc-for-legacy-supply-migration/3116/3) | Flag ineligible backups, shared secrets or indistinguishable signers | confirmed | Asks what remains private given both a shared account xpub and the signing key. |
| [Vincent 3225/4](https://delvingbitcoin.org/t/missing-a-migration-deadline-should-not-cost-you-your-bitcoin/3225/4) | Flag ineligible backups, shared secrets or indistinguishable signers | confirmed | Explicitly accepts the exclusion of a backup containing only a private key. |
| [duncan0k 3099/2](https://delvingbitcoin.org/t/post-quantum-recovery-framework/3099/2) | Flag ineligible backups, shared secrets or indistinguishable signers | weak | The census cannot see retained secrets. The table now distinguishes that measurement limit from a claim of ineligibility. |

## Commit now and reveal later

| Post | Reading tested | Verdict | Evidence and disposition |
|---|---|---|---|
| [JeremyRubin 2419/1](https://delvingbitcoin.org/t/commit-reveal-for-pq-migration/2419/1) | Anchor a payment or authentication before disclosure | confirmed | Describes a commitment window and possible redundant commitments opened later. |
| [shridlock 3199/1](https://delvingbitcoin.org/t/2009-a-5-year-exit-for-the-early-p2pk-coins-instead-of-a-freeze-and-p2pk-spend-stats-2018-2026/3199/1) | Anchor a payment or authentication before disclosure | wrong | This queue publishes a signed payment for a key already visible. Moved it to a separate row for fixing a payment before execution. |
| [jsalser 2467/1](https://delvingbitcoin.org/t/post-quantum-migrations-via-commit-then-reveal-ala-bip16-an-alternative-to-sunsetting/2467/1) | Anchor a payment or authentication before disclosure | confirmed | Anchors the ALL digest separately, waits for depth and gives priority to the earliest valid commitment. |
| [Phlebas 3199/2](https://delvingbitcoin.org/t/2009-a-5-year-exit-for-the-early-p2pk-coins-instead-of-a-freeze-and-p2pk-spend-stats-2018-2026/3199/2) | Use private or pooled evidence of earlier control | weak | Disputes the privacy objection and links elsewhere. The table now records that objection separately from the proposed evidence. |
| [besiktaspokemon 3306/1](https://delvingbitcoin.org/t/pqop-preserving-historical-bitcoin-ownership-through-confidential-pre-quantum-commitments/3306/1) | Use private or pooled evidence of earlier control | confirmed | Commits the ownership message and signature under an aggregated root. Recovery also requires the committed authorization. |
| [hellostranger 3306/4](https://delvingbitcoin.org/t/pqop-preserving-historical-bitcoin-ownership-through-confidential-pre-quantum-commitments/3306/4) | Allow a delayed delegate or heir | confirmed | Suggests a role for an heir with delay and cancellation in the committed policy. |
| [hellostranger 3261/1](https://delvingbitcoin.org/t/post-quantum-succession-for-outputs-that-cannot-migrate-heirs-delegates-and-the-bip-361-cutoff/3261/1) | Allow a delayed delegate or heir | confirmed | A role announces both identifiers of a fixed presigned spend and observes a delay subject to cancellation. |
| [reardencode 2419/2](https://delvingbitcoin.org/t/commit-reveal-for-pq-migration/2419/2) | Test age, exact binding or competing registrations | confirmed | Asks how to establish commitment age. |
| [fairsayan 3306/2](https://delvingbitcoin.org/t/pqop-preserving-historical-bitcoin-ownership-through-confidential-pre-quantum-commitments/3306/2) | Test age, exact binding or competing registrations | confirmed | Suggests two outputs under the same key and a test rejecting a changed output or recovery key. |
| [statoshi 3122/2](https://delvingbitcoin.org/t/a-bitcoin-quantum-roadmap-combining-bip-361-and-pacts-to-preserve-ownership-rights/3122/2) | Question participation or the missed window | confirmed | Questions participation and favors retaining several recovery options. |
| [shridlock 3199/5](https://delvingbitcoin.org/t/2009-a-5-year-exit-for-the-early-p2pk-coins-instead-of-a-freeze-and-p2pk-spend-stats-2018-2026/3199/5) | Question participation or the missed window | confirmed | Retracts the general privacy objection for timely commitments and retains the concern for late cases. |

## The destination and the route into it

| Post | Reading tested | Verdict | Evidence and disposition |
|---|---|---|---|
| [conduition 2603/32](https://delvingbitcoin.org/t/public-key-recovery-for-ec-leaves-in-p2mr-bip-360/2603/32) | Remove the exposed key path for the migration destination | confirmed | Requests a timing solution for P2TRv2 and explicitly welcomes key recovery in P2MR. |
| [conduition 2749/44](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/44) | Remove the exposed key path for the migration destination | confirmed | Requests agreement on P2MR given uncertainty about the old signature path. |
| [moonsettler 1811/31](https://delvingbitcoin.org/t/changes-to-bip-360-pay-to-quantum-resistant-hash-p2qrh/1811/31) | Remove the exposed key path for the migration destination | weak | Favors optional cheap script paths with a backup. This alone does not settle key-path removal. The table now separates that argument. |
| [sjors 3338/21](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/21) | Remove the exposed key path for the migration destination | weak | Gives a possible reason for P2MR with larger keys. The table now describes a conditional argument. |
| [ajtowns 2603/17](https://delvingbitcoin.org/t/public-key-recovery-for-ec-leaves-in-p2mr-bip-360/2603/17) | Explore recovery of the EC public key or a hashed tweak | confirmed | Suggests committing to the hash of a tweaked point and recovering the point from a signature. |
| [sipa 2603/9](https://delvingbitcoin.org/t/public-key-recovery-for-ec-leaves-in-p2mr-bip-360/2603/9) | Question reliance on hiding, or recovery complexity | confirmed | Identifies the loss of batch verification and the cost of breaking the signature abstraction. |

## Leaves, hybrids and which curves to retain

| Post | Reading tested | Verdict | Evidence and disposition |
|---|---|---|---|
| [jamesob 3338/6](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/6) | Retain secp256k1 as an additive option | confirmed | Recommends retaining secp256k1 so that it can be combined with a new scheme. |
| [joostjager 3338/140](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/140) | Retain secp256k1 as an additive option | confirmed | Discusses an optional secp256k1 hybrid in a first step with stateless SHRINCS. |
| [shinobi 3338/36](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/36) | Allow standalone secp256k1 or unrestricted mixing | confirmed | Wants to retain Schnorr signatures on secp256k1 without mandatory disabling. |
| [kloaec 3288/18](https://delvingbitcoin.org/t/separate-leaf-types-for-ecc-and-pqc-scripts/3288/18) | Allow standalone secp256k1 or unrestricted mixing | confirmed | Favors new signature opcodes without the proposed constraints. |
| [vostrnad 3338/112](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/112) | Allow standalone secp256k1 or unrestricted mixing | confirmed | Argues for a standalone secp256k1 option to limit initial costs. |
| [moonsettler 3338/151](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/151) | Allow standalone secp256k1 or unrestricted mixing | confirmed | Explicitly allows EC-only spending including secp256k1. |
| [donaldevine 3338/28](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/28) | Resist a standalone secp256k1 default | confirmed | Prefers P-521 over an old-curve path that may need early disabling. |
| [MattCorallo 3338/30](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/30) | Resist a standalone secp256k1 default | confirmed | Opposes a solo path on that risk while leaving the hybrid question open. |
| [MattCorallo 3338/95](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/95) | Resist a standalone secp256k1 default | confirmed | Raises a conditional example of costly preparation followed by inexpensive additional keys. |
| [jesseposner 3338/104](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/104) | Favor or consider a PQ first step without a new curve | confirmed | Suggests starting with P2MR and SHRINCS alone. |
| [pinheadmz 3338/208](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/208) | Consider a larger curve first, defer PQ | confirmed | Proposes a larger curve first and a later leaf version for post-quantum signatures. |
| [Phlebas 3338/179](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/179) | Prefer a hybrid over pure SHRINCS in the PQ leaf | confirmed | Proposes dropping the pure SHRINCS option despite the extra size of a hybrid. |
| [dr-orlovsky 3459/1](https://delvingbitcoin.org/t/simply-modernized-bitcoin-cryptography/3459/1) | Use separate opcodes to keep policies configurable | confirmed | Retains the existing script operations and adds separate checks. |
| [moonsettler 3459/2](https://delvingbitcoin.org/t/simply-modernized-bitcoin-cryptography/3459/2) | Consider type or key-length dispatch | confirmed | Suggests routing a signature check according to key length. |

## A larger curve and the evidence for choosing it

| Post | Reading tested | Verdict | Evidence and disposition |
|---|---|---|---|
| [weikengchen 3338/17](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/17) | Favor P-521 or cite existing support | confirmed | Favors P-521 and qualifies the concern about the present curve pending evidence. |
| [show1225 3338/92](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/92) | Favor P-521 or cite existing support | confirmed | Argues conditionally for a larger margin with P-521 and labels the premises speculative. |
| [real-or-random 3338/125](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/125) | Favor P-521 or cite existing support | confirmed | Cites available implementations as a reason for preferring P-521 for speed of adoption. |
| [benthecarman 3338/9](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/9) | Explore a larger Koblitz alternative | confirmed | Asks for a curve like secp512k1 and acknowledges its lack of standardization. |
| [dr-orlovsky 3459/8](https://delvingbitcoin.org/t/simply-modernized-bitcoin-cryptography/3459/8) | Favor Decaf448 | confirmed | Prefers Decaf448 for its provenance, size and support for Schnorr. |
| [dr-orlovsky 3338/121](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/121) | Favor Decaf448 | weak | Asks for an explanation of the choice. The preference is explicit in the other linked posts. Moved this link to the explanation. |
| [sjors 3338/21](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/21) | Question readiness, verification cost or available evidence | confirmed | Asks whether doubling the key size helps against the undisclosed weakness. |

## Tripwire and the limits of consensus

| Post | Reading tested | Verdict | Evidence and disposition |
|---|---|---|---|
| [sipa 3338/3](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/3) | Build disabling into use of the new EC version | confirmed | Describes the trigger as a way to set expectations for disabling the new leaf. |
| [sipa 3485/1](https://delvingbitcoin.org/t/the-need-for-an-expectation-of-ecc-disabling-in-new-output-types/3485/1) | Build disabling into use of the new EC version | confirmed | Argues against making the expectation optional because aggregate reliance matters. |
| [jonasnick 3288/4](https://delvingbitcoin.org/t/separate-leaf-types-for-ecc-and-pqc-scripts/3288/4) | Build disabling into use of the new EC version | confirmed | Cites prior key disclosure as a reason to prepare for disabling a new leaf. |
| [alexfkqxl10590 3485/58](https://delvingbitcoin.org/t/the-need-for-an-expectation-of-ecc-disabling-in-new-output-types/3485/58) | Build disabling into use of the new EC version | confirmed | Objects to an escape clause preserving the old path after a break. |
| [Kev 3338/108](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/108) | Build disabling into use of the new EC version | confirmed | Supports the trigger as an incentive to prepare and test a backup path on receipt. |
| [heavilyarmedclown 3338/192](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/192) | Build disabling into use of the new EC version | weak | Supports a mechanism to disable a compromised path given evidence. Moved to the row that leaves implementation open. |
| [jesseposner 3338/107](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/107) | Favor a wire, without settling every implementation choice | confirmed | Supports a trigger with EC opcodes and suggests starting with SHRINCS if agreement proves difficult. |
| [reardencode 3338/62](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/62) | Prefer choice or reject a mandatory wire | confirmed | Objects to a mandatory trigger on grounds of control over spending costs. |
| [jamesob 3338/117](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/117) | Prefer choice or reject a mandatory wire | confirmed | Wants an optional trigger because a costly demonstration may say little about small payments. |
| [ChiefOfTheStack 3485/52](https://delvingbitcoin.org/t/the-need-for-an-expectation-of-ecc-disabling-in-new-output-types/3485/52) | Prefer choice or reject a mandatory wire | confirmed | Favors an option and separately recommends avoiding the EC leaf in custody. |
| [xstoicunicornx 3485/68](https://delvingbitcoin.org/t/the-need-for-an-expectation-of-ecc-disabling-in-new-output-types/3485/68) | Prefer choice or reject a mandatory wire | confirmed | Explicitly disputes that protection requires a mandatory trigger. |
| [moonsettler 3485/65](https://delvingbitcoin.org/t/the-need-for-an-expectation-of-ecc-disabling-in-new-output-types/3485/65) | Rely on wallet standards and inspection | confirmed | Suggests a separate standard for tree construction and use of standard libraries. |
| [ChiefOfTheStack 3485/25](https://delvingbitcoin.org/t/the-need-for-an-expectation-of-ecc-disabling-in-new-output-types/3485/25) | Rely on wallet standards and inspection | weak | Assigns responsibility to wallets without specifying inspection or standards. The revised row allows that narrower reading. |
| [Jonny1000 3485/50](https://delvingbitcoin.org/t/the-need-for-an-expectation-of-ecc-disabling-in-new-output-types/3485/50) | Accept either outcome on the wire | confirmed | Explicitly accepts either outcome on the trigger. |
| [ZmnSCPxj 3338/69](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/69) | Consider extending triggers to the PQ path | confirmed | Suggests applying a trigger to SHRINCS too. |
| [jkczyz 3338/204](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/204) | Question multiple triggers or effective fallback strength | confirmed | Asks if publicly known private components could leave only one effective check. |

## Who decides and what ownership means

| Post | Reading tested | Verdict | Evidence and disposition |
|---|---|---|---|
| [Jane 3338/13](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/13) | Leave risk and choice to users or wallets, stress neutrality | confirmed | Argues for an optional migration and individual risk. |
| [calle 3338/20](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/20) | Leave risk and choice to users or wallets, stress neutrality | confirmed | Calls the choice of whether to use secp256k1 a user decision. |
| [cykros 3288/20](https://delvingbitcoin.org/t/separate-leaf-types-for-ecc-and-pqc-scripts/3288/20) | Leave risk and choice to users or wallets, stress neutrality | confirmed | Opposes compulsory use of post-quantum signatures. |
| [darioAnongba 3485/8](https://delvingbitcoin.org/t/the-need-for-an-expectation-of-ecc-disabling-in-new-output-types/3485/8) | Leave risk and choice to users or wallets, stress neutrality | confirmed | Argues that confidence follows from neutral rules and objects to protecting market value through consensus. |
| [ChiefOfTheStack 3485/25](https://delvingbitcoin.org/t/the-need-for-an-expectation-of-ecc-disabling-in-new-output-types/3485/25) | Leave risk and choice to users or wallets, stress neutrality | confirmed | Places responsibility on wallets. |
| [jamesob 3485/27](https://delvingbitcoin.org/t/the-need-for-an-expectation-of-ecc-disabling-in-new-output-types/3485/27) | Leave risk and choice to users or wallets, stress neutrality | confirmed | Objects to treating confidence as the chief design goal at the expense of flexibility. |
| [gmaxwell 3485/66](https://delvingbitcoin.org/t/the-need-for-an-expectation-of-ecc-disabling-in-new-output-types/3485/66) | Using theft risk to justify consensus limits | weak | The reply favors permissive protocol rules for script choices and describes wallet incentives. It does not settle how to weigh widespread theft. Narrowed the prose and table and removed the broader citation under live disagreement. |
| [sipa 3485/1](https://delvingbitcoin.org/t/the-need-for-an-expectation-of-ecc-disabling-in-new-output-types/3485/1) | Account for collective losses and confidence | confirmed | Argues that exposure elsewhere can affect confidence even after a migration. |
| [AntoineP 3485/30](https://delvingbitcoin.org/t/the-need-for-an-expectation-of-ecc-disabling-in-new-output-types/3485/30) | Account for collective losses and confidence | confirmed | Says long-term trust and effects on others already inform design. |
| [Danblitz 3485/12](https://delvingbitcoin.org/t/the-need-for-an-expectation-of-ecc-disabling-in-new-output-types/3485/12) | Account for collective losses and confidence | confirmed | Describes a loss of confidence from other exposed balances. |
| [pinheadmz 3338/161](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/161) | Account for collective losses and confidence | confirmed | Connects exposure on other outputs to the value of the system. |
| [jesseposner 3338/109](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/109) | Distinguish advance consent from a retroactive change | confirmed | Draws an explicit exception for invalidation encoded at creation. |
| [jesseposner 3485/46](https://delvingbitcoin.org/t/the-need-for-an-expectation-of-ecc-disabling-in-new-output-types/3485/46) | Prioritize unity or resist deciding by perceived popularity | confirmed | Prioritizes the merits of an argument over its perceived popularity. |
| [cora 3338/148](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/148) | Prioritize unity or resist deciding by perceived popularity | confirmed | Distinguishes a demonstrable break from a vote on proposal popularity. |

## Signing state, backups and the number of signatures per key

| Post | Reading tested | Verdict | Evidence and disposition |
|---|---|---|---|
| [weikengchen 3338/15](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/15) | Limit state to separate devices or bounded initializations | confirmed | Recommends a separate leaf per device to avoid state reuse. |
| [jonasnick 2158/13](https://delvingbitcoin.org/t/shrincs-324-byte-stateful-post-quantum-signatures-with-static-backups/2158/13) | Flag rollback, reuse or custody cost | confirmed | Points out that restoring an old disk on the same device can restore old state. |
| [MikKud 2158/18](https://delvingbitcoin.org/t/shrincs-324-byte-stateful-post-quantum-signatures-with-static-backups/2158/18) | Flag rollback, reuse or custody cost | confirmed | Describes the burden of tracking many states and the higher cost after discarding them. |
| [instagibbs 2355/7](https://delvingbitcoin.org/t/shrimps-2-5-kb-post-quantum-signatures-across-multiple-stateful-devices/2355/7) | Flag rollback, reuse or custody cost | confirmed | Raises the risk of too many signatures on a single instance. |
| [murch 2530/4](https://delvingbitcoin.org/t/p2wots-post-quantum-utxo-winternitz-signatures/2530/4) | Flag rollback, reuse or custody cost | confirmed | A second payment to the same script defeats uniqueness by output index. |
| [moonsettler 2158/26](https://delvingbitcoin.org/t/shrincs-324-byte-stateful-post-quantum-signatures-with-static-backups/2158/26) | Separate stateful primitives or allow a smaller budget | confirmed | Asks for a smaller optional signing budget. |
| [moonsettler 2158/28](https://delvingbitcoin.org/t/shrincs-324-byte-stateful-post-quantum-signatures-with-static-backups/2158/28) | Separate stateful primitives or allow a smaller budget | confirmed | Explicitly distinguishes separately optimized sizes from pruning. |
| [conduition 2158/27](https://delvingbitcoin.org/t/shrincs-324-byte-stateful-post-quantum-signatures-with-static-backups/2158/27) | Protect high-volume uses against exhaustion | confirmed | Gives frequent channel updates, automated signing and pruning as reasons for a larger budget. |
| [Jane 3338/74](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/74) | Ask for stronger composition or implementation evidence | confirmed | Asks about implementation risk and evidence for the signature scheme. |
| [nofetiko 2795/3](https://delvingbitcoin.org/t/libshrincs-a-c-implementation-with-a-machine-checked-security-proof/2795/3) | Ask for stronger composition or implementation evidence | confirmed | Asks for an argument about digest timing and reuse after rollback. |

## Block space before a deadline and fees after it

| Post | Reading tested | Verdict | Evidence and disposition |
|---|---|---|---|
| [vnprc 3489/1](https://delvingbitcoin.org/t/covenants-can-smooth-a-pq-migration-but-cannot-make-it-cheap/3489/1) | Defer outputs while keeping legacy input costs | confirmed | Shows that the emergency saving comes from deferring outputs. A covenant does not remove the old input signatures. |
| [leoxbt 3338/127](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/127) | Model later spending by signature, quorum or hardware | confirmed | Gives sizes for several quorum spends with one input and two outputs and states the assumptions. |
| [ohyijia 3574/6](https://delvingbitcoin.org/t/the-squeezing-effect-of-post-quantum-signatures-on-bitcoin-block-capacity/3574/6) | Model later spending by signature, quorum or hardware | confirmed | Tabulates possible throughput at different signature sizes under two accounting cases. |
| [gmaxwell 2158/15](https://delvingbitcoin.org/t/shrincs-324-byte-stateful-post-quantum-signatures-with-static-backups/2158/15) | Reduce repeated signatures on eligible inputs | confirmed | Suggests a single recovery signature for a sweep of outputs with a shared recovery key. |
| [conduition 2177/15](https://delvingbitcoin.org/t/op-cc-a-simple-introspection-opcode-to-enable-cheaper-consolidations/2177/15) | Reduce repeated signatures on eligible inputs | confirmed | Describes consolidation as a form of signature aggregation and favors deferring links to spend time. |
| [billymcbip 2177/1](https://delvingbitcoin.org/t/op-cc-a-simple-introspection-opcode-to-enable-cheaper-consolidations/2177/1) | Reduce repeated signatures on eligible inputs | confirmed | Uses a first signature committing to the whole transaction. Later inputs with the same locking script can rely on it. |
| [fjahr 2177/2](https://delvingbitcoin.org/t/op-cc-a-simple-introspection-opcode-to-enable-cheaper-consolidations/2177/2) | Challenge size or reuse assumptions | confirmed | Objects to incentivizing address reuse and discusses alternative designs. |
| [sipa 2177/7](https://delvingbitcoin.org/t/op-cc-a-simple-introspection-opcode-to-enable-cheaper-consolidations/2177/7) | Challenge size or reuse assumptions | confirmed | Argues that a privacy loss also affects other participants. |
| [murch 2177/14](https://delvingbitcoin.org/t/op-cc-a-simple-introspection-opcode-to-enable-cheaper-consolidations/2177/14) | Challenge size or reuse assumptions | confirmed | Rejects a financial incentive for reuse. |

## Where large signatures go and who pays to validate them

| Post | Reading tested | Verdict | Evidence and disposition |
|---|---|---|---|
| [Julian 3128/4](https://delvingbitcoin.org/t/handling-pq-signatures-on-the-stack/3128/4) | Consider a separate stack or explicit work metering | confirmed | Raises the lack of accounting for computation and discusses a narrower change with raised stack limits. |
| [ismaelsadeeq 3128/20](https://delvingbitcoin.org/t/handling-pq-signatures-on-the-stack/3128/20) | Consider a separate stack or explicit work metering | confirmed | Favors an isolated signature stack if implementation cost permits. |
| [roasbeef 3128/15](https://delvingbitcoin.org/t/handling-pq-signatures-on-the-stack/3128/15) | Resist chunking or excessive restrictions | confirmed | Warns against curtailing script operations to accommodate large signatures. |
| [ajtowns 2702/8](https://delvingbitcoin.org/t/segwit-commitment-to-post-quantum-witness-data/2702/8) | Question deployment, assumptions or prover cost | confirmed | Describes storage and deployment costs, including retrieving earlier data on upgrade. |
| [ZmnSCPxj 2875/4](https://delvingbitcoin.org/t/block-wide-signature-aggregation-via-snarks/2875/4) | Question deployment, assumptions or prover cost | confirmed | Identifies a risk to block production from failures of miner-side proving. |
| [jonasnick 2875/8](https://delvingbitcoin.org/t/block-wide-signature-aggregation-via-snarks/2875/8) | Question deployment, assumptions or prover cost | confirmed | Distinguishes the assumptions used for standalone and recursive proofs. |
| [EthnTuttle 2875/9](https://delvingbitcoin.org/t/block-wide-signature-aggregation-via-snarks/2875/9) | Question deployment, assumptions or prover cost | confirmed | Requests concrete prover hardware measurements and raises a centralization concern. |
| [lucasdbr05 2624/1](https://delvingbitcoin.org/t/fountain-codes-a-way-to-reduce-blockchain-storage-costs/2624/1) | Distribute archival storage across peers | confirmed | Describes reconstructing a chain from a sufficient number of encoded fragments. |
| [ajtowns 2749/10](https://delvingbitcoin.org/t/pqc-output-type-discussion/2749/10) | Distribute archival storage across peers | confirmed | Explains a distributed storage example requiring peers from distinct groups. |

## Address reuse, disclosure and privacy

| Post | Reading tested | Verdict | Evidence and disposition |
|---|---|---|---|
| [duncan0k 2866/11](https://delvingbitcoin.org/t/standardizing-an-exposure-classification-for-existing-outputs-pre-bip/2866/11) | Exposure windows and P2MR | confirmed | Describes separate long and short windows and corrects P2MR to exposure on spend. |
| [moonsettler 3338/210](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/210) | Stateful indices distinguish inputs in a collaborative payment | wrong | The reply proposes masking a repeated sibling hash. It does not discuss stateful counters. The counter observation now cites bitgould alone. |
| [moonsettler 2158/30](https://delvingbitcoin.org/t/shrincs-324-byte-stateful-post-quantum-signatures-with-static-backups/2158/30) | Request for the witness size with permuted indices | confirmed | Asks for the witness size of the proposed stateful spend. |
| [ClaraShk 1730/4](https://delvingbitcoin.org/t/bitcoin-and-quantum-computing/1730/4) | Reduce reuse or keep unrevealed keys private | confirmed | Urges immediate work on address reuse and short exposure. |
| [conduition 3197/5](https://delvingbitcoin.org/t/after-the-joint-statement-what-wallets-should-tell-everyday-users-about-quantum-exposure-right-now/3197/5) | Reduce reuse or keep unrevealed keys private | confirmed | Advises fresh hash addresses and keeping extended public keys private. |
| [sipa 3485/23](https://delvingbitcoin.org/t/the-need-for-an-expectation-of-ecc-disabling-in-new-output-types/3485/23) | Question assumptions about off-chain secrecy or reuse | confirmed | Warns against assuming no address reuse or xpub disclosure. |
| [ChiefOfTheStack 3485/28](https://delvingbitcoin.org/t/the-need-for-an-expectation-of-ecc-disabling-in-new-output-types/3485/28) | Question assumptions about off-chain secrecy or reuse | confirmed | Raises a leaked xpub as a risk even with other paths in use. |
| [duncan0k 2866/14](https://delvingbitcoin.org/t/standardizing-an-exposure-classification-for-existing-outputs-pre-bip/2866/14) | Use common labels, warn about incomplete coverage | confirmed | Treats all payments to one script as sharing the window opened by a spend. |
| [Anzus_GemWallet 2866/2](https://delvingbitcoin.org/t/standardizing-an-exposure-classification-for-existing-outputs-pre-bip/2866/2) | Use common labels, warn about incomplete coverage | confirmed | Suggests a corresponding action for each exposure level. |
| [hellostranger 3255/9](https://delvingbitcoin.org/t/a-static-page-that-tells-if-an-addresss-key-is-already-public-and-about-130-000-btc-behind-keys-shown-only-on-bitcoin-cash-and-other-chains/3255/9) | Use common labels, warn about incomplete coverage | confirmed | Treats absence from a list as undetermined and separates evidence on other chains. |
| [murch 2866/7](https://delvingbitcoin.org/t/standardizing-an-exposure-classification-for-existing-outputs-pre-bip/2866/7) | Question the need for a BIP | confirmed | Questions the benefit of standardizing this classification. |
| [billymcbip 2177/9](https://delvingbitcoin.org/t/op-cc-a-simple-introspection-opcode-to-enable-cheaper-consolidations/2177/9) | Accept some linking for sweep or backup efficiency | confirmed | Considers the scaling benefit worth the privacy cost. |
| [bitgould 3338/203](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/203) | Object to rewarding reuse or revealing shared state | confirmed | Describes linkage through repeated sibling hashes and exposure of stateful signing history. |
| [moonsettler 3338/210](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/210) | Change what a spend reveals | confirmed | Suggests a varying tag or inert key to mask a constant sibling hash. The separate point about counters belongs to bitgould. |

## Wallets, hardware and shared custody

| Post | Reading tested | Verdict | Evidence and disposition |
|---|---|---|---|
| [liamjackson 3197/4](https://delvingbitcoin.org/t/after-the-joint-statement-what-wallets-should-tell-everyday-users-about-quantum-exposure-right-now/3197/4) | Rotate addresses and explain exposure per key | confirmed | Recommends fresh change and warnings at receipt after a prior spend. |
| [Anzus_GemWallet 3197/6](https://delvingbitcoin.org/t/after-the-joint-statement-what-wallets-should-tell-everyday-users-about-quantum-exposure-right-now/3197/6) | Rotate addresses and explain exposure per key | confirmed | Lists fresh change, receive address rotation, warnings and an easy move from a reused address. |
| [Anzus_GemWallet 3197/8](https://delvingbitcoin.org/t/after-the-joint-statement-what-wallets-should-tell-everyday-users-about-quantum-exposure-right-now/3197/8) | Rotate addresses and explain exposure per key | confirmed | Favors labels per key with the limits of the check stated. |
| [Anzus_GemWallet 2767/3](https://delvingbitcoin.org/t/pq-single-address-backup-bip-38-for-p2mr-bc1z-104-char-encrypted-backup-format/2767/3) | Require backup tests or recoverable formats | confirmed | Requests authenticated version metadata, typo detection and tests of corrupted backups. |
| [Anzus_GemWallet 2767/8](https://delvingbitcoin.org/t/pq-single-address-backup-bip-38-for-p2mr-bc1z-104-char-encrypted-backup-format/2767/8) | Require backup tests or recoverable formats | confirmed | Explains why fixed length cannot detect a mistyped character. |
| [coldtest-berlin 2767/9](https://delvingbitcoin.org/t/pq-single-address-backup-bip-38-for-p2mr-bc1z-104-char-encrypted-backup-format/2767/9) | Require backup tests or recoverable formats | confirmed | Reports adding a checksum before key derivation. |
| [shinobi 3338/120](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/120) | Use a static PQ fallback alongside changing EC keys | confirmed | Describes a common SHRINCS leaf with a unique EC key at each address. |
| [moonsettler 3338/184](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/184) | Use a static PQ fallback alongside changing EC keys | confirmed | Describes read-only derivation by keeping a stateless public key fixed and deriving the EC key. |
| [coldtest-berlin 1811/34](https://delvingbitcoin.org/t/changes-to-bip-360-pay-to-quantum-resistant-hash-p2qrh/1811/34) | Preserve inheritance or timelocked plans in advance | confirmed | Proposes an encrypted paper backup for inheritance. |

## Urgency and what would count as evidence

| Post | Reading tested | Verdict | Evidence and disposition |
|---|---|---|---|
| [ClaraShk 1730/1](https://delvingbitcoin.org/t/bitcoin-and-quantum-computing/1730/1) | Prepare early given coordination time or long horizons | confirmed | Separates contingency work from a longer migration effort and distinguishes exposure at rest from the shorter spending window. |
| [Danblitz 3338/56](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/56) | Treat current warnings as grounds for prompt development | weak | Cites changes in other systems as grounds for concern. The reply gives no development schedule. Separated that observation. |
| [Danblitz 3338/103](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/103) | Treat current warnings as grounds for prompt development | weak | Treats the reaction to the report as a warning without proposing a specific timetable. Kept with the preceding observation. |
| [AdamISZ 1730/2](https://delvingbitcoin.org/t/bitcoin-and-quantum-computing/1730/2) | Doubt the timetable, evidence or pace | confirmed | Expresses doubt about the forecast and the prospect of resolving the issue cleanly. |
| [RobinLinus 3338/8](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/8) | Doubt the timetable, evidence or pace | confirmed | Calls for independently verifiable evidence before a rushed change. |
| [cmd 3338/11](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/11) | Doubt the timetable, evidence or pace | confirmed | Challenges the evidence for dropping the old curve while favoring P2MR. |
| [jamesob 3485/14](https://delvingbitcoin.org/t/the-need-for-an-expectation-of-ecc-disabling-in-new-output-types/3485/14) | Condition action on cost, evidence or attack type | confirmed | Contrasts the cost of a demonstration with the value of a small output. |
| [shinobi 3485/16](https://delvingbitcoin.org/t/the-need-for-an-expectation-of-ecc-disabling-in-new-output-types/3485/16) | Condition action on cost, evidence or attack type | confirmed | Distinguishes the economics of certificate compromise and key recovery for a single output. |
| [nebula-21 2498/4](https://delvingbitcoin.org/t/qcap-a-bitcoin-native-quantum-canary-alert/2498/4) | Seek or evaluate an independent warning signal | confirmed | Discusses the weaker curve and the cost of splitting a bounty among signals. |
| [sipa 3338/3](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/3) | Seek or evaluate an independent warning signal | confirmed | Distinguishes monitoring from a trigger in consensus. |

## What can change before a new output is available

| Post | Reading tested | Verdict | Evidence and disposition |
|---|---|---|---|
| [Anzus_GemWallet 3197/6](https://delvingbitcoin.org/t/after-the-joint-statement-what-wallets-should-tell-everyday-users-about-quantum-exposure-right-now/3197/6) | Reduce long exposure with fresh hash addresses | confirmed | Relays advice to use hash addresses and avoid reuse. |
| [sipa 3338/190](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/190) | Point out remaining disclosure or reorganization risk | confirmed | Points out immediate disclosure of public keys to anyone seeing a silent payment address. |
| [AntoineP 1730/5](https://delvingbitcoin.org/t/bitcoin-and-quantum-computing/1730/5) | Point out remaining disclosure or reorganization risk | confirmed | Identifies reorganization risk even with private submission to miners. |
| [benedikt 3228/3](https://delvingbitcoin.org/t/practical-quantum-safe-bitcoin/3228/3) | Offer existing-script stopgap | confirmed | Explicitly describes a temporary measure and qualifies the risk on reuse. |
| [Kidzo 3228/2](https://delvingbitcoin.org/t/practical-quantum-safe-bitcoin/3228/2) | Flag one-time use, repeated deposits or sunset risk | confirmed | Asks how practical a single-use key would be, including storage and recovery. |
| [ion_minus 2522/3](https://delvingbitcoin.org/t/pqc-lattice-based-signatures/2522/3) | Consider lattice alternatives or report tests | confirmed | Cites worst-case to average-case reductions as a reason to consider lattice schemes. |
| [donaldevine 3338/28](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/28) | Prefer a hash-based foundation | confirmed | Prefers a familiar hash-based construction under time pressure. |

## Lightning and the limits of an on-chain migration

| Post | Reading tested | Verdict | Evidence and disposition |
|---|---|---|---|
| [roasbeef 2893/2](https://delvingbitcoin.org/t/pqln-post-quantum-security-for-the-bitcoin-lightning-networks-off-chain-surfaces/2893/2) | What a new channel needs on chain | weak | The reply discusses transport, gossip and routing. Kept the new channel consensus requirement with the earlier layer-by-layer post. |
| [moonsettler 1303/3](https://delvingbitcoin.org/t/op-cat-vs-op-ctv-vs-xmr/1303/3) | Identify remaining dependencies on existing signatures | confirmed | Separates the covenant hash from the surrounding signature requirements. |
| [ahmet-kurt 2893/1](https://delvingbitcoin.org/t/pqln-post-quantum-security-for-the-bitcoin-lightning-networks-off-chain-surfaces/2893/1) | Identify remaining dependencies on existing signatures | confirmed | Leaves funding, commitments and penalties under the existing signatures. |
| [roasbeef 2893/2](https://delvingbitcoin.org/t/pqln-post-quantum-security-for-the-bitcoin-lightning-networks-off-chain-surfaces/2893/2) | Develop hybrid protection at the peer layer | confirmed | Recommends hybrid schemes and suggests beginning with transport. |
| [ahmet-kurt 2893/3](https://delvingbitcoin.org/t/pqln-post-quantum-security-for-the-bitcoin-lightning-networks-off-chain-surfaces/2893/3) | Develop hybrid protection at the peer layer | confirmed | Describes the hybrid handshake and limits protection to upgraded peers. |
| [ahmet-kurt 2893/1](https://delvingbitcoin.org/t/pqln-post-quantum-security-for-the-bitcoin-lightning-networks-off-chain-surfaces/2893/1) | Develop hybrid protection at the peer layer | confirmed | Describes pinning keys in gossip and combining secrets in the transport handshake. |
| [Anzus_GemWallet 2893/4](https://delvingbitcoin.org/t/pqln-post-quantum-security-for-the-bitcoin-lightning-networks-off-chain-surfaces/2893/4) | Question practical invoice delivery | confirmed | Distinguishes theoretical invoice capacity from scanning reliably on ordinary phones. |
