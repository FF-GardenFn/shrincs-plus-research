# A security argument for the padding-search design

Produced by GPT 6.2 Astra; kept as produced, not compiled in Lean.

---

**PROVED on paper for 2,826 bytes**, using q1a’s fixed wiring and candidate rule and q1b’s caps of 512 left and 32,768 right trials. The decisive change is to charge collisions among rejected rows when their tree first opens. Mandatory honest calls pay that charge without increasing the accepted per-call rate. Bare file citations below refer to the accepted entry.

**Game and accepted bound.** Sample an independent uniform key and random oracle. Give the adversary the public key and allow adaptive hash queries and \(2^{40}\) signing requests, failures included. A win is an accepting pair absent from the successful signing log, with at most \(Q\) hash calls including keygen, signing, repeats and final verification (RULES:69,123–135; contract `Parameters:35–43`).

The detached game charges first queries outside its allowed table. A circuit query guesses undisclosed parents or its answer matches the designated output at that physical site. The masses for a seed/key half/PK, first chain step, later step and Merkle output are respectively \(2^{-128}\), \(1/(241·2^{121})+2^{-185}\), \(1/(167·2^{121})+2^{-185}\), and \(m=1/M+2^{-184}\), \(M=167·2^{120}\). A PRF query guesses one key half. A WOTS query guesses an unsigned child pair or hits the designated codeword at rate \(w=100462/2^{144}\). Two hidden parents originally cost at most \(m^2\); the applicable input and output charges sum to at most \(c=1/M+2^{-179}\) (`SiteMass:7–16,328`; SecProjO2Site:430, `:212–240,677,857,898–930`).

A message query is charged for an accepted, covered digest away from the signed point; the event that half the round-two subtrees become known is charged separately (`SecDetachedB:393`; `SecDisclosed:708–714`). The expected maximum of the non-message and coverage rates is bounded by \(c+a_{\rm acc}\mu_{\rm tot}=0.999228313·2^{-127}\) (MaxFormClosure:747–765, `:824–855`). The early-hit and second-moment terms use \(\theta=2^{-45},2^{-76}\) on opposite sides of \(Q=2^{96}\) (`:872–895`). `SecFinish:53–57,189–211,265–282` adds the cap, bad-key and cascade tails. Below 65,440 calls winning is impossible; above \(2^{127}\) the bound is trivial.

**1. Search-record lemma.** A *spine* consists of the joins from an adjustable subtree to its half-root. Its ordinary root \(D\) comes from secret-seeded pad leaves and indexed joins (`Scheme:456–461,490–496,539–547`). The candidate is \((D+t)\bmod M\). The counter is public; \(D\) is not initially public. A winning label permits trials at relative offsets, and revealing \(D\) permits all trials.

Sample ordinary sites in dependency order. At each spine site keep a dictionary keyed by the varying child; its other child \(A\) is fixed. Draw 256 uniform bits on first input, replay on repetition. Store all visited rows and winning indices; fill other inputs from an independent base oracle. This is exactly the shared-oracle law: frames distinguish physical sites and child order (`Wire:203`; `SecFrame:378,403`). For fixed key and coins, a consistent complete trace has likelihood \(2^{-256n}\) for \(n\) distinct inputs; summing consistent completions gives the law after any public transcript. Initial inputs are distinct translates; subsequent aliases depend only on preceding equalities. Thus the answer arrays and alias pattern are independent of \(D,A\). Rebuilding reads the same record.

Write \(b=65536\), and let \(\nu\) be the reduced-answer law. In an untouched successful tree,
\[
\Pr[L=x,R=y]=\mathbf1_{x\equiv y\bmod b}\,b\,\nu(x)\nu(y).
\]
Fix the potential terminal-input equality patterns from the lower columns. Distinct terminal inputs have uniform residues independent of their remaining bits (`Params:101,140`). Permuting residue names makes the winning residue uniform even conditional on success. Selection never inspects the remaining bits, which are independent across sides. Both marginals are therefore \(\nu\). Fresh right misses are conditioned outside the retained set; discarded left duplicates are inside the then-retained set and can share the winner’s residue. Repeated inputs replay exactly.

**2. Adaptive disclosure lemma.** In the detached game expose the entire record to the simulator, including \(D\) and every fixed spine sibling, initially for the top tree and upon first successful opening for each lower tree. This exposes both children at every spine join: the fixed siblings root disjoint subtrees off the spine. No other ordinary join acquires an isolated disclosed child. Use the routed physical path for ordinary openings and the top carry selector. Upward closure, paired disclosure and secrecy of unsigned WOTS child pairs follow as in `SecDisclosed:197–209,401,655,929`.

For fixed structural data the WOTS counter tapes normalize independently; every routed message-carry target has the same digest fibers (`SecOverlayLaw:516`; `HMsgCode:1128,1141`; old selector `SecCircuit:558`). Hence, outside exhaustion, signing determines success and the tree addresses **before** revealing their records (`SecProjO2Couple:224–245`). Answer exposed rows exactly; use the base cache elsewhere and flag any pre-opening query to a private row. Until a flag the views coincide. In the detached game flags do not steer execution: each unopened record retains its independent law given the visible history. Revealing it preserves earlier checks’ expected probabilities by the tower law. This induction covers all \(2^{40}\) requests, including revisits.

Concretely, one designated input per live join survives; one programmed input per site fails (`SecCircuit:541`; `SecFrame:1007,1017,1049`; `SecOverlay:237,261,290`; `SecOverlayLaw:194,693,785,865`; honest evaluation `SecHonest:542,595`). The product sampler and reveal laws (`SecProjO2Factor:441,477,543,1004`) now factor by **record**. `SecProjO2Site:142,149,160,467,488,531,615` retain their independent-coordinate uses; within a record replace the two-label bound by lemma 1. The fresh-output bound `:669` applies to base draws. `SecPatch:501,834` still handles fresh updates and injectively indexed WOTS prefixes; candidate counters need not give distinct inputs above the first join.

**3. Charge lemma.** Per tree, an intermediate alias costs at most \(4·32769m\) per trial. Thus left stall probability is at most \(1/256\), right hit probability at least \(1/257\). Exhaustion has probability
\[
\delta\le 2^{512}256^{-257}+(256/257)^{32768}.
\]
Even union over all \(2^{28}+2^{18}+1\) indexed trees costs \(<2^{-156}\) (`Params:223–227`). Add this once for completeness, or once when conditioning the security proof on all searches succeeding. Success conditions factor by tree. Keygen failure loses; signing failure returns no signature.

Before opening, a spine query must guess \(A\) and one of at most 32,768 varying children. Each fixed trial’s child has marginal at most \(m\), independently of \(A\). Its union charge is at most \(32768m^2/(1-\delta)<bm^2\). A compatible hidden winning pair costs \(bm^2<2^{-238}\). Knowing one residue raises its mate’s point mass to at most \(bm\), but the halves disclose together. Both \(m+bm^2\) and \(w+bm^2\) fit \(c\).

After opening, a rejected row can match the authentic output only through a same-site collision. Charge **any** such reduced collision between distinct trials. Couple to independent candidate columns until the first collision. At depth \(d\) the charge is at most
\[
dm\,\mathbb E\!\left[\binom{N_L}{2}+\binom{N_R}{2}\right]/(1-\delta):
\]
whether trial \(j\) runs is decided before its draw, with at most \(j-1\) prior targets per site. Left count is dominated by \(\mathrm{NB}(256,255/256)\), right by \(\mathrm{Geom}(1/256)\), counting trials. Their expected pair counts are \(<32898\) and \(65280\).

Insert 300,000 R97 `other` steps before top disclosure and 500,000 per newly opened lower tree; halt before disclosure if fuel is insufficient. These cover the depth-three and depth-five charges at rate \(c\) and leave message state unchanged (`Bgs4/Ext2899/DetachedGameR97:216`; `SecProjHGen:318`). The respective builds spend at least \(416·22·42=384384\) and \(992·22·42=916608\) **actual chain calls** (`Params:229–250`; `Scheme:349,383–423,481,589`). These are separate from external checks and the single signing step (`SecTransfer:768–797`; `SecProjHLock:60–88`). Thus total debits fit \(Q\). The revised WOTS weights preserve the cap/key tails (audit.py:200–219; `PRTail:44,221`; `CapReduce:309`). SecFinish:123,165 leaves respectively \(>0.000582\) and \(>0.000710\) times \(Q2^{-127}\) after tails, enough for \(2^{-156}\).

**4. Strong uniqueness.** Expand bottom-up: \(y=b\,\mathrm{high}+(x\bmod b)\). At top, \(y=83531q+r\) gives \(q_{\rm low}=54115(x-r)\bmod b\). Reject out-of-range results and noncanonical packing (`Codec:75,85,559,1002`; `Scheme:741,766`). Stripping the restored bits recovers the original bytes. Off the charged events, backward extraction fixes every ordered input, codeword and counter; first-success uniqueness fixes the message trial (`SecExtract:572,988,1248,1265`). Recompression therefore yields exactly the logged signature. This proves strong unforgeability without assuming unconditional uniqueness on bad oracles.
