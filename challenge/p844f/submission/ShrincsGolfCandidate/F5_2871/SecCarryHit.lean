import ShrincsGolfCandidate.F5_2871.Extraction
import ShrincsGolfCandidate.F5_2871.Wire
import ShrincsGolfCandidate.F5_2871.SecAdvance
import ShrincsGolfCandidate.F5_2871.SecTransfer
import ShrincsGolfCandidate.F5_2871.SecCoverage

/-!
# F5_2871 WOTS+C Carry Digest-Hit Bound (`wots_digest_collisionC`, `wots_fresh_chargeC`)
-/

namespace ShrincsGolfCandidate.F5_2871.SecCarryHit

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Requests Spec Extraction Digits BgsCode
open SecTransfer SecCoverage SecPlanting
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

private theorem wotsChainF_kind9 (h : Hash) (q : Query) (a : BitVec 256) (kind : kindOf q = 9)
    (l : Fin 4) (lf ch : Nat) (ta : BitVec 64) :
    ∀ steps start (node : NodeC),
      wotsChainF (Function.update h q a) l lf ch ta start node steps =
        wotsChainF h l lf ch ta start node steps := by
  intro steps
  induction steps with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro start node
    simp only [wotsChainF]
    have ne : reqWotsStep l.val lf ch start ta node ≠ q := by
      intro eq
      have hk := kindOf_reqWotsStep l.val lf ch start ta node
      rw [eq, kind] at hk
      omega
    rw [Function.update_of_ne ne]
    exact ih (start + 1) _

private theorem xmssNodeMF_kind9 (h : Hash) (q : Query) (a : BitVec 256) (kind : kindOf q = 9)
    (sk : Node) (l : Fin 4) (ta : BitVec 64) :
    ∀ height idx,
      xmssNodeMF (Function.update h q a) sk l ta height idx = xmssNodeMF h sk l ta height idx := by
  intro height
  induction height with
  | zero =>
    intro idx
    have he : (fun c : Fin (htL l) =>
        wotsChainF (Function.update h q a) l idx c.val ta 0
          (loNodeC (Function.update h q a (reqPrfWots l.val idx c.val ta sk))) (htW l - 1)) =
        (fun c => wotsChainF h l idx c.val ta 0
          (loNodeC (h (reqPrfWots l.val idx c.val ta sk))) (htW l - 1)) := by
      funext c
      have neP : reqPrfWots l.val idx c.val ta sk ≠ q := by
        intro eq
        have hk := kindOf_reqPrfWots l.val idx c.val ta sk
        rw [eq, kind] at hk
        omega
      rw [Function.update_of_ne neP, wotsChainF_kind9 h q a kind]
    simp only [xmssNodeMF, wotsLeafF]
    rw [he]
    have ne : reqWotsCompress (htL l) (htL_le_23 l) l.val idx ta
        (fun c => wotsChainF h l idx c.val ta 0
          (loNodeC (h (reqPrfWots l.val idx c.val ta sk))) (htW l - 1)) ≠ q := by
      intro eq
      have hk := kindOf_reqWotsCompress (htL l) (htL_le_23 l) l.val idx ta
        (fun c => wotsChainF h l idx c.val ta 0
          (loNodeC (h (reqPrfWots l.val idx c.val ta sk))) (htW l - 1))
      rw [eq, kind] at hk
      omega
    rw [Function.update_of_ne ne]
  | succ n ih =>
    intro idx
    simp only [xmssNodeMF]
    rw [ih, ih]
    have ne : reqXmssNode l.val (n + 1) idx ta
        (xmssNodeMF h sk l ta n (2 * idx)) (xmssNodeMF h sk l ta n (2 * idx + 1)) ≠ q := by
      intro eq
      have hk := kindOf_reqXmssNode l.val (n + 1) idx ta
        (xmssNodeMF h sk l ta n (2 * idx)) (xmssNodeMF h sk l ta n (2 * idx + 1))
      rw [eq, kind] at hk
      omega
    rw [Function.update_of_ne ne]

theorem xmssAuthF_kind9 (h : Hash) (q : Query) (a : BitVec 256) (kind : kindOf q = 9)
    (sk : Node) (l : Fin 4) (ta : BitVec 64) (lf : Nat) :
    xmssAuthF (Function.update h q a) sk l ta lf = xmssAuthF h sk l ta lf := by
  funext k
  exact xmssNodeMF_kind9 h q a kind sk l ta k.val _

theorem htTargetF_kind9 (h : Hash) (q : Query) (a : BitVec 256) (kind : kindOf q = 9)
    (sk : Node) (pos : Nat) (l : Fin 4) :
    htTargetF (Function.update h q a) sk pos l = htTargetF h sk pos l := by
  unfold htTargetF
  rw [xmssAuthF_kind9 h q a kind]

theorem wots_digest_collisionC (h : Hash) (l : Fin 4) (lf : Nat)
    (tree : BitVec 64) (canonical : BitVec 256) (t : Nat) (q : Query) :
    Pr[fun ans : BitVec 256 => ∃ c,
        findWotsCtrF (Function.update h q ans) l lf tree canonical t = some c ∧
        reqWotsDigest l.val lf c tree canonical ≠ q ∧
        merkleWords ans = merkleWords (h (reqWotsDigest l.val lf c tree canonical)) |
      ($ᵗ BitVec 256)] ≤ Rates.rHi := by
  let wire := fun c => reqWotsDigest l.val lf c tree canonical
  let passes := fun ans : BitVec 256 => wotsAcceptAns l ans t
  let omitQuery := fun c => if wire c = q then false else passes (h (wire c))
  have without (ans : BitVec 256) (c : Nat)
      (found : findWotsCtrF (Function.update h q ans) l lf tree canonical t = some c)
      (ne : wire c ≠ q) :
      findCtrAux omitQuery (htGm l + 1) 0 = some c := by
    let updated := fun j => passes (Function.update h q ans (wire j))
    unfold findWotsCtrF at found
    change findCtrAux updated (htGm l + 1) 0 = some c at found
    obtain ⟨start, bound, good, earlier⟩ := findCtrAux_some _ _ _ _ found
    apply findCtrAux_eq_some _ _ _ _ start bound
    · simpa only [updated, Function.update_of_ne ne, omitQuery, if_neg ne] using good
    · intro j low high
      by_cases eq : wire j = q
      · simp only [omitQuery, if_pos eq]
      · simpa only [updated, Function.update_of_ne eq, omitQuery, if_neg eq] using earlier j low high
  cases target : findCtrAux omitQuery (htGm l + 1) 0 with
  | none =>
    refine (le_of_eq (probEvent_eq_zero_iff.mpr (fun ans _ hit => ?_))).trans zero_le
    obtain ⟨c, found, ne, _⟩ := hit
    have bad := without ans c found ne
    rw [target] at bad
    cases bad
  | some ctr =>
    refine (probEvent_mono (fun ans _ hit => ?_)).trans
      ((Rates.uniform_merkleWords (merkleWords (h (wire ctr)))).trans Rates.merkleMass_le_rHi)
    obtain ⟨c, found, ne, eq⟩ := hit
    have same := Option.some.inj (target.symm.trans (without ans c found ne))
    subst c
    exact eq

theorem wots_digest_collisionC_honest (h : Hash) (sk : Node) (pos : Nat) (l : Fin 4)
    (canonical : BitVec 256) (q : Query) (kind : kindOf q = 9) :
    Pr[fun ans : BitVec 256 => ∃ c,
        findWotsCtrF (Function.update h q ans) l (htLeafIdx pos l) (htTreeAddr pos l) canonical
            (htTargetF (Function.update h q ans) sk pos l) = some c ∧
        reqWotsDigest l.val (htLeafIdx pos l) c (htTreeAddr pos l) canonical ≠ q ∧
        merkleWords ans = merkleWords (h (reqWotsDigest l.val (htLeafIdx pos l) c (htTreeAddr pos l) canonical)) |
      ($ᵗ BitVec 256)] ≤ Rates.rHi := by
  have same : (fun ans : BitVec 256 => ∃ c,
      findWotsCtrF (Function.update h q ans) l (htLeafIdx pos l) (htTreeAddr pos l) canonical
          (htTargetF (Function.update h q ans) sk pos l) = some c ∧
      reqWotsDigest l.val (htLeafIdx pos l) c (htTreeAddr pos l) canonical ≠ q ∧
      merkleWords ans = merkleWords (h (reqWotsDigest l.val (htLeafIdx pos l) c (htTreeAddr pos l) canonical))) =
      (fun ans => ∃ c,
        findWotsCtrF (Function.update h q ans) l (htLeafIdx pos l) (htTreeAddr pos l) canonical
            (htTargetF h sk pos l) = some c ∧
        reqWotsDigest l.val (htLeafIdx pos l) c (htTreeAddr pos l) canonical ≠ q ∧
        merkleWords ans = merkleWords (h (reqWotsDigest l.val (htLeafIdx pos l) c (htTreeAddr pos l) canonical))) := by
    funext ans
    rw [htTargetF_kind9 h q ans kind]
  rw [same]
  exact wots_digest_collisionC h l (htLeafIdx pos l) (htTreeAddr pos l) canonical (htTargetF h sk pos l) q

def WotsCollisionC (h : Hash) (l : Fin 4) (lf : Nat) (tree : BitVec 64)
    (canonical : BitVec 256) (t : Nat) (q : Query) : Prop :=
  ∃ c, findWotsCtrF h l lf tree canonical t = some c ∧
    reqWotsDigest l.val lf c tree canonical ≠ q ∧
    merkleWords (h q) = merkleWords (h (reqWotsDigest l.val lf c tree canonical))

theorem wots_fresh_chargeC (E : Finset Query) (memo : QueryCache HashSpec)
    (l : Fin 4) (lf : Nat) (tree : BitVec 64) (canonical : BitVec 256) (t : Nat)
    (q : Query) (inside : q ∈ E) (fresh : memo q = none) :
    Pr[fun words : Words E =>
      WotsCollisionC (SecTransfer.extend E memo words) l lf tree canonical t q |
      ($ᵗ Words E)] ≤ Rates.rHi := by
  classical
  let mark : Hash → ProbComp Bool := fun h => pure (decide (WotsCollisionC h l lf tree canonical t q))
  have opened := SecTransfer.extend_sample_query E memo q inside (fun _ h => mark h)
  rw [randomOracle.run_eq, fresh] at opened
  simp only [bind_assoc, pure_bind] at opened
  have swap := evalSPMF_bind_bind_swap ($ᵗ BitVec 256) ($ᵗ Words E)
    (fun x words => mark (SecTransfer.extend E (memo.cacheQuery q x) words))
  have law := congrArg (fun law => Pr[(· = true) | law]) (opened.trans swap)
  rw [probEvent_evalSPMF, probEvent_evalSPMF] at law
  simp only [probEvent_bind_eq_expectedValue, mark, probEvent_pure, decide_eq_true_eq] at law
  rw [← SecCoverage.mean_indicator, law]
  refine (expectedValue_mono _ (fun words => ?_)).trans_eq (SecCoverage.mean_const _ _)
  rw [SecCoverage.mean_indicator ($ᵗ BitVec 256) (fun x =>
    WotsCollisionC (SecTransfer.extend E (memo.cacheQuery q x) words) l lf tree canonical t q)]
  have update (x : BitVec 256) :
      SecTransfer.extend E (memo.cacheQuery q x) words =
        Function.update (SecTransfer.extend E memo words) q x := by
    funext p
    by_cases eq : p = q
    · subst p
      simp only [SecTransfer.extend, QueryCache.cacheQuery_self, Option.getD_some, Function.update_self]
    · simp only [SecTransfer.extend, QueryCache.cacheQuery_of_ne _ _ eq, Function.update_of_ne eq]
  refine (probEvent_mono (fun x _ hit => ?_)).trans
    (wots_digest_collisionC (SecTransfer.extend E memo words) l lf tree canonical t q)
  rw [update] at hit
  obtain ⟨c, found, ne, collision⟩ := hit
  exact ⟨c, found, ne, by simpa only [Function.update_self, Function.update_of_ne ne] using collision⟩

theorem decodeSig_cleared [WireCodec] (w : Bytes SIG_BYTES) : CarryCleared (WireCodec.decodeSig w) :=
  WireCodec.decode_cleared w

end ShrincsGolfCandidate.F5_2871.SecCarryHit
