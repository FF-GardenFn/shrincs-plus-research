prelude
import Init.Data.Nat.Basic

/- A finite adaptive client and arbitrary stateful, typed oracle. The state may include
   a table of all replies, the entire ordered query log, coins, and the call counter.
   No uncharged oracle evaluations or iid assumptions are used here.
   This file is a standalone kernel lemma, not an instantiation of VCVio. -/
namespace PackedTransfer

inductive P (Q : Type) (A : Q → Type) (X : Type) where
  | done (x : X)
  | ask (q : Q) (next : A q → P Q A X)
variable {Q : Type} {A : Q → Type} {X Y M O N S : Type}

def evalP (H : (q : Q) → S → A q × S) : P Q A X → S → X × S
  | .done x, s => (x,s)
  | .ask q k, s => let t := H q s; evalP H (k t.1) t.2

def fmapP (f : X → Y) : P Q A X → P Q A Y
  | .done x => .done (f x)
  | .ask q k => .ask q (fun a => fmapP f (k a))

theorem eval_map (H : (q : Q) → S → A q × S) (f : X → Y) (p : P Q A X) (s : S) :
    evalP H (fmapP f p) s = (f (evalP H p s).1,(evalP H p s).2) := by
  induction p generalizing s with
  | done => rfl
  | ask q k ih => exact ih (H q s).1 (H q s).2

inductive C (Q : Type) (A : Q → Type) (M T X : Type) where
  | done (x : X)
  | ask (q : Q) (next : A q → C Q A M T X)
  | sign (m : M) (next : Option T → C Q A M T X)

abbrev Log (M T : Type) := List (M × Option T)
def entries (E : O → N) (l : Log M O) : Log M N := l.map (fun p => (p.1,Option.map E p.2))

def run (H : (q : Q) → S → A q × S) (signer : M → P Q A (Option O)) :
    C Q A M O X → S → Log M O → X × S × Log M O
  | .done x, s, log => (x,s,log)
  | .ask q k, s, log => let t := H q s; run H signer (k t.1) t.2 log
  | .sign m k, s, log =>
      let t := evalP H (signer m) s
      run H signer (k t.1) t.2 ((m,t.1)::log)

def translate (E : O → N) : C Q A M N X → C Q A M O X
  | .done x => .done x
  | .ask q k => .ask q (fun a => translate E (k a))
  | .sign m k => .sign m (fun a => translate E (k (Option.map E a)))

/-- All adaptive signing queries, failures and all world state are preserved. -/
theorem same_interaction (H : (q : Q) → S → A q × S) (signer : M → P Q A (Option O))
    (E : O → N) (adv : C Q A M N X) (s : S) (log : Log M O) :
    run H (fun m => fmapP (Option.map E) (signer m)) adv s (entries E log) =
      let t := run H signer (translate E adv) s log
      (t.1,t.2.1,entries E t.2.2) := by
  induction adv generalizing s log with
  | done => rfl
  | ask q k ih => exact ih (H q s).1 (H q s).2 log
  | sign m k ih =>
    simp only [translate,run,eval_map]
    exact ih (Option.map E (evalP H (signer m) s).1) (evalP H (signer m) s).2
      ((m,(evalP H (signer m) s).1)::log)

def bindC (p : C Q A M O X) (f : X → C Q A M O Y) : C Q A M O Y :=
  match p with
  | .done x => f x
  | .ask q k => .ask q (fun a => bindC (k a) f)
  | .sign m k => .sign m (fun a => bindC (k a) f)

def liftP : P Q A X → C Q A M O X
  | .done x => .done x
  | .ask q k => .ask q (fun a => liftP (k a))

theorem run_bind (H : (q : Q) → S → A q × S) (signer : M → P Q A (Option O))
    (p : C Q A M O X) (f : X → C Q A M O Y) (s : S) (log : Log M O) :
    run H signer (bindC p f) s log =
      let t := run H signer p s log
      run H signer (f t.1) t.2.1 t.2.2 := by
  induction p generalizing s log with
  | done => rfl
  | ask q k ih => exact ih (H q s).1 (H q s).2 log
  | sign m k ih =>
    exact ih (evalP H (signer m) s).1 (evalP H (signer m) s).2 ((m,(evalP H (signer m) s).1)::log)

theorem run_lift (H : (q : Q) → S → A q × S) (signer : M → P Q A (Option O))
    (p : P Q A X) (s : S) (log : Log M O) :
    run H signer (liftP p) s log = ((evalP H p s).1,(evalP H p s).2,log) := by
  induction p generalizing s log with
  | done => rfl
  | ask q k ih => exact ih (H q s).1 (H q s).2 log

def finish (dec : M → N → P Q A (Option O)) : Option (M × N) → P Q A (Option (M × O))
  | none => .done none
  | some (m,n) => fmapP (fun o => Option.map (fun y => (m,y)) o) (dec m n)

/-- Whole reduced adversary: one-for-one forward, then public decoder, then submit. -/
def reduce (E : O → N) (dec : M → N → P Q A (Option O))
    (adv : C Q A M N (Option (M × N))) : C Q A M O (Option (M × O)) :=
  bindC (translate E adv) (fun f => liftP (finish dec f))

theorem run_reduce (H : (q : Q) → S → A q × S) (signer : M → P Q A (Option O))
    (E : O → N) (dec : M → N → P Q A (Option O)) (adv : C Q A M N (Option (M × N)))
    (s : S) (log : Log M O) :
    (let v := run H signer (reduce E dec adv) s log
     (v.1,v.2.1,entries E v.2.2)) =
    (let u := run H (fun m => fmapP (Option.map E) (signer m)) adv s (entries E log)
     let d := evalP H (finish dec u.1) u.2.1
     (d.1,d.2,u.2.2)) := by
  simp only [reduce,run_bind,run_lift,same_interaction]

def Was (m : M) (o : O) : Log M O → Prop
  | .nil => False
  | (n,t)::xs => (n=m ∧ t=some o) ∨ Was m o xs

theorem logging (E : O → N) (m : M) (o : O) (l : Log M O) (h : Was m o l) :
    Was m (E o) (entries E l) := by
  induction l with
  | nil => exact False.elim h
  | cons p xs ih =>
    cases p with
    | mk n t =>
      cases h with
      | inl v =>
        have e : Option.map E t=some (E o) := congrArg (Option.map E) v.2
        exact Or.inl ⟨v.1,e⟩
      | inr v => exact Or.inr (ih v)

/-- This applies to any message, including already-signed ones. -/
theorem strong_fresh (E : O → N) (m : M) (old : O) (x : N) (l : Log M O)
    (rightInverse : E old=x) (fresh : ¬ Was m x (entries E l)) : ¬ Was m old l := by
  intro used
  exact fresh (rightInverse ▸ logging E m old l used)

theorem lifetime (E : O → N) (l : Log M O) : (entries E l).length=l.length := by
  induction l with
  | nil => rfl
  | cons p xs ih => exact congrArg Nat.succ ih

/-- Both games run the *same full original verifier* after the same decoder and state.
    Since `run_reduce` quantifies over all oracle states, it also applies when the
    state stores every repeated, failed and final query and its running count. -/
theorem same_final (H : (q : Q) → S → A q × S) (oldVerify : M → O → P Q A Bool)
    (y : M × O) (s t : S) (same : s=t) :
    evalP H (oldVerify y.1 y.2) s=evalP H (oldVerify y.1 y.2) t := congrArg _ same
end PackedTransfer
#print axioms PackedTransfer.same_interaction
#print axioms PackedTransfer.run_reduce
#print axioms PackedTransfer.strong_fresh
#print axioms PackedTransfer.lifetime
#print axioms PackedTransfer.same_final
