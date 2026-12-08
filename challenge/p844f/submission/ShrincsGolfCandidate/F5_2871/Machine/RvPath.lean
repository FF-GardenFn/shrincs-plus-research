import ShrincsGolfCandidate.F5_2871.Machine.Rv

/-!
# Checked symbolic paths through fixed-size loops

Unlike a single basic block, this executor follows branches when their next
PC is a literal symbolic expression. Unknown branches fail rather than being
assumed. The soundness result still requires every generated memory obligation.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

def literalNext (pc : Word) : Option E → Option Word
  | none => some (pc + 4)
  | some (.c next) => some next
  | some _ => none

theorem literalNext_sound {pc next : Word} {control : Option E}
    (h : literalNext pc control = some next) (s : MachineState) :
    nextPc s pc control = next := by
  cases control with
  | none => simpa [literalNext, nextPc] using h
  | some expr =>
      cases expr <;> simp only [literalNext, reduceCtorEq, Option.some.injEq] at h
      subst h
      rfl

def pathRun (cfg : Config) (image : Image) (stop : Word) :
    Nat → Word → SymState → Option Result
  | 0, pc, state => some ⟨state, .c pc, .fuel, 0, 0⟩
  | fuel + 1, pc, state =>
    if pc = stop then some ⟨state, .c pc, .endOfCode, 0, 0⟩ else
    match fetch image (initialMachine.setPC pc) with
    | none => none
    | some instruction =>
      if isEcall instruction then some ⟨state, .c pc, .ecall, 0, 0⟩ else
      match classify instruction with
      | none => none
      | some micro =>
        match symMicro cfg pc state micro with
        | none => none
        | some (state', control) =>
          match literalNext pc control with
          | none => none
          | some next =>
            match pathRun cfg image stop fuel next state' with
            | none => none
            | some result => some { result with
                steps := result.steps + 1
                cycles := instructionCycles instruction + result.cycles }

theorem fetch_toState (image : Image) (state : SymState) (s : MachineState) (pc : Word) :
    fetch image (state.toState s pc) = fetch image (initialMachine.setPC pc) := rfl

theorem pathRun_sound (cfg : Config) (image : Image) (stop : Word) (s : MachineState) :
    ∀ fuel pc state result,
      pathRun cfg image stop fuel pc state = some result →
      (∀ obligation ∈ result.st.obl, obligation.holds s) →
      Steps image (state.toState s pc) result.steps result.cycles (result.toState s) ∧
      state.obl ⊆ result.st.obl ∧
      (result.stop = .ecall → fetch image (result.toState s) = some (.base .ECALL)) := by
  intro fuel
  induction fuel with
  | zero =>
      intro pc state result h _
      simp only [pathRun, Option.some.injEq] at h
      subst result
      exact ⟨Steps.refl _, List.Subset.refl _, by simp⟩
  | succ fuel ih =>
      intro pc state result h hobligations
      simp only [pathRun] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst result
        exact ⟨Steps.refl _, List.Subset.refl _, by simp⟩
      · split at h
        · cases h
        · rename_i instruction hf
          split at h
          · rename_i hecall
            simp only [Option.some.injEq] at h
            subst result
            refine ⟨Steps.refl _, List.Subset.refl _, fun _ => ?_⟩
            rw [Result.toState, E.eval, fetch_toState, hf, isEcall_eq hecall]
          · split at h
            · cases h
            · rename_i micro hm
              split at h
              · cases h
              · rename_i state' control hs
                split at h
                · cases h
                · rename_i next hn
                  split at h
                  · cases h
                  · rename_i tail ht
                    simp only [Option.some.injEq] at h
                    subst result
                    obtain ⟨hsteps, hsub, hecall⟩ := ih _ _ _ ht hobligations
                    obtain ⟨hsub', hstep⟩ := symMicro_sound hs s
                      (fun obligation hmem => hobligations obligation (hsub hmem))
                    refine ⟨?_, List.Subset.trans hsub' hsub, hecall⟩
                    apply Steps.step (i := instruction) (fetch_toState image state s pc |>.trans hf)
                    · rw [classify_sound hm, hstep, literalNext_sound hn]
                    · exact hsteps

end ShrincsGolfCandidate.F5_2871.Machine.Rv

