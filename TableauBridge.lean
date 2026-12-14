import NPComplete.CookLevin.Machines.TM2to0
import NPComplete.CookLevin.Tableau.Forward

/-!
# Exposing the certificate cells of the Cook–Levin tableau

The vendored tableau lemmas state satisfiability only. The reduction to linear constraints reads
the certificate from fixed cell variables at time zero, so we record which variables carry the
input in a satisfying assignment, and that a halting machine has a unique output.
-/

namespace Hull.Tableau

open Turing TM0
open NPComplete.SAT (Literal)
open NPComplete.CookLevin
open NPComplete.CookLevin.TM2to1 (StepsTo)

private lemma iterate_none {α : Type*} (f : α → Option α) (k : ℕ) :
    (fun s : Option α => s.bind f)^[k] none = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih

private lemma halted_eq_of_le {α : Type*} {f : α → Option α} {a b c : α} {s t : ℕ}
    (hst : s ≤ t) (hb : StepsTo f a b s) (hfb : f b = none) (hc : StepsTo f a c t) : b = c := by
  unfold StepsTo at hb hc
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  rw [Nat.add_comm, Function.iterate_add_apply, hb] at hc
  cases k with
  | zero => exact Option.some.inj hc
  | succ k =>
    rw [Function.iterate_succ_apply] at hc
    simp [hfb, iterate_none] at hc

/-- Two halting configurations reached from the same start coincide. -/
lemma halted_eq {α : Type*} {f : α → Option α} {a b c : α} {s t : ℕ}
    (hb : StepsTo f a b s) (hfb : f b = none) (hc : StepsTo f a c t) (hfc : f c = none) :
    b = c := by
  rcases le_total s t with h | h
  · exact halted_eq_of_le h hb hfb hc
  · exact (halted_eq_of_le h hc hfc hb).symm

lemma outputs_eq {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] {M : Machine Γ Λ}
    {i o₁ o₂ : List Γ} {m₁ m₂ : ℕ}
    (h₁ : MachineOutputsInTime M i o₁ m₁) (h₂ : MachineOutputsInTime M i o₂ m₂) :
    Tape.mk₁ o₁ = Tape.mk₁ o₂ := by
  obtain ⟨q₁, t₁, -, s₁, e₁⟩ := h₁
  obtain ⟨q₂, t₂, -, s₂, e₂⟩ := h₂
  exact congrArg Cfg.Tape (halted_eq s₁ e₁ s₂ e₂)

/-- A machine that outputs `[v]` and also halts with `[true]` on the same input accepts. -/
lemma accepts_of_outputs {Λ : Type*} [Inhabited Λ] {M : Machine (Option Bool) Λ}
    {i : List (Option Bool)} {v : Bool} {m₁ m₂ : ℕ}
    (h₁ : MachineOutputsInTime M i (tapeSymbols [v]) m₁)
    (h₂ : MachineOutputsInTime M i (tapeSymbols [true]) m₂) : v = true := by
  have h := congrArg Tape.head (outputs_eq h₁ h₂)
  simpa [Tape.mk₁, Tape.mk₂, tapeSymbols] using h

variable {Γ Λ : Type*}

/-- The satisfying assignment built from a run also sets the cell variables of the input at time
zero. This is `tableauMachineWithInit_sat_of_run` with that extra conclusion. -/
lemma sat_of_run_cells [Inhabited Γ] [Fintype Γ] [DecidableEq Γ] [Inhabited Λ] [DecidableEq Λ]
    {M : Machine Γ Λ} {S : Finset Λ}
    {input output pref : List Γ} {freeLen : ℕ} {allowed : List Γ} {T : ℕ}
    (hS : Supports M ↑S)
    (hRun : MachineOutputsInTime M input output T)
    (hprefix : ∀ p, p < T + pref.length →
      initSymbol input (idxToPos T p) = initSymbol pref (idxToPos T p))
    (hallowed : ∀ p, T + pref.length ≤ p →
      p < T + pref.length + freeLen →
      ∃ a ∈ allowed, initSymbol input (idxToPos T p) = a)
    (hblank : ∀ p, T + pref.length + freeLen ≤ p →
      initSymbol input (idxToPos T p) = (default : Γ)) :
    ∃ τ : Literal.Assignment,
      (∀ c ∈ (tableauMachineWithInit M S input output T
        (prefixInitClauses S pref freeLen allowed
          (windowSize input.length output.length T) T)).clauses, c.Satisfied τ) ∧
      ∀ p, p < windowSize input.length output.length T →
        τ (cellVar 0 p (letterIdx (initSymbol input (idxToPos T p)))) = true := by
  obtain ⟨τ, hτ⟩ := (tableauMachine_sat_iff M S input output T hS).mpr hRun
  let W := windowSize input.length output.length T
  have hstdInit : ∀ c ∈ initClauses S input W T, c.Satisfied τ := by
    intro c hc
    apply hτ
    simp only [tableauMachine, tableauMachineWithInit, List.mem_append]
    aesop
  have hstdCell : ∀ p, p < W →
      τ (cellVar 0 p (letterIdx (initSymbol input (idxToPos T p)))) = true := by
    intro p hp
    apply eval_unitPos
    apply hstdInit
    simp only [initClauses, List.mem_cons, List.mem_map]
    exact Or.inr (Or.inr ⟨p, List.mem_range.mpr hp, rfl⟩)
  have hcustom : ∀ c ∈ prefixInitClauses S pref freeLen allowed W T, c.Satisfied τ := by
    intro c hc
    simp only [prefixInitClauses, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact hstdInit _ (by simp [initClauses])
    rcases hc with rfl | hc
    · exact hstdInit _ (by simp [initClauses])
    simp only [List.mem_map] at hc
    rcases hc with ⟨p, hp, rfl⟩
    have hpW : p < W := List.mem_range.mp hp
    by_cases hfix : p < T + pref.length
    · rw [if_pos hfix]
      refine satisfied_unitPos ?_
      simpa [hprefix p hfix] using hstdCell p hpW
    · by_cases hfree : p < T + pref.length + freeLen
      · rw [if_neg hfix, if_pos hfree]
        obtain ⟨a, ha, hEq⟩ := hallowed p (by omega) hfree
        refine satisfied_atLeastOne (List.mem_map.mpr ⟨a, ha, rfl⟩) ?_
        simpa [hEq] using hstdCell p hpW
      · rw [if_neg hfix, if_neg hfree]
        refine satisfied_unitPos ?_
        simpa [hblank p (by omega)] using hstdCell p hpW
  refine ⟨τ, ?_, hstdCell⟩
  intro c hc
  simp only [tableauMachineWithInit, List.mem_append] at hc
  rcases hc with (((hc | hc) | hc) | hc) | hc
  · exact hτ c (by simp only [tableauMachine, tableauMachineWithInit, List.mem_append]; tauto)
  · exact hcustom c hc
  · exact hτ c (by simp only [tableauMachine, tableauMachineWithInit, List.mem_append]; tauto)
  · exact hτ c (by simp only [tableauMachine, tableauMachineWithInit, List.mem_append]; tauto)
  · exact hτ c (by simp only [tableauMachine, tableauMachineWithInit, List.mem_append]; tauto)

end Hull.Tableau

#print axioms Hull.Tableau.accepts_of_outputs
#print axioms Hull.Tableau.sat_of_run_cells
