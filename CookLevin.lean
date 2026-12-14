import TableauTM
open ConnLean

/-!
# Cook–Levin with readable certificates

For a polynomial-time verifier `V (a, z)` and a polynomial certificate length `L a`, a formula
`cnf a` is generated in polynomial time from `a`, together with variables `pos a i` holding the
certificate bits. Satisfying assignments give accepted certificates (read at `pos a i`), and every
accepted certificate extends to a satisfying assignment. The machine is the vendored TM2→TM0
simulation and the formula is its computation tableau.
-/

namespace Hull.Tableau

open Turing TM0
open NPComplete.SAT (Literal)
open NPComplete.CookLevin
open Hull.Rel (addTM mulTM cTM)

/-- Satisfaction of a clause given as signed variables. -/
def clSat (τ : ℕ → Bool) (c : List (Bool × ℕ)) : Prop := ∃ l ∈ c, τ l.2 = l.1

lemma clSat_clL (τ : ℕ → Bool) (c : Clause) : clSat τ (clL c) ↔ c.Satisfied τ := by
  unfold clSat clL Clause.Satisfied
  simp only [List.mem_map, exists_exists_and_eq_and]
  refine exists_congr fun l => and_congr_right fun _ => ?_
  cases l <;> simp [litL, Literal.eval]

variable {α : Type} {e : α → List Bool}

lemma polyEvalTM (P : Polynomial ℕ) {f : α → ℕ} (hf : PolyTM e encNat f) :
    PolyTM e encNat (fun a => P.eval (f a)) := by
  induction P using Polynomial.induction_on with
  | C c => exact PolyTM.of_eq (fun _ => by simp) (cTM c)
  | add p q hp hq => exact PolyTM.of_eq (fun _ => by simp) (addTM hp hq)
  | monomial n c h =>
    exact PolyTM.of_eq (fun _ => by simp [pow_succ, mul_assoc]) (mulTM h hf)

lemma encList_encBool' (w : List Bool) : encList encBool w = encPair w [] := by
  induction w with
  | nil => rfl
  | cons b t ih => simp [encList, encBool, encPair, ih]

lemma bitsToListTM : PolyTM _root_.id (encList encBool) _root_.id := by
  have h := PolyTM.pair (PolyTM.id _root_.id) (PolyTM.const _root_.id _root_.id [])
  obtain ⟨m⟩ := h
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun w => ?_⟩⟩
  simpa [encList_encBool'] using m.outputsFun w

lemma encPair_nil (x z : List Bool) : encPair x z = encPair x [] ++ z := by
  simp [encPair]

theorem cookLevin {V : α × List Bool → Bool} (hV : PolyTM (encProd e _root_.id) encBool V)
    {L : α → ℕ} (hL : PolyTM e encNat L) (P : Polynomial ℕ)
    (hP : ∀ a, L a ≤ P.eval (e a).length) :
    ∃ (cnf : α → List (List (Bool × ℕ))) (pos : α → ℕ → ℕ),
      PolyTM e (encList encCl) cnf ∧ PolyTM (encProd e encNat) encNat (fun q => pos q.1 q.2) ∧
      (∀ a (τ : ℕ → Bool), (∀ c ∈ cnf a, clSat τ c) →
        V (a, (List.range (L a)).map fun i => τ (pos a i)) = true) ∧
      (∀ a z, z.length = L a → V (a, z) = true →
        ∃ τ : ℕ → Bool, (∀ c ∈ cnf a, clSat τ c) ∧ ∀ i < L a, τ (pos a i) = z.getD i false) := by
  obtain ⟨h⟩ := hV
  let H := TM2ComputableInPolyTime.toTM0 (ea := encProd e _root_.id) (f := V) h
  let bits : α → List Bool := fun a => encPair (e a) []
  let T : α → ℕ := fun a => H.time.eval ((bits a).length + L a)
  have hbits : PolyTM e (encList encBool) bits := by
    have h1 : PolyTM e (encProd e _root_.id) (fun a => (a, ([] : List Bool))) :=
      PolyTM.pair (PolyTM.id e) (PolyTM.const e _root_.id [])
    have h2 : PolyTM (encProd e _root_.id) _root_.id (encProd e _root_.id) :=
      PolyTM.reindex (fun _ => rfl)
    exact PolyTM.of_eq (fun _ => rfl) ((h1.comp h2).comp bitsToListTM)
  have hlen : ∀ a, (bits a).length = 2 * (e a).length + 1 := fun a => by
    simp [bits, encPair]
    omega
  have hblen : PolyTM e encNat (fun a => (bits a).length) := hbits.comp (PolyTM.listLen splitEncBool)
  have hT : PolyTM e encNat T := polyEvalTM H.time (addTM hblen hL)
  let Q : Polynomial ℕ := 2 * Polynomial.X + 1 + P
  have hQ : ∀ a, (bits a).length + L a ≤ Q.eval (e a).length := fun a => by
    simp only [Q, hlen, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_ofNat]
    have := hP a
    omega
  have hcnf := cnfTM H.M H.S hbits hL hT (Q + H.time.comp Q) (fun a => by
    have h1 := hQ a
    have h2 : T a ≤ H.time.eval (Q.eval (e a).length) := poly_eval_mono _ h1
    simp only [Polynomial.eval_add, Polynomial.eval_comp]
    omega)
  refine ⟨fun a => (cnfOf H.M H.S (bits a) (L a) (T a)).clauses.map clL,
    fun a i => cellVar 0 (T a + (bits a).length + i) (letterIdx (some true)), hcnf, ?_, ?_, ?_⟩
  · have ha : PolyTM (encProd e encNat) e Prod.fst := PolyTM.fst
    have hi : PolyTM (encProd e encNat) encNat Prod.snd := PolyTM.snd
    exact cellVarTM (cTM 0) (addTM (addTM (ha.comp hT) (ha.comp hblen)) hi) (cTM _)
  · intro a τ hτ
    have hsat : ∀ c ∈ (cnfOf H.M H.S (bits a) (L a) (T a)).clauses, c.Satisfied τ :=
      fun c hc => (clSat_clL τ c).1 (hτ _ (List.mem_map.2 ⟨c, hc, rfl⟩))
    have hrun := cnfOf_sound H.M H.S H.supports hsat
    set z := freeBits τ (T a) (bits a).length (L a)
    have hout := H.outputsFun (a, z)
    have henc : encProd e _root_.id (a, z) = bits a ++ z := encPair_nil _ _
    rw [henc] at hout
    exact accepts_of_outputs hout hrun
  · intro a z hz hVz
    have hout := H.outputsFun (a, z)
    have henc : encProd e _root_.id (a, z) = bits a ++ z := encPair_nil _ _
    rw [henc, hVz] at hout
    have hT' : H.time.eval (tapeSymbols (bits a ++ z)).length = T a := by
      simp [T, tapeSymbols, hz]
    rw [show (bits a ++ z).length = (bits a).length + L a by simp [hz]] at hout
    obtain ⟨τ, hsat, hfree⟩ := cnfOf_complete H.M H.S H.supports (T := T a) hout
    refine ⟨τ, ?_, ?_⟩
    · rw [hz] at hsat
      intro c hc
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
      exact (clSat_clL τ c').2 (hsat c' hc')
    · intro i hi
      rw [hz] at hfree
      rw [← hfree]
      simp [freeBits, hi]

end Hull.Tableau

#print axioms Hull.Tableau.cookLevin
