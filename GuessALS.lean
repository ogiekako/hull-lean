import ALSLower
import Guess
open ConnLean

/-!
# A guessed integer CBP reduces to ALS: correctness

Let `f (x, w)` be the guessed integer CBP. The verifier `V (x, z)` reads `w` as the first `Lw x`
bits of `z` and checks that the next `bitLen D` bits are the fixed-shape encoding of `f (x, w)`.
The ALS instance is built from the tableau formula of `V` and the positions of those bits.
-/

namespace Hull.Lower

open Hull.Rel (Mof bof)
open Hull.Tableau (clSat)

section Verifier

variable {a : Problem} (bp : Polynomial ℕ) (f : a.domain × List Bool → IntCBP) (Q : Polynomial ℕ)

def Lw (x : a.domain) : ℕ := bp.eval (a.code x).length

def DD (x : a.domain) : ℕ := Q.eval (2 * (a.code x).length + 1 + Lw bp x) + 1

def pOf (x : a.domain) (z : List Bool) : IntCBP := f (x, z.take (Lw bp x))

def V (q : a.domain × List Bool) : Bool :=
  ((List.range (bitLen (DD bp Q q.1))).filter fun j =>
    !(q.2.getD (Lw bp q.1 + j) false ==
      bitAt (DD bp Q q.1) (Mof (pOf bp f q.1 q.2)) (bof (pOf bp f q.1 q.2))
        (pOf bp f q.1 q.2).cap j)).isEmpty

lemma V_iff (x : a.domain) (z : List Bool) :
    V bp f Q (x, z) = true ↔ ∀ j < bitLen (DD bp Q x),
      z.getD (Lw bp x + j) false = bitAt (DD bp Q x) (Mof (pOf bp f x z)) (bof (pOf bp f x z))
        (pOf bp f x z).cap j := by
  unfold V
  rw [List.isEmpty_iff, List.filter_eq_nil_iff]
  simp only [List.mem_range, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, not_not]

/-- The bound on the code of the guessed system. -/
def Fits : Prop := ∀ y, (f y).code.length ≤ Q.eval (encProd a.code _root_.id y).length

lemma code_lt (hQ : Fits f Q) (x : a.domain) (w : List Bool) (hw : w.length = Lw bp x) :
    (f (x, w)).code.length < DD bp Q x := by
  have := hQ (x, w)
  simp only [encProd, encPair_length, _root_.id, hw] at this
  unfold DD
  omega

lemma pattern_of {D : ℕ} {β : ℕ → ℕ} {b : ℕ → Bool} (p : IntCBP) (hD : p.code.length < D)
    (hbits : ∀ j < bitLen D, b (β j) = bitAt D (Mof p) (bof p) p.cap j) :
    Pattern D β (Mof p) (bof p) p.cap b := by
  have lt : ∀ n : ℕ, n ≤ 2 ^ p.code.length → n < 2 ^ D := fun n h =>
    h.trans_lt (Nat.pow_lt_pow_right (by norm_num) hD)
  have parts : ∀ g : GaussianInt, g.re.natAbs ≤ 2 ^ p.code.length →
      g.im.natAbs ≤ 2 ^ p.code.length → ∀ q, part g q < 2 ^ D := fun g h1 h2 q =>
    part_lt (lt _ h1) (lt _ h2) q
  refine ⟨hbits, fun r _ i _ q _ => ?_, fun r _ q _ => ?_, lt _ (IntCBP.shape p).2.2⟩
  · rw [entryL_Mof]
    split_ifs with h
    · exact parts _ (p.mat_size _ _).1 (p.mat_size _ _).2 q
    · exact parts 0 (by simp) (by simp) q
  · rw [bof_getD]
    split_ifs with h
    · exact parts _ (p.rhs_size _).1 (p.rhs_size _).2 q
    · exact parts 0 (by simp) (by simp) q

end Verifier

section Correct

variable {a : Problem} {bp : Polynomial ℕ} {f : a.domain × List Bool → IntCBP} {Q : Polynomial ℕ}

/-- The instance for `x`, from the tableau formula and certificate positions of `V`. -/
def instOf (cnf : a.domain → List (List (Bool × ℕ))) (pos : a.domain → ℕ → ℕ) (x : a.domain) :
    ALS.Instance :=
  inst (cnf x) (DD bp Q x) fun j => pos x (Lw bp x + j)

theorem instOf_iff (hiff : ∀ x, a.accepts x ↔
      ∃ w : List Bool, w.length = bp.eval (a.code x).length ∧ (f (x, w)).yes)
    (hQ : Fits f Q) (cnf : a.domain → List (List (Bool × ℕ))) (pos : a.domain → ℕ → ℕ)
    (hsound : ∀ x (τ : ℕ → Bool), (∀ c ∈ cnf x, clSat τ c) →
      V bp f Q (x, (List.range (Lw bp x + bitLen (DD bp Q x))).map fun i => τ (pos x i)) = true)
    (hcomp : ∀ x z, z.length = Lw bp x + bitLen (DD bp Q x) → V bp f Q (x, z) = true →
      ∃ τ : ℕ → Bool, (∀ c ∈ cnf x, clSat τ c) ∧
        ∀ i < Lw bp x + bitLen (DD bp Q x), τ (pos x i) = z.getD i false)
    (x : a.domain) : a.accepts x ↔ ALS.yes (instOf (bp := bp) (Q := Q) cnf pos x) := by
  rw [hiff x]
  constructor
  · rintro ⟨w, hw, hyes⟩
    have hw : w.length = Lw bp x := hw
    let z := w ++ (List.range (bitLen (DD bp Q x))).map
      (bitAt (DD bp Q x) (Mof (f (x, w))) (bof (f (x, w))) (f (x, w)).cap)
    have hz : z.length = Lw bp x + bitLen (DD bp Q x) := by simp [z, hw]
    have hpz : pOf bp f x z = f (x, w) := by
      simp only [pOf, z]
      rw [List.take_left' hw]
    have hget : ∀ j < bitLen (DD bp Q x), z.getD (Lw bp x + j) false =
        bitAt (DD bp Q x) (Mof (f (x, w))) (bof (f (x, w))) (f (x, w)).cap j := by
      intro j hj
      rw [List.getD_eq_getElem _ _ (by rw [hz]; omega), List.getElem_append_right (by omega)]
      simp [hw]
    have hV : V bp f Q (x, z) = true := by
      rw [V_iff, hpz]
      exact hget
    obtain ⟨τ, hsat, hpos⟩ := hcomp x z hz hV
    have hD := code_lt bp f Q hQ x w hw
    have hpat : Pattern (DD bp Q x) (fun j => pos x (Lw bp x + j)) (Mof (f (x, w)))
        (bof (f (x, w))) (f (x, w)).cap τ := by
      refine pattern_of _ hD fun j hj => ?_
      rw [hpos _ (by omega), hget j hj]
    have hr := (IntCBP.shape (f (x, w))).2.1
    have hc := (IntCBP.shape (f (x, w))).1
    obtain ⟨v, heq, hcost⟩ := (paddedYes_iff (f (x, w)) (D := DD bp Q x) (by omega) (by omega)).2 hyes
    exact inst_complete hsat hpat v heq hcost
  · rintro ⟨xr, hbox, τ, hH⟩
    have hcl : ∀ c ∈ cnf x, clSat τ c := fun c hc =>
      (clauseRow_le c xr τ).1 (hH.2.1 _ (List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩)))
    have hV := hsound x τ hcl
    let z := (List.range (Lw bp x + bitLen (DD bp Q x))).map fun i => τ (pos x i)
    have hzlen : z.length = Lw bp x + bitLen (DD bp Q x) := by simp [z]
    let w := z.take (Lw bp x)
    have hw : w.length = Lw bp x := by simp [w, hzlen]
    have hD := code_lt bp f Q hQ x w hw
    rw [V_iff] at hV
    have hpat : Pattern (DD bp Q x) (fun j => pos x (Lw bp x + j)) (Mof (f (x, w)))
        (bof (f (x, w))) (f (x, w)).cap τ := by
      refine pattern_of _ hD fun j hj => ?_
      have := hV j hj
      rw [List.getD_eq_getElem _ _ (by rw [hzlen]; omega)] at this
      simp only [List.getElem_map, List.getElem_range] at this
      exact this
    obtain ⟨-, v, heq, hcost⟩ := inst_sound hbox hH hpat
    have hr := (IntCBP.shape (f (x, w))).2.1
    have hc := (IntCBP.shape (f (x, w))).1
    exact ⟨w, hw, (paddedYes_iff (f (x, w)) (D := DD bp Q x) (by omega) (by omega)).1
      ⟨v, heq, hcost⟩⟩

end Correct

end Hull.Lower

#print axioms Hull.Lower.instOf_iff
