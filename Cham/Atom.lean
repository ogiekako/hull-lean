import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Linear atoms and Fourier–Motzkin elimination

An atom is `∑ a i * y i + c < 0` or `≤ 0` with integer coefficients. Eliminating the last
variable of a conjunction of atoms gives a conjunction of atoms whose coefficients are bounded by
`2 M ^ 2` when those of the input are bounded by `M` (`elim_iff`, `elim_bound`).
-/

namespace Hull.Cham

/-- The atom `∑ a i * y i + c < 0` (`strict`) or `∑ a i * y i + c ≤ 0`. -/
structure Atom (d : ℕ) where
  a : Fin d → ℤ
  c : ℤ
  strict : Bool

namespace Atom

variable {d : ℕ}

def val (l : Atom d) (y : Fin d → ℝ) : ℝ := ∑ i, (l.a i : ℝ) * y i + l.c

def Holds (l : Atom d) (y : Fin d → ℝ) : Prop := if l.strict then l.val y < 0 else l.val y ≤ 0

/-- The negation of an atom. -/
def neg (l : Atom d) : Atom d := ⟨-l.a, -l.c, !l.strict⟩

theorem val_neg (l : Atom d) (y : Fin d → ℝ) : l.neg.val y = -l.val y := by
  simp [neg, val, Finset.sum_neg_distrib]; ring

theorem holds_neg (l : Atom d) (y : Fin d → ℝ) : l.neg.Holds y ↔ ¬l.Holds y := by
  unfold Holds
  rw [val_neg]
  cases h : l.strict <;> simp [neg, h]

theorem Holds.weak {l : Atom d} {y : Fin d → ℝ} (h : l.Holds y) : l.val y ≤ 0 := by
  unfold Holds at h
  split at h <;> linarith

theorem holds_of_strict (l : Atom d) (y : Fin d → ℝ) (h : l.val y < 0) : l.Holds y := by
  unfold Holds; split <;> linarith

/-- Restriction to the first `d` variables. -/
def init (l : Atom (d + 1)) : Atom d := ⟨fun i => l.a i.castSucc, l.c, l.strict⟩

/-- The coefficient of the last variable. -/
def last (l : Atom (d + 1)) : ℤ := l.a (Fin.last d)

theorem val_snoc (l : Atom (d + 1)) (y : Fin d → ℝ) (x : ℝ) :
    l.val (Fin.snoc y x) = l.init.val y + l.last * x := by
  simp only [val, init, last, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  ring

/-- The combination of an atom with positive and one with negative last coefficient. -/
def comb (p m : Atom (d + 1)) : Atom d :=
  ⟨fun i => -m.last * p.a i.castSucc + p.last * m.a i.castSucc, -m.last * p.c + p.last * m.c,
    p.strict || m.strict⟩

theorem val_comb (p m : Atom (d + 1)) (y : Fin d → ℝ) :
    (comb p m).val y = -(m.last : ℝ) * p.init.val y + p.last * m.init.val y := by
  simp only [val, comb, init, Int.cast_add, Int.cast_mul, Int.cast_neg, add_mul,
    Finset.sum_add_distrib, mul_add, Finset.mul_sum, mul_assoc]
  ring

/-- Fourier–Motzkin elimination of the last variable. -/
def elim (L : List (Atom (d + 1))) : List (Atom d) :=
  (L.filter (fun l => l.last = 0)).map init ++
    (L.filter (fun l => 0 < l.last)).flatMap fun p => (L.filter (fun l => l.last < 0)).map (comb p)

theorem comb_sign {a b P Q : ℝ} (ha : 0 < a) (hb : 0 < b) (s t : Bool)
    (h1 : if s then P < 0 else P ≤ 0) (h2 : if t then Q < 0 else Q ≤ 0) :
    if (s || t) then a * P + b * Q < 0 else a * P + b * Q ≤ 0 := by
  cases s <;> cases t <;> simp only [Bool.false_eq_true, if_false, if_true, Bool.or_self,
    Bool.or_true, Bool.true_or] at h1 h2 ⊢ <;> nlinarith

end Atom

/-- Finitely many lower and upper bounds that are pairwise compatible have a common point. -/
theorem exists_between_bounds (lo up : List (ℝ × Bool))
    (h : ∀ a ∈ lo, ∀ b ∈ up, if a.2 || b.2 then a.1 < b.1 else a.1 ≤ b.1) :
    ∃ x, (∀ a ∈ lo, if a.2 then a.1 < x else a.1 ≤ x) ∧
      (∀ b ∈ up, if b.2 then x < b.1 else x ≤ b.1) := by
  have hlow : ∀ (L : List (ℝ × Bool)), ∃ m : ℝ, ∀ b ∈ L, m < b.1 := by
    intro L
    refine ⟨-(L.map fun b => |b.1|).sum - 1, fun b hb => ?_⟩
    have h1 : |b.1| ≤ (L.map fun b => |b.1|).sum :=
      List.single_le_sum (fun _ hx => by
        obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _) _
        (List.mem_map.2 ⟨b, hb, rfl⟩)
    have := neg_abs_le b.1
    linarith
  have hhigh : ∀ (L : List (ℝ × Bool)), ∃ m : ℝ, ∀ b ∈ L, b.1 < m := by
    intro L
    refine ⟨(L.map fun b => |b.1|).sum + 1, fun b hb => ?_⟩
    have h1 : |b.1| ≤ (L.map fun b => |b.1|).sum :=
      List.single_le_sum (fun _ hx => by
        obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _) _
        (List.mem_map.2 ⟨b, hb, rfl⟩)
    have := le_abs_self b.1
    linarith
  by_cases hlo : lo = []
  · subst hlo
    obtain ⟨m, hm⟩ := hlow up
    exact ⟨m, by simp, fun b hb => by have := hm b hb; split <;> linarith⟩
  by_cases hup : up = []
  · subst hup
    obtain ⟨m, hm⟩ := hhigh lo
    exact ⟨m, fun a ha => by have := hm a ha; split <;> linarith, by simp⟩
  obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_max_image lo.toFinset Prod.fst
    (List.toFinset_nonempty_iff _ |>.2 hlo)
  obtain ⟨b₀, hb₀, hmin⟩ := Finset.exists_min_image up.toFinset Prod.fst
    (List.toFinset_nonempty_iff _ |>.2 hup)
  rw [List.mem_toFinset] at ha₀ hb₀
  have hab : a₀.1 ≤ b₀.1 := by have := h a₀ ha₀ b₀ hb₀; split at this <;> linarith
  rcases hab.lt_or_eq with hlt | heq
  · refine ⟨(a₀.1 + b₀.1) / 2, fun a ha => ?_, fun b hb => ?_⟩
    · have := hmax a (List.mem_toFinset.2 ha); split <;> linarith
    · have := hmin b (List.mem_toFinset.2 hb); split <;> linarith
  · refine ⟨a₀.1, fun a ha => ?_, fun b hb => ?_⟩
    · have h1 := hmax a (List.mem_toFinset.2 ha)
      have h2 := h a ha b₀ hb₀
      split
      · rename_i hs; simp only [hs, Bool.true_or, if_true] at h2; linarith
      · exact h1
    · have h1 := hmin b (List.mem_toFinset.2 hb)
      have h2 := h a₀ ha₀ b hb
      split
      · rename_i hs; simp only [hs, Bool.or_true, if_true] at h2; exact h2
      · rw [heq]; exact h1

namespace Atom

variable {d : ℕ}

theorem elim_iff (L : List (Atom (d + 1))) (y : Fin d → ℝ) :
    (∃ x, ∀ l ∈ L, l.Holds (Fin.snoc y x)) ↔ ∀ l ∈ elim L, l.Holds y := by
  constructor
  · rintro ⟨x, hx⟩ l hl
    simp only [elim, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap,
      decide_eq_true_eq] at hl
    rcases hl with ⟨k, ⟨hk, h0⟩, rfl⟩ | ⟨p, ⟨hp, hp0⟩, m, ⟨hm, hm0⟩, rfl⟩
    · have := hx k hk
      unfold Holds at this ⊢
      rw [val_snoc, h0] at this
      simpa [init] using this
    · have h1 := hx p hp
      have h2 := hx m hm
      unfold Holds at h1 h2 ⊢
      rw [val_snoc] at h1 h2
      rw [val_comb]
      have hp' : (0 : ℝ) < p.last := by exact_mod_cast hp0
      have hm' : (0 : ℝ) < -(m.last : ℝ) := by
        have : (m.last : ℝ) < 0 := by exact_mod_cast hm0
        linarith
      have e : -(m.last : ℝ) * p.init.val y + p.last * m.init.val y =
          -(m.last : ℝ) * (p.init.val y + p.last * x) + p.last * (m.init.val y + m.last * x) := by
        ring
      rw [e]
      exact comb_sign hm' hp' p.strict m.strict h1 h2
  · intro h
    -- lower bounds from negative last coefficients, upper bounds from positive ones
    let lo := (L.filter fun l => l.last < 0).map fun m =>
      (m.init.val y / -(m.last : ℝ), m.strict)
    let up := (L.filter fun l => 0 < l.last).map fun p =>
      (-p.init.val y / (p.last : ℝ), p.strict)
    have hpair : ∀ a ∈ lo, ∀ b ∈ up, if a.2 || b.2 then a.1 < b.1 else a.1 ≤ b.1 := by
      intro a ha b hb
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
      rw [List.mem_filter, decide_eq_true_eq] at hm hp
      have hc := h (comb p m) (by
        simp only [elim, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
          decide_eq_true_eq]
        exact Or.inr ⟨p, ⟨hp.1, hp.2⟩, m, ⟨hm.1, hm.2⟩, rfl⟩)
      unfold Holds at hc
      rw [val_comb] at hc
      have hp' : (0 : ℝ) < p.last := by exact_mod_cast hp.2
      have hm' : (0 : ℝ) < -(m.last : ℝ) := by
        have : (m.last : ℝ) < 0 := by exact_mod_cast hm.2
        linarith
      have hm0 : (m.last : ℝ) ≠ 0 := by linarith
      have hp0 : (p.last : ℝ) ≠ 0 := by linarith
      have key : m.init.val y / -(m.last : ℝ) - -p.init.val y / (p.last : ℝ) =
          (-(m.last : ℝ) * p.init.val y + p.last * m.init.val y) / (-(m.last : ℝ) * p.last) := by
        field_simp
        ring
      have hpos : 0 < -(m.last : ℝ) * p.last := mul_pos hm' hp'
      have hc' : (comb p m).strict = (m.strict || p.strict) := by simp [comb, Bool.or_comm]
      rw [hc'] at hc
      dsimp only
      by_cases hs : (m.strict || p.strict) = true
      · rw [if_pos hs] at hc ⊢
        have := div_neg_of_neg_of_pos hc hpos
        linarith
      · rw [if_neg hs] at hc ⊢
        have := div_nonpos_of_nonpos_of_nonneg hc hpos.le
        linarith
    obtain ⟨x, hlo, hup⟩ := exists_between_bounds lo up hpair
    refine ⟨x, fun l hl => ?_⟩
    unfold Holds
    rw [val_snoc]
    rcases lt_trichotomy l.last 0 with hn | hz | hpo
    · have := hlo _ (List.mem_map.2 ⟨l, List.mem_filter.2 ⟨hl, by simpa using hn⟩, rfl⟩)
      dsimp only at this
      have hm' : (0 : ℝ) < -(l.last : ℝ) := by
        have : (l.last : ℝ) < 0 := by exact_mod_cast hn
        linarith
      have hl0 : (l.last : ℝ) ≠ 0 := by linarith
      have e : l.init.val y + l.last * x = -(l.last : ℝ) * (l.init.val y / -(l.last : ℝ) - x) := by
        field_simp; ring
      rw [e]
      by_cases hs : l.strict = true
      · rw [if_pos hs] at this ⊢
        exact mul_neg_of_pos_of_neg hm' (by linarith)
      · rw [if_neg hs] at this ⊢
        exact mul_nonpos_of_nonneg_of_nonpos hm'.le (by linarith)
    · have := h (init l) (by
        simp only [elim, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact Or.inl ⟨l, ⟨hl, hz⟩, rfl⟩)
      unfold Holds at this
      rw [hz]
      simpa [init] using this
    · have := hup _ (List.mem_map.2 ⟨l, List.mem_filter.2 ⟨hl, by simpa using hpo⟩, rfl⟩)
      dsimp only at this
      have hp' : (0 : ℝ) < l.last := by exact_mod_cast hpo
      have hl0 : (l.last : ℝ) ≠ 0 := by linarith
      have e : l.init.val y + l.last * x = (l.last : ℝ) * (x - -l.init.val y / (l.last : ℝ)) := by
        field_simp; ring
      rw [e]
      by_cases hs : l.strict = true
      · rw [if_pos hs] at this ⊢
        exact mul_neg_of_pos_of_neg hp' (by linarith)
      · rw [if_neg hs] at this ⊢
        exact mul_nonpos_of_nonneg_of_nonpos hp'.le (by linarith)

/-- Coefficients of variables are bounded by `M`. -/
def Bound (M : ℕ) (L : List (Atom d)) : Prop := ∀ l ∈ L, ∀ i, |l.a i| ≤ M

theorem elim_bound {M : ℕ} {L : List (Atom (d + 1))} (h : Bound M L) :
    Bound (2 * M ^ 2) (elim L) := by
  intro l hl i
  simp only [elim, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap,
    decide_eq_true_eq] at hl
  rcases hl with ⟨k, ⟨hk, -⟩, rfl⟩ | ⟨p, ⟨hp, -⟩, m, ⟨hm, -⟩, rfl⟩
  · have := h k hk i.castSucc
    simp only [init]
    push_cast
    nlinarith [this, abs_nonneg (k.a i.castSucc)]
  · simp only [comb, last]
    have h1 := h p hp i.castSucc
    have h2 := h m hm (Fin.last d)
    have h3 := h p hp (Fin.last d)
    have h4 := h m hm i.castSucc
    calc |-m.a (Fin.last d) * p.a i.castSucc + p.a (Fin.last d) * m.a i.castSucc|
        ≤ |m.a (Fin.last d)| * |p.a i.castSucc| + |p.a (Fin.last d)| * |m.a i.castSucc| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_neg]
      _ ≤ M * M + M * M := by
          gcongr
      _ = ((2 * M ^ 2 : ℕ) : ℤ) := by push_cast; ring

end Atom

end Hull.Cham
