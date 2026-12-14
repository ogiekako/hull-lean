import MonomialSpan
open Polynomial
open scoped Classical
noncomputable section
namespace Hull.Gap
variable {ι : Type} [Fintype ι] {g : ι → Point ι → ℝ} {z : ℝ → Point ι} {b : ℕ}

lemma reduce_power (hg : ∀ i, Form 3 (4*b) (g i)) (h : ∀ u, Critical g u (z u))
    (k : ℕ) (a : Power ι) (ha : deg a ≤ k) :
    Rep z ((1+8*b)^k) (fun u => u^k * mon a (z u)) := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero]
    exact Rep.basic _ _ (fun i => by have := deg_ge a i; omega) _
  | succ k ih =>
    by_cases small : ∀ i, a i < 7
    · exact (Rep.basic z a small (k+1)).change (one_le_pow₀ (by omega)) (fun _ => rfl)
    push Not at small
    obtain ⟨i,hi⟩ := small
    let r := a - spike i 7
    have e : r + spike i 7 = a := remove _ _ _ hi
    have dr := congrArg deg e
    rw [deg_add,deg_spike] at dr
    have first := (ih (r + spike i 6) (by rw [deg_add,deg_spike]; omega)).timesX
    have nextTerm (l : ℕ) (hl : l ≤ 2) :
        Rep z (4*b*(1+8*b)^k) (fun u => u^k * mon r (z u) * (z u i)^l * g i (z u)) := by
      apply Rep.expand (hg i)
      intro p hp
      apply (ih (r + spike i l + p) (by rw [deg_add,deg_add,deg_spike]; omega)).change le_rfl
      intro u; rw [mon_add,mon_add,mon_spike]; ring
    have last := (nextTerm 2 le_rfl).scale (-1) (show (-1:ℤ).natAbs ≤ 1 by decide)
    apply ((first.add (nextTerm 1 (by decide))).add last).change (by rw [pow_succ]; exact le_of_eq (by ring))
    intro u
    rw [← e,mon_add,mon_add,mon_spike,mon_spike,Int.cast_neg,Int.cast_one]
    linear_combination -u^k * mon r (z u) * h u i

def steps (n : ℕ) := 6*n + 4
def entryBound (n b : ℕ) := b*(1+8*b)^steps n
def gapDenom (n b : ℕ) := (7^n).factorial * (1+entryBound n b)^(7^n)

theorem box_gap {f : Point ι → ℝ} (hf : Form 4 b f) {x : Point ι} (hx : x ∈ cube ι)
    (hm : IsMinOn f (cube ι) x) (hp : 0 < f x) :
    1 ≤ (gapDenom (Fintype.card ι) b:ℝ) * f x := by
  obtain ⟨g,y,hg,h,lim⟩ := critical_limit hf hx hm
  let n := Fintype.card ι
  have row (i : Small ι) :
      Rep y (entryBound n b) (fun u => u^steps n * f (y u) * mon (powers i) (y u)) := by
    have t : Rep y (entryBound n b) (fun u => u^steps n * mon (powers i) (y u) * f (y u)) := by
      apply Rep.expand hf
      intro a ha
      have d : deg (powers i + a) ≤ steps n :=
        (deg_add _ _).trans_le (Nat.add_le_add (deg_small i) ha)
      apply (reduce_power hg h _ _ d).change le_rfl
      intro u; rw [mon_add,mul_assoc]
    exact t.change le_rfl fun u => by ring
  unfold Rep at row
  choose M bound eq using row
  have c : Fintype.card (Small ι) = 7^n := by simp [Small,n]
  unfold gapDenom
  rw [← show Fintype.card (Small ι) = 7^Fintype.card ι from c]
  apply elimination_gap (Matrix.of M) (steps n) bound hp lim
  intro u _
  refine ⟨fun j => mon (powers j) (y u),?_,fun i => eq i u⟩
  intro t
  have z := congrFun t (fun _ => 0)
  simp [mon,powers] at z

end Hull.Gap
#print axioms Hull.Gap.box_gap
