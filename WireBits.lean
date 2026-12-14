import WireShare
import CBPSeed
noncomputable section
namespace Hull.Wire.Cost
open Newton
variable {S : Set ℝ} {n b : ℕ} {x : ℝ}

lemma two : Cost S 3 2 := by simpa only [one_add_one_eq_two] using (one (S:=S)).add one

lemma double (a : Cost S n x) : Cost S (n+1) (x+x) :=
  Builds.chain a (Gate.add (Set.mem_singleton x) (Set.mem_singleton x)).cost

lemma nat (h : n ≤ 2^b) : Cost S (1+3*b) (n:ℝ) := by
  induction b generalizing n with
  | zero =>
    have e : n = 0 ∨ n = 1 := by simp at h; omega
    rcases e with rfl|rfl
    · simpa using (zero (S:=S))
    · simpa using (one (S:=S))
  | succ b ih =>
    rw [pow_succ] at h
    have a := (ih (n:=n/2) (by omega)).double
    by_cases t : n%2 = 0
    · rw [show n = n/2+n/2 by omega,Nat.cast_add]
      exact a.mono (by omega)
    rw [show n = n/2+n/2+1 by omega,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    exact (a.add one).mono (by omega)

lemma pow_two_bits (h : n ≤ 2^b) : Cost S (3+5*b) ((2:ℝ)^n) := by
  induction b generalizing n with
  | zero =>
    have e : n = 0 ∨ n = 1 := by simp at h; omega
    rcases e with rfl|rfl
    · rw [pow_zero]; exact one.mono (by decide)
    · simpa using (two (S:=S))
  | succ b ih =>
    rw [pow_succ] at h
    have a := (ih (n:=n/2) (by omega)).sq
    by_cases t : n%2 = 0
    · rw [show n = n/2*2 by omega,pow_mul]
      exact a.mono (by omega)
    rw [show n = n/2*2+1 by omega,pow_succ,pow_mul]
    exact (a.mul two).mono (by omega)

lemma seed (h : n ≤ 2^b) (r : ℝ) : Cost S (12+10*b) (IntCBP.seedValue n r) := by
  have u : IntCBP.seedIndex n r ≤ 2^(b+1) := by
    rw [pow_succ']
    exact (IntCBP.seed_bound n r).trans (Nat.mul_le_mul_left 2 h)
  exact ((pow_two_bits u).div (pow_two_bits h)).mono (by omega)

lemma heron_step {y : ℝ} (a : Cost S n x) : Cost (S ∪ {y}) (n+6) (heron x y) := by
  have c : Cost (S ∪ {y}) 0 y := free (by simp)
  exact ((c.add ((a.extend Set.subset_union_left).div c)).div two).mono (by omega)

lemma root {m : ℕ} {y : ℝ} (a : Cost S n x) (c : Cost S m y) (k : ℕ) :
    Cost S (m+k*(n+6)) ((heron x)^[k] y) :=
  iterate (heron x) (fun _ => heron_step a) k c

lemma inv (a : Cost S n x) : Cost S (n+2) x⁻¹ := by
  rw [← one_div]
  exact (one.div a).mono (by omega)

lemma smoothing {N : ℕ} (h : IntCBP.precision N ≤ 2^b) :
    Cost S (24+5*b+5*N) (IntCBP.smoothing N) := by
  have r : Cost S (3+5*N+1+1) (IntCBP.radial N:ℝ) := by
    simp only [IntCBP.radial,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    exact (pow_two_bits Nat.lt_two_pow_self.le).add one
  have e : Cost S 10 8 := by
    simpa using (nat (S:=S) (n:=8) (b:=3) (by decide))
  exact ((pow_two_bits h).inv.div (e.mul r)).mono (by omega)

end Hull.Wire.Cost
#print axioms Hull.Wire.Cost.smoothing
#print axioms Hull.Wire.Cost.root
