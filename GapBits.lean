import BoxGap
open ConnLean
namespace Hull.Gap

def expBound (n b : ℕ) := 3*n + (1 + (b+(1+8*b)*steps n))
def gapBits (n b : ℕ) := expBound n b * 7^n

lemma gapDenom_le (n b : ℕ) : gapDenom n b ≤ 2^gapBits n b := by
  have u : 7^n ≤ 2^(3*n) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have v : entryBound n b ≤ 2^(b+(1+8*b)*steps n) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  have t : 1 + entryBound n b ≤ 2^(1+(b+(1+8*b)*steps n)) := by
    rw [pow_add,pow_one]
    have := Nat.two_pow_pos (b+(1+8*b)*steps n)
    omega
  unfold gapDenom gapBits expBound
  rw [pow_mul,pow_add,mul_pow]
  exact Nat.mul_le_mul ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left u _))
    (Nat.pow_le_pow_left t _)

theorem tiny_iff {ι : Type} [Fintype ι] {f : Point ι → ℝ} {b : ℕ}
    (hf : Form 4 b f) (hn : ∀ x ∈ cube ι, 0 ≤ f x) :
    (∃ x ∈ cube ι, f x = 0) ↔ ∃ x ∈ cube ι, (2:ℝ)^gapBits (Fintype.card ι) b * f x < 1 := by
  constructor
  · rintro ⟨x,h,e⟩
    exact ⟨x,h,by simp [e]⟩
  rintro ⟨x,h,t⟩
  obtain ⟨y,hy,m⟩ := cube_min hf.continuous
  refine ⟨y,hy,?_⟩
  by_contra nz
  have a := (hn y hy).lt_of_ne (Ne.symm nz)
  apply t.not_ge
  exact (box_gap hf hy m a).trans
    (mul_le_mul (by exact_mod_cast gapDenom_le (Fintype.card ι) b) (m h) a.le (by positivity))

lemma gapBitsTM : PolyTM (encProd encUnary encNat) encNat (fun x => gapBits x.1 x.2) := by
  let E := encProd encUnary encNat
  have n : PolyTM E encNat Prod.fst := PolyTM.fst.comp PolyTM.unaryToNat
  have b : PolyTM E encNat Prod.snd := PolyTM.snd
  have s := (n.comp (PolyTM.natMulConst 6)).comp (PolyTM.natAddConst 4)
  have t := PolyTM.comp₂ (PolyTM.const E encNat 1) (b.comp (PolyTM.natMulConst 8)) PolyTM.natAdd
  have e := PolyTM.comp₂ b (PolyTM.comp₂ t s PolyTM.natMul) PolyTM.natAdd
  have f := PolyTM.comp₂ (PolyTM.const E encNat 1) e PolyTM.natAdd
  have z := PolyTM.comp₂ (n.comp (PolyTM.natMulConst 3)) f PolyTM.natAdd
  have p := PolyTM.natPow_on (PolyTM.const E encNat 7) n Polynomial.X (by
    intro x
    rw [Polynomial.eval_X]
    exact le_trans (by simp [encUnary]) (left_le_encProd_length encUnary encNat x))
  have g := PolyTM.comp₂ z p PolyTM.natMul
  exact g

end Hull.Gap
#print axioms Hull.Gap.tiny_iff
#print axioms Hull.Gap.gapBitsTM
