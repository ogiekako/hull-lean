import CBPFinish
noncomputable section
namespace Hull.IntCBP
open Newton

variable (p : IntCBP)
local notation "N" => p.code.length
local notation "M" => magnitude N
local notation "D" => Fintype.card p.Axes

structure Parameters (n k q : ℕ) (ε η : ℝ) : Prop where
  prec : Precision D n k M ε η
  start : ((D:ℝ)+1)*((2:ℝ)^q)⁻¹ ≤ ε
  length : 2*fraction k*M ≤ smoothing N/4
  finish : M*(2*M^4*(129*η)) ≤ accuracy N/4

def generate (n k q : ℕ) (u : Fin p.cols → ℕ) (a : p.Axes → ℕ)
    (l : List (Finset p.Axes)) : p.Data :=
  let d := fun j => dyadic n (u j) / 2
  p.run (smoothing N) d n k l (p.initialPoint d q a)

theorem generated_iff {n k q : ℕ} {ε η : ℝ} (par : p.Parameters n k q ε η) :
    p.yes ↔ ∃ (u : Fin p.cols → ℕ) (a : p.Axes → ℕ) (l : List (Finset p.Axes)),
      (∀ j, u j ≤ 2*n) ∧ (∀ i, a i ≤ 4*2^q) ∧ l.length = D ∧
      let y := p.generate n k q u a l
      p.accept y (p.candidate n k y) := by
  refine ⟨fun yes => ?_,fun ⟨_,_,_,_,_,_,ok⟩ => p.accept_sound ok⟩
  have hd := smoothing_pos N
  obtain ⟨z,minim⟩ := p.smooth_min hd
  obtain ⟨v,hv⟩ := p.smooth_iff.mp yes
  have small := (minim v).trans hv
  have b := p.bounds_of_small small
  have bits := par.prec.bits
  obtain ⟨a,x,ha,hx,eq⟩ := b.start hd bits q
  have init := (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (D:ℝ)+1)).trans par.start
  obtain ⟨l,len,close⟩ := b.chain (b.scaling bits hd) minim par.prec x init
  let u := fun j => seedIndex n ‖lift (z j) (smoothing N)‖
  refine ⟨u,a,l,fun _ => seed_bound ..,ha,len,?_⟩
  apply p.witness_of_close small bits par.length
  intro j
  rw [← eq] at close
  exact (close j).trans par.finish

end Hull.IntCBP
#print axioms Hull.IntCBP.generated_iff
