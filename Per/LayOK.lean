import Per.LaySys
import Per.LayCut

/-!
# The layout of a core instance satisfies the rigidity conditions

For the geometric system `Sys.sys C k σ αη` of a core instance in normal form and layout
parameters `P` satisfying `SysPar`, the rational layout `play` satisfies `PLay.OK` (the numeric
hypotheses of `pocket_rigid`) and `PathOK` (the hypotheses of the path lemma).
-/

namespace Hull.Per

open Hull.Core Hull.Core.Expand

namespace Sys

/-- The parameters of the layout of a core instance. -/
structure SysPar (C : Instance) (k : ℕ) (σ αη : ℚ) (P : LPar) : Prop where
  hC : WF C
  hk : 1 ≤ k
  rows : 3 * nSig C k + 5 ≤ P.N
  blocks : nO C + (tests C k).length ≤ P.m
  αη0 : 0 < αη
  hcl : 1024 * (αη * nSig C k) / (1 / 4) ^ 2 ≤ dlt (nC C k) / (2 * (1 / 4 + αη * nSig C k))
  αη1 : αη * nSig C k ≤ 1 / 4
  σ0 : 0 ≤ σ
  σn : ((nC C k : ℚ) + 1) * σ ≤ dlt (nC C k) / 1000
  η0 : 0 < P.η
  κ1 : 2 * P.η ≤ 1 / 50
  ρ0 : 0 < P.ρl
  ρ1 : P.ρl ≤ 9 / 100
  small : 120 * (P.N : ℚ) ^ 3 * (P.N * P.η + P.ρl + 2 ^ 14 * P.ρl) ≤ 1
  δa0 : 0 < P.δa
  δa1 : P.δa * (1 + 2 * nSig C k) * 2 ^ 14 ≤ 1 / 2
  pl0 : 0 < P.pl
  pl1 : P.pl ≤ 1 / 10

/-- The separation `δ` of the layout. -/
def δL (C : Instance) (k : ℕ) (αη : ℚ) (P : LPar) : ℚ :=
  min (min (GSys.δ1 (1 / 4 + αη * nSig C k) αη (nC C k)) P.δU)
    (min P.δa (min (1 / (nB C + 1)) (dlt (nC C k) / 16)))

theorem δL_pos {C : Instance} {k : ℕ} {αη : ℚ} {P : LPar} (hαη : 0 < αη) (hδa : 0 < P.δa) :
    0 < δL C k αη P := by
  have h1 : 0 < GSys.δ1 (1 / 4 + αη * nSig C k) αη (nC C k) := by
    unfold GSys.δ1
    have := TCode.dlt_pos (nC C k)
    have : 0 < 1 / 4 + αη * nSig C k := by positivity
    apply lt_min <;> positivity
  have h2 : 0 < P.δU := by unfold LPar.δU; positivity
  have := TCode.dlt_pos (nC C k)
  unfold δL
  apply lt_min (lt_min h1 h2) (lt_min hδa (lt_min (by positivity) (by positivity)))

theorem δL_le_δa (C : Instance) (k : ℕ) (αη : ℚ) (P : LPar) : δL C k αη P ≤ P.δa :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem δL_le_nB (C : Instance) (k : ℕ) (αη : ℚ) (P : LPar) : δL C k αη P ≤ 1 / (nB C + 1) :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

theorem δL_le_dlt (C : Instance) (k : ℕ) (αη : ℚ) (P : LPar) :
    δL C k αη P ≤ dlt (nC C k) / 16 :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

theorem δL_le_lam (C : Instance) (k : ℕ) (αη : ℚ) (P : LPar) :
    δL C k αη P ≤ min (GSys.δ1 (1 / 4 + αη * nSig C k) αη (nC C k)) P.δU := min_le_left _ _

/-! ## The bottom widths -/

namespace LParW

variable (P : LPar)

theorem sum_w : ∑ s ∈ Finset.range P.N, P.w s = P.N := by
  unfold LPar.w
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.sum_mul]
  have hN : 1 ≤ P.N := by unfold LPar.N; omega
  have h := Finset.sum_range_id_mul_two P.N
  have h' : (∑ i ∈ Finset.range P.N, (i : ℚ)) * 2 = (P.N : ℚ) * ((P.N : ℚ) - 1) := by
    have := congrArg (fun x : ℕ => (x : ℚ)) h
    push_cast [Nat.cast_sub hN] at this
    exact this
  have e : ∑ s ∈ Finset.range P.N, (2 * (s : ℚ) - ((P.N : ℚ) - 1)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range]
    simp only [nsmul_eq_mul]
    linarith
  rw [e]; simp

theorem abs_w_sub (hη : 0 ≤ P.η) {s : ℕ} (hs : s < P.N) : |P.w s - 1| ≤ P.N * P.η := by
  unfold LPar.w
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hη]
  have hs' : (s : ℚ) + 1 ≤ P.N := by exact_mod_cast hs
  have : |2 * (s : ℚ) - ((P.N : ℚ) - 1)| ≤ P.N := by
    rw [abs_le]; constructor <;> nlinarith [(Nat.cast_nonneg s : (0 : ℚ) ≤ s)]
  exact mul_le_mul_of_nonneg_right this hη

theorem w_sub_w0 (hη : 0 ≤ P.η) {t : ℕ} (ht : 1 ≤ t) : P.w 0 + 2 * P.η ≤ P.w t := by
  unfold LPar.w
  have : (1 : ℚ) ≤ t := by exact_mod_cast ht
  push_cast
  nlinarith

end LParW

variable {C : Instance} {k : ℕ} {σ αη : ℚ} {P : LPar}

theorem SysPar.nO_le_nC (_h : SysPar C k σ αη P) : nO C ≤ nC C k := by unfold nC; omega

theorem SysPar.cutSlopes (h : SysPar C k σ αη P) : CutSlopes (nC C k) σ :=
  cutSlopes_of h.σ0 h.σn

/-- **The layout of a core instance satisfies the numeric conditions of the rigidity
argument.** -/
theorem SysPar.ok (h : SysPar C k σ αη P) :
    ((sys C k σ αη).play P).OK (P.N * P.η) P.ρl (2 ^ 14) (9 / 100) (δL C k αη P) P.ρl
      (2 * P.η) := by
  have hL := sys_lamOK (σ := σ) h.hC h.hk h.αη0.le h.hcl
  have hα₁ : 1 / 4 + αη * nSig C k ≤ 1 / 2 := by linarith [h.αη1]
  have hδ0 := δL_pos (C := C) (k := k) h.αη0 h.δa0
  have hδa := δL_le_δa C k αη P
  have hδb := δL_le_nB C k αη P
  have hδd := δL_le_dlt C k αη P
  have hdlt := TCode.dlt_le (nC C k)
  have hcs := h.cutSlopes
  have hnO := h.nO_le_nC
  have hlen := length_tests C k
  have hcl : (sys C k σ αη).cuts.length = nO C := length_cuts C k
  have hη := h.η0.le
  have hpc : ((sys C k σ αη).play P).nC = nO C := hcl
  have hpb : ((sys C k σ αη).play P).nB = nB C := rfl
  have hpa : ((sys C k σ αη).play P).nA = nSig C k := rfl
  have hN6 : P.N = 12 * P.m + 6 := rfl
  refine
    { six := ⟨P.m, rfl⟩
      wsum := LParW.sum_w P
      wη := fun s hs => LParW.abs_w_sub P hη hs
      wid := fun t ht _ => LParW.w_sub_w0 P hη ht
      l := fun _ _ _ => ⟨le_rfl, le_rfl⟩
      lam := fun r s hJ => hL.lam_mem (by norm_num) hα₁ P hJ
      lamI := fun r s r' s' hJ hJ' hne =>
        (δL_le_lam C k αη P).trans (hL.lamI (by norm_num) P hJ hJ' hne)
      small := h.small
      aL := ?_
      aR := ?_
      aLi := ?_
      aRi := ?_
      aLR := ?_
      ar3 := fun i => by show 3 ≤ 3 * (i : ℕ) + 3; omega
      arN := fun i => by
        show 3 * (i : ℕ) + 3 + 2 ≤ P.N
        have := i.2; have := h.rows
        change (i : ℕ) < nSig C k at *; omega
      sepa := fun i i' hne => by
        show 3 * (i : ℕ) + 3 + 2 ≤ 3 * (i' : ℕ) + 3 ∨ 3 * (i' : ℕ) + 3 + 2 ≤ 3 * (i : ℕ) + 3
        have : (i : ℕ) ≠ i' := fun e => hne (Fin.ext e)
        omega
      cc4 := fun c => by show 4 ≤ 12 * (c : ℕ) + 6 + 1; omega
      ccN := fun c => by
        show 12 * (c : ℕ) + 6 + 1 + 2 ≤ P.N
        have := c.2; have := h.blocks
        change (c : ℕ) < (sys C k σ αη).cuts.length at *
        omega
      sepc := fun c c' hne => by
        show 12 * (c : ℕ) + 6 + 1 + 4 ≤ 12 * (c' : ℕ) + 6 + 1 ∨
          12 * (c' : ℕ) + 6 + 1 + 4 ≤ 12 * (c : ℕ) + 6 + 1
        have : (c : ℕ) ≠ c' := fun e => hne (Fin.ext e)
        omega
      gL := fun c => by
        have := hcs.gL c (by have := c.2; omega)
        exact ⟨this.1, this.2.trans (by norm_num)⟩
      gR := fun c => by
        have := hcs.gR c (by have := c.2; omega)
        exact ⟨this.1, this.2.trans (by norm_num)⟩
      fL := fun c => by
        have := hcs.fL c (by have := c.2; omega)
        exact ⟨le_trans (by norm_num) this.1, this.2.trans (by norm_num)⟩
      fR := fun c => by
        have := hcs.fR c (by have := c.2; omega)
        exact ⟨le_trans (by norm_num) this.1, this.2.trans (by norm_num)⟩
      gLi := fun c c' hne => hδd.trans (hcs.gLi c c'
        (by have := c.2; omega)
        (by have := c'.2; omega) (fun e => hne (Fin.ext e)))
      gRi := fun c c' hne => hδd.trans (hcs.gRi c c'
        (by have := c.2; omega)
        (by have := c'.2; omega) (fun e => hne (Fin.ext e)))
      fLi := fun c c' hne => hδd.trans (hcs.fLi c c'
        (by have := c.2; omega)
        (by have := c'.2; omega) (fun e => hne (Fin.ext e)))
      fRi := fun c c' hne => hδd.trans (hcs.fRi c c'
        (by have := c.2; omega)
        (by have := c'.2; omega) (fun e => hne (Fin.ext e)))
      δg := by linarith
      δ8 := by linarith
      wg := h.ρ1
      pl0 := h.pl0
      pl1 := h.pl1
      sg := ?_
      sgi := ?_
      sce := fun b => by
        show 12 * ((sys C k σ αη).cuts.length + 2 * (b : ℕ) + 0) + 6 - 1 ≠
          12 * ((sys C k σ αη).cuts.length + 2 * (b : ℕ) + 1) + 6 - 1
        omega
      scN := fun b e => by
        show 12 * ((sys C k σ αη).cuts.length + 2 * (b : ℕ) + e) + 6 - 1 < P.N
        have := b.2; have := e.2; have := h.blocks
        change (b : ℕ) < nB C at *
        omega
      M2 := by norm_num
      δ0 := hδ0
      wm0 := h.ρ0
      wm5 := by linarith [h.ρ1]
      κ1 := h.κ1 }
  · intro i
    have hi : ((i : ℕ) : ℚ) + 1 ≤ nSig C k := by
      have : (i : ℕ) < nSig C k := i.2; exact_mod_cast this
    have hi0 : (0 : ℚ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have hδ1 := h.δa1
    have hda := h.δa0
    show δL C k αη P ≤ P.δa * (1 + ((i : ℕ) : ℚ)) ∧ P.δa * (1 + ((i : ℕ) : ℚ)) * 2 ^ 14 ≤ 1 / 2 ∧
      P.δa * (1 + ((i : ℕ) : ℚ)) ≤ 1 / 5
    have e1 : P.δa * (1 + ((i : ℕ) : ℚ)) ≤ P.δa * (1 + 2 * nSig C k) := by nlinarith
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · intro i
    have hi : ((i : ℕ) : ℚ) + 1 ≤ nSig C k := by
      have : (i : ℕ) < nSig C k := i.2; exact_mod_cast this
    have hi0 : (0 : ℚ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have hδ1 := h.δa1
    have hda := h.δa0
    show δL C k αη P ≤ P.δa * (1 + (nSig C k : ℚ) + ((i : ℕ) : ℚ)) ∧
      P.δa * (1 + (nSig C k : ℚ) + ((i : ℕ) : ℚ)) * 2 ^ 14 ≤ 1 / 2 ∧
      P.δa * (1 + (nSig C k : ℚ) + ((i : ℕ) : ℚ)) ≤ 1 / 5
    have e1 : P.δa * (1 + (nSig C k : ℚ) + ((i : ℕ) : ℚ)) ≤ P.δa * (1 + 2 * nSig C k) := by
      nlinarith
    have : (0 : ℚ) ≤ nSig C k := Nat.cast_nonneg _
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · intro i i' hne
    show δL C k αη P ≤ |P.δa * (1 + ((i : ℕ) : ℚ)) - P.δa * (1 + ((i' : ℕ) : ℚ))|
    rw [show P.δa * (1 + ((i : ℕ) : ℚ)) - P.δa * (1 + ((i' : ℕ) : ℚ)) =
      P.δa * (i : ℕ) - P.δa * (i' : ℕ) by ring]
    exact hδa.trans (TCode.gap_nat (fun e => hne (Fin.ext e)) h.δa0.le le_rfl)
  · intro i i' hne
    show δL C k αη P ≤ |P.δa * (1 + (nSig C k : ℚ) + ((i : ℕ) : ℚ)) -
      P.δa * (1 + (nSig C k : ℚ) + ((i' : ℕ) : ℚ))|
    rw [show P.δa * (1 + (nSig C k : ℚ) + ((i : ℕ) : ℚ)) -
      P.δa * (1 + (nSig C k : ℚ) + ((i' : ℕ) : ℚ)) = P.δa * (i : ℕ) - P.δa * (i' : ℕ) by ring]
    exact hδa.trans (TCode.gap_nat (fun e => hne (Fin.ext e)) h.δa0.le le_rfl)
  · intro i i'
    show δL C k αη P ≤ |P.δa * (1 + ((i : ℕ) : ℚ)) - P.δa * (1 + (nSig C k : ℚ) + ((i' : ℕ) : ℚ))|
    have hi : (i : ℕ) < nSig C k := i.2
    rw [show P.δa * (1 + ((i : ℕ) : ℚ)) - P.δa * (1 + (nSig C k : ℚ) + ((i' : ℕ) : ℚ)) =
      P.δa * (i : ℕ) - P.δa * ((nSig C k + i' : ℕ) : ℚ) by push_cast; ring]
    exact hδa.trans (TCode.gap_nat (by omega) h.δa0.le le_rfl)
  · intro b
    have hb : ((b : ℕ) : ℚ) + 1 ≤ nB C := by
      have : (b : ℕ) < nB C := b.2; exact_mod_cast this
    have hb0 : (0 : ℚ) ≤ (b : ℕ) := Nat.cast_nonneg _
    show 3 ≤ 3 + ((b : ℕ) : ℚ) / (nB C + 1) ∧ 3 + ((b : ℕ) : ℚ) / (nB C + 1) ≤ 2 ^ 14
    have h1 : ((b : ℕ) : ℚ) / (nB C + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    constructor
    · have : 0 ≤ ((b : ℕ) : ℚ) / (nB C + 1) := by positivity
      linarith
    · linarith
  · intro b b' hne
    show δL C k αη P ≤ |(3 + ((b : ℕ) : ℚ) / (nB C + 1)) - (3 + ((b' : ℕ) : ℚ) / (nB C + 1))|
    rw [show (3 + ((b : ℕ) : ℚ) / (nB C + 1)) - (3 + ((b' : ℕ) : ℚ) / (nB C + 1)) =
      1 / (nB C + 1) * (b : ℕ) - 1 / (nB C + 1) * (b' : ℕ) by ring]
    exact hδb.trans (TCode.gap_nat (fun e => hne (Fin.ext e)) (by positivity) le_rfl)

end Sys

end Hull.Per
