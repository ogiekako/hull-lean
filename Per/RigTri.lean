import Per.RigHyp

/-!
# Gluing the cut triangles

Most template rows have a normal `(-b v, b)` with `b = ±1`; `v` is the *slope value* of the kind
(`Tg.sv`). An edge with outward normal `(σ, -1)` and direction `(1, σ)` is faced, in the opposite
orientation, only by rows with `b = 1` and slope value `σ` (`edge_facts`). If the slope values
are separated, a cut triangle's lower sides have unique mates, the cut lines of the two cells it
was cut from, and `glue` positions the triangle against these cells.
-/

namespace Hull.Per

open Hull.Cham MeasureTheory Set Matrix

noncomputable section

namespace Tg

variable {π : PT}

/-- The slope value of a kind of the form `(-b v, b)`. -/
def sv : Tg π → ℝ
  | .bl r s => -π.g.lam r s
  | .tr r s => -π.g.lam r s
  | .slot b => π.sg b
  | .plg b => π.sg b
  | .cLi c => π.gL c
  | .cLo c => -π.fL c
  | .cRi c => -π.gR c
  | .cRo c => π.fR c
  | .tLi c => π.gL c
  | .tLo c => -π.fL c
  | .tRi c => -π.gR c
  | .tRo c => π.fR c
  | _ => 0

/-- The second coordinate of such a normal. -/
def sb : Tg π → ℝ
  | .ax v => if v = 2 then 1 else -1
  | .tr _ _ => 1
  | .plg _ => 1
  | .cLi _ => 1
  | .cLo _ => 1
  | .cRi _ => 1
  | .cRo _ => 1
  | _ => -1

/-- The kinds of the form `(-b v, b)`. -/
def IsSl : Tg π → Prop
  | .ax v => v = 2 ∨ v = 3
  | .hyp => False
  | .cLlo _ => False
  | .cLup _ => False
  | .cRlo _ => False
  | .cRup _ => False
  | .aLlo _ => False
  | .aLup _ => False
  | .aRlo _ => False
  | .aRup _ => False
  | _ => True

theorem vec_eq (a b : ℝ) (x : P) (h0 : x 0 = a) (h1 : x 1 = b) : x = ![a, b] := by
  ext i; fin_cases i <;> simp [h0, h1]

theorem nrm_of_sl {T : Tg π} (h : T.IsSl) : T.nrm = ![-(T.sb * T.sv), T.sb] := by
  cases T with
  | ax v =>
    rcases h with rfl | rfl <;> refine vec_eq _ _ _ ?_ ?_ <;> simp [nrm, axv, sb, sv]
  | hyp => exact absurd h id
  | cLlo => exact absurd h id
  | cLup => exact absurd h id
  | cRlo => exact absurd h id
  | cRup => exact absurd h id
  | aLlo => exact absurd h id
  | aLup => exact absurd h id
  | aRlo => exact absurd h id
  | aRup => exact absurd h id
  | _ => refine vec_eq _ _ _ ?_ ?_ <;> simp [nrm, sb, sv]

theorem sb_cases {T : Tg π} (h : T.IsSl) : T.sb = 1 ∨ T.sb = -1 := by
  cases T with
  | ax v => simp only [sb]; split_ifs <;> simp
  | tr => left; rfl
  | plg => left; rfl
  | cLi => left; rfl
  | cLo => left; rfl
  | cRi => left; rfl
  | cRo => left; rfl
  | _ => right; rfl

/-- **The classification.** A kind is a slope kind, nearly horizontal-normal (the anchors and the
vertical sides), or the hypotenuse. -/
theorem cls {M : ℝ} (hS : π.Sep M) (T : Tg π) :
    T.IsSl ∨ (|T.nrm 0| = 1 ∧ |T.nrm 1| ≤ 1 / 3) ∨ T = .hyp := by
  cases T with
  | ax v =>
    fin_cases v
    · right; left; simp [nrm, axv]
    · right; left; simp [nrm, axv]
    · left; left; rfl
    · left; right; rfl
  | hyp => right; right; rfl
  | cLlo i =>
    right; left; obtain ⟨a0, a1⟩ := hS.aL i
    simp only [nrm, cons_val_zero, cons_val_one]
    refine ⟨by norm_num, ?_⟩
    rw [abs_of_nonneg a0]; exact a1
  | cLup i =>
    right; left; obtain ⟨a0, a1⟩ := hS.aL i
    simp only [nrm, cons_val_zero, cons_val_one]
    refine ⟨by norm_num, ?_⟩
    rw [abs_neg, abs_of_nonneg a0]; exact a1
  | cRlo i =>
    right; left; obtain ⟨a0, a1⟩ := hS.aR i
    simp only [nrm, cons_val_zero, cons_val_one]
    refine ⟨by norm_num, ?_⟩
    rw [abs_of_nonneg a0]; exact a1
  | cRup i =>
    right; left; obtain ⟨a0, a1⟩ := hS.aR i
    simp only [nrm, cons_val_zero, cons_val_one]
    refine ⟨by norm_num, ?_⟩
    rw [abs_neg, abs_of_nonneg a0]; exact a1
  | aLlo i =>
    right; left; obtain ⟨a0, a1⟩ := hS.aL i
    simp only [nrm, cons_val_zero, cons_val_one]
    refine ⟨by norm_num, ?_⟩
    rw [abs_neg, abs_of_nonneg a0]; exact a1
  | aLup i =>
    right; left; obtain ⟨a0, a1⟩ := hS.aL i
    simp only [nrm, cons_val_zero, cons_val_one]
    refine ⟨by norm_num, ?_⟩
    rw [abs_of_nonneg a0]; exact a1
  | aRlo i =>
    right; left; obtain ⟨a0, a1⟩ := hS.aR i
    simp only [nrm, cons_val_zero, cons_val_one]
    refine ⟨by norm_num, ?_⟩
    rw [abs_neg, abs_of_nonneg a0]; exact a1
  | aRup i =>
    right; left; obtain ⟨a0, a1⟩ := hS.aR i
    simp only [nrm, cons_val_zero, cons_val_one]
    refine ⟨by norm_num, ?_⟩
    rw [abs_of_nonneg a0]; exact a1
  | _ => left; trivial

/-- Slope values are bounded by `M`. -/
theorem sv_le {M : ℝ} (hS : π.Sep M) {j : PPc π} {q : P × ℝ} {T : Tg π} (hI : T.Info j q) :
    |T.sv| ≤ M := by
  have hM := hS.M2
  have hsmall : ∀ x : ℝ, 0 ≤ x → x ≤ 2 → |x| ≤ M ∧ |-x| ≤ M := fun x h0 h2 =>
    ⟨by rw [abs_of_nonneg h0]; linarith, by rw [abs_neg, abs_of_nonneg h0]; linarith⟩
  cases T with
  | bl r s =>
    obtain ⟨k, -, h0k, h1k, hr, hs, -⟩ := hI
    have hk0 : (k 0 : ℕ) < π.g.W := (k 0).isLt
    have hk1 : (k 1 : ℕ) < π.g.H := (k 1).isLt
    obtain ⟨hl0, hlM⟩ := hS.lam r s hr (by omega) hs (by omega)
    simp only [sv]; rw [abs_neg, abs_of_pos hl0]; exact hlM
  | tr r s =>
    obtain ⟨k, -, h0k, h1k, hr, hs, -⟩ := hI
    have hk0 : (k 0 : ℕ) < π.g.W := (k 0).isLt
    have hk1 : (k 1 : ℕ) < π.g.H := (k 1).isLt
    obtain ⟨hl0, hlM⟩ := hS.lam r s (by omega) hr (by omega) hs
    simp only [sv]; rw [abs_neg, abs_of_pos hl0]; exact hlM
  | slot b => obtain ⟨a0, a1⟩ := hS.sg b; simp only [sv]; rw [abs_of_pos (by linarith)]; exact a1
  | plg b => obtain ⟨a0, a1⟩ := hS.sg b; simp only [sv]; rw [abs_of_pos (by linarith)]; exact a1
  | cLi c => obtain ⟨a0, a1⟩ := hS.gL c; exact (hsmall _ a0 a1).1
  | cLo c => obtain ⟨a0, a1⟩ := hS.fL c; exact (hsmall _ a0 a1).2
  | cRi c => obtain ⟨a0, a1⟩ := hS.gR c; exact (hsmall _ a0 a1).2
  | cRo c => obtain ⟨a0, a1⟩ := hS.fR c; exact (hsmall _ a0 a1).1
  | tLi c => obtain ⟨a0, a1⟩ := hS.gL c; exact (hsmall _ a0 a1).1
  | tLo c => obtain ⟨a0, a1⟩ := hS.fL c; exact (hsmall _ a0 a1).2
  | tRi c => obtain ⟨a0, a1⟩ := hS.gR c; exact (hsmall _ a0 a1).2
  | tRo c => obtain ⟨a0, a1⟩ := hS.fR c; exact (hsmall _ a0 a1).1
  | _ => simp only [sv, abs_zero]; linarith

end Tg

open Tg

/-! ## Edges of slope `σ` -/

section Edge

variable {π : PT} {M : ℝ} (hS : π.Sep M) (hT : π.g.nT = 0) {σ δ : ℝ} (hσ : |σ| ≤ 1 / 2)
  (hδ0 : 0 < δ) (hδ : δ ≤ 5 / 6)
  (hsep : ∀ j q (T : Tg π), T.Info j q → T.IsSl → T.sv ≠ σ → δ ≤ |σ - T.sv|)
include hS hT hσ hδ0 hδ hsep

/-- **What an edge of slope `σ` sees.** -/
theorem edge_facts {j : PPc π} {q : P × ℝ} (hq : q ∈ π.L0 j) :
    (q.1 ⬝ᵥ ![1, σ] ≠ 0 → δ ≤ |q.1 ⬝ᵥ ![1, σ]|) ∧ |q.1 ⬝ᵥ ![σ, -1]| ≤ M + 11 ∧
      (q.1 ⬝ᵥ ![1, σ] = 0 → q.1 ⬝ᵥ ![σ, -1] < 0 →
        ∃ T : Tg π, T.Info j q ∧ T.IsSl ∧ T.sv = σ ∧ T.sb = 1) := by
  obtain ⟨T, hTn, hI⟩ := census hT hq
  have hM := hS.M2
  have hσ' := abs_le.1 hσ
  rw [hTn]
  rcases T.cls hS with hsl | ⟨h0, h1⟩ | rfl
  · have hv := sv_le hS hI
    have hv' := abs_le.1 hv
    rw [nrm_of_sl hsl, dot_vec, dot_vec]
    simp only [cons_val_zero, cons_val_one]
    have ed : -(T.sb * T.sv) * 1 + T.sb * σ = T.sb * (σ - T.sv) := by ring
    have en : -(T.sb * T.sv) * σ + T.sb * -1 = -(T.sb * (T.sv * σ + 1)) := by ring
    rw [ed, en]
    have hb : |T.sb| = 1 := by rcases sb_cases hsl with h | h <;> simp [h]
    refine ⟨fun hne => ?_, ?_, fun h0 hneg => ?_⟩
    · rw [abs_mul, hb, one_mul]
      have : T.sv ≠ σ := fun e => hne (by rw [e, sub_self, mul_zero])
      exact hsep j q T hI hsl this
    · rw [abs_neg, abs_mul, hb, one_mul]
      calc |T.sv * σ + 1| ≤ |T.sv * σ| + |1| := abs_add_le _ _
        _ = |T.sv| * |σ| + 1 := by rw [abs_mul, abs_one]
        _ ≤ M * (1 / 2) + 1 := by gcongr
        _ ≤ M + 11 := by linarith
    · have hsv : T.sv = σ := by
        rcases mul_eq_zero.1 h0 with h | h
        · rcases sb_cases hsl with e | e <;> rw [e] at h <;> norm_num at h
        · linarith
      refine ⟨T, hI, hsl, hsv, ?_⟩
      rw [hsv] at hneg
      have : 0 < σ * σ + 1 := by nlinarith
      rcases sb_cases hsl with e | e
      · exact e
      · rw [e] at hneg; nlinarith
  · have hd : 5 / 6 ≤ |T.nrm ⬝ᵥ ![1, σ]| := by
      rw [dotProduct_comm, dot_vec, one_mul]
      have : |σ * T.nrm 1| ≤ 1 / 6 := by
        rw [abs_mul]
        calc |σ| * |T.nrm 1| ≤ 1 / 2 * (1 / 3) := by gcongr
          _ = 1 / 6 := by norm_num
      have := abs_sub_abs_le_abs_sub (T.nrm 0) (-(σ * T.nrm 1))
      rw [abs_neg, sub_neg_eq_add, h0] at this
      linarith
    refine ⟨fun _ => hδ.trans hd, ?_, fun h0 _ => ?_⟩
    · rw [dotProduct_comm, dot_vec]
      calc |σ * T.nrm 0 + -1 * T.nrm 1| ≤ |σ * T.nrm 0| + |-1 * T.nrm 1| := abs_add_le _ _
        _ = |σ| * |T.nrm 0| + |T.nrm 1| := by rw [abs_mul, abs_mul, abs_neg, abs_one, one_mul]
        _ ≤ 1 / 2 * 1 + 1 / 3 := by rw [h0]; gcongr
        _ ≤ M + 11 := by linarith
    · rw [h0, abs_zero] at hd; linarith
  · simp only [nrm, dot_vec, cons_val_zero, cons_val_one]
    refine ⟨fun _ => ?_, ?_, fun h0 _ => ?_⟩
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_le]; constructor <;> linarith
    · linarith

end Edge

/-! ## Gluing along an edge of slope `σ` -/

namespace Cfg

variable {π : PT}

/-- The error of gluing along an edge of the piece `S` with direction `w (1, σ)`. -/
def gC (C : Cfg π) (S : PPc π) (A t w δ M : ℝ) : ℝ :=
  A / ((1 - C.s) * |w| * t) +
    (∑ k, ((C.obs S k).length : ℝ)) * (t * ((M + 11) / (δ * |w|) / (1 - C.s)))

variable {C : Cfg π} {r M : ℝ}

theorem ext_facts {σ δ : ℝ} (hM : 2 ≤ M) (hσ : |σ| ≤ 1 / 2) (hδ : δ ≤ 5 / 6) (hδσ : δ ≤ |σ|)
    (i : Fin 3) {q : P × ℝ} (hq : q ∈ π.ext i) :
    δ ≤ |q.1 ⬝ᵥ ![1, σ]| ∧ |q.1 ⬝ᵥ ![σ, -1]| ≤ M + 11 := by
  have hσ' := abs_le.1 hσ
  fin_cases i <;> simp only [PT.ext, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val_zero,
    cons_val_one, cons_val_two, head_cons, tail_cons, List.mem_singleton] at hq <;> subst hq <;>
    simp only [dot_vec, cons_val_zero, cons_val_one]
  · refine ⟨by norm_num; linarith, ?_⟩
    rw [abs_le]; constructor <;> linarith
  · refine ⟨by simpa using hδσ, ?_⟩
    norm_num; linarith
  · refine ⟨?_, ?_⟩
    · rw [abs_le] at hσ; rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_le]; constructor <;> linarith

/-- **Gluing along an edge of slope `σ`.** -/
theorem glue_cut (hC : C.OK r) (hS : π.Sep M) (hT : π.g.nT = 0) {σ δ : ℝ} (hσ : |σ| ≤ 1 / 2)
    (hδ0 : 0 < δ) (hδ : δ ≤ 5 / 6) (hδσ : δ ≤ |σ|)
    (hsep : ∀ j q (T : Tg π), T.Info j q → T.IsSl → T.sv ≠ σ → δ ≤ |σ - T.sv|)
    {S M' : PPc π} {qS qM : P × ℝ} {Q1 Q2 : P} {w : ℝ}
    (hqS : qS ∈ π.L0 S) (hn : qS.1 = ![σ, -1]) (hQ1 : Q1 ∈ HSet (π.L0 S))
    (hQ2 : Q2 ∈ HSet (π.L0 S)) (hQ1e : qS.1 ⬝ᵥ Q1 = qS.2) (hQ2e : qS.1 ⬝ᵥ Q2 = qS.2)
    (hw : w ≠ 0) (hd : Q2 - Q1 = w • ![1, σ])
    (hMline : ∀ x ∈ HSet (π.L0 M'), qM.1 ⬝ᵥ x = qM.2 →
      qS.1 ⬝ᵥ x = qS.2 ∧ (Q2 - Q1) ⬝ᵥ Q1 ≤ (Q2 - Q1) ⬝ᵥ x ∧ (Q2 - Q1) ⬝ᵥ x ≤ (Q2 - Q1) ⬝ᵥ Q2)
    (huniq : ∀ j, j ≠ S → ∀ q ∈ π.L0 j, ∀ T : Tg π, T.Info j q → T.IsSl → T.sv = σ →
      T.sb = 1 → j = M' ∧ q = qM)
    {t A : ℝ} (ht : 0 < t) (hA0 : 0 ≤ A)
    (hA : volume (HSet π.pocket \ ⋃ k, HSet (C.V k)) ≤ ENNReal.ofReal A)
    (hγ1 : C.gC S A t w δ M < 1) :
    ∀ i, |(C.t M' - C.t S + C.s • (C.c M' - C.c S)) i| ≤ C.gC S A t w δ M * |w| + t := by
  have hM := hS.M2
  have hs1 := hC.s1
  have hs0 := hC.s0
  have h1s : 0 < 1 - C.s := by linarith
  have hw0 : 0 < |w| := abs_pos.2 hw
  have hσ' := abs_le.1 hσ
  set Λ := (M + 11) / (δ * |w|) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  -- the row bounds
  have hrow : ∀ a : P, (a ⬝ᵥ ![1, σ] ≠ 0 → δ ≤ |a ⬝ᵥ ![1, σ]|) → |a ⬝ᵥ ![σ, -1]| ≤ M + 11 →
      a ⬝ᵥ (Q2 - Q1) ≠ 0 → |a ⬝ᵥ qS.1| ≤ Λ * |a ⬝ᵥ (Q2 - Q1)| := by
    intro a h1 h2 h3
    rw [hd, dotProduct_smul, smul_eq_mul] at h3 ⊢
    have h4 : a ⬝ᵥ ![1, σ] ≠ 0 := fun h => h3 (by rw [h, mul_zero])
    have h5 := h1 h4
    rw [hn, abs_mul, hΛ]
    calc |a ⬝ᵥ ![σ, -1]| ≤ M + 11 := h2
      _ = (M + 11) / (δ * |w|) * (|w| * δ) := by field_simp
      _ ≤ (M + 11) / (δ * |w|) * (|w| * |a ⬝ᵥ ![1, σ]|) := by gcongr
  have hΛt : ∀ j, ∀ q ∈ π.L0 j, q.1 ⬝ᵥ (Q2 - Q1) ≠ 0 → |q.1 ⬝ᵥ qS.1| ≤ Λ * |q.1 ⬝ᵥ (Q2 - Q1)| :=
    fun j q hq => by
      have := edge_facts hS hT hσ hδ0 hδ hsep hq
      exact hrow q.1 this.1 this.2.1
  have hΛe : ∀ i, ∀ q ∈ π.ext i, q.1 ⬝ᵥ (Q2 - Q1) ≠ 0 →
      |q.1 ⬝ᵥ qS.1| ≤ Λ * |q.1 ⬝ᵥ (Q2 - Q1)| := fun i q hq => by
    have := ext_facts hM hσ hδ hδσ i hq
    exact hrow q.1 (fun _ => this.1) this.2
  have hdet : (1 - C.s) * |w| ≤ |(C.mp S Q2 - C.mp S Q1) 0 * qS.1 1 -
      qS.1 0 * (C.mp S Q2 - C.mp S Q1) 1| := by
    rw [C.mp_sub, hd, hn]
    simp only [Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one]
    have e : (1 - C.s) * (w * 1) * -1 - σ * ((1 - C.s) * (w * σ)) =
        -((1 - C.s) * w * (1 + σ ^ 2)) := by ring
    rw [e, abs_neg, abs_mul, abs_mul, abs_of_pos h1s, abs_of_pos (by positivity : (0 : ℝ) < 1 + σ ^ 2)]
    have := mul_nonneg (mul_nonneg h1s.le hw0.le) (sq_nonneg σ)
    nlinarith [this]
  have hJ : 0 < |(Q2 - Q1) 0 * qS.1 1 - qS.1 0 * (Q2 - Q1) 1| := by
    rw [hd, hn]
    simp only [Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one]
    have e : w * 1 * -1 - σ * (w * σ) = -(w * (1 + σ ^ 2)) := by ring
    rw [e, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 + σ ^ 2)]
    positivity
  have hface := facing hC hqS hQ1 hQ2 hQ1e hQ2e hJ ht hA0 hA hΛt hΛe hΛ0
  have hγ0 : 0 ≤ C.gC S A t w δ M := by
    unfold gC
    have : 0 ≤ ∑ k, ((C.obs S k).length : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have : 0 ≤ M + 11 := by linarith
    positivity
  have hγ : volume {u ∈ Icc (0 : ℝ) 1 |
      ¬ Faces (C.obs S) (C.mp S Q1) (C.mp S Q2 - C.mp S Q1) qS.1 t u} ≤
      ENNReal.ofReal (C.gC S A t w δ M) := by
    refine hface.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold gC
    gcongr
  have hQ : Q1 ≠ Q2 := by
    intro e
    rw [e, sub_self] at hd
    have := congrFun hd 0
    simp at this
    exact hw this.symm
  have huniq' : ∀ j, j ≠ S → ∀ q ∈ π.L0 j, q.1 ⬝ᵥ (Q2 - Q1) = 0 → q.1 ⬝ᵥ qS.1 < 0 →
      j = M' ∧ q = qM := by
    intro j hj q hq h0 hneg
    rw [hd, dotProduct_smul, smul_eq_mul] at h0
    have h0' : q.1 ⬝ᵥ ![1, σ] = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h hw
      · exact h
    rw [hn] at hneg
    obtain ⟨T, hI, hsl, hsv, hsb⟩ := (edge_facts hS hT hσ hδ0 hδ hsep hq).2.2 h0' hneg
    exact huniq j hj q hq T hI hsl hsv hsb
  have hext : ∀ i, ∀ q ∈ π.ext i, q.1 ⬝ᵥ (Q2 - Q1) = 0 → ¬ q.1 ⬝ᵥ qS.1 < 0 := by
    intro i q hq h0
    exfalso
    have := (ext_facts hM hσ hδ hδσ i hq).1
    rw [hd, dotProduct_smul, smul_eq_mul] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · exact hw h
    · rw [h, abs_zero] at this; linarith
  obtain ⟨g1, g2, g3⟩ := glue hC hqS hQ hQ1e hQ2e hMline huniq' hext hγ0 hγ1 hγ
  have hdn : (Q2 - Q1) ⬝ᵥ qS.1 = 0 := by
    rw [hd, hn, smul_dotProduct, smul_eq_mul, dot_vec]
    simp only [cons_val_zero, cons_val_one]; ring
  have hd0 : Q2 - Q1 ≠ 0 := sub_ne_zero.2 hQ.symm
  have hn0 : qS.1 ≠ 0 := by
    rw [hn]; intro h; have := congrFun h 1; simp at this
  have hdd' := dot_self_pos hd0
  have hnn' := dot_self_pos hn0
  have hdec := decomp2 hdn hd0 hn0 (C.t M' - C.t S + C.s • (C.c M' - C.c S))
  intro i
  have hdi : |(Q2 - Q1) i| ≤ |w| := by
    rw [hd]
    fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      cons_val_zero, cons_val_one, mul_one, abs_mul]
    · exact le_rfl
    · nlinarith [abs_nonneg w, abs_le.2 hσ']
  have hni : |qS.1 i| ≤ 1 := by
    rw [hn]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, cons_val_zero, cons_val_one]
    · linarith [abs_le.2 hσ']
    · norm_num
  rw [hdec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have f1 : |(Q2 - Q1) ⬝ᵥ (C.t M' - C.t S + C.s • (C.c M' - C.c S))| /
      ((Q2 - Q1) ⬝ᵥ (Q2 - Q1)) ≤ C.gC S A t w δ M := by
    rw [div_le_iff₀ hdd']
    refine g1.trans ?_
    have : (1 - C.s) * ((Q2 - Q1) ⬝ᵥ (Q2 - Q1)) ≤ (Q2 - Q1) ⬝ᵥ (Q2 - Q1) := by nlinarith
    exact mul_le_mul_of_nonneg_left this hγ0
  have f2 : qS.1 ⬝ᵥ (C.t M' - C.t S + C.s • (C.c M' - C.c S)) / (qS.1 ⬝ᵥ qS.1) ≤ t := by
    rw [div_le_iff₀ hnn']; exact g3
  have e1 := mul_le_mul f1 hdi (abs_nonneg _) hγ0
  have e2 := mul_le_mul f2 hni (abs_nonneg _) ht.le
  rw [← abs_of_pos hdd', ← abs_div, ← abs_mul] at e1
  rw [← abs_of_nonneg (div_nonneg g2 hnn'.le), ← abs_mul, mul_one] at e2
  exact (abs_add_le _ _).trans (add_le_add e1 e2)

end Cfg

/-! ## The design of the cuts -/

/-- The junction `(r, s)` (rows `r - 1, r`, columns `s - 1, s`) is an interior junction. -/
def PT.Jn (π : PT) (r s : ℕ) : Prop :=
  1 ≤ r ∧ r < π.g.H ∧ 1 ≤ s ∧ s < π.g.W

/-- The cut slopes: inner slopes small, outer slopes moderate, each family separated by `δ`; the
junction slopes at least `1` and pairwise separated by `δ`. Distinct cuts use disjoint columns. -/
structure PT.CutOK (π : PT) (gm δ : ℝ) : Prop where
  cc2 : ∀ c, 2 ≤ π.cc c
  ccW : ∀ c, π.cc c + 2 ≤ π.g.W
  gL : ∀ c, gm ≤ π.gL c ∧ π.gL c ≤ 1 / 8
  gR : ∀ c, gm ≤ π.gR c ∧ π.gR c ≤ 1 / 8
  fL : ∀ c, 1 / 4 ≤ π.fL c ∧ π.fL c ≤ 1 / 2
  fR : ∀ c, 1 / 4 ≤ π.fR c ∧ π.fR c ≤ 1 / 2
  gLi : ∀ c c', c ≠ c' → δ ≤ |π.gL c - π.gL c'|
  gRi : ∀ c c', c ≠ c' → δ ≤ |π.gR c - π.gR c'|
  fLi : ∀ c c', c ≠ c' → δ ≤ |π.fL c - π.fL c'|
  fRi : ∀ c c', c ≠ c' → δ ≤ |π.fR c - π.fR c'|
  /-- The junction slopes are at least `1`, above the cut slopes. -/
  lam1 : ∀ r s, π.Jn r s → 1 ≤ π.g.lam r s
  /-- Distinct junctions have distinct slopes, so that every diagonal has a unique mate. -/
  lamI : ∀ r s r' s', π.Jn r s → π.Jn r' s' → (r ≠ r' ∨ s ≠ s') →
    δ ≤ |π.g.lam r s - π.g.lam r' s'|
  δ0 : 0 < δ
  δg : δ ≤ gm
  δ8 : δ ≤ 1 / 8
  /-- Distinct cuts use disjoint columns. -/
  sepc : ∀ c c', c ≠ c' → π.cc c + 4 ≤ π.cc c' ∨ π.cc c' + 4 ≤ π.cc c

namespace Tg

variable {π : PT}

/-- **The slope values.** -/
theorem sv_cases {M gm δ : ℝ} (hS : π.Sep M) (hK : π.CutOK gm δ) {j : PPc π} {q : P × ℝ}
    {T : Tg π} (hI : T.Info j q) (hsl : T.IsSl) :
    T.sv = 0 ∨ T.sv ≤ -1 ∨ 3 ≤ T.sv ∨
      (∃ c, T.sv = π.gL c ∧ (T = .cLi c ∨ T = .tLi c)) ∨
      (∃ c, T.sv = -π.fL c ∧ (T = .cLo c ∨ T = .tLo c)) ∨
      (∃ c, T.sv = -π.gR c ∧ (T = .cRi c ∨ T = .tRi c)) ∨
      (∃ c, T.sv = π.fR c ∧ (T = .cRo c ∨ T = .tRo c)) ∨
      (∃ r s, T.sv = -π.g.lam r s ∧ 1 ≤ π.g.lam r s ∧ π.g.lam r s ≤ M ∧
        π.Jn r s ∧ (T = .bl r s ∨ T = .tr r s)) := by
  cases T with
  | ax v => left; rfl
  | bl r s =>
    obtain ⟨k, -, h0k, h1k, hr, hs, -⟩ := hI
    have hk0 : (k 0 : ℕ) < π.g.W := (k 0).isLt
    have hk1 : (k 1 : ℕ) < π.g.H := (k 1).isLt
    have hF' : π.Jn r s := ⟨hr, by omega, hs, by omega⟩
    right; right; right; right; right; right; right
    exact ⟨r, s, rfl, hK.lam1 r s hF', (hS.lam r s hr (by omega) hs (by omega)).2, hF', Or.inl rfl⟩
  | tr r s =>
    obtain ⟨k, -, h0k, h1k, hr, hs, -⟩ := hI
    have hk0 : (k 0 : ℕ) < π.g.W := (k 0).isLt
    have hk1 : (k 1 : ℕ) < π.g.H := (k 1).isLt
    have hF' : π.Jn r s := ⟨by omega, hr, by omega, hs⟩
    right; right; right; right; right; right; right
    exact ⟨r, s, rfl, hK.lam1 r s hF', (hS.lam r s (by omega) hr (by omega) hs).2, hF', Or.inr rfl⟩
  | slot b => right; right; left; exact (hS.sg b).1
  | plg b => right; right; left; exact (hS.sg b).1
  | cLi c => right; right; right; left; exact ⟨c, rfl, Or.inl rfl⟩
  | tLi c => right; right; right; left; exact ⟨c, rfl, Or.inr rfl⟩
  | cLo c => right; right; right; right; left; exact ⟨c, rfl, Or.inl rfl⟩
  | tLo c => right; right; right; right; left; exact ⟨c, rfl, Or.inr rfl⟩
  | cRi c => right; right; right; right; right; left; exact ⟨c, rfl, Or.inl rfl⟩
  | tRi c => right; right; right; right; right; left; exact ⟨c, rfl, Or.inr rfl⟩
  | cRo c => right; right; right; right; right; right; left; exact ⟨c, rfl, Or.inl rfl⟩
  | tRo c => right; right; right; right; right; right; left; exact ⟨c, rfl, Or.inr rfl⟩
  | hyp => exact absurd hsl id
  | cLlo => exact absurd hsl id
  | cLup => exact absurd hsl id
  | cRlo => exact absurd hsl id
  | cRup => exact absurd hsl id
  | aLlo => exact absurd hsl id
  | aLup => exact absurd hsl id
  | aRlo => exact absurd hsl id
  | aRup => exact absurd hsl id

end Tg

/-! ## Separation for the four cut slopes -/

section CutSep

variable {π : PT} {M gm δ : ℝ} (hS : π.Sep M) (hK : π.CutOK gm δ)
include hS hK

theorem sep_gL (c : Fin π.nC) : ∀ j q (T : Tg π), T.Info j q → T.IsSl → T.sv ≠ π.gL c →
    δ ≤ |π.gL c - T.sv| := by
  intro j q T hI hsl hne
  have := hK.δ0; have := hK.δg; have := hK.δ8; have := hK.gL c
  rcases Tg.sv_cases hS hK hI hsl with h | h | h | ⟨c', h, -⟩ | ⟨c', h, -⟩ | ⟨c', h, -⟩ |
    ⟨c', h, -⟩ | ⟨r', hr'⟩
  · rw [h]; exact le_abs.2 (Or.inl (by linarith))
  · exact le_abs.2 (Or.inl (by linarith))
  · exact le_abs.2 (Or.inr (by linarith))
  · rw [h] at hne ⊢
    exact hK.gLi c c' (fun e => hne (by rw [e]))
  · have := hK.fL c'; rw [h]; exact le_abs.2 (Or.inl (by linarith))
  · have := hK.gR c'; rw [h]; exact le_abs.2 (Or.inl (by linarith))
  · have := hK.fR c'; rw [h]; exact le_abs.2 (Or.inr (by linarith))
  · obtain ⟨s', h, l1, l2, -⟩ := hr'
    rw [h]; exact le_abs.2 (Or.inl (by linarith))

theorem sep_fL (c : Fin π.nC) : ∀ j q (T : Tg π), T.Info j q → T.IsSl → T.sv ≠ -π.fL c →
    δ ≤ |-π.fL c - T.sv| := by
  intro j q T hI hsl hne
  have := hK.δ0; have := hK.δg; have := hK.δ8; have := hK.fL c
  rcases Tg.sv_cases hS hK hI hsl with h | h | h | ⟨c', h, -⟩ | ⟨c', h, -⟩ | ⟨c', h, -⟩ |
    ⟨c', h, -⟩ | ⟨r', hr'⟩
  · rw [h]; exact le_abs.2 (Or.inr (by linarith))
  · exact le_abs.2 (Or.inl (by linarith))
  · exact le_abs.2 (Or.inr (by linarith))
  · have := hK.gL c'; rw [h]; exact le_abs.2 (Or.inr (by linarith))
  · rw [h] at hne ⊢
    rw [show -π.fL c - -π.fL c' = -(π.fL c - π.fL c') by ring, abs_neg]
    exact hK.fLi c c' (fun e => hne (by rw [e]))
  · have := hK.gR c'; rw [h]; exact le_abs.2 (Or.inr (by linarith))
  · have := hK.fR c'; rw [h]; exact le_abs.2 (Or.inr (by linarith))
  · obtain ⟨s', h, l1, l2, -⟩ := hr'
    rw [h]; exact le_abs.2 (Or.inl (by linarith))

theorem sep_gR (c : Fin π.nC) : ∀ j q (T : Tg π), T.Info j q → T.IsSl → T.sv ≠ -π.gR c →
    δ ≤ |-π.gR c - T.sv| := by
  intro j q T hI hsl hne
  have := hK.δ0; have := hK.δg; have := hK.δ8; have := hK.gR c
  rcases Tg.sv_cases hS hK hI hsl with h | h | h | ⟨c', h, -⟩ | ⟨c', h, -⟩ | ⟨c', h, -⟩ |
    ⟨c', h, -⟩ | ⟨r', hr'⟩
  · rw [h]; exact le_abs.2 (Or.inr (by linarith))
  · exact le_abs.2 (Or.inl (by linarith))
  · exact le_abs.2 (Or.inr (by linarith))
  · have := hK.gL c'; rw [h]; exact le_abs.2 (Or.inr (by linarith))
  · have := hK.fL c'; rw [h]; exact le_abs.2 (Or.inl (by linarith))
  · rw [h] at hne ⊢
    have := hK.gRi c c' (fun e => hne (by rw [e]))
    rwa [show -π.gR c - -π.gR c' = -(π.gR c - π.gR c') by ring, abs_neg]
  · have := hK.fR c'; rw [h]; exact le_abs.2 (Or.inr (by linarith))
  · obtain ⟨s', h, l1, l2, -⟩ := hr'
    rw [h]; exact le_abs.2 (Or.inl (by linarith))

theorem sep_fR (c : Fin π.nC) : ∀ j q (T : Tg π), T.Info j q → T.IsSl → T.sv ≠ π.fR c →
    δ ≤ |π.fR c - T.sv| := by
  intro j q T hI hsl hne
  have := hK.δ0; have := hK.δg; have := hK.δ8; have := hK.fR c
  rcases Tg.sv_cases hS hK hI hsl with h | h | h | ⟨c', h, -⟩ | ⟨c', h, -⟩ | ⟨c', h, -⟩ |
    ⟨c', h, -⟩ | ⟨r', hr'⟩
  · rw [h]; exact le_abs.2 (Or.inl (by linarith))
  · exact le_abs.2 (Or.inl (by linarith))
  · exact le_abs.2 (Or.inr (by linarith))
  · have := hK.gL c'; rw [h]; exact le_abs.2 (Or.inl (by linarith))
  · have := hK.fL c'; rw [h]; exact le_abs.2 (Or.inl (by linarith))
  · have := hK.gR c'; rw [h]; exact le_abs.2 (Or.inl (by linarith))
  · rw [h] at hne ⊢
    exact hK.fRi c c' (fun e => hne (by rw [e]))
  · obtain ⟨s', h, l1, l2, -⟩ := hr'
    rw [h]; exact le_abs.2 (Or.inl (by linarith))

end CutSep

/-! ## The four sides -/

theorem PT.cell_box {π : PT} {k : Cell π.g.D} {x : P} (hx : x ∈ HSet (π.L0 (.cell k))) :
    π.g.X (k 1) (k 0) ≤ x 0 ∧ x 0 ≤ π.g.X (k 1) ((k 0 : ℕ) + 1) ∧
      x 1 ≤ π.g.Y ((k 1 : ℕ) + 1) (k 0) := by
  have h := (Tmpl.mem_cell.1 (PT.mem_cell.1 hx).1).1
  rw [Tmpl.mem_full] at h
  exact ⟨h.1, h.2.1, h.2.2.2.1⟩

/-- Top-row seams are about one apart. -/
theorem PT.XT_gap {π : PT} {β : ℝ} (hG : GridOK π.g β) {s : ℕ} (hs : 1 ≤ s) (hsW : s ≤ π.g.W) :
    1 - 2 * β ≤ π.XT s - π.XT (s - 1) ∧ π.XT s - π.XT (s - 1) ≤ 1 + 2 * β := by
  have h1 := abs_le.1 (hG.nearX (π.g.H - 1) s hsW)
  have h2 := abs_le.1 (hG.nearX (π.g.H - 1) (s - 1) (by omega))
  have e : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub hs, Nat.cast_one]
  rw [e] at h2
  unfold PT.XT
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

namespace Cfg

variable {π : PT} {C : Cfg π} {r M gm δ β : ℝ}

/-- **The inner side of a left triangle** meets the cut line of the cell `(cc - 1, H - 1)`. -/
theorem tri_Li (hC : C.OK r) (hS : π.Sep M) (hT : π.g.nT = 0) (hK : π.CutOK gm δ)
    (hG : GridOK π.g β) (c : Fin π.nC) (k : Cell π.g.D) (hk0 : (k 0 : ℕ) + 1 = π.cc c)
    (hk1 : (k 1 : ℕ) + 1 = π.g.H) {t A : ℝ} (ht : 0 < t) (hA0 : 0 ≤ A)
    (hA : volume (HSet π.pocket \ ⋃ k, HSet (C.V k)) ≤ ENNReal.ofReal A)
    (hγ1 : C.gC (.triL c) A t (π.XT (π.cc c) - π.XT (π.cc c - 1)) δ M < 1) :
    ∀ i, |(C.t (.cell k) - C.t (.triL c) + C.s • (C.c (.cell k) - C.c (.triL c))) i| ≤
      C.gC (.triL c) A t (π.XT (π.cc c) - π.XT (π.cc c - 1)) δ M *
        |π.XT (π.cc c) - π.XT (π.cc c - 1)| + t := by
  set X := π.XT (π.cc c - 1) with hX
  set w := π.XT (π.cc c) - X with hw
  have hβ := hG.β_lt
  have hβ0 := hG.β0
  have hgap := π.XT_gap hG (s := π.cc c) (by have := hK.cc2 c; omega)
    (by have := hK.ccW c; omega)
  have hw0 : 0 < w := by linarith [hgap.1]
  obtain ⟨hg0, hg1⟩ := hK.gL c
  have hgm := hK.δg
  have hδ0 := hK.δ0
  have hgpos : 0 < π.gL c := by linarith
  have hdL : π.dL c = π.gL c * w := rfl
  have hdL0 : 0 ≤ π.dL c := by rw [hdL]; positivity
  have hfL := hK.fL c
  refine glue_cut hC hS hT (σ := π.gL c) (δ := δ)
    (by rw [abs_le]; constructor <;> linarith) hδ0 (by linarith)
    (by rw [abs_of_pos hgpos]; linarith) (sep_gL hS hK c)
    (S := .triL c) (M' := .cell k) (qS := (![π.gL c, -1], π.gL c * X - π.H + π.dL c))
    (qM := π.cutLi c) (Q1 := ![X, π.H - π.dL c]) (Q2 := ![π.XT (π.cc c), π.H]) (w := w)
    (by simp [PT.L0, PT.triL, hX]) rfl ?_ ?_ ?_ ?_ hw0.ne' ?_ ?_ ?_ ht hA0 hA hγ1
  · rw [PT.L0, PT.mem_triL]
    simp only [cons_val_zero, cons_val_one]
    refine ⟨by linarith, by rw [← hX]; linarith, by rw [← hX]; linarith⟩
  · rw [PT.L0, PT.mem_triL]
    simp only [cons_val_zero, cons_val_one]
    refine ⟨le_rfl, by rw [← hX, hdL]; linarith, ?_⟩
    rw [← hX]
    have : 0 ≤ π.fL c * (π.XT (π.cc c) - X) := by
      apply mul_nonneg (by linarith); linarith
    linarith
  · simp only [dot_vec, cons_val_zero, cons_val_one]; ring
  · simp only [dot_vec, cons_val_zero, cons_val_one]; rw [hdL, hw]; ring
  · ext i
    fin_cases i
    · simp [hw]
    · simp [hw, hdL]; ring
  · intro x hx hline
    obtain ⟨hb1, hb2, -⟩ := PT.cell_box hx
    have e1 : (k 1 : ℕ) = π.g.H - 1 := by omega
    have e0 : (k 0 : ℕ) = π.cc c - 1 := by omega
    have e0' : (k 0 : ℕ) + 1 = π.cc c := hk0
    rw [e1, e0] at hb1
    rw [e1, e0'] at hb2
    change X ≤ x 0 at hb1
    change x 0 ≤ π.XT (π.cc c) at hb2
    simp only [PT.cutLi, dot_vec] at hline
    have hl : x 1 = π.gL c * (x 0 - X) + π.H - π.dL c := by rw [← hX] at hline; linarith
    have hdiff : (![π.XT (π.cc c), π.H] - ![X, π.H - π.dL c] : P) = ![w, π.dL c] := by
      ext i; fin_cases i <;> simp [hw]
    rw [hdiff]
    simp only [dot_vec, cons_val_zero, cons_val_one]
    refine ⟨by rw [hl]; ring, ?_, ?_⟩
    · rw [hl, hdL]
      have : 0 ≤ (w + π.gL c * w * π.gL c) * (x 0 - X) := by
        apply mul_nonneg (by positivity); linarith
      linarith
    · rw [hl, hdL]
      have : 0 ≤ (w + π.gL c * w * π.gL c) * (π.XT (π.cc c) - x 0) := by
        apply mul_nonneg (by positivity); linarith
      nlinarith
  · intro j hj q hq T hI hsl hsv hsb
    rcases Tg.sv_cases hS hK hI hsl with h | h | h | ⟨c', h, hT'⟩ | ⟨c', h, -⟩ | ⟨c', h, -⟩ |
      ⟨c', h, -⟩ | ⟨r', s', h, l1, l2, -⟩
    · linarith
    · linarith
    · linarith
    · have hcc : c' = c := by
        by_contra hne
        have := hK.gLi c c' (Ne.symm hne)
        rw [← hsv, h, sub_self, abs_zero] at this
        linarith
      subst hcc
      rcases hT' with rfl | rfl
      · obtain ⟨k', rfl, h1, h2, rfl⟩ := hI
        refine ⟨?_, rfl⟩
        congr 1
        exact cell_ext 0 (Fin.ext (by omega)) (Fin.ext (by
          show (k' (Fin.rev 0) : ℕ) = k (Fin.rev 0)
          have : (Fin.rev (0 : Fin 2)) = 1 := rfl
          rw [this]; omega))
      · have h' : (-1 : ℝ) = 1 := hsb
        norm_num at h'
    · have := hK.fL c'; linarith
    · have := hK.gR c'; linarith
    · have := hK.fR c'; linarith
    · have := hK.δ0; linarith

/-- **The outer side of a left triangle** meets the cut line of the cell `(cc - 2, H - 1)`. -/
theorem tri_Lo (hC : C.OK r) (hS : π.Sep M) (hT : π.g.nT = 0) (hK : π.CutOK gm δ)
    (hG : GridOK π.g β) (c : Fin π.nC) (k : Cell π.g.D) (hk0 : (k 0 : ℕ) + 2 = π.cc c)
    (hk1 : (k 1 : ℕ) + 1 = π.g.H) {t A : ℝ} (ht : 0 < t) (hA0 : 0 ≤ A)
    (hA : volume (HSet π.pocket \ ⋃ k, HSet (C.V k)) ≤ ENNReal.ofReal A)
    (hγ1 : C.gC (.triL c) A t (π.dL c / π.fL c) δ M < 1) :
    ∀ i, |(C.t (.cell k) - C.t (.triL c) + C.s • (C.c (.cell k) - C.c (.triL c))) i| ≤
      C.gC (.triL c) A t (π.dL c / π.fL c) δ M * |π.dL c / π.fL c| + t := by
  set X := π.XT (π.cc c - 1) with hX
  have hβ := hG.β_lt
  have hβ0 := hG.β0
  have hgap := π.XT_gap hG (s := π.cc c) (by have := hK.cc2 c; omega)
    (by have := hK.ccW c; omega)
  obtain ⟨hg0, hg1⟩ := hK.gL c
  obtain ⟨hf0, hf1⟩ := hK.fL c
  have hgm := hK.δg
  have hδ0 := hK.δ0
  have hδ8 := hK.δ8
  have hgpos : 0 < π.gL c := by linarith
  have hfpos : 0 < π.fL c := by linarith
  have hdL0 : 0 < π.dL c := by
    show 0 < π.gL c * (π.XT (π.cc c) - π.XT (π.cc c - 1))
    apply mul_pos hgpos; linarith [hgap.1]
  set w := π.dL c / π.fL c with hw
  have hw0 : 0 < w := by positivity
  have hdw : π.dL c = π.fL c * w := by rw [hw]; field_simp
  refine glue_cut hC hS hT (σ := -π.fL c) (δ := δ)
    (by rw [abs_neg, abs_le]; constructor <;> linarith) hδ0 (by linarith)
    (by rw [abs_neg, abs_of_pos hfpos]; linarith) (sep_fL hS hK c)
    (S := .triL c) (M' := .cell k)
    (qS := (![-π.fL c, -1], -(π.fL c * X) - π.H + π.dL c))
    (qM := π.cutLo c) (Q1 := ![X - w, π.H]) (Q2 := ![X, π.H - π.dL c]) (w := w)
    (by simp [PT.L0, PT.triL, hX]) rfl ?_ ?_ ?_ ?_ hw0.ne' ?_ ?_ ?_ ht hA0 hA hγ1
  · rw [PT.L0, PT.mem_triL]
    simp only [cons_val_zero, cons_val_one]
    refine ⟨le_rfl, by rw [← hX]; nlinarith, by rw [← hX, hdw]; nlinarith⟩
  · rw [PT.L0, PT.mem_triL]
    simp only [cons_val_zero, cons_val_one]
    refine ⟨by linarith, by rw [← hX]; linarith, by rw [← hX]; linarith⟩
  · simp only [dot_vec, cons_val_zero, cons_val_one]; rw [hdw]; ring
  · simp only [dot_vec, cons_val_zero, cons_val_one]; ring
  · ext i
    fin_cases i
    · simp
    · simp [hdw]; ring
  · intro x hx hline
    obtain ⟨-, hb2, hb3⟩ := PT.cell_box hx
    have e1 : (k 1 : ℕ) = π.g.H - 1 := by omega
    have e0' : (k 0 : ℕ) + 1 = π.cc c - 1 := by omega
    rw [e1, e0'] at hb2
    rw [hk1, hG.YH] at hb3
    change x 0 ≤ X at hb2
    change x 1 ≤ π.H at hb3
    simp only [PT.cutLo, dot_vec] at hline
    have hl : x 1 = π.H - π.dL c - π.fL c * (x 0 - X) := by rw [← hX] at hline; linarith
    have hdiff : (![X, π.H - π.dL c] - ![X - w, π.H] : P) = ![w, -π.dL c] := by
      ext i; fin_cases i <;> simp
    rw [hdiff]
    simp only [dot_vec, cons_val_zero, cons_val_one]
    have hx0 : X - w ≤ x 0 := by
      rw [hl, hdw] at hb3
      nlinarith
    refine ⟨by rw [hl]; ring, ?_, ?_⟩
    · rw [hl, hdw]
      have : 0 ≤ w * (1 + π.fL c ^ 2) * (x 0 - (X - w)) := by
        apply mul_nonneg (by positivity); linarith
      nlinarith
    · rw [hl, hdw]
      have : 0 ≤ w * (1 + π.fL c ^ 2) * (X - x 0) := by
        apply mul_nonneg (by positivity); linarith
      nlinarith
  · intro j hj q hq T hI hsl hsv hsb
    rcases Tg.sv_cases hS hK hI hsl with h | h | h | ⟨c', h, -⟩ | ⟨c', h, hT'⟩ | ⟨c', h, -⟩ |
      ⟨c', h, -⟩ | ⟨r', s', h, l1, l2, -⟩
    · linarith
    · linarith
    · linarith
    · have := hK.gL c'; linarith
    · have hcc : c' = c := by
        by_contra hne
        have := hK.fLi c c' (Ne.symm hne)
        have e : π.fL c = π.fL c' := by linarith
        rw [e, sub_self, abs_zero] at this
        linarith
      subst hcc
      rcases hT' with rfl | rfl
      · obtain ⟨k', rfl, h1, h2, rfl⟩ := hI
        refine ⟨?_, rfl⟩
        congr 1
        exact cell_ext 0 (Fin.ext (by omega)) (Fin.ext (by
          show (k' (Fin.rev 0) : ℕ) = k (Fin.rev 0)
          have : (Fin.rev (0 : Fin 2)) = 1 := rfl
          rw [this]; omega))
      · have h' : (-1 : ℝ) = 1 := hsb
        norm_num at h'
    · have := hK.gR c'; linarith
    · have := hK.fR c'; linarith
    · have := hK.δ0; linarith

/-- **The inner side of a right triangle** meets the cut line of the cell `(cc, H - 1)`. -/
theorem tri_Ri (hC : C.OK r) (hS : π.Sep M) (hT : π.g.nT = 0) (hK : π.CutOK gm δ)
    (hG : GridOK π.g β) (c : Fin π.nC) (k : Cell π.g.D) (hk0 : (k 0 : ℕ) = π.cc c)
    (hk1 : (k 1 : ℕ) + 1 = π.g.H) {t A : ℝ} (ht : 0 < t) (hA0 : 0 ≤ A)
    (hA : volume (HSet π.pocket \ ⋃ k, HSet (C.V k)) ≤ ENNReal.ofReal A)
    (hγ1 : C.gC (.triR c) A t (π.XT (π.cc c + 1) - π.XT (π.cc c)) δ M < 1) :
    ∀ i, |(C.t (.cell k) - C.t (.triR c) + C.s • (C.c (.cell k) - C.c (.triR c))) i| ≤
      C.gC (.triR c) A t (π.XT (π.cc c + 1) - π.XT (π.cc c)) δ M *
        |π.XT (π.cc c + 1) - π.XT (π.cc c)| + t := by
  set X' := π.XT (π.cc c + 1) with hX'
  set X := π.XT (π.cc c) with hX
  set w := X' - X with hw
  have hβ := hG.β_lt
  have hβ0 := hG.β0
  have hgap := π.XT_gap hG (s := π.cc c + 1) (by omega) (by have := hK.ccW c; omega)
  simp only [Nat.add_sub_cancel] at hgap
  have hw0 : 0 < w := by rw [hw, hX', hX]; linarith [hgap.1]
  obtain ⟨hg0, hg1⟩ := hK.gR c
  have hgm := hK.δg
  have hδ0 := hK.δ0
  have hgpos : 0 < π.gR c := by linarith
  have hdR : π.dR c = π.gR c * w := rfl
  have hfR := hK.fR c
  refine glue_cut hC hS hT (σ := -π.gR c) (δ := δ)
    (by rw [abs_neg, abs_le]; constructor <;> linarith) hδ0 (by linarith)
    (by rw [abs_neg, abs_of_pos hgpos]; linarith) (sep_gR hS hK c)
    (S := .triR c) (M' := .cell k) (qS := (![-π.gR c, -1], -(π.gR c * X') - π.H + π.dR c))
    (qM := π.cutRi c) (Q1 := ![X, π.H]) (Q2 := ![X', π.H - π.dR c]) (w := w)
    (by simp [PT.L0, PT.triR, hX']) rfl ?_ ?_ ?_ ?_ hw0.ne' ?_ ?_ ?_ ht hA0 hA hγ1
  · rw [PT.L0, PT.mem_triR]
    simp only [cons_val_zero, cons_val_one]
    refine ⟨le_rfl, by rw [← hX', hdR, hw]; linarith, ?_⟩
    rw [← hX']
    have : 0 ≤ π.fR c * (X' - X) := mul_nonneg (by linarith) (by linarith)
    have : 0 ≤ π.dR c := by rw [hdR]; positivity
    linarith
  · rw [PT.L0, PT.mem_triR]
    simp only [cons_val_zero, cons_val_one]
    have : 0 ≤ π.dR c := by rw [hdR]; positivity
    refine ⟨by linarith, by rw [← hX']; linarith, by rw [← hX']; linarith⟩
  · simp only [dot_vec, cons_val_zero, cons_val_one]; rw [hdR, hw]; ring
  · simp only [dot_vec, cons_val_zero, cons_val_one]; ring
  · ext i
    fin_cases i
    · simp [hw]
    · simp [hdR]; ring
  · intro x hx hline
    obtain ⟨hb1, hb2, -⟩ := PT.cell_box hx
    have e1 : (k 1 : ℕ) = π.g.H - 1 := by omega
    rw [e1, hk0] at hb1 hb2
    change X ≤ x 0 at hb1
    change x 0 ≤ X' at hb2
    simp only [PT.cutRi, dot_vec] at hline
    have hl : x 1 = π.H - π.dR c - π.gR c * (x 0 - X') := by rw [← hX'] at hline; linarith
    have hdiff : (![X', π.H - π.dR c] - ![X, π.H] : P) = ![w, -π.dR c] := by
      ext i; fin_cases i <;> simp [hw]
    rw [hdiff]
    simp only [dot_vec, cons_val_zero, cons_val_one]
    have hX'w : X' = X + w := by rw [hw]; ring
    refine ⟨by rw [hl]; ring, ?_, ?_⟩
    · rw [hl, hdR, hX'w]
      have : 0 ≤ w * (1 + π.gR c ^ 2) * (x 0 - X) := by
        apply mul_nonneg (by positivity); linarith
      nlinarith
    · rw [hl, hdR, hX'w]
      have : 0 ≤ w * (1 + π.gR c ^ 2) * (X + w - x 0) := by
        apply mul_nonneg (by positivity); linarith
      nlinarith
  · intro j hj q hq T hI hsl hsv hsb
    rcases Tg.sv_cases hS hK hI hsl with h | h | h | ⟨c', h, -⟩ | ⟨c', h, -⟩ | ⟨c', h, hT'⟩ |
      ⟨c', h, -⟩ | ⟨r', s', h, l1, l2, -⟩
    · linarith
    · linarith
    · linarith
    · have := hK.gL c'; linarith
    · have := hK.fL c'; linarith
    · have hcc : c' = c := by
        by_contra hne
        have := hK.gRi c c' (Ne.symm hne)
        have e : π.gR c = π.gR c' := by linarith
        rw [e, sub_self, abs_zero] at this
        linarith
      subst hcc
      rcases hT' with rfl | rfl
      · obtain ⟨k', rfl, h1, h2, rfl⟩ := hI
        refine ⟨?_, rfl⟩
        congr 1
        exact cell_ext 0 (Fin.ext (by omega)) (Fin.ext (by
          show (k' (Fin.rev 0) : ℕ) = k (Fin.rev 0)
          have : (Fin.rev (0 : Fin 2)) = 1 := rfl
          rw [this]; omega))
      · have h' : (-1 : ℝ) = 1 := hsb
        norm_num at h'
    · have := hK.fR c'; linarith
    · have := hK.δ0; linarith

/-- **The outer side of a right triangle** meets the cut line of the cell `(cc + 1, H - 1)`. -/
theorem tri_Ro (hC : C.OK r) (hS : π.Sep M) (hT : π.g.nT = 0) (hK : π.CutOK gm δ)
    (hG : GridOK π.g β) (c : Fin π.nC) (k : Cell π.g.D) (hk0 : (k 0 : ℕ) = π.cc c + 1)
    (hk1 : (k 1 : ℕ) + 1 = π.g.H) {t A : ℝ} (ht : 0 < t) (hA0 : 0 ≤ A)
    (hA : volume (HSet π.pocket \ ⋃ k, HSet (C.V k)) ≤ ENNReal.ofReal A)
    (hγ1 : C.gC (.triR c) A t (π.dR c / π.fR c) δ M < 1) :
    ∀ i, |(C.t (.cell k) - C.t (.triR c) + C.s • (C.c (.cell k) - C.c (.triR c))) i| ≤
      C.gC (.triR c) A t (π.dR c / π.fR c) δ M * |π.dR c / π.fR c| + t := by
  set X' := π.XT (π.cc c + 1) with hX'
  have hβ := hG.β_lt
  have hβ0 := hG.β0
  have hgap := π.XT_gap hG (s := π.cc c + 1) (by omega) (by have := hK.ccW c; omega)
  simp only [Nat.add_sub_cancel] at hgap
  obtain ⟨hg0, hg1⟩ := hK.gR c
  obtain ⟨hf0, hf1⟩ := hK.fR c
  have hgm := hK.δg
  have hδ0 := hK.δ0
  have hδ8 := hK.δ8
  have hgpos : 0 < π.gR c := by linarith
  have hfpos : 0 < π.fR c := by linarith
  have hdR0 : 0 < π.dR c := by
    show 0 < π.gR c * (π.XT (π.cc c + 1) - π.XT (π.cc c))
    apply mul_pos hgpos; linarith [hgap.1]
  set w := π.dR c / π.fR c with hw
  have hw0 : 0 < w := by positivity
  have hdw : π.dR c = π.fR c * w := by rw [hw]; field_simp
  refine glue_cut hC hS hT (σ := π.fR c) (δ := δ)
    (by rw [abs_le]; constructor <;> linarith) hδ0 (by linarith)
    (by rw [abs_of_pos hfpos]; linarith) (sep_fR hS hK c)
    (S := .triR c) (M' := .cell k)
    (qS := (![π.fR c, -1], π.fR c * X' - π.H + π.dR c))
    (qM := π.cutRo c) (Q1 := ![X', π.H - π.dR c]) (Q2 := ![X' + w, π.H]) (w := w)
    (by simp [PT.L0, PT.triR, hX']) rfl ?_ ?_ ?_ ?_ hw0.ne' ?_ ?_ ?_ ht hA0 hA hγ1
  · rw [PT.L0, PT.mem_triR]
    simp only [cons_val_zero, cons_val_one]
    refine ⟨by linarith, by rw [← hX']; linarith, by rw [← hX']; linarith⟩
  · rw [PT.L0, PT.mem_triR]
    simp only [cons_val_zero, cons_val_one]
    refine ⟨le_rfl, by rw [← hX']; nlinarith, by rw [← hX', hdw]; nlinarith⟩
  · simp only [dot_vec, cons_val_zero, cons_val_one]; ring
  · simp only [dot_vec, cons_val_zero, cons_val_one]; rw [hdw]; ring
  · ext i
    fin_cases i
    · simp
    · simp [hdw]; ring
  · intro x hx hline
    obtain ⟨hb1, -, hb3⟩ := PT.cell_box hx
    have e1 : (k 1 : ℕ) = π.g.H - 1 := by omega
    rw [e1, hk0] at hb1
    rw [hk1, hG.YH] at hb3
    change X' ≤ x 0 at hb1
    change x 1 ≤ π.H at hb3
    simp only [PT.cutRo, dot_vec] at hline
    have hl : x 1 = π.H - π.dR c + π.fR c * (x 0 - X') := by rw [← hX'] at hline; linarith
    have hdiff : (![X' + w, π.H] - ![X', π.H - π.dR c] : P) = ![w, π.dR c] := by
      ext i; fin_cases i <;> simp
    rw [hdiff]
    simp only [dot_vec, cons_val_zero, cons_val_one]
    have hx0 : x 0 ≤ X' + w := by
      rw [hl, hdw] at hb3
      nlinarith
    refine ⟨by rw [hl]; ring, ?_, ?_⟩
    · rw [hl, hdw]
      have : 0 ≤ w * (1 + π.fR c ^ 2) * (x 0 - X') := by
        apply mul_nonneg (by positivity); linarith
      nlinarith
    · rw [hl, hdw]
      have : 0 ≤ w * (1 + π.fR c ^ 2) * (X' + w - x 0) := by
        apply mul_nonneg (by positivity); linarith
      nlinarith
  · intro j hj q hq T hI hsl hsv hsb
    rcases Tg.sv_cases hS hK hI hsl with h | h | h | ⟨c', h, -⟩ | ⟨c', h, -⟩ | ⟨c', h, -⟩ |
      ⟨c', h, hT'⟩ | ⟨r', s', h, l1, l2, -⟩
    · linarith
    · linarith
    · linarith
    · have := hK.gL c'; linarith
    · have := hK.fL c'; linarith
    · have := hK.gR c'; linarith
    · have hcc : c' = c := by
        by_contra hne
        have := hK.fRi c c' (Ne.symm hne)
        have e : π.fR c = π.fR c' := by linarith
        rw [e, sub_self, abs_zero] at this
        linarith
      subst hcc
      rcases hT' with rfl | rfl
      · obtain ⟨k', rfl, h1, h2, rfl⟩ := hI
        refine ⟨?_, rfl⟩
        congr 1
        exact cell_ext 0 (Fin.ext (by omega)) (Fin.ext (by
          show (k' (Fin.rev 0) : ℕ) = k (Fin.rev 0)
          have : (Fin.rev (0 : Fin 2)) = 1 := rfl
          rw [this]; omega))
      · have h' : (-1 : ℝ) = 1 := hsb
        norm_num at h'
    · have := hK.δ0; linarith

end Cfg

end

end Hull.Per
