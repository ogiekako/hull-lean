import Per.RigTri

/-!
# Gluing the side anchors

The rows with nearly horizontal normals (the vertical sides and the anchor cuts) have a normal
`(b, -b v)` with `b = ±1`; `v` is their *steep value* (`Tg.tv`). An edge with outward normal
`κ (1, -σ)` and direction `(σ, 1)` is faced, in the opposite orientation, only by such rows with
`b = -κ` and steep value `σ` (`st_facts`). If the anchor parameters are separated (`PT.AncOK`), each
sloping side of an anchor has a unique mate, the cut line of the cell it was cut from, and `glue`
positions the anchor against that cell (`anc_Llo`, `anc_Lup`, `anc_Rlo`, `anc_Rup`). The error is
the same `gC` as for the cut triangles.
-/

namespace Hull.Per

open Hull.Cham MeasureTheory Set Matrix

noncomputable section

namespace Tg

variable {π : PT}

/-- The steep value of a kind of the form `(b, -b v)`. -/
def tv : Tg π → ℝ
  | .cLlo i => π.g.aL i
  | .cLup i => -π.g.aL i
  | .cRlo i => -π.g.aR i
  | .cRup i => π.g.aR i
  | .aLlo i => π.g.aL i
  | .aLup i => -π.g.aL i
  | .aRlo i => -π.g.aR i
  | .aRup i => π.g.aR i
  | _ => 0

/-- The first coordinate of such a normal. -/
def tb : Tg π → ℝ
  | .ax v => if v = 0 then 1 else -1
  | .cRlo _ => 1
  | .cRup _ => 1
  | .aLlo _ => 1
  | .aLup _ => 1
  | _ => -1

/-- The kinds of the form `(b, -b v)`. -/
def IsSt : Tg π → Prop
  | .ax v => v = 0 ∨ v = 1
  | .cLlo _ => True
  | .cLup _ => True
  | .cRlo _ => True
  | .cRup _ => True
  | .aLlo _ => True
  | .aLup _ => True
  | .aRlo _ => True
  | .aRup _ => True
  | _ => False

theorem nrm_of_st {T : Tg π} (h : T.IsSt) : T.nrm = ![T.tb, -(T.tb * T.tv)] := by
  cases T with
  | ax v =>
    rcases h with rfl | rfl <;> refine vec_eq _ _ _ ?_ ?_ <;> simp [nrm, axv, tb, tv]
  | cLlo => refine vec_eq _ _ _ ?_ ?_ <;> simp [nrm, tb, tv]
  | cLup => refine vec_eq _ _ _ ?_ ?_ <;> simp [nrm, tb, tv]
  | cRlo => refine vec_eq _ _ _ ?_ ?_ <;> simp [nrm, tb, tv]
  | cRup => refine vec_eq _ _ _ ?_ ?_ <;> simp [nrm, tb, tv]
  | aLlo => refine vec_eq _ _ _ ?_ ?_ <;> simp [nrm, tb, tv]
  | aLup => refine vec_eq _ _ _ ?_ ?_ <;> simp [nrm, tb, tv]
  | aRlo => refine vec_eq _ _ _ ?_ ?_ <;> simp [nrm, tb, tv]
  | aRup => refine vec_eq _ _ _ ?_ ?_ <;> simp [nrm, tb, tv]
  | _ => exact absurd h id

theorem tb_cases (T : Tg π) : T.tb = 1 ∨ T.tb = -1 := by
  cases T with
  | ax v => simp only [tb]; split_ifs <;> simp
  | cRlo => left; rfl
  | cRup => left; rfl
  | aLlo => left; rfl
  | aLup => left; rfl
  | _ => right; rfl

/-- **The classification.** -/
theorem cls2 (T : Tg π) : T.IsSl ∨ T.IsSt ∨ T = .hyp := by
  cases T with
  | ax v =>
    fin_cases v
    · right; left; left; rfl
    · right; left; right; rfl
    · left; left; rfl
    · left; right; rfl
  | hyp => right; right; rfl
  | cLlo => right; left; trivial
  | cLup => right; left; trivial
  | cRlo => right; left; trivial
  | cRup => right; left; trivial
  | aLlo => right; left; trivial
  | aLup => right; left; trivial
  | aRlo => right; left; trivial
  | aRup => right; left; trivial
  | _ => left; trivial

theorem tv_le {M : ℝ} (hS : π.Sep M) (T : Tg π) : |T.tv| ≤ 1 / 3 := by
  have hl : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 3 → |x| ≤ 1 / 3 ∧ |-x| ≤ 1 / 3 := fun x h0 h1 =>
    ⟨by rw [abs_of_nonneg h0]; exact h1, by rw [abs_neg, abs_of_nonneg h0]; exact h1⟩
  cases T with
  | cLlo i => exact (hl _ (hS.aL i).1 (hS.aL i).2).1
  | cLup i => exact (hl _ (hS.aL i).1 (hS.aL i).2).2
  | cRlo i => exact (hl _ (hS.aR i).1 (hS.aR i).2).2
  | cRup i => exact (hl _ (hS.aR i).1 (hS.aR i).2).1
  | aLlo i => exact (hl _ (hS.aL i).1 (hS.aL i).2).1
  | aLup i => exact (hl _ (hS.aL i).1 (hS.aL i).2).2
  | aRlo i => exact (hl _ (hS.aR i).1 (hS.aR i).2).2
  | aRup i => exact (hl _ (hS.aR i).1 (hS.aR i).2).1
  | _ => simp only [tv, abs_zero]; norm_num

end Tg

open Tg

/-! ## Edges of steep value `σ` -/

section Edge

variable {π : PT} {M : ℝ} (hS : π.Sep M) (hT : π.g.nT = 0) {σ δ κ : ℝ} (hσ : |σ| ≤ 1 / 5)
  (hσM : |σ| * M ≤ 1 / 2) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hκ : κ = 1 ∨ κ = -1)
  (hsep : ∀ j q (T : Tg π), T.Info j q → T.IsSt → T.tv ≠ σ → δ ≤ |σ - T.tv|)
include hS hT hσ hσM hδ0 hδ hκ hsep

/-- **What a steep edge of value `σ` sees.** -/
theorem st_facts {j : PPc π} {q : P × ℝ} (hq : q ∈ π.L0 j) :
    (q.1 ⬝ᵥ ![σ, 1] ≠ 0 → δ ≤ |q.1 ⬝ᵥ ![σ, 1]|) ∧ |q.1 ⬝ᵥ ![1, -σ]| ≤ M + 11 ∧
      (q.1 ⬝ᵥ ![σ, 1] = 0 → κ * (q.1 ⬝ᵥ ![1, -σ]) < 0 →
        ∃ T : Tg π, T.Info j q ∧ T.IsSt ∧ T.tv = σ ∧ T.tb = -κ) := by
  obtain ⟨T, hTn, hI⟩ := census hT hq
  have hM := hS.M2
  have hσ' := abs_le.1 hσ
  rw [hTn]
  rcases T.cls2 with hsl | hst | rfl
  · have hv := sv_le hS hI
    have hb : |T.sb| = 1 := by rcases sb_cases hsl with h | h <;> simp [h]
    rw [nrm_of_sl hsl, dot_vec, dot_vec]
    simp only [cons_val_zero, cons_val_one]
    have hsvσ : |T.sv * σ| ≤ 1 / 2 := by
      rw [abs_mul]
      calc |T.sv| * |σ| ≤ M * |σ| := by gcongr
        _ ≤ 1 / 2 := by linarith
    have ed : -(T.sb * T.sv) * σ + T.sb * 1 = T.sb * (1 - T.sv * σ) := by ring
    have en : -(T.sb * T.sv) * 1 + T.sb * -σ = -(T.sb * (T.sv + σ)) := by ring
    rw [ed, en]
    have hd : 1 / 2 ≤ |T.sb * (1 - T.sv * σ)| := by
      rw [abs_mul, hb, one_mul]
      have := abs_le.1 hsvσ
      rw [abs_of_pos (by linarith)]; linarith
    refine ⟨fun _ => hδ.trans hd, ?_, fun h0 _ => ?_⟩
    · rw [abs_neg, abs_mul, hb, one_mul]
      calc |T.sv + σ| ≤ |T.sv| + |σ| := abs_add_le _ _
        _ ≤ M + 1 / 5 := add_le_add hv hσ
        _ ≤ M + 11 := by linarith
    · rw [h0, abs_zero] at hd; linarith
  · have hv := tv_le hS T
    have hb : |T.tb| = 1 := by rcases tb_cases T with h | h <;> simp [h]
    rw [nrm_of_st hst, dot_vec, dot_vec]
    simp only [cons_val_zero, cons_val_one]
    have ed : T.tb * σ + -(T.tb * T.tv) * 1 = T.tb * (σ - T.tv) := by ring
    have en : T.tb * 1 + -(T.tb * T.tv) * -σ = T.tb * (1 + T.tv * σ) := by ring
    rw [ed, en]
    refine ⟨fun hne => ?_, ?_, fun h0 hneg => ?_⟩
    · rw [abs_mul, hb, one_mul]
      have : T.tv ≠ σ := fun e => hne (by rw [e, sub_self, mul_zero])
      exact hsep j q T hI hst this
    · rw [abs_mul, hb, one_mul]
      calc |1 + T.tv * σ| ≤ |1| + |T.tv * σ| := abs_add_le _ _
        _ = 1 + |T.tv| * |σ| := by rw [abs_one, abs_mul]
        _ ≤ 1 + 1 / 3 * (1 / 5) := by gcongr
        _ ≤ M + 11 := by linarith
    · have htv : T.tv = σ := by
        rcases mul_eq_zero.1 h0 with h | h
        · rcases tb_cases T with e | e <;> rw [e] at h <;> norm_num at h
        · linarith
      refine ⟨T, hI, hst, htv, ?_⟩
      rw [htv] at hneg
      have : 0 < 1 + σ * σ := by nlinarith
      rcases hκ with rfl | rfl <;> rcases tb_cases T with e | e <;> rw [e] at hneg ⊢ <;>
        first | rfl | nlinarith
  · simp only [nrm, dot_vec, cons_val_zero, cons_val_one]
    refine ⟨fun _ => ?_, ?_, fun h0 _ => ?_⟩
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_le]; constructor <;> linarith
    · linarith

end Edge

namespace Cfg

variable {π : PT} {C : Cfg π} {r M : ℝ}

theorem ext_st {σ δ : ℝ} (hM : 2 ≤ M) (hσ : |σ| ≤ 1 / 5) (hδσ : δ ≤ |σ|)
    (i : Fin 3) {q : P × ℝ} (hq : q ∈ π.ext i) :
    δ ≤ |q.1 ⬝ᵥ ![σ, 1]| ∧ |q.1 ⬝ᵥ ![1, -σ]| ≤ M + 11 := by
  have hσ' := abs_le.1 hσ
  fin_cases i <;> simp only [PT.ext, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val_zero,
    cons_val_one, cons_val_two, head_cons, tail_cons, List.mem_singleton] at hq <;> subst hq <;>
    simp only [dot_vec, cons_val_zero, cons_val_one]
  · refine ⟨by simpa using hδσ, ?_⟩
    norm_num; linarith
  · refine ⟨by norm_num; linarith, ?_⟩
    rw [abs_le]; constructor <;> linarith
  · refine ⟨?_, ?_⟩
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_le]; constructor <;> linarith

/-- **Gluing along a steep edge of value `σ`.** -/
theorem glue_st (hC : C.OK r) (hS : π.Sep M) (hT : π.g.nT = 0) {σ δ κ : ℝ} (hσ : |σ| ≤ 1 / 5)
    (hσM : |σ| * M ≤ 1 / 2) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hδσ : δ ≤ |σ|)
    (hκ : κ = 1 ∨ κ = -1)
    (hsep : ∀ j q (T : Tg π), T.Info j q → T.IsSt → T.tv ≠ σ → δ ≤ |σ - T.tv|)
    {S M' : PPc π} {qS qM : P × ℝ} {Q1 Q2 : P} {w : ℝ}
    (hqS : qS ∈ π.L0 S) (hn : qS.1 = ![κ, -(κ * σ)]) (hQ1 : Q1 ∈ HSet (π.L0 S))
    (hQ2 : Q2 ∈ HSet (π.L0 S)) (hQ1e : qS.1 ⬝ᵥ Q1 = qS.2) (hQ2e : qS.1 ⬝ᵥ Q2 = qS.2)
    (hw : w ≠ 0) (hd : Q2 - Q1 = w • ![σ, 1])
    (hMline : ∀ x ∈ HSet (π.L0 M'), qM.1 ⬝ᵥ x = qM.2 →
      qS.1 ⬝ᵥ x = qS.2 ∧ (Q2 - Q1) ⬝ᵥ Q1 ≤ (Q2 - Q1) ⬝ᵥ x ∧ (Q2 - Q1) ⬝ᵥ x ≤ (Q2 - Q1) ⬝ᵥ Q2)
    (huniq : ∀ j, j ≠ S → ∀ q ∈ π.L0 j, ∀ T : Tg π, T.Info j q → T.IsSt → T.tv = σ →
      T.tb = -κ → j = M' ∧ q = qM)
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
  have hκa : |κ| = 1 := by rcases hκ with rfl | rfl <;> simp
  have hnκ : qS.1 = κ • ![1, -σ] := by
    rw [hn]; ext i; fin_cases i <;> simp
  set Λ := (M + 11) / (δ * |w|) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  -- the row bounds
  have hrow : ∀ a : P, (a ⬝ᵥ ![σ, 1] ≠ 0 → δ ≤ |a ⬝ᵥ ![σ, 1]|) → |a ⬝ᵥ ![1, -σ]| ≤ M + 11 →
      a ⬝ᵥ (Q2 - Q1) ≠ 0 → |a ⬝ᵥ qS.1| ≤ Λ * |a ⬝ᵥ (Q2 - Q1)| := by
    intro a h1 h2 h3
    rw [hd, dotProduct_smul, smul_eq_mul] at h3 ⊢
    have h4 : a ⬝ᵥ ![σ, 1] ≠ 0 := fun h => h3 (by rw [h, mul_zero])
    have h5 := h1 h4
    rw [hnκ, dotProduct_smul, smul_eq_mul, abs_mul, hκa, one_mul, abs_mul, hΛ]
    calc |a ⬝ᵥ ![1, -σ]| ≤ M + 11 := h2
      _ = (M + 11) / (δ * |w|) * (|w| * δ) := by field_simp
      _ ≤ (M + 11) / (δ * |w|) * (|w| * |a ⬝ᵥ ![σ, 1]|) := by gcongr
  have hΛt : ∀ j, ∀ q ∈ π.L0 j, q.1 ⬝ᵥ (Q2 - Q1) ≠ 0 → |q.1 ⬝ᵥ qS.1| ≤ Λ * |q.1 ⬝ᵥ (Q2 - Q1)| :=
    fun j q hq => by
      have := st_facts hS hT hσ hσM hδ0 hδ hκ hsep hq
      exact hrow q.1 this.1 this.2.1
  have hΛe : ∀ i, ∀ q ∈ π.ext i, q.1 ⬝ᵥ (Q2 - Q1) ≠ 0 →
      |q.1 ⬝ᵥ qS.1| ≤ Λ * |q.1 ⬝ᵥ (Q2 - Q1)| := fun i q hq => by
    have := ext_st hM hσ hδσ i hq
    exact hrow q.1 (fun _ => this.1) this.2
  have hJ : 0 < |(Q2 - Q1) 0 * qS.1 1 - qS.1 0 * (Q2 - Q1) 1| := by
    rw [hd, hn]
    simp only [Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one]
    have e : w * σ * -(κ * σ) - κ * (w * 1) = -(κ * w * (1 + σ ^ 2)) := by ring
    rw [e, abs_neg, abs_mul, abs_mul, hκa, one_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 + σ ^ 2)]
    positivity
  have hface := facing hC hqS hQ1 hQ2 hQ1e hQ2e hJ ht hA0 hA hΛt hΛe hΛ0
  have hdet : (1 - C.s) * |w| ≤ |(C.mp S Q2 - C.mp S Q1) 0 * qS.1 1 -
      qS.1 0 * (C.mp S Q2 - C.mp S Q1) 1| := by
    rw [C.mp_sub, hd, hn]
    simp only [Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one]
    have e : (1 - C.s) * (w * σ) * -(κ * σ) - κ * ((1 - C.s) * (w * 1)) =
        -(κ * ((1 - C.s) * w * (1 + σ ^ 2))) := by ring
    rw [e, abs_neg, abs_mul, hκa, one_mul, abs_mul, abs_mul, abs_of_pos h1s,
      abs_of_pos (by positivity : (0 : ℝ) < 1 + σ ^ 2)]
    have := mul_nonneg (mul_nonneg h1s.le hw0.le) (sq_nonneg σ)
    nlinarith [this]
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
    have := congrFun hd 1
    simp at this
    exact hw this.symm
  have huniq' : ∀ j, j ≠ S → ∀ q ∈ π.L0 j, q.1 ⬝ᵥ (Q2 - Q1) = 0 → q.1 ⬝ᵥ qS.1 < 0 →
      j = M' ∧ q = qM := by
    intro j hj q hq h0 hneg
    rw [hd, dotProduct_smul, smul_eq_mul] at h0
    have h0' : q.1 ⬝ᵥ ![σ, 1] = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h hw
      · exact h
    rw [hnκ, dotProduct_smul, smul_eq_mul] at hneg
    obtain ⟨T, hI, hst, htv, htb⟩ := (st_facts hS hT hσ hσM hδ0 hδ hκ hsep hq).2.2 h0' hneg
    exact huniq j hj q hq T hI hst htv htb
  have hext : ∀ i, ∀ q ∈ π.ext i, q.1 ⬝ᵥ (Q2 - Q1) = 0 → ¬ q.1 ⬝ᵥ qS.1 < 0 := by
    intro i q hq h0
    exfalso
    have := (ext_st hM hσ hδσ i hq).1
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
    rw [hn]; intro h; have := congrFun h 0; simp at this
    rcases hκ with rfl | rfl <;> norm_num at this
  have hdd' := dot_self_pos hd0
  have hnn' := dot_self_pos hn0
  have hdec := decomp2 hdn hd0 hn0 (C.t M' - C.t S + C.s • (C.c M' - C.c S))
  intro i
  have hdi : |(Q2 - Q1) i| ≤ |w| := by
    rw [hd]
    fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      cons_val_zero, cons_val_one, mul_one, abs_mul]
    · nlinarith [abs_nonneg w, abs_le.2 hσ']
    · exact le_rfl
  have hni : |qS.1 i| ≤ 1 := by
    rw [hn]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, cons_val_zero, cons_val_one]
    · rw [hκa]
    · rw [abs_neg, abs_mul, hκa, one_mul]; linarith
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

/-! ## The design of the anchors -/

/-- The anchor parameters: positive, steep enough against all slope values, and separated. -/
structure PT.AncOK (π : PT) (M δ : ℝ) : Prop where
  aL : ∀ i, δ ≤ π.g.aL i ∧ π.g.aL i * M ≤ 1 / 2 ∧ π.g.aL i ≤ 1 / 5
  aR : ∀ i, δ ≤ π.g.aR i ∧ π.g.aR i * M ≤ 1 / 2 ∧ π.g.aR i ≤ 1 / 5
  aLi : ∀ i i', i ≠ i' → δ ≤ |π.g.aL i - π.g.aL i'|
  aRi : ∀ i i', i ≠ i' → δ ≤ |π.g.aR i - π.g.aR i'|
  aLR : ∀ i i', δ ≤ |π.g.aL i - π.g.aR i'|
  ar1 : ∀ i, 1 ≤ π.g.ar i
  /-- No anchor reaches the top row. -/
  arH : ∀ i, π.g.ar i + 2 ≤ π.g.H
  /-- Anchors at distinct seams are two rows apart. -/
  sepa : ∀ i i', i ≠ i' → π.g.ar i + 2 ≤ π.g.ar i' ∨ π.g.ar i' + 2 ≤ π.g.ar i
  δ0 : 0 < δ
  δ2 : δ ≤ 1 / 2

section AncSep

variable {π : PT} {M δ : ℝ}

theorem sep_st {σ : ℝ} (h0 : δ ≤ |σ|) (hL : ∀ i', σ ≠ π.g.aL i' → δ ≤ |σ - π.g.aL i'|)
    (hL' : ∀ i', σ ≠ -π.g.aL i' → δ ≤ |σ + π.g.aL i'|)
    (hR : ∀ i', σ ≠ π.g.aR i' → δ ≤ |σ - π.g.aR i'|)
    (hR' : ∀ i', σ ≠ -π.g.aR i' → δ ≤ |σ + π.g.aR i'|) :
    ∀ j q (T : Tg π), T.Info j q → T.IsSt → T.tv ≠ σ → δ ≤ |σ - T.tv| := by
  intro j q T _ hst hne
  cases T with
  | ax v => simpa only [tv, sub_zero] using h0
  | cLlo i' => exact hL i' (Ne.symm hne)
  | cLup i' => simpa only [tv, sub_neg_eq_add] using hL' i' (Ne.symm hne)
  | cRlo i' => simpa only [tv, sub_neg_eq_add] using hR' i' (Ne.symm hne)
  | cRup i' => exact hR i' (Ne.symm hne)
  | aLlo i' => exact hL i' (Ne.symm hne)
  | aLup i' => simpa only [tv, sub_neg_eq_add] using hL' i' (Ne.symm hne)
  | aRlo i' => simpa only [tv, sub_neg_eq_add] using hR' i' (Ne.symm hne)
  | aRup i' => exact hR i' (Ne.symm hne)
  | _ => exact absurd hst id

variable (hAn : π.AncOK M δ)
include hAn

theorem sep_aL (i : Fin π.g.nA) :
    ∀ j q (T : Tg π), T.Info j q → T.IsSt → T.tv ≠ π.g.aL i → δ ≤ |π.g.aL i - T.tv| := by
  have a := hAn.aL i
  have hδ0 := hAn.δ0
  refine sep_st (by rw [abs_of_pos (by linarith)]; exact a.1) (fun i' hne => ?_)
    (fun i' _ => ?_) (fun i' _ => hAn.aLR i i') (fun i' _ => ?_)
  · exact hAn.aLi i i' (fun e => hne (by rw [e]))
  · have := (hAn.aL i').1; rw [abs_of_pos (by linarith)]; linarith
  · have := (hAn.aR i').1; rw [abs_of_pos (by linarith)]; linarith

theorem sep_naL (i : Fin π.g.nA) :
    ∀ j q (T : Tg π), T.Info j q → T.IsSt → T.tv ≠ -π.g.aL i → δ ≤ |-π.g.aL i - T.tv| := by
  have a := hAn.aL i
  have hδ0 := hAn.δ0
  refine sep_st (by rw [abs_neg, abs_of_pos (by linarith)]; exact a.1)
    (fun i' _ => ?_) (fun i' hne => ?_) (fun i' _ => ?_) (fun i' _ => ?_)
  · have := (hAn.aL i').1; rw [abs_of_neg (by linarith)]; linarith
  · rw [show -π.g.aL i + π.g.aL i' = -(π.g.aL i - π.g.aL i') by ring, abs_neg]
    exact hAn.aLi i i' (fun e => hne (by rw [e]))
  · have := (hAn.aR i').1; rw [abs_of_neg (by linarith)]; linarith
  · rw [show -π.g.aL i + π.g.aR i' = -(π.g.aL i - π.g.aR i') by ring, abs_neg]
    exact hAn.aLR i i'

theorem sep_aR (i : Fin π.g.nA) :
    ∀ j q (T : Tg π), T.Info j q → T.IsSt → T.tv ≠ π.g.aR i → δ ≤ |π.g.aR i - T.tv| := by
  have a := hAn.aR i
  have hδ0 := hAn.δ0
  refine sep_st (by rw [abs_of_pos (by linarith)]; exact a.1) (fun i' _ => ?_)
    (fun i' _ => ?_) (fun i' hne => ?_) (fun i' _ => ?_)
  · rw [abs_sub_comm]; exact hAn.aLR i' i
  · have := (hAn.aL i').1; rw [abs_of_pos (by linarith)]; linarith
  · exact hAn.aRi i i' (fun e => hne (by rw [e]))
  · have := (hAn.aR i').1; rw [abs_of_pos (by linarith)]; linarith

theorem sep_naR (i : Fin π.g.nA) :
    ∀ j q (T : Tg π), T.Info j q → T.IsSt → T.tv ≠ -π.g.aR i → δ ≤ |-π.g.aR i - T.tv| := by
  have a := hAn.aR i
  have hδ0 := hAn.δ0
  refine sep_st (by rw [abs_neg, abs_of_pos (by linarith)]; exact a.1)
    (fun i' _ => ?_) (fun i' _ => ?_) (fun i' _ => ?_) (fun i' hne => ?_)
  · have := (hAn.aL i').1; rw [abs_of_neg (by linarith)]; linarith
  · rw [show -π.g.aR i + π.g.aL i' = -(π.g.aR i - π.g.aL i') by ring, abs_neg, abs_sub_comm]
    exact hAn.aLR i' i
  · have := (hAn.aR i').1; rw [abs_of_neg (by linarith)]; linarith
  · rw [show -π.g.aR i + π.g.aR i' = -(π.g.aR i - π.g.aR i') by ring, abs_neg]
    exact hAn.aRi i i' (fun e => hne (by rw [e]))

end AncSep

/-- The sides of a template cell. -/
theorem PT.cell_full {π : PT} {k : Cell π.g.D} {x : P} (hx : x ∈ HSet (π.L0 (.cell k))) :
    π.g.X (k 1) (k 0) ≤ x 0 ∧ x 0 ≤ π.g.X (k 1) ((k 0 : ℕ) + 1) ∧
      π.g.Y (k 1) (k 0) ≤ x 1 ∧ x 1 ≤ π.g.Y ((k 1 : ℕ) + 1) (k 0) := by
  have h := (Tmpl.mem_cell.1 (PT.mem_cell.1 hx).1).1
  rw [Tmpl.mem_full] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

namespace Cfg

variable {π : PT} {C : Cfg π} {r M δ β : ℝ}

theorem cell_eq_of {k k' : Cell π.g.D} (h0 : (k' 0 : ℕ) = k 0) (h1 : (k' 1 : ℕ) = k 1) :
    k' = k :=
  cell_ext 0 (Fin.ext h0) (Fin.ext (by
    show (k' (Fin.rev 0) : ℕ) = k (Fin.rev 0)
    have : (Fin.rev (0 : Fin 2)) = 1 := rfl
    rw [this]; exact h1))

/-- **The lower side of a left anchor** meets the cut line of the cell `(0, ar - 1)`. -/
theorem anc_Llo (hC : C.OK r) (hS : π.Sep M) (hT : π.g.nT = 0) (hAn : π.AncOK M δ)
    (hG : GridOK π.g β) (i : Fin π.g.nA) (k : Cell π.g.D) (hk0 : (k 0 : ℕ) = 0)
    (hk1 : (k 1 : ℕ) + 1 = π.g.ar i) {t A : ℝ} (ht : 0 < t) (hA0 : 0 ≤ A)
    (hA : volume (HSet π.pocket \ ⋃ k, HSet (C.V k)) ≤ ENNReal.ofReal A)
    (hγ1 : C.gC (.ancL i) A t (1 / 5) δ M < 1) :
    ∀ i', |(C.t (.cell k) - C.t (.ancL i) + C.s • (C.c (.cell k) - C.c (.ancL i))) i'| ≤
      C.gC (.ancL i) A t (1 / 5) δ M * |1 / 5| + t := by
  set Y := π.g.Y (π.g.ar i) 0 with hY
  set a := π.g.aL i with ha
  obtain ⟨a0, aM, a5⟩ := hAn.aL i
  have hδ0 := hAn.δ0
  have hapos : 0 < a := by linarith
  refine glue_st hC hS hT (σ := a) (δ := δ) (κ := 1) (by rw [abs_of_pos hapos]; exact a5)
    (by rw [abs_of_pos hapos]; exact aM) hδ0 hAn.δ2 (by rw [abs_of_pos hapos]; exact a0)
    (Or.inl rfl) (sep_aL hAn i)
    (S := .ancL i) (M' := .cell k) (qS := (![1, -a], -(a * (Y - 1 / 5))))
    (qM := π.g.cutLlo i) (Q1 := ![0, Y - 1 / 5]) (Q2 := ![a / 5, Y]) (w := 1 / 5)
    (by simp [PT.L0, Tmpl.ancL, hY, ha]) (by simp) ?_ ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ ht hA0 hA hγ1
  · rw [PT.L0, Tmpl.mem_ancL]
    simp only [cons_val_zero, cons_val_one, ← hY, ← ha]
    refine ⟨le_rfl, by linarith, by nlinarith⟩
  · rw [PT.L0, Tmpl.mem_ancL]
    simp only [cons_val_zero, cons_val_one, ← hY, ← ha]
    refine ⟨by positivity, by linarith, by linarith⟩
  · simp only [dot_vec, cons_val_zero, cons_val_one]; ring
  · simp only [dot_vec, cons_val_zero, cons_val_one]; ring
  · ext j; fin_cases j <;> simp; ring
  · intro x hx hline
    obtain ⟨hb1, -, -, hb4⟩ := PT.cell_full hx
    rw [hk0, hG.X0] at hb1
    rw [hk1, hk0, ← hY] at hb4
    simp only [Tmpl.cutLlo, dot_vec, ← ha, ← hY] at hline
    have hl : x 0 = a * (x 1 - Y + 1 / 5) := by linarith
    have hdiff : (![a / 5, Y] - ![0, Y - 1 / 5] : P) = ![a / 5, 1 / 5] := by
      ext j; fin_cases j <;> simp
    rw [hdiff]
    simp only [dot_vec, cons_val_zero, cons_val_one]
    refine ⟨by linarith, ?_, ?_⟩
    · have : 0 ≤ a * x 0 := mul_nonneg hapos.le hb1
      have : Y - 1 / 5 ≤ x 1 := by
        by_contra hc; push Not at hc
        have : a * (x 1 - Y + 1 / 5) < 0 := mul_neg_of_pos_of_neg hapos (by linarith)
        linarith
      nlinarith
    · have : x 0 ≤ a / 5 := by rw [hl]; nlinarith
      nlinarith
  · intro j hj q hq T hI hst htv htb
    cases T with
    | ax v =>
      simp only [tv] at htv; linarith
    | cLlo i' =>
      have hii : i' = i := by
        by_contra hne
        have := hAn.aLi i i' (Ne.symm hne)
        simp only [tv] at htv
        rw [htv, sub_self, abs_zero] at this; linarith
      subst hii
      obtain ⟨k', rfl, h1, h2, rfl⟩ := hI
      have hk' : k' = k := cell_eq_of (by rw [h1, hk0]) (by omega)
      subst hk'
      exact ⟨rfl, rfl⟩
    | cLup i' =>
      have := (hAn.aL i').1; simp only [tv] at htv; linarith
    | aRlo i' =>
      have := (hAn.aR i').1; simp only [tv] at htv; linarith
    | aRup i' =>
      have := hAn.aLR i i'; simp only [tv] at htv; rw [← ha, ← htv, sub_self, abs_zero] at this
      linarith
    | cRlo => simp only [tb] at htb; norm_num at htb
    | cRup => simp only [tb] at htb; norm_num at htb
    | aLlo => simp only [tb] at htb; norm_num at htb
    | aLup => simp only [tb] at htb; norm_num at htb
    | _ => exact absurd hst id

/-- **The upper side of a left anchor** meets the cut line of the cell `(0, ar)`. -/
theorem anc_Lup (hC : C.OK r) (hS : π.Sep M) (hT : π.g.nT = 0) (hAn : π.AncOK M δ)
    (hG : GridOK π.g β) (i : Fin π.g.nA) (k : Cell π.g.D) (hk0 : (k 0 : ℕ) = 0)
    (hk1 : (k 1 : ℕ) = π.g.ar i) {t A : ℝ} (ht : 0 < t) (hA0 : 0 ≤ A)
    (hA : volume (HSet π.pocket \ ⋃ k, HSet (C.V k)) ≤ ENNReal.ofReal A)
    (hγ1 : C.gC (.ancL i) A t (1 / 5) δ M < 1) :
    ∀ i', |(C.t (.cell k) - C.t (.ancL i) + C.s • (C.c (.cell k) - C.c (.ancL i))) i'| ≤
      C.gC (.ancL i) A t (1 / 5) δ M * |1 / 5| + t := by
  set Y := π.g.Y (π.g.ar i) 0 with hY
  set a := π.g.aL i with ha
  obtain ⟨a0, aM, a5⟩ := hAn.aL i
  have hδ0 := hAn.δ0
  have hapos : 0 < a := by linarith
  refine glue_st hC hS hT (σ := -a) (δ := δ) (κ := 1) (by rw [abs_neg, abs_of_pos hapos]; exact a5)
    (by rw [abs_neg, abs_of_pos hapos]; exact aM) hδ0 hAn.δ2
    (by rw [abs_neg, abs_of_pos hapos]; exact a0) (Or.inl rfl) (sep_naL hAn i)
    (S := .ancL i) (M' := .cell k) (qS := (![1, a], a * (Y + 1 / 5)))
    (qM := π.g.cutLup i) (Q1 := ![a / 5, Y]) (Q2 := ![0, Y + 1 / 5]) (w := 1 / 5)
    (by simp [PT.L0, Tmpl.ancL, hY, ha]) (by simp) ?_ ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ ht hA0 hA hγ1
  · rw [PT.L0, Tmpl.mem_ancL]
    simp only [cons_val_zero, cons_val_one, ← hY, ← ha]
    refine ⟨by positivity, by linarith, by linarith⟩
  · rw [PT.L0, Tmpl.mem_ancL]
    simp only [cons_val_zero, cons_val_one, ← hY, ← ha]
    refine ⟨le_rfl, by nlinarith, by linarith⟩
  · simp only [dot_vec, cons_val_zero, cons_val_one]; ring
  · simp only [dot_vec, cons_val_zero, cons_val_one]; ring
  · ext j; fin_cases j <;> simp; ring
  · intro x hx hline
    obtain ⟨hb1, -, hb3, -⟩ := PT.cell_full hx
    rw [hk0, hG.X0] at hb1
    rw [hk1, hk0, ← hY] at hb3
    simp only [Tmpl.cutLup, dot_vec, ← ha, ← hY] at hline
    have hl : x 0 = a * (Y + 1 / 5 - x 1) := by linarith
    have hdiff : (![0, Y + 1 / 5] - ![a / 5, Y] : P) = ![-(a / 5), 1 / 5] := by
      ext j; fin_cases j <;> simp
    rw [hdiff]
    simp only [dot_vec, cons_val_zero, cons_val_one]
    refine ⟨by linarith, ?_, ?_⟩
    · have : x 0 ≤ a / 5 := by rw [hl]; nlinarith
      nlinarith
    · have : 0 ≤ a * x 0 := mul_nonneg hapos.le hb1
      have : x 1 ≤ Y + 1 / 5 := by
        by_contra hc; push Not at hc
        have : a * (Y + 1 / 5 - x 1) < 0 := mul_neg_of_pos_of_neg hapos (by linarith)
        linarith
      nlinarith
  · intro j hj q hq T hI hst htv htb
    cases T with
    | ax v =>
      simp only [tv] at htv; linarith
    | cLup i' =>
      have hii : i' = i := by
        by_contra hne
        have := hAn.aLi i i' (Ne.symm hne)
        simp only [tv] at htv
        rw [← ha, show π.g.aL i' = a by linarith, sub_self, abs_zero] at this; linarith
      subst hii
      obtain ⟨k', rfl, h1, h2, rfl⟩ := hI
      have hk' : k' = k := cell_eq_of (by rw [h1, hk0]) (by omega)
      subst hk'
      exact ⟨rfl, rfl⟩
    | cLlo i' =>
      have := (hAn.aL i').1; simp only [tv] at htv; linarith
    | aRup i' =>
      have := (hAn.aR i').1; simp only [tv] at htv; linarith
    | aRlo i' =>
      have := hAn.aLR i i'; simp only [tv] at htv
      rw [← ha, show π.g.aR i' = a by linarith, sub_self, abs_zero] at this
      linarith
    | cRlo => simp only [tb] at htb; norm_num at htb
    | cRup => simp only [tb] at htb; norm_num at htb
    | aLlo => simp only [tb] at htb; norm_num at htb
    | aLup => simp only [tb] at htb; norm_num at htb
    | _ => exact absurd hst id

/-- **The lower side of a right anchor** meets the cut line of the cell `(W - 1, ar - 1)`. -/
theorem anc_Rlo (hC : C.OK r) (hS : π.Sep M) (hT : π.g.nT = 0) (hAn : π.AncOK M δ)
    (hG : GridOK π.g β) (i : Fin π.g.nA) (k : Cell π.g.D) (hk0 : (k 0 : ℕ) + 1 = π.g.W)
    (hk1 : (k 1 : ℕ) + 1 = π.g.ar i) {t A : ℝ} (ht : 0 < t) (hA0 : 0 ≤ A)
    (hA : volume (HSet π.pocket \ ⋃ k, HSet (C.V k)) ≤ ENNReal.ofReal A)
    (hγ1 : C.gC (.ancR i) A t (1 / 5) δ M < 1) :
    ∀ i', |(C.t (.cell k) - C.t (.ancR i) + C.s • (C.c (.cell k) - C.c (.ancR i))) i'| ≤
      C.gC (.ancR i) A t (1 / 5) δ M * |1 / 5| + t := by
  set Y := π.g.Y (π.g.ar i) (π.g.W - 1) with hY
  set b := π.g.aR i with hb
  set W : ℝ := (π.g.W : ℝ) with hW
  obtain ⟨a0, aM, a5⟩ := hAn.aR i
  have hδ0 := hAn.δ0
  have hbpos : 0 < b := by linarith
  refine glue_st hC hS hT (σ := -b) (δ := δ) (κ := -1)
    (by rw [abs_neg, abs_of_pos hbpos]; exact a5)
    (by rw [abs_neg, abs_of_pos hbpos]; exact aM) hδ0 hAn.δ2
    (by rw [abs_neg, abs_of_pos hbpos]; exact a0) (Or.inr rfl) (sep_naR hAn i)
    (S := .ancR i) (M' := .cell k) (qS := (![-1, -b], -W - b * (Y - 1 / 5)))
    (qM := π.g.cutRlo i) (Q1 := ![W, Y - 1 / 5]) (Q2 := ![W - b / 5, Y]) (w := 1 / 5)
    (by simp [PT.L0, Tmpl.ancR, hY, hb, hW]) (by simp) ?_ ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ ht hA0
    hA hγ1
  · rw [PT.L0, Tmpl.mem_ancR]
    simp only [cons_val_zero, cons_val_one, ← hY, ← hb, ← hW]
    refine ⟨le_rfl, by linarith, by nlinarith⟩
  · rw [PT.L0, Tmpl.mem_ancR]
    simp only [cons_val_zero, cons_val_one, ← hY, ← hb, ← hW]
    refine ⟨by linarith, by linarith, by linarith⟩
  · simp only [dot_vec, cons_val_zero, cons_val_one]; ring
  · simp only [dot_vec, cons_val_zero, cons_val_one]; ring
  · ext j; fin_cases j <;> simp; ring
  · intro x hx hline
    obtain ⟨-, hb2, -, hb4⟩ := PT.cell_full hx
    have hk0' : (k 0 : ℕ) = π.g.W - 1 := by omega
    rw [hk0, hG.XW, ← hW] at hb2
    rw [hk1, hk0', ← hY] at hb4
    simp only [Tmpl.cutRlo, dot_vec, ← hb, ← hY, ← hW] at hline
    have hl : x 0 = W - b * (x 1 - Y + 1 / 5) := by linarith
    have hdiff : (![W - b / 5, Y] - ![W, Y - 1 / 5] : P) = ![-(b / 5), 1 / 5] := by
      ext j; fin_cases j <;> simp
    rw [hdiff]
    simp only [dot_vec, cons_val_zero, cons_val_one]
    refine ⟨by linarith, ?_, ?_⟩
    · have : Y - 1 / 5 ≤ x 1 := by
        by_contra hc; push Not at hc
        have : b * (x 1 - Y + 1 / 5) < 0 := mul_neg_of_pos_of_neg hbpos (by linarith)
        linarith
      nlinarith
    · have : W - b / 5 ≤ x 0 := by rw [hl]; nlinarith
      nlinarith
  · intro j hj q hq T hI hst htv htb
    cases T with
    | ax v =>
      simp only [tv] at htv; linarith
    | cRlo i' =>
      have hii : i' = i := by
        by_contra hne
        have := hAn.aRi i i' (Ne.symm hne)
        simp only [tv] at htv
        rw [← hb, show π.g.aR i' = b by linarith, sub_self, abs_zero] at this; linarith
      subst hii
      obtain ⟨k', rfl, h1, h2, rfl⟩ := hI
      have hk' : k' = k := cell_eq_of (by omega) (by omega)
      subst hk'
      exact ⟨rfl, rfl⟩
    | cRup i' =>
      have := (hAn.aR i').1; simp only [tv] at htv; linarith
    | aLlo i' =>
      have := (hAn.aL i').1; simp only [tv] at htv; linarith
    | aLup i' =>
      have := hAn.aLR i' i; simp only [tv] at htv
      rw [← hb, show π.g.aL i' = b by linarith, sub_self, abs_zero] at this
      linarith
    | cLlo => simp only [tb] at htb; norm_num at htb
    | cLup => simp only [tb] at htb; norm_num at htb
    | aRlo => simp only [tb] at htb; norm_num at htb
    | aRup => simp only [tb] at htb; norm_num at htb
    | _ => exact absurd hst id

/-- **The upper side of a right anchor** meets the cut line of the cell `(W - 1, ar)`. -/
theorem anc_Rup (hC : C.OK r) (hS : π.Sep M) (hT : π.g.nT = 0) (hAn : π.AncOK M δ)
    (hG : GridOK π.g β) (i : Fin π.g.nA) (k : Cell π.g.D) (hk0 : (k 0 : ℕ) + 1 = π.g.W)
    (hk1 : (k 1 : ℕ) = π.g.ar i) {t A : ℝ} (ht : 0 < t) (hA0 : 0 ≤ A)
    (hA : volume (HSet π.pocket \ ⋃ k, HSet (C.V k)) ≤ ENNReal.ofReal A)
    (hγ1 : C.gC (.ancR i) A t (1 / 5) δ M < 1) :
    ∀ i', |(C.t (.cell k) - C.t (.ancR i) + C.s • (C.c (.cell k) - C.c (.ancR i))) i'| ≤
      C.gC (.ancR i) A t (1 / 5) δ M * |1 / 5| + t := by
  set Y := π.g.Y (π.g.ar i) (π.g.W - 1) with hY
  set b := π.g.aR i with hb
  set W : ℝ := (π.g.W : ℝ) with hW
  obtain ⟨a0, aM, a5⟩ := hAn.aR i
  have hδ0 := hAn.δ0
  have hbpos : 0 < b := by linarith
  refine glue_st hC hS hT (σ := b) (δ := δ) (κ := -1) (by rw [abs_of_pos hbpos]; exact a5)
    (by rw [abs_of_pos hbpos]; exact aM) hδ0 hAn.δ2 (by rw [abs_of_pos hbpos]; exact a0)
    (Or.inr rfl) (sep_aR hAn i)
    (S := .ancR i) (M' := .cell k) (qS := (![-1, b], -W + b * (Y + 1 / 5)))
    (qM := π.g.cutRup i) (Q1 := ![W - b / 5, Y]) (Q2 := ![W, Y + 1 / 5]) (w := 1 / 5)
    (by simp [PT.L0, Tmpl.ancR, hY, hb, hW]) (by simp) ?_ ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ ht hA0
    hA hγ1
  · rw [PT.L0, Tmpl.mem_ancR]
    simp only [cons_val_zero, cons_val_one, ← hY, ← hb, ← hW]
    refine ⟨by linarith, by linarith, by linarith⟩
  · rw [PT.L0, Tmpl.mem_ancR]
    simp only [cons_val_zero, cons_val_one, ← hY, ← hb, ← hW]
    refine ⟨le_rfl, by nlinarith, by linarith⟩
  · simp only [dot_vec, cons_val_zero, cons_val_one]; ring
  · simp only [dot_vec, cons_val_zero, cons_val_one]; ring
  · ext j; fin_cases j <;> simp; ring
  · intro x hx hline
    obtain ⟨-, hb2, hb3, -⟩ := PT.cell_full hx
    have hk0' : (k 0 : ℕ) = π.g.W - 1 := by omega
    rw [hk0, hG.XW, ← hW] at hb2
    rw [hk1, hk0', ← hY] at hb3
    simp only [Tmpl.cutRup, dot_vec, ← hb, ← hY, ← hW] at hline
    have hl : x 0 = W - b * (Y + 1 / 5 - x 1) := by linarith
    have hdiff : (![W, Y + 1 / 5] - ![W - b / 5, Y] : P) = ![b / 5, 1 / 5] := by
      ext j; fin_cases j <;> simp
    rw [hdiff]
    simp only [dot_vec, cons_val_zero, cons_val_one]
    refine ⟨by linarith, ?_, ?_⟩
    · have : W - b / 5 ≤ x 0 := by rw [hl]; nlinarith
      nlinarith
    · have : x 1 ≤ Y + 1 / 5 := by
        by_contra hc; push Not at hc
        have : b * (Y + 1 / 5 - x 1) < 0 := mul_neg_of_pos_of_neg hbpos (by linarith)
        linarith
      nlinarith
  · intro j hj q hq T hI hst htv htb
    cases T with
    | ax v =>
      simp only [tv] at htv; linarith
    | cRup i' =>
      have hii : i' = i := by
        by_contra hne
        have := hAn.aRi i i' (Ne.symm hne)
        simp only [tv] at htv
        rw [← hb, show π.g.aR i' = b by linarith, sub_self, abs_zero] at this; linarith
      subst hii
      obtain ⟨k', rfl, h1, h2, rfl⟩ := hI
      have hk' : k' = k := cell_eq_of (by omega) (by omega)
      subst hk'
      exact ⟨rfl, rfl⟩
    | cRlo i' =>
      have := (hAn.aR i').1; simp only [tv] at htv; linarith
    | aLup i' =>
      have := (hAn.aL i').1; simp only [tv] at htv; linarith
    | aLlo i' =>
      have := hAn.aLR i' i; simp only [tv] at htv
      rw [← hb, show π.g.aL i' = b by linarith, sub_self, abs_zero] at this
      linarith
    | cLlo => simp only [tb] at htb; norm_num at htb
    | cLup => simp only [tb] at htb; norm_num at htb
    | aRlo => simp only [tb] at htb; norm_num at htb
    | aRup => simp only [tb] at htb; norm_num at htb
    | _ => exact absurd hst id

end Cfg

end

end Hull.Per
