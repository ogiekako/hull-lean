import Per.RigRun

/-!
# The plugs after the grid is fixed

The plugs are dropped in the `L¹` count, so the rigidity of the grid says nothing about them. Once
the cells are fixed, a plug is glued along its hypotenuse: the strip outside it faces only the slot
rows of its bit (`PT.plug_facts`), and the two slots of the bit are about `1` apart, so all of the
strip faces one slot. The gluing (`Cfg.glue_off`) is `glue` with an offset `v` between the template
edges and with uniqueness asked only of the points actually faced.
-/

namespace Hull.Per

open Hull.Cham MeasureTheory Set Matrix
open scoped ENNReal symmDiff

noncomputable section

namespace Cfg

variable {π : PT} {C : Cfg π} {r : ℝ}

/-- **Gluing with an offset.** As `glue`, but the edge of `M` is the edge of `S` moved by `v`, and
the mate needs to be unique only among the points faced. -/
theorem glue_off (hC : C.OK r) {S M : PPc π} {qS qM : P × ℝ} {Q1 Q2 v : P} (hqS : qS ∈ π.L0 S)
    (hQ : Q1 ≠ Q2) (hQ1e : qS.1 ⬝ᵥ Q1 = qS.2) (hQ2e : qS.1 ⬝ᵥ Q2 = qS.2)
    (hMline : ∀ x ∈ HSet (π.L0 M), qM.1 ⬝ᵥ x = qM.2 →
      qS.1 ⬝ᵥ (x - v) = qS.2 ∧ (Q2 - Q1) ⬝ᵥ Q1 ≤ (Q2 - Q1) ⬝ᵥ (x - v) ∧
        (Q2 - Q1) ⬝ᵥ (x - v) ≤ (Q2 - Q1) ⬝ᵥ Q2)
    {t γ : ℝ}
    (huniq : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, j ≠ S → ∀ q ∈ π.L0 j, q.1 ⬝ᵥ (Q2 - Q1) = 0 →
      q.1 ⬝ᵥ qS.1 < 0 → ∀ s ∈ Icc 0 t, ∀ x ∈ HSet (π.L0 j), q.1 ⬝ᵥ x = q.2 →
      pt (C.mp S Q1) (C.mp S Q2 - C.mp S Q1) qS.1 u s = C.mp j x → j = M ∧ q = qM)
    (hext : ∀ i, ∀ q ∈ π.ext i, q.1 ⬝ᵥ (Q2 - Q1) = 0 → ¬ q.1 ⬝ᵥ qS.1 < 0)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hγ : volume {u ∈ Icc (0 : ℝ) 1 |
        ¬ Faces (C.obs S) (C.mp S Q1) (C.mp S Q2 - C.mp S Q1) qS.1 t u} ≤ ENNReal.ofReal γ) :
    |(Q2 - Q1) ⬝ᵥ (C.t M - C.t S + C.s • (C.c M - C.c S) + (1 - C.s) • v)| ≤
        γ * ((1 - C.s) * ((Q2 - Q1) ⬝ᵥ (Q2 - Q1))) ∧
      0 ≤ qS.1 ⬝ᵥ (C.t M - C.t S + C.s • (C.c M - C.c S) + (1 - C.s) • v) ∧
      qS.1 ⬝ᵥ (C.t M - C.t S + C.s • (C.c M - C.c S) + (1 - C.s) • v) ≤ t * (qS.1 ⬝ᵥ qS.1) := by
  have hs1 := hC.s1
  have h1s : 0 < 1 - C.s := by linarith
  set d0 := Q2 - Q1 with hd0
  set n := qS.1 with hn
  set D := C.t M - C.t S + C.s • (C.c M - C.c S) + (1 - C.s) • v with hD
  have hdQ : C.mp S Q2 - C.mp S Q1 = (1 - C.s) • d0 := C.mp_sub S Q1 Q2
  have hdn0 : d0 ⬝ᵥ n = 0 := by
    rw [hd0, dotProduct_comm, dotProduct_sub, hQ1e, hQ2e, sub_self]
  have hnn : 0 < n ⬝ᵥ n := dot_self_pos (hC.nz S qS hqS)
  have hdd : 0 < d0 ⬝ᵥ d0 := dot_self_pos (sub_ne_zero.2 hQ.symm)
  have key : ∀ u ∈ Icc (0 : ℝ) 1,
      Faces (C.obs S) (C.mp S Q1) (C.mp S Q2 - C.mp S Q1) n t u →
      (0 ≤ u * ((1 - C.s) * (d0 ⬝ᵥ d0)) - d0 ⬝ᵥ D ∧
        u * ((1 - C.s) * (d0 ⬝ᵥ d0)) - d0 ⬝ᵥ D ≤ (1 - C.s) * (d0 ⬝ᵥ d0)) ∧
      (0 ≤ n ⬝ᵥ D ∧ n ⬝ᵥ D ≤ t * (n ⬝ᵥ n)) := by
    intro u hu hf
    rcases C.faces_cases hs1 hf with ⟨j, hj, q, hq, hqd, hqn, s', hs', x, hx, hxq, hpx⟩ |
      ⟨i, q, hq, hqd, hqn⟩
    · have hqd0 : q.1 ⬝ᵥ d0 = 0 := by
        rw [hdQ, dotProduct_smul, smul_eq_mul] at hqd
        rcases mul_eq_zero.1 hqd with h | h
        · linarith
        · exact h
      obtain ⟨rfl, rfl⟩ := huniq u hu j hj q hq hqd0 hqn s' hs' x hx hxq hpx
      obtain ⟨hxl, hx1, hx2⟩ := hMline x hx hxq
      rw [hdQ] at hpx
      have e1 := congrArg (fun y => d0 ⬝ᵥ y) hpx
      have e2 := congrArg (fun y => n ⬝ᵥ y) hpx
      simp only [pt, Cfg.mp, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul,
        hdn0] at e1
      simp only [pt, Cfg.mp, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul] at e2
      rw [dotProduct_comm n d0, hdn0] at e2
      simp only [dotProduct_sub] at hxl hx1 hx2
      have E1 : u * ((1 - C.s) * (d0 ⬝ᵥ d0)) - d0 ⬝ᵥ D =
          (1 - C.s) * ((d0 ⬝ᵥ x - d0 ⬝ᵥ v) - d0 ⬝ᵥ Q1) := by
        simp only [hD, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
        linarith
      have E2 : n ⬝ᵥ D = s' * (n ⬝ᵥ n) := by
        have hxl' : n ⬝ᵥ x - n ⬝ᵥ v = n ⬝ᵥ Q1 := by rw [hQ1e]; exact hxl
        have hxl'' : C.s * (n ⬝ᵥ x - n ⬝ᵥ v) = C.s * (n ⬝ᵥ Q1) := by rw [hxl']
        simp only [hD, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
        linarith
      have hdQ1 : d0 ⬝ᵥ Q2 - d0 ⬝ᵥ Q1 = d0 ⬝ᵥ d0 := by
        rw [← dotProduct_sub, hd0]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · rw [E1]; exact mul_nonneg h1s.le (by linarith)
      · rw [E1]; exact mul_le_mul_of_nonneg_left (by linarith) h1s.le
      · rw [E2]; exact mul_nonneg hs'.1 hnn.le
      · rw [E2]; exact mul_le_mul_of_nonneg_right hs'.2 hnn.le
    · exact absurd hqn (hext i q hq (by
        rw [hdQ, dotProduct_smul, smul_eq_mul] at hqd
        rcases mul_eq_zero.1 hqd with h | h
        · linarith
        · exact h))
  have hk : 0 < (1 - C.s) * (d0 ⬝ᵥ d0) := mul_pos h1s hdd
  set α := d0 ⬝ᵥ D / ((1 - C.s) * (d0 ⬝ᵥ d0)) with hα
  have hwin : ∀ u ∈ Icc (0 : ℝ) 1,
      Faces (C.obs S) (C.mp S Q1) (C.mp S Q2 - C.mp S Q1) n t u → α ≤ u ∧ u ≤ α + 1 := by
    intro u hu hf
    obtain ⟨⟨h1, h2⟩, -⟩ := key u hu hf
    refine ⟨?_, ?_⟩
    · rw [hα, div_le_iff₀ hk]; linarith
    · rw [hα, div_add_one hk.ne', le_div_iff₀ hk]; linarith
  have habs := abs_le_of_window hγ0 hγ1 hγ hwin
  obtain ⟨u, hu, hf⟩ := exists_of_window hγ0 hγ1 hγ
  obtain ⟨-, hn1, hn2⟩ := key u hu hf
  refine ⟨?_, hn1, hn2⟩
  have : d0 ⬝ᵥ D = α * ((1 - C.s) * (d0 ⬝ᵥ d0)) := by rw [hα]; field_simp
  rw [this, abs_mul, abs_of_pos hk]
  exact mul_le_mul_of_nonneg_right habs hk.le

end Cfg

/-! ## What the hypotenuse of a plug sees -/

/-- The design of the plugs: tiny, one separated slope per bit, two slots per bit in different
columns. -/
structure PT.PlugOK (π : PT) (δ : ℝ) : Prop where
  pl0 : 0 < π.pl
  pl1 : π.pl ≤ 1 / 10
  sgi : ∀ b b', b ≠ b' → δ ≤ |π.sg b - π.sg b'|
  sce : ∀ b, π.sc b 0 ≠ π.sc b 1
  scW : ∀ b e, π.sc b e < π.g.W

theorem pf_easy {δ K a c : ℝ} {X : Prop} (hδ : 0 < δ) (ha : δ ≤ |a|) (hc : |c| ≤ K) :
    (a ≠ 0 → δ ≤ |a|) ∧ |c| ≤ K ∧ (a = 0 → c < 0 → X) :=
  ⟨fun _ => ha, hc, fun h0 _ => by rw [h0, abs_zero] at ha; exact absurd ha (not_le.2 hδ)⟩

theorem pf_num {M δ sg x y : ℝ} {X : Prop} (hδ0 : 0 < δ) (h : δ ≤ |x * 1 + y * sg|)
    (hc : |x * -sg + y * 1| ≤ M ^ 2 + 12 * M + 16) :
    ((![x, y] : P) ⬝ᵥ ![1, sg] ≠ 0 → δ ≤ |(![x, y] : P) ⬝ᵥ ![1, sg]|) ∧
      |(![x, y] : P) ⬝ᵥ ![-sg, 1]| ≤ M ^ 2 + 12 * M + 16 ∧
      ((![x, y] : P) ⬝ᵥ ![1, sg] = 0 → (![x, y] : P) ⬝ᵥ ![-sg, 1] < 0 → X) := by
  simp only [dot_vec, cons_val_zero, cons_val_one]
  exact pf_easy hδ0 h hc

/-- An anchor normal `(x, y)` with `x = ±1` and `|y|` small. -/
theorem anc_num {M δ sg x y : ℝ} (h3 : 3 ≤ sg) (hsM : sg ≤ M) (hδ : δ ≤ 1 / 2)
    (hx : x = 1 ∨ x = -1) (hy : |y| * M ≤ 1 / 2) (hy5 : |y| ≤ 1 / 5) :
    δ ≤ |x * 1 + y * sg| ∧ |x * -sg + y * 1| ≤ M ^ 2 + 12 * M + 16 := by
  have h1 : |y * sg| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < sg)]
    calc |y| * sg ≤ |y| * M := by gcongr
      _ ≤ 1 / 2 := hy
  have h1' := abs_le.1 h1
  have hy' := abs_le.1 hy5
  rcases hx with rfl | rfl
  · exact ⟨le_abs.2 (Or.inl (by linarith)), abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩
  · exact ⟨le_abs.2 (Or.inr (by linarith)), abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩

/-- A cut normal `(x, y)` with `y = ±1` and `|x| ≤ 2`. -/
theorem cut_num {M δ sg x y : ℝ} (h3 : 3 ≤ sg) (hsM : sg ≤ M) (hδ : δ ≤ 1 / 2)
    (hy : y = 1 ∨ y = -1) (hx : |x| ≤ 2) :
    δ ≤ |x * 1 + y * sg| ∧ |x * -sg + y * 1| ≤ M ^ 2 + 12 * M + 16 := by
  have hx' := abs_le.1 hx
  have hxs : |x * sg| ≤ 2 * M := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < sg)]
    calc |x| * sg ≤ 2 * sg := by gcongr
      _ ≤ 2 * M := by linarith
  have hxs' := abs_le.1 hxs
  rcases hy with rfl | rfl
  · exact ⟨le_abs.2 (Or.inl (by linarith)), abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩
  · exact ⟨le_abs.2 (Or.inr (by linarith)), abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩

/-- A junction normal `±(l, 1)` with `0 < l ≤ M`. -/
theorem lam_num {M δ sg l x y : ℝ} (hM : 2 ≤ M) (h3 : 3 ≤ sg) (hsM : sg ≤ M) (hδ : δ ≤ 1 / 2)
    (hl0 : 0 < l) (hlM : l ≤ M) (hy : y = 1 ∨ y = -1) (hxy : x = y * l) :
    δ ≤ |x * 1 + y * sg| ∧ |x * -sg + y * 1| ≤ M ^ 2 + 12 * M + 16 := by
  have hls : l * sg ≤ M * M := by nlinarith
  subst hxy
  rcases hy with rfl | rfl
  · exact ⟨le_abs.2 (Or.inl (by linarith)), abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩
  · exact ⟨le_abs.2 (Or.inr (by linarith)), abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩

open Tg in
/-- **What the hypotenuse of a plug of bit `b` sees.** Every template row is at least `δ` away from
the direction `(1, sg)` of the hypotenuse, or parallel to it; the parallel rows facing it are the
slot rows of the bit. -/
theorem PT.plug_facts {π : PT} {M δ : ℝ} (hS : π.Sep M) (hT : π.g.nT = 0) (hAn : π.AncOK M δ)
    (hPl : π.PlugOK δ) (b : Fin π.nB) {j : PPc π} {q : P × ℝ} (hq : q ∈ π.L0 j) :
    (q.1 ⬝ᵥ ![1, π.sg b] ≠ 0 → δ ≤ |q.1 ⬝ᵥ ![1, π.sg b]|) ∧
      |q.1 ⬝ᵥ ![-π.sg b, 1]| ≤ M ^ 2 + 12 * M + 16 ∧
      (q.1 ⬝ᵥ ![1, π.sg b] = 0 → q.1 ⬝ᵥ ![-π.sg b, 1] < 0 →
        ∃ e, ∃ k : Cell π.g.D, j = .cell k ∧ (k 0 : ℕ) = π.sc b e ∧ (k 1 : ℕ) = 0 ∧
          q = π.slot b e) := by
  obtain ⟨T, hTn, hI⟩ := census hT hq
  have hM := hS.M2
  obtain ⟨g3, gM⟩ := hS.sg b
  have hδ0 := hAn.δ0
  have hδ2 := hAn.δ2
  have ha : ∀ x y : ℝ, (x = 1 ∨ x = -1) → |y| * M ≤ 1 / 2 → |y| ≤ 1 / 5 →
      δ ≤ |x * 1 + y * π.sg b| ∧ |x * -π.sg b + y * 1| ≤ M ^ 2 + 12 * M + 16 :=
    fun x y hx hy hy5 => anc_num g3 gM hδ2 hx hy hy5
  have hc : ∀ x y : ℝ, (y = 1 ∨ y = -1) → |x| ≤ 2 →
      δ ≤ |x * 1 + y * π.sg b| ∧ |x * -π.sg b + y * 1| ≤ M ^ 2 + 12 * M + 16 :=
    fun x y hy hx => cut_num g3 gM hδ2 hy hx
  have hpos : ∀ x : ℝ, 0 ≤ x → x * M ≤ 1 / 2 → x ≤ 1 / 5 → |x| * M ≤ 1 / 2 ∧ |x| ≤ 1 / 5 :=
    fun x h0 h1 h2 => by rw [abs_of_nonneg h0]; exact ⟨h1, h2⟩
  have hneg : ∀ x : ℝ, 0 ≤ x → x * M ≤ 1 / 2 → x ≤ 1 / 5 → |-x| * M ≤ 1 / 2 ∧ |-x| ≤ 1 / 5 :=
    fun x h0 h1 h2 => by rw [abs_neg, abs_of_nonneg h0]; exact ⟨h1, h2⟩
  have hc2 : ∀ x : ℝ, 0 ≤ x → x ≤ 2 → |x| ≤ 2 ∧ |-x| ≤ 2 :=
    fun x h0 h2 => by rw [abs_neg, abs_of_nonneg h0]; exact ⟨h2, h2⟩
  rw [hTn]
  cases T with
  | ax v =>
    fin_cases v
    · exact pf_num hδ0 (ha 1 0 (Or.inl rfl) (by norm_num) (by norm_num)).1
        (ha 1 0 (Or.inl rfl) (by norm_num) (by norm_num)).2
    · exact pf_num hδ0 (ha (-1) 0 (Or.inr rfl) (by norm_num) (by norm_num)).1
        (ha (-1) 0 (Or.inr rfl) (by norm_num) (by norm_num)).2
    · exact pf_num hδ0 (hc 0 1 (Or.inl rfl) (by norm_num)).1 (hc 0 1 (Or.inl rfl) (by norm_num)).2
    · exact pf_num hδ0 (hc 0 (-1) (Or.inr rfl) (by norm_num)).1
        (hc 0 (-1) (Or.inr rfl) (by norm_num)).2
  | hyp =>
    refine pf_num hδ0 (le_abs.2 (Or.inr (by linarith))) (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
  | bl rr ss =>
    obtain ⟨k, -, hk0, hk1, hr, hs, -⟩ := hI
    obtain ⟨l0, lM⟩ := hS.lam rr ss hr (by rw [← hk1]; exact (k 1).isLt)
      hs (by rw [← hk0]; exact (k 0).isLt)
    have := lam_num hM g3 gM hδ2 l0 lM (Or.inr rfl) (x := -π.g.lam rr ss) (by ring)
    exact pf_num hδ0 this.1 this.2
  | tr rr ss =>
    obtain ⟨k, -, hk0, hk1, hr, hs, -⟩ := hI
    obtain ⟨l0, lM⟩ := hS.lam rr ss (by omega) hr (by omega) hs
    have := lam_num hM g3 gM hδ2 l0 lM (Or.inl rfl) (x := π.g.lam rr ss) (by ring)
    exact pf_num hδ0 this.1 this.2
  | cLlo i =>
    obtain ⟨a0, aM, a5⟩ := hAn.aL i
    have h := hpos _ (by linarith) aM a5
    exact pf_num hδ0 (ha _ _ (Or.inr rfl) h.1 h.2).1 (ha _ _ (Or.inr rfl) h.1 h.2).2
  | cLup i =>
    obtain ⟨a0, aM, a5⟩ := hAn.aL i
    have h := hneg _ (by linarith) aM a5
    exact pf_num hδ0 (ha _ _ (Or.inr rfl) h.1 h.2).1 (ha _ _ (Or.inr rfl) h.1 h.2).2
  | cRlo i =>
    obtain ⟨a0, aM, a5⟩ := hAn.aR i
    have h := hpos _ (by linarith) aM a5
    exact pf_num hδ0 (ha _ _ (Or.inl rfl) h.1 h.2).1 (ha _ _ (Or.inl rfl) h.1 h.2).2
  | cRup i =>
    obtain ⟨a0, aM, a5⟩ := hAn.aR i
    have h := hneg _ (by linarith) aM a5
    exact pf_num hδ0 (ha _ _ (Or.inl rfl) h.1 h.2).1 (ha _ _ (Or.inl rfl) h.1 h.2).2
  | aLlo i =>
    obtain ⟨a0, aM, a5⟩ := hAn.aL i
    have h := hneg _ (by linarith) aM a5
    exact pf_num hδ0 (ha _ _ (Or.inl rfl) h.1 h.2).1 (ha _ _ (Or.inl rfl) h.1 h.2).2
  | aLup i =>
    obtain ⟨a0, aM, a5⟩ := hAn.aL i
    have h := hpos _ (by linarith) aM a5
    exact pf_num hδ0 (ha _ _ (Or.inl rfl) h.1 h.2).1 (ha _ _ (Or.inl rfl) h.1 h.2).2
  | aRlo i =>
    obtain ⟨a0, aM, a5⟩ := hAn.aR i
    have h := hneg _ (by linarith) aM a5
    exact pf_num hδ0 (ha _ _ (Or.inr rfl) h.1 h.2).1 (ha _ _ (Or.inr rfl) h.1 h.2).2
  | aRup i =>
    obtain ⟨a0, aM, a5⟩ := hAn.aR i
    have h := hpos _ (by linarith) aM a5
    exact pf_num hδ0 (ha _ _ (Or.inr rfl) h.1 h.2).1 (ha _ _ (Or.inr rfl) h.1 h.2).2
  | slot b' =>
    obtain ⟨g3', gM'⟩ := hS.sg b'
    simp only [nrm, dot_vec, cons_val_zero, cons_val_one]
    by_cases hb : b' = b
    · subst hb
      refine ⟨fun h => absurd (by ring) h, abs_le.2 ⟨by nlinarith, by nlinarith⟩,
        fun _ _ => hI⟩
    · have := hPl.sgi b' b hb
      refine pf_easy hδ0 ?_ (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
      rw [show π.sg b' * 1 + -1 * π.sg b = π.sg b' - π.sg b by ring]; exact this
  | plg b' =>
    obtain ⟨g3', gM'⟩ := hS.sg b'
    simp only [nrm, dot_vec, cons_val_zero, cons_val_one]
    by_cases hb : b' = b
    · subst hb
      refine ⟨fun h => absurd (by ring) h, abs_le.2 ⟨by nlinarith, by nlinarith⟩,
        fun _ h => absurd h (by nlinarith)⟩
    · have := hPl.sgi b b' (Ne.symm hb)
      refine pf_easy hδ0 ?_ (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
      rw [show -π.sg b' * 1 + 1 * π.sg b = π.sg b - π.sg b' by ring]; exact this
  | cLi c =>
    obtain ⟨c0, c2⟩ := hS.gL c
    have h := hc2 _ c0 c2
    exact pf_num hδ0 (hc _ _ (Or.inl rfl) h.2).1 (hc _ _ (Or.inl rfl) h.2).2
  | cLo c =>
    obtain ⟨c0, c2⟩ := hS.fL c
    have h := hc2 _ c0 c2
    exact pf_num hδ0 (hc _ _ (Or.inl rfl) h.1).1 (hc _ _ (Or.inl rfl) h.1).2
  | cRi c =>
    obtain ⟨c0, c2⟩ := hS.gR c
    have h := hc2 _ c0 c2
    exact pf_num hδ0 (hc _ _ (Or.inl rfl) h.1).1 (hc _ _ (Or.inl rfl) h.1).2
  | cRo c =>
    obtain ⟨c0, c2⟩ := hS.fR c
    have h := hc2 _ c0 c2
    exact pf_num hδ0 (hc _ _ (Or.inl rfl) h.2).1 (hc _ _ (Or.inl rfl) h.2).2
  | tLi c =>
    obtain ⟨c0, c2⟩ := hS.gL c
    have h := hc2 _ c0 c2
    exact pf_num hδ0 (hc _ _ (Or.inr rfl) h.1).1 (hc _ _ (Or.inr rfl) h.1).2
  | tLo c =>
    obtain ⟨c0, c2⟩ := hS.fL c
    have h := hc2 _ c0 c2
    exact pf_num hδ0 (hc _ _ (Or.inr rfl) h.2).1 (hc _ _ (Or.inr rfl) h.2).2
  | tRi c =>
    obtain ⟨c0, c2⟩ := hS.gR c
    have h := hc2 _ c0 c2
    exact pf_num hδ0 (hc _ _ (Or.inr rfl) h.2).1 (hc _ _ (Or.inr rfl) h.2).2
  | tRo c =>
    obtain ⟨c0, c2⟩ := hS.fR c
    have h := hc2 _ c0 c2
    exact pf_num hδ0 (hc _ _ (Or.inr rfl) h.1).1 (hc _ _ (Or.inr rfl) h.1).2

theorem PT.plug_ext {π : PT} {M δ : ℝ} (hS : π.Sep M) (hδ : δ ≤ 1 / 2) (b : Fin π.nB) (i : Fin 3)
    {q : P × ℝ} (hq : q ∈ π.ext i) :
    δ ≤ |q.1 ⬝ᵥ ![1, π.sg b]| ∧ |q.1 ⬝ᵥ ![-π.sg b, 1]| ≤ M ^ 2 + 12 * M + 16 := by
  have hM := hS.M2
  obtain ⟨g3, gM⟩ := hS.sg b
  fin_cases i <;> simp only [PT.ext, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val_zero,
    cons_val_one, cons_val_two, head_cons, tail_cons, List.mem_singleton] at hq <;> subst hq <;>
    simp only [dot_vec, cons_val_zero, cons_val_one]
  · exact ⟨le_abs.2 (Or.inl (by linarith)), abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩
  · exact ⟨le_abs.2 (Or.inr (by linarith)), abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩
  · exact ⟨le_abs.2 (Or.inl (by linarith)), abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩

/-! ## Gluing a plug to a slot -/

namespace PT

variable {π : PT} {β : ℝ}

theorem pt_close {x₀ d n : P} {u u' s s' t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc 0 t) (hs' : s' ∈ Icc 0 t) (i : Fin 2) :
    |pt x₀ d n u s i - pt x₀ d n u' s' i| ≤ |d i| + t * |n i| := by
  simp only [pt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have e : x₀ i + u * d i + s * n i - (x₀ i + u' * d i + s' * n i) =
      (u - u') * d i + (s - s') * n i := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · have : |u - u'| ≤ 1 := abs_le.2 ⟨by linarith [hu.1, hu'.2], by linarith [hu.2, hu'.1]⟩
    nlinarith [abs_nonneg (d i)]
  · have : |s - s'| ≤ t := abs_le.2 ⟨by linarith [hs.1, hs'.2], by linarith [hs.2, hs'.1]⟩
    nlinarith [abs_nonneg (n i)]

/-- A point of a slot cell on the slot line lies on the slot edge. -/
theorem slot_x (hG : GridOK π.g β) (b : Fin π.nB) (e : Fin 2) (hsg : 0 < π.sg b)
    {k : Cell π.g.D} (hk0 : (k 0 : ℕ) = π.sc b e) (hk1 : (k 1 : ℕ) = 0) {x : P}
    (hx : x ∈ HSet (π.L0 (.cell k))) (hl : (π.slot b e).1 ⬝ᵥ x = (π.slot b e).2) :
    π.px b e - π.pl / π.sg b ≤ x 0 ∧ x 0 ≤ π.px b e ∧ 0 ≤ x 1 := by
  have hf := Tmpl.mem_full.1 (cell_sub_full k hx)
  obtain ⟨-, h2, h3, -⟩ := hf
  rw [hk1, hG.Y0] at h3
  rw [hk1, hk0] at h2
  simp only [slot, dot_vec] at hl
  have h4 : π.px b e - x 0 ≤ π.pl / π.sg b := by
    rw [le_div_iff₀ hsg]
    nlinarith
  exact ⟨by linarith, h2, h3⟩

/-- Two slots of a bit are about `1` apart. -/
theorem px_sep (hG : GridOK π.g β) (b : Fin π.nB) {e e' : Fin 2} (h : π.sc b e ≠ π.sc b e')
    (he : π.sc b e < π.g.W) (he' : π.sc b e' < π.g.W) :
    1 - 2 * β ≤ |π.px b e - π.px b e'| := by
  have h1 := abs_le.1 (hG.nearX 0 (π.sc b e + 1) he)
  have h2 := abs_le.1 (hG.nearX 0 (π.sc b e' + 1) he')
  unfold px
  push_cast at h1 h2
  rcases lt_or_gt_of_ne h with hl | hl
  · have : (π.sc b e : ℝ) + 1 ≤ π.sc b e' := by exact_mod_cast hl
    rw [abs_sub_comm, le_abs]; left; linarith
  · have : (π.sc b e' : ℝ) + 1 ≤ π.sc b e := by exact_mod_cast hl
    rw [le_abs]; left; linarith

variable (π)

/-- The hypotenuse of a plug: its row and its two ends. -/
def pq (b : Fin π.nB) (e : Fin 2) : P × ℝ := (![-π.sg b, 1], -(π.sg b * π.px b e) + π.pl)
def pQ1 (b : Fin π.nB) (e : Fin 2) : P := ![π.px b e - π.pl / π.sg b, 0]
def pQ2 (b : Fin π.nB) (e : Fin 2) : P := ![π.px b e, π.pl]

variable {π}

theorem pq_mem (b : Fin π.nB) (e : Fin 2) : π.pq b e ∈ π.L0 (.plug b e) := by
  simp [pq, L0, plug]

theorem pQ_sub {b : Fin π.nB} (e : Fin 2) (hsg : 0 < π.sg b) :
    π.pQ2 b e - π.pQ1 b e = (π.pl / π.sg b) • ![1, π.sg b] := by
  ext i; fin_cases i <;> simp [pQ1, pQ2]; field_simp

theorem pQ1_mem {b : Fin π.nB} (e : Fin 2) (hsg : 0 < π.sg b) (hpl : 0 < π.pl) :
    π.pQ1 b e ∈ HSet (π.L0 (.plug b e)) := by
  rw [L0, mem_plug]
  simp only [pQ1, cons_val_zero, cons_val_one]
  have : 0 ≤ π.pl / π.sg b := by positivity
  refine ⟨le_rfl, by linarith, ?_⟩
  field_simp; linarith

theorem pQ2_mem {b : Fin π.nB} (e : Fin 2) (hpl : 0 < π.pl) :
    π.pQ2 b e ∈ HSet (π.L0 (.plug b e)) := by
  rw [L0, mem_plug]
  simp only [pQ2, cons_val_zero, cons_val_one]
  exact ⟨hpl.le, le_rfl, by linarith⟩

theorem pQ1_e {b : Fin π.nB} (e : Fin 2) (hsg : 0 < π.sg b) :
    (π.pq b e).1 ⬝ᵥ π.pQ1 b e = (π.pq b e).2 := by
  simp only [pq, pQ1, dot_vec, cons_val_zero, cons_val_one]; field_simp; ring

theorem pQ2_e (b : Fin π.nB) (e : Fin 2) : (π.pq b e).1 ⬝ᵥ π.pQ2 b e = (π.pq b e).2 := by
  simp only [pq, pQ2, dot_vec, cons_val_zero, cons_val_one]; ring

/-- The slot edge of `e'` is the plug edge of `e` moved by the difference of the columns. -/
theorem plug_line (hG : GridOK π.g β) {b : Fin π.nB} (e e' : Fin 2) (hsg : 0 < π.sg b)
    (hpl : 0 < π.pl) {k : Cell π.g.D} (hk0 : (k 0 : ℕ) = π.sc b e') (hk1 : (k 1 : ℕ) = 0) :
    ∀ x ∈ HSet (π.L0 (.cell k)), (π.slot b e').1 ⬝ᵥ x = (π.slot b e').2 →
      (π.pq b e).1 ⬝ᵥ (x - ![π.px b e' - π.px b e, 0]) = (π.pq b e).2 ∧
      (π.pQ2 b e - π.pQ1 b e) ⬝ᵥ π.pQ1 b e ≤
        (π.pQ2 b e - π.pQ1 b e) ⬝ᵥ (x - ![π.px b e' - π.px b e, 0]) ∧
      (π.pQ2 b e - π.pQ1 b e) ⬝ᵥ (x - ![π.px b e' - π.px b e, 0]) ≤
        (π.pQ2 b e - π.pQ1 b e) ⬝ᵥ π.pQ2 b e := by
  intro x hx hl
  obtain ⟨hx0, hx1, -⟩ := slot_x hG b e' hsg hk0 hk1 hx hl
  simp only [slot, dot_vec] at hl
  rw [pQ_sub e hsg, smul_dotProduct, smul_dotProduct, smul_dotProduct]
  simp only [pq, pQ1, pQ2, smul_eq_mul, dot_vec, cons_val_zero, cons_val_one, Pi.sub_apply,
    sub_zero]
  have hw : 0 < π.pl / π.sg b := div_pos hpl hsg
  set z := x 0 - π.px b e' with hz
  have hz0 : -(π.pl / π.sg b) ≤ z := by rw [hz]; linarith
  have hz1 : z ≤ 0 := by rw [hz]; linarith
  have hx1' : x 1 = π.sg b * z + π.pl := by rw [hz]; linarith
  have hsq : 0 ≤ 1 + π.sg b ^ 2 := by positivity
  have hm : (1 + π.sg b ^ 2) * -(π.pl / π.sg b) ≤ (1 + π.sg b ^ 2) * z :=
    mul_le_mul_of_nonneg_left hz0 hsq
  have hm' : (1 + π.sg b ^ 2) * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsq hz1
  have hpe : (1 + π.sg b ^ 2) * (π.pl / π.sg b) = π.pl / π.sg b + π.sg b * π.pl := by
    field_simp
  refine ⟨by rw [hx1']; ring, ?_, ?_⟩
  · apply mul_le_mul_of_nonneg_left _ hw.le
    rw [hx1']
    nlinarith
  · apply mul_le_mul_of_nonneg_left _ hw.le
    rw [hx1']
    nlinarith

/-- What a parallel row facing the plug hypotenuse is. -/
theorem plug_meet {M δ : ℝ} (hS : π.Sep M) (hT : π.g.nT = 0) (hAn : π.AncOK M δ)
    (hPl : π.PlugOK δ) (hG : GridOK π.g β) (b : Fin π.nB) (e : Fin 2) {j : PPc π}
    {q : P × ℝ} (hq : q ∈ π.L0 j) (h0 : q.1 ⬝ᵥ (π.pQ2 b e - π.pQ1 b e) = 0)
    (hneg : q.1 ⬝ᵥ (π.pq b e).1 < 0) {x : P} (hx : x ∈ HSet (π.L0 j)) (hxq : q.1 ⬝ᵥ x = q.2) :
    ∃ e', ∃ k : Cell π.g.D, j = .cell k ∧ (k 0 : ℕ) = π.sc b e' ∧ (k 1 : ℕ) = 0 ∧
      q = π.slot b e' ∧ π.px b e' - π.pl / π.sg b ≤ x 0 ∧ x 0 ≤ π.px b e' := by
  have hsg : 0 < π.sg b := by linarith [(hS.sg b).1]
  have hw : 0 < π.pl / π.sg b := div_pos hPl.pl0 hsg
  have h0' : q.1 ⬝ᵥ ![1, π.sg b] = 0 := by
    rw [pQ_sub e hsg, dotProduct_smul, smul_eq_mul] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · exact h
  obtain ⟨e', k, rfl, hk0, hk1, rfl⟩ := (plug_facts hS hT hAn hPl b hq).2.2 h0' hneg
  have := slot_x hG b e' hsg hk0 hk1 hx hxq
  exact ⟨e', k, rfl, hk0, hk1, rfl, this.1, this.2.1⟩

/-- Two points on slot edges of a bit within `1/2` are on the same slot. -/
theorem slot_same (hG : GridOK π.g β) {δ : ℝ} (hPl : π.PlugOK δ) (b : Fin π.nB) {e e' : Fin 2}
    (he : π.sc b e < π.g.W) (he' : π.sc b e' < π.g.W) (h3 : 3 ≤ π.sg b) {x x' : ℝ}
    (hx : π.px b e - π.pl / π.sg b ≤ x ∧ x ≤ π.px b e)
    (hx' : π.px b e' - π.pl / π.sg b ≤ x' ∧ x' ≤ π.px b e') (hxx : |x - x'| ≤ 1 / 2) :
    e = e' := by
  by_contra hne
  have hsc : π.sc b e ≠ π.sc b e' := by
    have := hPl.sce b
    fin_cases e <;> fin_cases e'
    · exact absurd rfl hne
    · exact this
    · exact fun h => this h.symm
    · exact absurd rfl hne
  have hsep := px_sep hG b hsc he he'
  have hβ := hG.β_lt
  have : π.pl / π.sg b ≤ π.pl / 3 := div_le_div_of_nonneg_left hPl.pl0.le (by norm_num) h3
  have := hPl.pl1
  have c := abs_le.1 hxx
  rw [le_abs] at hsep
  rcases hsep with h | h <;> linarith

end PT

namespace Cfg

variable {π : PT} {C : Cfg π} {r M δ β : ℝ}

/-- The strip estimate for the hypotenuse of a plug. -/
theorem plug_window (hC : C.OK r) (hS : π.Sep M) (hT : π.g.nT = 0) (hAn : π.AncOK M δ)
    (hPl : π.PlugOK δ) (b : Fin π.nB) (e : Fin 2) {t A : ℝ} (ht : 0 < t) (hA0 : 0 ≤ A)
    (hA : volume (HSet π.pocket \ ⋃ k, HSet (C.V k)) ≤ ENNReal.ofReal A) :
    volume {u ∈ Icc (0 : ℝ) 1 | ¬ Faces (C.obs (.plug b e)) (C.mp (.plug b e) (π.pQ1 b e))
        (C.mp (.plug b e) (π.pQ2 b e) - C.mp (.plug b e) (π.pQ1 b e)) (π.pq b e).1 t u} ≤
      ENNReal.ofReal (C.gC (.plug b e) A t (π.pl / π.sg b) δ (M ^ 2 + 12 * M + 5)) := by
  have hM := hS.M2
  obtain ⟨g3, gM⟩ := hS.sg b
  have hsg : 0 < π.sg b := by linarith
  have hpl := hPl.pl0
  have hδ0 := hAn.δ0
  have hδ2 := hAn.δ2
  have hs1 := hC.s1
  have h1s : 0 < 1 - C.s := by linarith
  set w := π.pl / π.sg b with hwd
  have hw : 0 < w := div_pos hpl hsg
  have hd := PT.pQ_sub (π := π) e hsg
  rw [← hwd] at hd
  set K : ℝ := M ^ 2 + 12 * M + 16 with hK
  set Λ := K / (δ * w) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hrow : ∀ a : P, (a ⬝ᵥ ![1, π.sg b] ≠ 0 → δ ≤ |a ⬝ᵥ ![1, π.sg b]|) →
      |a ⬝ᵥ ![-π.sg b, 1]| ≤ K → a ⬝ᵥ (π.pQ2 b e - π.pQ1 b e) ≠ 0 →
      |a ⬝ᵥ (π.pq b e).1| ≤ Λ * |a ⬝ᵥ (π.pQ2 b e - π.pQ1 b e)| := by
    intro a h1 h2 h3
    rw [hd, dotProduct_smul, smul_eq_mul] at h3 ⊢
    have h4 : a ⬝ᵥ ![1, π.sg b] ≠ 0 := fun h => h3 (by rw [h, mul_zero])
    have h5 := h1 h4
    rw [abs_mul, abs_of_pos hw, hΛ]
    calc |a ⬝ᵥ (π.pq b e).1| ≤ K := h2
      _ = K / (δ * w) * (w * δ) := by field_simp
      _ ≤ K / (δ * w) * (w * |a ⬝ᵥ ![1, π.sg b]|) := by gcongr
  have hΛt : ∀ j, ∀ q ∈ π.L0 j, q.1 ⬝ᵥ (π.pQ2 b e - π.pQ1 b e) ≠ 0 →
      |q.1 ⬝ᵥ (π.pq b e).1| ≤ Λ * |q.1 ⬝ᵥ (π.pQ2 b e - π.pQ1 b e)| := fun j q hq => by
    have := PT.plug_facts hS hT hAn hPl b hq
    exact hrow q.1 this.1 this.2.1
  have hΛe : ∀ i, ∀ q ∈ π.ext i, q.1 ⬝ᵥ (π.pQ2 b e - π.pQ1 b e) ≠ 0 →
      |q.1 ⬝ᵥ (π.pq b e).1| ≤ Λ * |q.1 ⬝ᵥ (π.pQ2 b e - π.pQ1 b e)| := fun i q hq => by
    have := PT.plug_ext hS hδ2 b i hq
    exact hrow q.1 (fun _ => this.1) this.2
  have hJ : 0 < |(π.pQ2 b e - π.pQ1 b e) 0 * (π.pq b e).1 1 -
      (π.pq b e).1 0 * (π.pQ2 b e - π.pQ1 b e) 1| := by
    rw [hd]
    simp only [PT.pq, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one]
    rw [show w * 1 * 1 - -π.sg b * (w * π.sg b) = w * (1 + π.sg b ^ 2) by ring]
    positivity
  have hface := facing hC (PT.pq_mem b e) (PT.pQ1_mem e hsg hpl) (PT.pQ2_mem e hpl)
    (PT.pQ1_e e hsg) (PT.pQ2_e b e) hJ ht hA0 hA hΛt hΛe hΛ0
  refine hface.trans (ENNReal.ofReal_le_ofReal ?_)
  have hdet : (1 - C.s) * w ≤ |(C.mp (.plug b e) (π.pQ2 b e) - C.mp (.plug b e) (π.pQ1 b e)) 0 *
      (π.pq b e).1 1 - (π.pq b e).1 0 *
        (C.mp (.plug b e) (π.pQ2 b e) - C.mp (.plug b e) (π.pQ1 b e)) 1| := by
    rw [C.mp_sub, hd]
    simp only [PT.pq, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one]
    rw [show (1 - C.s) * (w * 1) * 1 - -π.sg b * ((1 - C.s) * (w * π.sg b)) =
      (1 - C.s) * w * (1 + π.sg b ^ 2) by ring]
    rw [abs_of_pos (by positivity)]
    have := mul_nonneg (mul_nonneg h1s.le hw.le) (sq_nonneg (π.sg b))
    nlinarith
  unfold gC
  rw [abs_of_pos hw, show M ^ 2 + 12 * M + 5 + 11 = K by rw [hK]; ring]
  gcongr

/-- Coordinates from the two components along an edge and across it. -/
theorem coord_of {d0 n D : P} {γ t a m : ℝ} (hdn : d0 ⬝ᵥ n = 0) (hd0 : d0 ≠ 0) (hn0 : n ≠ 0)
    (hγ0 : 0 ≤ γ) (ht : 0 ≤ t) (h1 : |d0 ⬝ᵥ D| ≤ γ * (d0 ⬝ᵥ d0)) (h2 : 0 ≤ n ⬝ᵥ D)
    (h3 : n ⬝ᵥ D ≤ t * (n ⬝ᵥ n)) (i : Fin 2) (ha : |d0 i| ≤ a) (hm : |n i| ≤ m) :
    |D i| ≤ γ * a + t * m := by
  have hdd' := dot_self_pos hd0
  have hnn' := dot_self_pos hn0
  have hdec := decomp2 hdn hd0 hn0 D
  rw [hdec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have f1 : |d0 ⬝ᵥ D| / (d0 ⬝ᵥ d0) ≤ γ := by rw [div_le_iff₀ hdd']; exact h1
  have f2 : n ⬝ᵥ D / (n ⬝ᵥ n) ≤ t := by rw [div_le_iff₀ hnn']; exact h3
  have e1 := mul_le_mul f1 ha (abs_nonneg _) hγ0
  have e2 := mul_le_mul f2 hm (abs_nonneg _) ht
  rw [← abs_of_pos hdd', ← abs_div, ← abs_mul] at e1
  rw [← abs_of_nonneg (div_nonneg h2 hnn'.le), ← abs_mul] at e2
  exact (abs_add_le _ _).trans (add_le_add e1 e2)

/-- **A plug is glued to a slot of its bit**, once the cells are nearly fixed. -/
theorem plug_glue (hC : C.OK r) (hS : π.Sep M) (hT : π.g.nT = 0) (hAn : π.AncOK M δ)
    (hPl : π.PlugOK δ) (hG : GridOK π.g β) (b : Fin π.nB) (e : Fin 2) {t A ρ : ℝ} (ht : 0 < t)
    (hA0 : 0 ≤ A) (hA : volume (HSet π.pocket \ ⋃ k, HSet (C.V k)) ≤ ENNReal.ofReal A)
    (hγ1 : C.gC (.plug b e) A t (π.pl / π.sg b) δ (M ^ 2 + 12 * M + 5) < 1)
    (hcell : ∀ k, ∀ x ∈ HSet (π.L0 (.cell k)), |(C.mp (.cell k) x - x) 0| ≤ ρ)
    (hρ : ρ ≤ 1 / 10) (htM : t * M ≤ 1 / 10) :
    ∃ e', ∃ k : Cell π.g.D, (k 0 : ℕ) = π.sc b e' ∧ (k 1 : ℕ) = 0 ∧
      ∀ i, |(C.t (.cell k) - C.t (.plug b e) + C.s • (C.c (.cell k) - C.c (.plug b e)) +
        (1 - C.s) • ![π.px b e' - π.px b e, 0]) i| ≤
        C.gC (.plug b e) A t (π.pl / π.sg b) δ (M ^ 2 + 12 * M + 5) * π.pl + t * M := by
  have hM := hS.M2
  obtain ⟨g3, gM⟩ := hS.sg b
  have hsg : 0 < π.sg b := by linarith
  have hpl := hPl.pl0
  have hpl1 := hPl.pl1
  have hδ2 := hAn.δ2
  have hδ0 := hAn.δ0
  have hs1 := hC.s1
  have hs0 := hC.s0
  have h1s : 0 < 1 - C.s := by linarith
  set S : PPc π := .plug b e with hSd
  set γ := C.gC S A t (π.pl / π.sg b) δ (M ^ 2 + 12 * M + 5) with hγd
  have hγ := plug_window hC hS hT hAn hPl b e ht hA0 hA
  rw [← hSd, ← hγd] at hγ
  have hγ0 : 0 ≤ γ := by
    rw [hγd]; unfold gC
    have : 0 ≤ ∑ k, ((C.obs S k).length : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have : 0 ≤ M ^ 2 + 12 * M + 5 + 11 := by positivity
    positivity
  have hw : 0 < π.pl / π.sg b := div_pos hpl hsg
  have hw3 : π.pl / π.sg b ≤ π.pl / 3 := div_le_div_of_nonneg_left hpl.le (by norm_num) g3
  have hd := PT.pQ_sub (π := π) e hsg
  have hdQ : C.mp S (π.pQ2 b e) - C.mp S (π.pQ1 b e) = (1 - C.s) • (π.pQ2 b e - π.pQ1 b e) :=
    C.mp_sub S _ _
  have hpar : ∀ a : P, a ⬝ᵥ (C.mp S (π.pQ2 b e) - C.mp S (π.pQ1 b e)) = 0 →
      a ⬝ᵥ (π.pQ2 b e - π.pQ1 b e) = 0 := fun a h0 => by
    rw [hdQ, dotProduct_smul, smul_eq_mul] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · exact h
  have hparE : ∀ i, ∀ q ∈ π.ext i, q.1 ⬝ᵥ (π.pQ2 b e - π.pQ1 b e) ≠ 0 := fun i q hq h0 => by
    have := (PT.plug_ext hS hδ2 b i hq).1
    rw [hd, dotProduct_smul, smul_eq_mul] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · rw [h, abs_zero] at this; linarith
  -- the faced points
  have hmeet : ∀ u ∈ Icc (0 : ℝ) 1, Faces (C.obs S) (C.mp S (π.pQ1 b e))
      (C.mp S (π.pQ2 b e) - C.mp S (π.pQ1 b e)) (π.pq b e).1 t u →
      ∃ e', ∃ k : Cell π.g.D, (k 0 : ℕ) = π.sc b e' ∧ (k 1 : ℕ) = 0 ∧ ∃ s ∈ Icc 0 t, ∃ x : P,
        π.px b e' - π.pl / π.sg b ≤ x 0 ∧ x 0 ≤ π.px b e' ∧ x ∈ HSet (π.L0 (.cell k)) ∧
        pt (C.mp S (π.pQ1 b e)) (C.mp S (π.pQ2 b e) - C.mp S (π.pQ1 b e)) (π.pq b e).1 u s =
          C.mp (.cell k) x := by
    intro u _ hf
    rcases C.faces_cases hs1 hf with ⟨j, -, q, hq, hqd, hqn, s', hs', x, hx, hxq, hpx⟩ |
      ⟨i, q, hq, hqd, -⟩
    · obtain ⟨e', k, rfl, hk0, hk1, -, hx0, hx1⟩ :=
        PT.plug_meet hS hT hAn hPl hG b e hq (hpar _ hqd) hqn hx hxq
      exact ⟨e', k, hk0, hk1, s', hs', x, hx0, hx1, hx, hpx⟩
    · exact absurd (hpar _ hqd) (hparE i q hq)
  obtain ⟨u0, hu0, hf0⟩ := exists_of_window hγ0 hγ1 hγ
  obtain ⟨e', k', hk0, hk1, s0, hs0', x0, hxa, hxb, hx0, hpx0⟩ := hmeet u0 hu0 hf0
  refine ⟨e', k', hk0, hk1, ?_⟩
  have hk'W : π.sc b e' < π.g.W := by rw [← hk0]; exact (k' 0).isLt
  have huniq : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, j ≠ S → ∀ q ∈ π.L0 j,
      q.1 ⬝ᵥ (π.pQ2 b e - π.pQ1 b e) = 0 → q.1 ⬝ᵥ (π.pq b e).1 < 0 → ∀ s ∈ Icc 0 t,
      ∀ x ∈ HSet (π.L0 j), q.1 ⬝ᵥ x = q.2 →
      pt (C.mp S (π.pQ1 b e)) (C.mp S (π.pQ2 b e) - C.mp S (π.pQ1 b e)) (π.pq b e).1 u s =
        C.mp j x → j = .cell k' ∧ q = π.slot b e' := by
    intro u hu j _ q hq h0 hneg s hs x hx hxq hpx
    obtain ⟨e'', k'', rfl, hk0', hk1', rfl, hxa', hxb'⟩ :=
      PT.plug_meet hS hT hAn hPl hG b e hq h0 hneg hx hxq
    have hcl := PT.pt_close (x₀ := C.mp S (π.pQ1 b e))
      (d := C.mp S (π.pQ2 b e) - C.mp S (π.pQ1 b e)) (n := (π.pq b e).1) hu hu0 hs hs0' 0
    rw [hpx, hpx0] at hcl
    have hd0 : |(C.mp S (π.pQ2 b e) - C.mp S (π.pQ1 b e)) 0| ≤ π.pl / π.sg b := by
      rw [hdQ, hd]
      simp only [Pi.smul_apply, smul_eq_mul, cons_val_zero, mul_one]
      rw [abs_mul, abs_of_pos h1s, abs_of_pos hw]
      nlinarith
    have hn0 : t * |(π.pq b e).1 0| ≤ 1 / 10 := by
      simp only [PT.pq, cons_val_zero, abs_neg, abs_of_pos hsg]
      nlinarith
    have c1 := abs_le.1 (hcell k'' x hx)
    have c2 := abs_le.1 (hcell k' x0 hx0)
    have c3 := abs_le.1 hcl
    simp only [Pi.sub_apply] at c1 c2
    have hee : e'' = e' := PT.slot_same hG hPl b (by rw [← hk0']; exact (k'' 0).isLt) hk'W g3
      ⟨hxa', hxb'⟩ ⟨hxa, hxb⟩ (abs_le.2 ⟨by linarith, by linarith⟩)
    subst hee
    have : k'' = k' := cell_ext 0 (Fin.ext (by omega)) (Fin.ext (by
      show (k'' (Fin.rev 0) : ℕ) = k' (Fin.rev 0)
      have : (Fin.rev (0 : Fin 2)) = 1 := rfl
      rw [this]; omega))
    exact ⟨by rw [this], rfl⟩
  have hext : ∀ i, ∀ q ∈ π.ext i, q.1 ⬝ᵥ (π.pQ2 b e - π.pQ1 b e) = 0 →
      ¬ q.1 ⬝ᵥ (π.pq b e).1 < 0 := fun i q hq h0 => absurd h0 (hparE i q hq)
  have hQ : π.pQ1 b e ≠ π.pQ2 b e := by
    intro h
    have := congrFun h 1
    simp [PT.pQ1, PT.pQ2] at this
    linarith
  obtain ⟨g1, g2, g3'⟩ := glue_off hC (PT.pq_mem b e) hQ (PT.pQ1_e e hsg) (PT.pQ2_e b e)
    (PT.plug_line hG e e' hsg hpl hk0 hk1) huniq hext hγ0 hγ1 hγ
  have hdn : (π.pQ2 b e - π.pQ1 b e) ⬝ᵥ (π.pq b e).1 = 0 := by
    rw [dotProduct_comm, dotProduct_sub, PT.pQ1_e e hsg, PT.pQ2_e b e, sub_self]
  have hd0 : π.pQ2 b e - π.pQ1 b e ≠ 0 := sub_ne_zero.2 hQ.symm
  have hn0 : (π.pq b e).1 ≠ 0 := hC.nz S _ (PT.pq_mem b e)
  have hdd' := dot_self_pos hd0
  intro i
  refine coord_of hdn hd0 hn0 hγ0 ht.le ?_ g2 g3' i ?_ ?_
  · refine g1.trans ?_
    have : (1 - C.s) * ((π.pQ2 b e - π.pQ1 b e) ⬝ᵥ (π.pQ2 b e - π.pQ1 b e)) ≤
        (π.pQ2 b e - π.pQ1 b e) ⬝ᵥ (π.pQ2 b e - π.pQ1 b e) := by nlinarith
    exact mul_le_mul_of_nonneg_left this hγ0
  · rw [hd]
    have hw' : π.pl / π.sg b * π.sg b = π.pl := by field_simp
    fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      cons_val_zero, cons_val_one, mul_one, abs_mul, abs_of_pos hw, abs_of_pos hsg]
    · linarith
    · linarith
  · fin_cases i <;> simp only [PT.pq, Fin.zero_eta, Fin.mk_one, cons_val_zero, cons_val_one,
      abs_neg, abs_of_pos hsg, abs_one]
    · exact gM
    · linarith

/-- **Two plugs of a bit are not glued to the same slot**: the center of one would lie in the
other. -/
theorem plug_inj (hC : C.OK r) {b : Fin π.nB} {e1 e2 e' : Fin 2} {K : PPc π} {ε : ℝ}
    (h1 : ∀ i, |(C.t K - C.t (.plug b e1) + C.s • (C.c K - C.c (.plug b e1)) +
      (1 - C.s) • ![π.px b e' - π.px b e1, 0]) i| ≤ ε)
    (h2 : ∀ i, |(C.t K - C.t (.plug b e2) + C.s • (C.c K - C.c (.plug b e2)) +
      (1 - C.s) • ![π.px b e' - π.px b e2, 0]) i| ≤ ε)
    (hε : 2 * ε < (1 - C.s) * r) : e1 = e2 := by
  by_contra hne
  have hj : (PPc.plug b e2 : PPc π) ≠ .plug b e1 := fun h => hne (PPc.plug.inj h).2.symm
  refine hC.not_mem_of_interior hj (hC.center_mem_interior (.plug b e1)) ?_
  intro q' hq'
  obtain ⟨q, hq, rfl⟩ := C.mem_V.1 hq'
  -- the corresponding row of the first plug
  set u : P := ![π.px b e2 - π.px b e1, 0] with hu
  have hrow : ∃ q₁ ∈ π.L0 (.plug b e1), q₁.1 = q.1 ∧ q₁.2 = q.2 - q.1 ⬝ᵥ u := by
    simp only [PT.L0, PT.plug, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨(![0, -1], 0), by simp [PT.L0, PT.plug], rfl, by simp [hu]⟩
    · exact ⟨(![1, 0], π.px b e1), by simp [PT.L0, PT.plug], rfl, by simp [hu]⟩
    · exact ⟨(![-π.sg b, 1], -(π.sg b * π.px b e1) + π.pl), by simp [PT.L0, PT.plug], rfl,
        by simp [hu]; ring⟩
  obtain ⟨q₁, hq₁, e1q, e2q⟩ := hrow
  have hm := hC.margin (.plug b e1) q₁ hq₁
  rw [e1q, e2q] at hm
  have hw : 0 < wt q.1 := wt_pos (hC.nz _ q hq)
  set D1 := C.t K - C.t (.plug b e1) + C.s • (C.c K - C.c (.plug b e1)) +
    (1 - C.s) • ![π.px b e' - π.px b e1, 0] with hD1
  set D2 := C.t K - C.t (.plug b e2) + C.s • (C.c K - C.c (.plug b e2)) +
    (1 - C.s) • ![π.px b e' - π.px b e2, 0] with hD2
  have hdot : |q.1 ⬝ᵥ (D2 - D1)| ≤ wt q.1 * (2 * ε) := by
    rw [dot_two]
    unfold wt
    have a0 : |(D2 - D1) 0| ≤ 2 * ε := by
      simp only [Pi.sub_apply]
      have := abs_sub (D2 0) (D1 0); linarith [h1 0, h2 0]
    have a1 : |(D2 - D1) 1| ≤ 2 * ε := by
      simp only [Pi.sub_apply]
      have := abs_sub (D2 1) (D1 1); linarith [h1 1, h2 1]
    calc |q.1 0 * (D2 - D1) 0 + q.1 1 * (D2 - D1) 1|
        ≤ |q.1 0| * |(D2 - D1) 0| + |q.1 1| * |(D2 - D1) 1| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |q.1 0| * (2 * ε) + |q.1 1| * (2 * ε) := by gcongr
      _ = (|q.1 0| + |q.1 1|) * (2 * ε) := by ring
  -- the key identity
  have hv : ![π.px b e' - π.px b e1, 0] - ![π.px b e' - π.px b e2, 0] = u := by
    rw [hu]; ext i; fin_cases i <;> simp
  have d1 : q.1 ⬝ᵥ D1 = q.1 ⬝ᵥ C.t K - q.1 ⬝ᵥ C.t (.plug b e1) +
      C.s * (q.1 ⬝ᵥ C.c K - q.1 ⬝ᵥ C.c (.plug b e1)) +
      (1 - C.s) * (q.1 ⬝ᵥ ![π.px b e' - π.px b e1, 0]) := by
    simp only [hD1, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have d2 : q.1 ⬝ᵥ D2 = q.1 ⬝ᵥ C.t K - q.1 ⬝ᵥ C.t (.plug b e2) +
      C.s * (q.1 ⬝ᵥ C.c K - q.1 ⬝ᵥ C.c (.plug b e2)) +
      (1 - C.s) * (q.1 ⬝ᵥ ![π.px b e' - π.px b e2, 0]) := by
    simp only [hD2, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have dv : q.1 ⬝ᵥ ![π.px b e' - π.px b e1, 0] - q.1 ⬝ᵥ ![π.px b e' - π.px b e2, 0] =
      q.1 ⬝ᵥ u := by rw [← dotProduct_sub, hv]
  have dmp : q.1 ⬝ᵥ C.mp (.plug b e1) (C.c (.plug b e1)) =
      q.1 ⬝ᵥ C.c (.plug b e1) + q.1 ⬝ᵥ C.t (.plug b e1) := by
    simp only [Cfg.mp, sub_self, smul_zero, add_zero, dotProduct_add]
  have key : q.1 ⬝ᵥ C.mp (.plug b e1) (C.c (.plug b e1)) -
      ((1 - C.s) * (q.2 + q.1 ⬝ᵥ C.t (.plug b e2)) +
        C.s * (q.1 ⬝ᵥ (C.c (.plug b e2) + C.t (.plug b e2)))) =
      (1 - C.s) * (q.1 ⬝ᵥ C.c (.plug b e1) + q.1 ⬝ᵥ u - q.2) + q.1 ⬝ᵥ (D2 - D1) := by
    rw [dmp, dotProduct_sub, d1, d2, dotProduct_add, ← dv]
    ring
  have hs1 := hC.s1
  have hs0 := hC.s0
  have h1s : 0 < 1 - C.s := by linarith
  have hr := hC.r0
  have hneg : (1 - C.s) * (q.1 ⬝ᵥ C.c (.plug b e1) + q.1 ⬝ᵥ u - q.2) ≤
      -((1 - C.s) * (r * wt q.1)) := by
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (by linarith) h1s.le
  have hε' : wt q.1 * (2 * ε) < wt q.1 * ((1 - C.s) * r) := mul_lt_mul_of_pos_left hε hw
  have := abs_le.1 hdot
  show q.1 ⬝ᵥ C.mp (.plug b e1) (C.c (.plug b e1)) ≤
    (1 - C.s) * (q.2 + q.1 ⬝ᵥ C.t (.plug b e2)) + C.s * (q.1 ⬝ᵥ (C.c (.plug b e2) +
      C.t (.plug b e2)))
  nlinarith

/-- A template plug lies in `[0, N]²`. -/
theorem _root_.Hull.Per.PT.plug_abs {π : PT} {β M δ : ℝ} (hG : GridOK π.g β) (hS : π.Sep M)
    (hPl : π.PlugOK δ) (b : Fin π.nB) (e : Fin 2) {y : P} (hy : y ∈ HSet (π.L0 (.plug b e)))
    (i : Fin 2) : |y i| ≤ π.N := by
  rw [PT.L0, PT.mem_plug] at hy
  obtain ⟨h1, h2, h3⟩ := hy
  obtain ⟨g3, -⟩ := hS.sg b
  have hpl1 := hPl.pl1
  have hW := hPl.scW b e
  have hx1 := hG.X_leW (r := 0) (s := π.sc b e + 1) (by omega)
  have hx0 : π.g.X 0 0 + 1 - 3 * β ≤ π.g.X 0 1 := hG.X_lt (by omega) (by have := hG.W2; omega)
  have hx01 : π.g.X 0 1 ≤ π.g.X 0 (π.sc b e + 1) := hG.X_le (by omega) (by omega)
  rw [hG.X0] at hx0
  have hβ := hG.β_lt
  have hW2 : (2 : ℝ) ≤ π.g.W := by exact_mod_cast hG.W2
  unfold PT.px at h2 h3
  have h4 : π.sg b * (π.g.X 0 (π.sc b e + 1) - y 0) ≤ π.pl := by linarith
  have h5 : π.g.X 0 (π.sc b e + 1) - y 0 ≤ 1 / 30 := by nlinarith
  have h6 : y 1 ≤ π.pl := by nlinarith
  unfold PT.N
  fin_cases i
  · simp only [Fin.zero_eta]; rw [abs_le]; constructor <;> linarith
  · simp only [Fin.mk_one]; rw [abs_le]; constructor <;> linarith

/-- **The plugs in numbers.** -/
theorem plug_bnd (hC : C.OK r) (hP : π.Good β gm δ M wm κ Vs) (hPl : π.PlugOK δ) {τ : ℝ}
    (hτ : 0 < τ) (hτ2 : τ ≤ 1 / 2) (hs : C.s ≤ τ ^ 2) (hτc : τ * π.Kc M δ ≤ wm / 2)
    (hτj : τ * π.Kc (M ^ 2 + 12 * M + 5) δ ≤ wm / 2)
    (hτH : τ * π.KH M ≤ 1 / 16) (hEb : π.Eb M δ τ Vs ≤ κ / 4) (hρ : τ * π.Kj M δ ≤ 1 / 10)
    (hτM : τ * M ≤ 1 / 10) (hcl : 12 * π.Eb M δ τ Vs + 4 * π.N * τ ^ 2 ≤ 1 / 10)
    (hτP : τ * π.Kc (M ^ 2 + 12 * M + 5) δ * M < π.pl) (b : Fin π.nB) (e : Fin 2) :
    ∃ e', ∃ k : Cell π.g.D, (k 0 : ℕ) = π.sc b e' ∧ (k 1 : ℕ) = 0 ∧
      ∀ i, |(C.t (.cell k) - C.t (.plug b e) + C.s • (C.c (.cell k) - C.c (.plug b e)) +
        (1 - C.s) • ![π.px b e' - π.px b e, 0]) i| ≤
        τ * M * (π.Kc (M ^ 2 + 12 * M + 5) δ + 1) := by
  have hs0 := hC.s0
  have hs2 : C.s ≤ 1 / 2 := by nlinarith
  have hN := hP.N0
  have hM := hP.sep.M2
  obtain ⟨g3, gM⟩ := hP.sep.sg b
  have hsg : 0 < π.sg b := by linarith
  have hpl := hPl.pl0
  have hδ0 := hP.δ0
  have hw : 0 < π.pl / π.sg b := div_pos hpl hsg
  have hM' : (0 : ℝ) ≤ M ^ 2 + 12 * M + 5 + 11 := by positivity
  have hg := gC_numP (S := .plug b e) (N' := π.N) hC hδ0 hM' hτ hs hs2 hw.ne'
  rw [abs_of_pos hw] at hg
  have hKc : π.Kc (M ^ 2 + 12 * M + 5) δ = 144 * π.N ^ 2 +
      2 * π.Rb * (M ^ 2 + 12 * M + 5 + 11) / δ := rfl
  rw [← hKc] at hg
  set K' := π.Kc (M ^ 2 + 12 * M + 5) δ with hK'
  set γ := C.gC (.plug b e) (72 * C.s * π.N ^ 2) τ (π.pl / π.sg b) δ (M ^ 2 + 12 * M + 5)
    with hγd
  have hK'0 : 0 ≤ K' := by
    rw [hK']; unfold PT.Kc; have := π.Rb_nonneg; positivity
  have hγ0 : 0 ≤ γ := by
    rw [hγd]; unfold gC
    have : 0 ≤ ∑ k, ((C.obs (.plug b e) k).length : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have : 0 ≤ 72 * C.s * π.N ^ 2 := by positivity
    have : 0 < 1 - C.s := by linarith
    positivity
  have hwM : π.pl / M ≤ π.pl / π.sg b := div_le_div_of_nonneg_left hpl.le hsg gM
  have hτK : τ * K' < π.pl / M := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hγ1 : γ < 1 := by
    by_contra hc
    push Not at hc
    have : π.pl / π.sg b ≤ γ * (π.pl / π.sg b) := le_mul_of_one_le_left hw.le hc
    linarith
  have hEb0 := Eb_pos hP hτ
  have hcell : ∀ k, ∀ x ∈ HSet (π.L0 (.cell k)), |(C.mp (.cell k) x - x) 0| ≤
      12 * π.Eb M δ τ Vs + 4 * π.N * τ ^ 2 := by
    intro k x hx
    have ht := grid_rigid hC hP hτ hτ2 hs hτc hτj hτH hEb hρ k 0
    have hc := hC.c_abs hP (j := .cell k) rfl 0
    have hxb := PT.full_sq hP.cov k (PT.cell_sub_full k hx)
    have e : (C.mp (.cell k) x - x) 0 = C.t (.cell k) 0 + C.s * (C.c (.cell k) 0 - x 0) := by
      simp only [Cfg.mp, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hs0]
    have : |C.c (.cell k) 0 - x 0| ≤ 4 * π.N := by
      have := abs_le.1 hc
      rw [abs_le]; constructor <;> linarith [hxb.1, hxb.2.1]
    have : C.s * |C.c (.cell k) 0 - x 0| ≤ τ ^ 2 * (4 * π.N) :=
      mul_le_mul hs this (abs_nonneg _) (by positivity)
    linarith
  obtain ⟨e', k, hk0, hk1, hb⟩ := plug_glue hC hP.sep hP.cov.nT hP.anc hPl hP.cov.grid b e hτ
    (by positivity) (uncov_num hC hP) hγ1 hcell hcl hτM
  refine ⟨e', k, hk0, hk1, fun i => (hb i).trans ?_⟩
  have h1 : γ * π.pl ≤ τ * K' * M := by
    have e : γ * π.pl = γ * (π.pl / π.sg b) * π.sg b := by field_simp
    rw [e]
    calc γ * (π.pl / π.sg b) * π.sg b ≤ τ * K' * π.sg b :=
          mul_le_mul_of_nonneg_right hg hsg.le
      _ ≤ τ * K' * M := mul_le_mul_of_nonneg_left gM (by positivity)
  nlinarith

/-- **The rigidity of the upper pocket.** Under the design conditions and a shrink ratio at most
`τ²`, the fillers, the cells and the notched pieces (cut triangles and anchors) are near their
template positions, and the plugs of each bit are near the template positions of the plugs of that
bit up to a permutation (the bit). -/
theorem pocket_rigid (hC : C.OK r) (hP : π.Good β gm δ M wm κ Vs) (hPl : π.PlugOK δ) {τ : ℝ}
    (hτ : 0 < τ) (hτ2 : τ ≤ 1 / 2) (hs : C.s ≤ τ ^ 2) (hτc : τ * π.Kc M δ ≤ wm / 2)
    (hτj : τ * π.Kc (M ^ 2 + 12 * M + 5) δ ≤ wm / 2)
    (hτH : τ * π.KH M ≤ 1 / 16) (hEb : π.Eb M δ τ Vs ≤ κ / 4) (hρ : τ * π.Kj M δ ≤ 1 / 10)
    (hτM : τ * M ≤ 1 / 10) (hcl : 12 * π.Eb M δ τ Vs + 4 * π.N * τ ^ 2 ≤ 1 / 10)
    (hτP : τ * π.Kc (M ^ 2 + 12 * M + 5) δ * M < π.pl)
    (hr : 4 * (τ * M * (π.Kc (M ^ 2 + 12 * M + 5) δ + 1)) < r) :
    (∀ i, |C.t .fLow i| ≤ τ * π.Kf M ∧ |C.t .fRight i| ≤ τ * π.Kf M) ∧
    (∀ k i, |C.t (.cell k) i| ≤ 12 * π.Eb M δ τ Vs) ∧
    (∀ z : PT.NtI π, ∀ i, |C.t (π.pcN z) i| ≤ 12 * π.Eb M δ τ Vs + τ * π.Kn M δ) ∧
    ∃ σ : Fin π.nB → Equiv.Perm (Fin 2), ∀ b e i,
      |(C.t (.plug b e) - (1 - C.s) • ![π.px b (σ b e) - π.px b e, 0]) i| ≤
        12 * π.Eb M δ τ Vs + 4 * π.N * τ ^ 2 + τ * M * (π.Kc (M ^ 2 + 12 * M + 5) δ + 1) := by
  have hs0 := hC.s0
  have hs2 : C.s ≤ 1 / 2 := by nlinarith
  have hN := hP.N0
  have hcell := grid_rigid hC hP hτ hτ2 hs hτc hτj hτH hEb hρ
  refine ⟨?_, hcell, ?_, ?_⟩
  · rcases fill_bnd hC hP hτ hτ2 hs hτH with hd | hr'
    · exact hd
    · exact (not_rev hC hP hτ hτ2 hs hτc hEb (fun i => (hr' i).1) (fun i => (hr' i).2)).elim
  · intro z i
    obtain ⟨k, hk⟩ := PT.exists_ncut hP.cut hP.anc (by have := hP.cov.grid.H3; omega)
      (by have := hP.cov.grid.W2; omega) z
    have h1 := notch_bnd hC hP hτ hτ2 hs hτc hk i
    have h2 := hcell k i
    simp only [Pi.sub_apply] at h1
    have := abs_sub (C.t (.cell k) i) (C.t (π.pcN z) i)
    calc |C.t (π.pcN z) i| = |C.t (.cell k) i - (C.t (.cell k) i - C.t (π.pcN z) i)| := by
          ring_nf
      _ ≤ |C.t (.cell k) i| + |C.t (.cell k) i - C.t (π.pcN z) i| := abs_sub _ _
      _ ≤ _ := add_le_add h2 h1
  · set ε := τ * M * (π.Kc (M ^ 2 + 12 * M + 5) δ + 1) with hε
    choose f k hk0 hk1 hb using fun b e =>
      plug_bnd hC hP hPl hτ hτ2 hs hτc hτj hτH hEb hρ hτM hcl hτP b e
    have hinj : ∀ b, Function.Injective (f b) := by
      intro b e1 e2 he
      have hkk : k b e2 = k b e1 := cell_ext 0 (Fin.ext (by rw [hk0, hk0, he]))
        (Fin.ext (by
          show (k b e2 (Fin.rev 0) : ℕ) = k b e1 (Fin.rev 0)
          have : (Fin.rev (0 : Fin 2)) = 1 := rfl
          rw [this, hk1, hk1]))
      have h1 := hb b e1
      have h2 := hb b e2
      rw [hkk, ← he] at h2
      refine plug_inj hC h1 h2 ?_
      have hr0 := hC.r0
      nlinarith
    refine ⟨fun b => Equiv.ofBijective (f b) (Finite.injective_iff_bijective.1 (hinj b)),
      fun b e i => ?_⟩
    simp only [Equiv.ofBijective_apply]
    have h1 := hb b e i
    have h2 := hcell (k b e) i
    have hcK := hC.c_abs hP (j := .cell (k b e)) rfl i
    have hcP := PT.plug_abs hP.cov.grid hP.sep hPl b e (hC.c_mem (.plug b e)) i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    have hc : C.s * |C.c (.cell (k b e)) i - C.c (.plug b e) i| ≤ τ ^ 2 * (4 * π.N) := by
      have : |C.c (.cell (k b e)) i - C.c (.plug b e) i| ≤ 4 * π.N := by
        have := abs_sub (C.c (.cell (k b e)) i) (C.c (.plug b e) i); linarith
      exact mul_le_mul hs this (abs_nonneg _) (by positivity)
    have e : C.t (.plug b e) i - (1 - C.s) * (![π.px b (f b e) - π.px b e, 0] : P) i =
        C.t (.cell (k b e)) i + C.s * (C.c (.cell (k b e)) i - C.c (.plug b e) i) -
          (C.t (.cell (k b e)) i - C.t (.plug b e) i +
            C.s * (C.c (.cell (k b e)) i - C.c (.plug b e) i) +
            (1 - C.s) * (![π.px b (f b e) - π.px b e, 0] : P) i) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) h1).trans ?_
    rw [abs_mul, abs_of_nonneg hs0]
    linarith

end Cfg

end

end Hull.Per
