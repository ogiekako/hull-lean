import Cham.TmplPost

/-!
# Mates in the template

After the frame lemma, each anchor moves with the two cells it was cut from, each top triangle
with its two cells, and two cells meeting at a junction of the first row or the first column move
together. Each case is an application of `glue`: the facet has a unique mate among all normals of
the pieces (by the distinctness of the slopes and of the anchor and top parameters), the mate's
facet lies in the segment, and the facet is interior to the union (`OK.hint`).
-/

namespace Hull.Cham

open Set Matrix

noncomputable section

namespace Tmpl

variable {τ : Tmpl} {β γ : ℝ}

theorem cellEq {a b : Cell τ.D} (h0 : (a 0 : ℕ) = b 0) (h1 : (a 1 : ℕ) = b 1) : a = b :=
  cell_ext 0 (Fin.ext h0) (Fin.ext h1)

theorem smul_coords {v : P} {μ c d : ℝ} (h : v = μ • ![c, d]) : v 0 = μ * c ∧ v 1 = μ * d :=
  ⟨by rw [h]; simp, by rw [h]; simp⟩

namespace OK

variable (h : τ.OK β γ)
include h

/-- The anchor and top cuts are strict at points of a full cell away from the sides and the top. -/
theorem extra_strict {s r : ℕ} {y : P} (hy : y ∈ HSet (τ.full s r)) (h0 : 1 / 100 ≤ y 0)
    (h1 : y 0 ≤ τ.W - 1 / 100) (h2 : y 1 ≤ τ.H - 1 / 2) :
    ∀ q ∈ τ.extra s r, q.1 ⬝ᵥ y < q.2 := by
  obtain ⟨f1, f2, f3, f4⟩ := full_rect hy
  intro q hq
  rcases mem_extra_iff.1 hq with ⟨i, hi⟩ | ⟨j, hj⟩
  · have ha := h.aL_pos i
    have ha' := h.aL_le i
    have hb := h.aR_pos i
    have hb' := h.aR_le i
    rcases hi with ⟨rfl, hri, rfl⟩ | ⟨rfl, hri, rfl⟩ | ⟨hsW, hri, rfl⟩ | ⟨hsW, hri, rfl⟩ <;>
      simp only [cutLlo, cutLup, cutRlo, cutRup, dot_vec]
    · rw [hri]
      have := mul_le_mul_of_nonneg_left f4 ha.le
      linarith
    · rw [hri]
      have := mul_le_mul_of_nonneg_left f3 ha.le
      linarith
    · obtain rfl : s = τ.W - 1 := by omega
      rw [hri]
      have := mul_le_mul_of_nonneg_left f4 hb.le
      linarith
    · obtain rfl : s = τ.W - 1 := by omega
      rw [hri]
      have := mul_le_mul_of_nonneg_left f3 hb.le
      linarith
  · have hg := h.g_gt j
    rcases hj with ⟨hrH, hsj, rfl⟩ | ⟨hrH, hsj, rfl⟩ <;> simp only [cutTl, cutTr, dot_vec]
    · obtain rfl : r = τ.H - 1 := by omega
      rw [hsj]
      have := mul_le_mul_of_nonneg_left f2 (by linarith : (0 : ℝ) ≤ τ.g j)
      linarith
    · obtain rfl : r = τ.H - 1 := by omega
      rw [hsj]
      have := mul_le_mul_of_nonneg_left f1 (by linarith : (0 : ℝ) ≤ τ.g j)
      linarith

theorem mem_cell_of_full {s r : ℕ} {y : P} (hy : y ∈ HSet (τ.full s r)) (h0 : 1 / 100 ≤ y 0)
    (h1 : y 0 ≤ τ.W - 1 / 100) (h2 : y 1 ≤ τ.H - 1 / 2) : y ∈ HSet (τ.cell s r) :=
  mem_cell.2 ⟨hy, fun q hq => (h.extra_strict hy h0 h1 h2 q hq).le⟩

variable {t : Pc τ → P} (hp : Post τ t)
include hp

/-! ## Anchors on the left -/

theorem glue_ancL_up (i : Fin τ.nA) (c : Cell τ.D) (hc0 : (c 0 : ℕ) = 0)
    (hc1 : (c 1 : ℕ) = τ.ar i) : t (.ancL i) = t (.cell c) := by
  have ha := h.aL_pos i
  have ha' := h.aL_le i
  set a := τ.aL i with hadef
  set y0 := τ.Y (τ.ar i) 0 with hy0def
  have hp1 : (![0, y0 + 1 / 5] : P) ∈ HSet (τ.L0 (.ancL i)) := by
    rw [L0, mem_ancL]; simp only [v0, v1]; refine ⟨le_rfl, by linarith, by linarith⟩
  have hp2 : (![a / 5, y0] : P) ∈ HSet (τ.L0 (.ancL i)) := by
    rw [L0, mem_ancL]; simp only [v0, v1]; refine ⟨by linarith, by linarith, by linarith⟩
  refine glue (L0 := τ.L0) hp.disj (a := .ancL i) (c := .cell c)
    (qa := (![1, a], a * (y0 + 1 / 5))) (qc := τ.cutLup i)
    (by simp [L0, Tmpl.ancL, hadef, hy0def]) (ne_zero_of_fst one_ne_zero) hp1 hp2
    (by simp only [dot_vec, v0, v1]; ring) (by simp only [dot_vec, v0, v1]; ring) ?_ ?_ ?_
    (h.hint hp (a := .ancL i) trivial hp1 hp2 (by simp only [v1]; linarith))
  · intro q hq
    simp only [L0, Tmpl.ancL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · right; right; simp only [dot_vec, v0, v1]; linarith
    · right; left; simp only [dot_vec, v0, v1]; linarith
    · left; rfl
  · intro k _ q hq μ hμ he
    obtain ⟨e0, e1⟩ := smul_coords he
    have hμa := mul_pos hμ ha
    rcases normal_cases hq with hax | hsl | ⟨c', rfl, h1, h2, rfl⟩ | ⟨c', rfl, h1, h2, rfl⟩ |
      ⟨c', i', rfl, h1, h2, rfl⟩ | ⟨c', i', rfl, h1, h2, rfl⟩ | ⟨c', i', rfl, h1, h2, rfl⟩ |
      ⟨c', i', rfl, h1, h2, rfl⟩ | ⟨c', j, rfl, h1, h2, rfl⟩ | ⟨c', j, rfl, h1, h2, rfl⟩ |
      ⟨i', rfl, hq1⟩ | ⟨i', rfl, hq1⟩ | ⟨j, rfl, hq1⟩
    · exfalso
      rcases hax with e | e
      · rw [e] at e0; linarith
      · rw [e] at e1; linarith
    · exfalso
      rcases hsl with e | e | e | e <;> rw [e] at e0 e1 <;> simp only [v0, v1] at e0 e1
      · have : μ = 1 := by linarith
        subst this; linarith
      · linarith
      · linarith
      · linarith
    · exfalso
      simp only [BL, v0, v1] at e0 e1
      have hle := h.lam_le _ _ h1 (cell_lt c').2 h2 (cell_lt c').1
      have : μ = τ.lam (c' 1) (c' 0) := by linarith
      subst this
      nlinarith
    · exfalso
      simp only [TR, v0, v1] at e0 e1
      have := h.lam_pos _ _ (by omega) h1 (by omega) h2
      linarith
    · exfalso
      simp only [cutLlo, v0, v1] at e0 e1
      have := h.aL_pos i'
      linarith
    · simp only [cutLup, v0, v1] at e0 e1
      have : μ = 1 := by linarith
      subst this
      have hi : i' = i := h.aL_inj (by linarith)
      subst hi
      exact ⟨congrArg Pc.cell (cellEq (by rw [h1, hc0]) (by rw [← h2, hc1])), rfl⟩
    · exfalso; simp only [cutRlo, v0, v1] at e0 e1; linarith
    · exfalso; simp only [cutRup, v0, v1] at e0 e1; linarith
    · exfalso; simp only [cutTl, v0, v1] at e0 e1; linarith
    · exfalso; simp only [cutTr, v0, v1] at e0 e1; linarith
    · exfalso
      rcases hq1 with e | e <;> rw [e] at e0 e1 <;> simp only [v0, v1] at e0 e1 <;> linarith
    · exfalso
      have hne := h.aLR i i'
      have := h.aR_pos i'
      rcases hq1 with e | e <;> rw [e] at e0 e1 <;> simp only [v0, v1] at e0 e1
      · have : μ = 1 := by linarith
        subst this
        exact hne (by linarith)
      · linarith
    · exfalso
      have := h.g_lt j
      have := h.g_gt j
      rcases hq1 with e | e <;> rw [e] at e0 e1 <;> simp only [v0, v1] at e0 e1
      · have : μ = τ.g j := by linarith
        subst this
        nlinarith
      · linarith
  · intro y hy he
    rw [L0] at hy
    have hf := cell_sub_full hy
    rw [hc0, hc1] at hf
    obtain ⟨f1, -, f3, -⟩ := full_rect hf
    rw [h.X0] at f1
    simp only [cutLup, dot_vec] at he
    have hθ : 0 ≤ y0 + 1 / 5 - y 1 := by
      by_contra hc
      push Not at hc
      nlinarith
    rw [segment_eq_image']
    refine ⟨5 * (y0 + 1 / 5 - y 1), ⟨by linarith, by linarith⟩, ?_⟩
    funext j
    fin_cases j <;> simp <;> linarith

theorem glue_ancL_lo (i : Fin τ.nA) (c : Cell τ.D) (hc0 : (c 0 : ℕ) = 0)
    (hc1 : (c 1 : ℕ) + 1 = τ.ar i) : t (.ancL i) = t (.cell c) := by
  have ha := h.aL_pos i
  have ha' := h.aL_le i
  set a := τ.aL i with hadef
  set y0 := τ.Y (τ.ar i) 0 with hy0def
  have hp1 : (![0, y0 - 1 / 5] : P) ∈ HSet (τ.L0 (.ancL i)) := by
    rw [L0, mem_ancL]; simp only [v0, v1]; refine ⟨le_rfl, by linarith, by linarith⟩
  have hp2 : (![a / 5, y0] : P) ∈ HSet (τ.L0 (.ancL i)) := by
    rw [L0, mem_ancL]; simp only [v0, v1]; refine ⟨by linarith, by linarith, by linarith⟩
  refine glue (L0 := τ.L0) hp.disj (a := .ancL i) (c := .cell c)
    (qa := (![1, -a], -(a * (y0 - 1 / 5)))) (qc := τ.cutLlo i)
    (by simp [L0, Tmpl.ancL, hadef, hy0def]) (ne_zero_of_fst one_ne_zero) hp1 hp2
    (by simp only [dot_vec, v0, v1]; ring) (by simp only [dot_vec, v0, v1]; ring) ?_ ?_ ?_
    (h.hint hp (a := .ancL i) trivial hp1 hp2 (by simp only [v1]; linarith))
  · intro q hq
    simp only [L0, Tmpl.ancL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · right; right; simp only [dot_vec, v0, v1]; linarith
    · left; rfl
    · right; left; simp only [dot_vec, v0, v1]; linarith
  · intro k _ q hq μ hμ he
    obtain ⟨e0, e1⟩ := smul_coords he
    have hμa := mul_pos hμ ha
    rcases normal_cases hq with hax | hsl | ⟨c', rfl, h1, h2, rfl⟩ | ⟨c', rfl, h1, h2, rfl⟩ |
      ⟨c', i', rfl, h1, h2, rfl⟩ | ⟨c', i', rfl, h1, h2, rfl⟩ | ⟨c', i', rfl, h1, h2, rfl⟩ |
      ⟨c', i', rfl, h1, h2, rfl⟩ | ⟨c', j, rfl, h1, h2, rfl⟩ | ⟨c', j, rfl, h1, h2, rfl⟩ |
      ⟨i', rfl, hq1⟩ | ⟨i', rfl, hq1⟩ | ⟨j, rfl, hq1⟩
    · exfalso
      rcases hax with e | e
      · rw [e] at e0; linarith
      · rw [e] at e1; linarith
    · exfalso
      rcases hsl with e | e | e | e <;> rw [e] at e0 e1 <;> simp only [v0, v1] at e0 e1
      · have : μ = 1 := by linarith
        subst this; linarith
      · linarith
      · have : μ = 1 := by linarith
        subst this; linarith
      · linarith
    · exfalso
      simp only [BL, v0, v1] at e0 e1
      linarith
    · exfalso
      simp only [TR, v0, v1] at e0 e1
      have := h.lam_pos _ _ (by omega) h1 (by omega) h2
      linarith
    · simp only [cutLlo, v0, v1] at e0 e1
      have : μ = 1 := by linarith
      subst this
      have hi : i' = i := h.aL_inj (by linarith)
      subst hi
      exact ⟨congrArg Pc.cell (cellEq (by rw [h1, hc0]) (by omega)), rfl⟩
    · exfalso
      simp only [cutLup, v0, v1] at e0 e1
      have := h.aL_pos i'
      linarith
    · exfalso; simp only [cutRlo, v0, v1] at e0 e1; linarith
    · exfalso; simp only [cutRup, v0, v1] at e0 e1; linarith
    · exfalso; simp only [cutTl, v0, v1] at e0 e1; have := h.g_gt j; linarith
    · exfalso
      simp only [cutTr, v0, v1] at e0 e1
      have := h.g_lt j
      have : μ = τ.g j := by linarith
      subst this
      nlinarith
    · exfalso
      rcases hq1 with e | e <;> rw [e] at e0 e1 <;> simp only [v0, v1] at e0 e1 <;> linarith
    · exfalso
      have hne := h.aLR i i'
      have := h.aR_pos i'
      rcases hq1 with e | e <;> rw [e] at e0 e1 <;> simp only [v0, v1] at e0 e1
      · linarith
      · have : μ = 1 := by linarith
        subst this
        exact hne (by linarith)
    · exfalso
      have := h.g_gt j
      rcases hq1 with e | e <;> rw [e] at e0 e1 <;> simp only [v0, v1] at e0 e1 <;> linarith
  · intro y hy he
    rw [L0] at hy
    have hf := cell_sub_full hy
    obtain ⟨f1, -, -, f4⟩ := full_rect hf
    rw [hc0, h.X0] at f1
    rw [hc0, hc1] at f4
    simp only [cutLlo, dot_vec] at he
    have hθ : 0 ≤ y 1 - y0 + 1 / 5 := by
      by_contra hc
      push Not at hc
      nlinarith
    rw [segment_eq_image']
    refine ⟨5 * (y 1 - y0 + 1 / 5), ⟨by linarith, by linarith⟩, ?_⟩
    funext j
    fin_cases j <;> simp <;> linarith

/-! ## Anchors on the right -/

theorem glue_ancR_lo (i : Fin τ.nA) (c : Cell τ.D) (hc0 : (c 0 : ℕ) + 1 = τ.W)
    (hc1 : (c 1 : ℕ) + 1 = τ.ar i) : t (.ancR i) = t (.cell c) := by
  have ha := h.aR_pos i
  have ha' := h.aR_le i
  set a := τ.aR i with hadef
  set y0 := τ.Y (τ.ar i) (τ.W - 1) with hy0def
  have hp1 : (![(τ.W : ℝ), y0 - 1 / 5] : P) ∈ HSet (τ.L0 (.ancR i)) := by
    rw [L0, mem_ancR]; simp only [v0, v1]; refine ⟨le_rfl, by linarith, by linarith⟩
  have hp2 : (![τ.W - a / 5, y0] : P) ∈ HSet (τ.L0 (.ancR i)) := by
    rw [L0, mem_ancR]; simp only [v0, v1]; refine ⟨by linarith, by linarith, by linarith⟩
  refine glue (L0 := τ.L0) hp.disj (a := .ancR i) (c := .cell c)
    (qa := (![-1, -a], -τ.W - a * (y0 - 1 / 5))) (qc := τ.cutRlo i)
    (by simp [L0, Tmpl.ancR, hadef, hy0def]) (ne_zero_of_fst (by norm_num)) hp1 hp2
    (by simp only [dot_vec, v0, v1]; ring) (by simp only [dot_vec, v0, v1]; ring) ?_ ?_ ?_
    (h.hint hp (a := .ancR i) trivial hp1 hp2 (by simp only [v1]; linarith))
  · intro q hq
    simp only [L0, Tmpl.ancR, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · right; right; simp only [dot_vec, v0, v1]; linarith
    · left; rfl
    · right; left; simp only [dot_vec, v0, v1]; linarith
  · intro k _ q hq μ hμ he
    obtain ⟨e0, e1⟩ := smul_coords he
    have hμa := mul_pos hμ ha
    rcases normal_cases hq with hax | hsl | ⟨c', rfl, h1, h2, rfl⟩ | ⟨c', rfl, h1, h2, rfl⟩ |
      ⟨c', i', rfl, h1, h2, rfl⟩ | ⟨c', i', rfl, h1, h2, rfl⟩ | ⟨c', i', rfl, h1, h2, rfl⟩ |
      ⟨c', i', rfl, h1, h2, rfl⟩ | ⟨c', j, rfl, h1, h2, rfl⟩ | ⟨c', j, rfl, h1, h2, rfl⟩ |
      ⟨i', rfl, hq1⟩ | ⟨i', rfl, hq1⟩ | ⟨j, rfl, hq1⟩
    · exfalso
      rcases hax with e | e
      · rw [e] at e0; linarith
      · rw [e] at e1; linarith
    · exfalso
      rcases hsl with e | e | e | e <;> rw [e] at e0 e1 <;> simp only [v0, v1] at e0 e1
      · linarith
      · have : μ = 1 := by linarith
        subst this; linarith
      · linarith
      · have : μ = 1 := by linarith
        subst this; linarith
    · exfalso
      simp only [BL, v0, v1] at e0 e1
      have := h.lam_pos _ _ h1 (cell_lt c').2 h2 (cell_lt c').1
      linarith
    · exfalso
      simp only [TR, v0, v1] at e0 e1
      have hle := h.lam_le _ _ (by omega) h1 (by omega) h2
      have : μ = τ.lam (c' 1 + 1) (c' 0 + 1) := by linarith
      subst this
      nlinarith
    · exfalso; simp only [cutLlo, v0, v1] at e0 e1; linarith
    · exfalso; simp only [cutLup, v0, v1] at e0 e1; linarith
    · simp only [cutRlo, v0, v1] at e0 e1
      have : μ = 1 := by linarith
      subst this
      have hi : i' = i := h.aR_inj (by linarith)
      subst hi
      exact ⟨congrArg Pc.cell (cellEq (by omega) (by omega)), rfl⟩
    · exfalso
      simp only [cutRup, v0, v1] at e0 e1
      have := h.aR_pos i'
      linarith
    · exfalso
      simp only [cutTl, v0, v1] at e0 e1
      have := h.g_lt j
      have : μ = τ.g j := by linarith
      subst this
      nlinarith
    · exfalso; simp only [cutTr, v0, v1] at e0 e1; have := h.g_gt j; linarith
    · exfalso
      have hne := h.aLR i' i
      have := h.aL_pos i'
      rcases hq1 with e | e <;> rw [e] at e0 e1 <;> simp only [v0, v1] at e0 e1
      · linarith
      · have : μ = 1 := by linarith
        subst this
        exact hne (by linarith)
    · exfalso
      rcases hq1 with e | e <;> rw [e] at e0 e1 <;> simp only [v0, v1] at e0 e1 <;> linarith
    · exfalso
      have := h.g_gt j
      rcases hq1 with e | e <;> rw [e] at e0 e1 <;> simp only [v0, v1] at e0 e1 <;> linarith
  · intro y hy he
    rw [L0] at hy
    have hf := cell_sub_full hy
    obtain ⟨-, f2, -, f4⟩ := full_rect hf
    have hcW : (c 0 : ℕ) = τ.W - 1 := by omega
    rw [hc0, h.XW] at f2
    rw [hcW, hc1] at f4
    simp only [cutRlo, dot_vec] at he
    have hθ : 0 ≤ y 1 - y0 + 1 / 5 := by
      by_contra hc
      push Not at hc
      nlinarith
    rw [segment_eq_image']
    refine ⟨5 * (y 1 - y0 + 1 / 5), ⟨by linarith, by linarith⟩, ?_⟩
    funext j
    fin_cases j <;> simp <;> linarith

theorem glue_ancR_up (i : Fin τ.nA) (c : Cell τ.D) (hc0 : (c 0 : ℕ) + 1 = τ.W)
    (hc1 : (c 1 : ℕ) = τ.ar i) : t (.ancR i) = t (.cell c) := by
  have ha := h.aR_pos i
  have ha' := h.aR_le i
  set a := τ.aR i with hadef
  set y0 := τ.Y (τ.ar i) (τ.W - 1) with hy0def
  have hp1 : (![(τ.W : ℝ), y0 + 1 / 5] : P) ∈ HSet (τ.L0 (.ancR i)) := by
    rw [L0, mem_ancR]; simp only [v0, v1]; refine ⟨le_rfl, by linarith, by linarith⟩
  have hp2 : (![τ.W - a / 5, y0] : P) ∈ HSet (τ.L0 (.ancR i)) := by
    rw [L0, mem_ancR]; simp only [v0, v1]; refine ⟨by linarith, by linarith, by linarith⟩
  refine glue (L0 := τ.L0) hp.disj (a := .ancR i) (c := .cell c)
    (qa := (![-1, a], -τ.W + a * (y0 + 1 / 5))) (qc := τ.cutRup i)
    (by simp [L0, Tmpl.ancR, hadef, hy0def]) (ne_zero_of_fst (by norm_num)) hp1 hp2
    (by simp only [dot_vec, v0, v1]; ring) (by simp only [dot_vec, v0, v1]; ring) ?_ ?_ ?_
    (h.hint hp (a := .ancR i) trivial hp1 hp2 (by simp only [v1]; linarith))
  · intro q hq
    simp only [L0, Tmpl.ancR, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · right; right; simp only [dot_vec, v0, v1]; linarith
    · right; left; simp only [dot_vec, v0, v1]; linarith
    · left; rfl
  · intro k _ q hq μ hμ he
    obtain ⟨e0, e1⟩ := smul_coords he
    have hμa := mul_pos hμ ha
    rcases normal_cases hq with hax | hsl | ⟨c', rfl, h1, h2, rfl⟩ | ⟨c', rfl, h1, h2, rfl⟩ |
      ⟨c', i', rfl, h1, h2, rfl⟩ | ⟨c', i', rfl, h1, h2, rfl⟩ | ⟨c', i', rfl, h1, h2, rfl⟩ |
      ⟨c', i', rfl, h1, h2, rfl⟩ | ⟨c', j, rfl, h1, h2, rfl⟩ | ⟨c', j, rfl, h1, h2, rfl⟩ |
      ⟨i', rfl, hq1⟩ | ⟨i', rfl, hq1⟩ | ⟨j, rfl, hq1⟩
    · exfalso
      rcases hax with e | e
      · rw [e] at e0; linarith
      · rw [e] at e1; linarith
    · exfalso
      rcases hsl with e | e | e | e <;> rw [e] at e0 e1 <;> simp only [v0, v1] at e0 e1
      · linarith
      · have : μ = 1 := by linarith
        subst this; linarith
      · linarith
      · linarith
    · exfalso
      simp only [BL, v0, v1] at e0 e1
      have := h.lam_pos _ _ h1 (cell_lt c').2 h2 (cell_lt c').1
      linarith
    · exfalso
      simp only [TR, v0, v1] at e0 e1
      linarith
    · exfalso; simp only [cutLlo, v0, v1] at e0 e1; linarith
    · exfalso; simp only [cutLup, v0, v1] at e0 e1; linarith
    · exfalso
      simp only [cutRlo, v0, v1] at e0 e1
      have := h.aR_pos i'
      linarith
    · simp only [cutRup, v0, v1] at e0 e1
      have : μ = 1 := by linarith
      subst this
      have hi : i' = i := h.aR_inj (by linarith)
      subst hi
      exact ⟨congrArg Pc.cell (cellEq (by omega) (by omega)), rfl⟩
    · exfalso; simp only [cutTl, v0, v1] at e0 e1; linarith
    · exfalso; simp only [cutTr, v0, v1] at e0 e1; have := h.g_gt j; linarith
    · exfalso
      have hne := h.aLR i' i
      have := h.aL_pos i'
      rcases hq1 with e | e <;> rw [e] at e0 e1 <;> simp only [v0, v1] at e0 e1
      · have : μ = 1 := by linarith
        subst this
        exact hne (by linarith)
      · linarith
    · exfalso
      rcases hq1 with e | e <;> rw [e] at e0 e1 <;> simp only [v0, v1] at e0 e1 <;> linarith
    · exfalso
      have := h.g_gt j
      have := h.g_lt j
      rcases hq1 with e | e <;> rw [e] at e0 e1 <;> simp only [v0, v1] at e0 e1
      · linarith
      · have : μ = τ.g j := by linarith
        subst this
        nlinarith
  · intro y hy he
    rw [L0] at hy
    have hf := cell_sub_full hy
    obtain ⟨-, f2, f3, -⟩ := full_rect hf
    have hcW : (c 0 : ℕ) = τ.W - 1 := by omega
    rw [hc0, h.XW] at f2
    rw [hcW, hc1] at f3
    simp only [cutRup, dot_vec] at he
    have hθ : 0 ≤ y0 + 1 / 5 - y 1 := by
      by_contra hc
      push Not at hc
      nlinarith
    rw [segment_eq_image']
    refine ⟨5 * (y0 + 1 / 5 - y 1), ⟨by linarith, by linarith⟩, ?_⟩
    funext j
    fin_cases j <;> simp <;> linarith

/-! ## Top triangles -/

theorem glue_top_l (j : Fin τ.nT) (c : Cell τ.D) (hc0 : (c 0 : ℕ) + 1 = τ.tc j)
    (hc1 : (c 1 : ℕ) + 1 = τ.H) : t (.top j) = t (.cell c) := by
  have hg := h.g_gt j
  have hg' := h.g_lt j
  obtain ⟨w, hw0, hwg⟩ : ∃ w : ℝ, 0 < w ∧ τ.g j * w = 1 / 5 :=
    ⟨1 / (5 * τ.g j), by positivity, by field_simp⟩
  have hp1 : (![τ.X (τ.H - 1) (τ.tc j) - w, (τ.H : ℝ)] : P) ∈ HSet (τ.L0 (.top j)) := by
    rw [L0, mem_top]; simp only [v0, v1]; refine ⟨le_rfl, by linarith, by linarith⟩
  have hp2 : (![τ.X (τ.H - 1) (τ.tc j), (τ.H : ℝ) - 1 / 5] : P) ∈ HSet (τ.L0 (.top j)) := by
    rw [L0, mem_top]; simp only [v0, v1]; refine ⟨by linarith, by linarith, by linarith⟩
  refine glue (L0 := τ.L0) hp.disj (a := .top j) (c := .cell c)
    (qa := (![-τ.g j, -1], -(τ.g j * τ.X (τ.H - 1) (τ.tc j) + τ.H - 1 / 5))) (qc := τ.cutTl j)
    (by simp [L0, Tmpl.top]) (ne_zero_of_snd (by norm_num)) hp1 hp2
    (by simp only [dot_vec, v0, v1]; linarith) (by simp only [dot_vec, v0, v1]; ring) ?_ ?_ ?_
    (h.hint hp (a := .top j) trivial hp1 hp2 (by simp only [v1]; linarith))
  · intro q hq
    simp only [L0, Tmpl.top, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · right; right; simp only [dot_vec, v0, v1]; linarith
    · left; rfl
    · right; left; simp only [dot_vec, v0, v1]; linarith
  · intro k _ q hq μ hμ he
    obtain ⟨e0, e1⟩ := smul_coords he
    have hμg := mul_pos hμ (by linarith : (0 : ℝ) < τ.g j)
    rcases normal_cases hq with hax | hsl | ⟨c', rfl, h1, h2, rfl⟩ | ⟨c', rfl, h1, h2, rfl⟩ |
      ⟨c', i', rfl, h1, h2, rfl⟩ | ⟨c', i', rfl, h1, h2, rfl⟩ | ⟨c', i', rfl, h1, h2, rfl⟩ |
      ⟨c', i', rfl, h1, h2, rfl⟩ | ⟨c', j', rfl, h1, h2, rfl⟩ | ⟨c', j', rfl, h1, h2, rfl⟩ |
      ⟨i', rfl, hq1⟩ | ⟨i', rfl, hq1⟩ | ⟨j', rfl, hq1⟩
    · exfalso
      rcases hax with e | e
      · rw [e] at e0; linarith
      · rw [e] at e1; linarith
    · exfalso
      rcases hsl with e | e | e | e <;> rw [e] at e0 e1 <;> simp only [v0, v1] at e0 e1
      · linarith
      · linarith
      · linarith
      · have : μ = 7 := by linarith
        subst this; linarith
    · exfalso
      simp only [BL, v0, v1] at e0 e1
      have := h.lam_pos _ _ h1 (cell_lt c').2 h2 (cell_lt c').1
      linarith
    · exfalso
      simp only [TR, v0, v1] at e0 e1
      have hne := h.g_lam j _ _ (by omega) h1 (by omega) h2
      have : μ = 1 := by linarith
      subst this
      exact hne (by linarith)
    · exfalso; simp only [cutLlo, v0, v1] at e0 e1; linarith
    · exfalso; simp only [cutLup, v0, v1] at e0 e1; linarith
    · exfalso
      simp only [cutRlo, v0, v1] at e0 e1
      have := h.aR_le i'
      have : μ = τ.aR i' := by linarith
      subst this
      nlinarith
    · exfalso
      simp only [cutRup, v0, v1] at e0 e1
      have := h.aR_pos i'
      linarith
    · simp only [cutTl, v0, v1] at e0 e1
      have : μ = 1 := by linarith
      subst this
      have hj : j' = j := h.g_inj (by linarith)
      subst hj
      exact ⟨congrArg Pc.cell (cellEq (by omega) (by omega)), rfl⟩
    · exfalso
      simp only [cutTr, v0, v1] at e0 e1
      have := h.g_gt j'
      linarith
    · exfalso
      have := h.aL_le i'
      have := h.aL_pos i'
      rcases hq1 with e | e <;> rw [e] at e0 e1 <;> simp only [v0, v1] at e0 e1
      · linarith
      · have : μ = τ.aL i' := by linarith
        subst this
        nlinarith
    · exfalso
      rcases hq1 with e | e <;> rw [e] at e0 e1 <;> simp only [v0, v1] at e0 e1 <;> linarith
    · exfalso
      have := h.g_gt j'
      rcases hq1 with e | e <;> rw [e] at e0 e1 <;> simp only [v0, v1] at e0 e1 <;> linarith
  · intro y hy he
    rw [L0] at hy
    have hf := cell_sub_full hy
    obtain ⟨-, f2, -, f4⟩ := full_rect hf
    have hc1' : (c 1 : ℕ) = τ.H - 1 := by omega
    rw [hc0, hc1'] at f2
    rw [hc1, h.YH] at f4
    simp only [cutTl, dot_vec] at he
    have hx := mul_le_mul_of_nonneg_left f2 (by linarith : (0 : ℝ) ≤ τ.g j)
    have hw : τ.g j * w * (y 0 - τ.X (τ.H - 1) (τ.tc j)) =
        1 / 5 * (y 0 - τ.X (τ.H - 1) (τ.tc j)) := by rw [hwg]
    rw [segment_eq_image']
    refine ⟨5 * τ.g j * (y 0 - τ.X (τ.H - 1) (τ.tc j)) + 1, ⟨by linarith, by linarith⟩, ?_⟩
    funext i
    fin_cases i <;> simp <;> linarith

theorem glue_top_r (j : Fin τ.nT) (c : Cell τ.D) (hc0 : (c 0 : ℕ) = τ.tc j)
    (hc1 : (c 1 : ℕ) + 1 = τ.H) : t (.top j) = t (.cell c) := by
  have hg := h.g_gt j
  have hg' := h.g_lt j
  obtain ⟨w, hw0, hwg⟩ : ∃ w : ℝ, 0 < w ∧ τ.g j * w = 1 / 5 :=
    ⟨1 / (5 * τ.g j), by positivity, by field_simp⟩
  have hp1 : (![τ.X (τ.H - 1) (τ.tc j) + w, (τ.H : ℝ)] : P) ∈ HSet (τ.L0 (.top j)) := by
    rw [L0, mem_top]; simp only [v0, v1]; refine ⟨le_rfl, by linarith, by linarith⟩
  have hp2 : (![τ.X (τ.H - 1) (τ.tc j), (τ.H : ℝ) - 1 / 5] : P) ∈ HSet (τ.L0 (.top j)) := by
    rw [L0, mem_top]; simp only [v0, v1]; refine ⟨by linarith, by linarith, by linarith⟩
  refine glue (L0 := τ.L0) hp.disj (a := .top j) (c := .cell c)
    (qa := (![τ.g j, -1], τ.g j * τ.X (τ.H - 1) (τ.tc j) - τ.H + 1 / 5)) (qc := τ.cutTr j)
    (by simp [L0, Tmpl.top]) (ne_zero_of_snd (by norm_num)) hp1 hp2
    (by simp only [dot_vec, v0, v1]; linarith) (by simp only [dot_vec, v0, v1]; ring) ?_ ?_ ?_
    (h.hint hp (a := .top j) trivial hp1 hp2 (by simp only [v1]; linarith))
  · intro q hq
    simp only [L0, Tmpl.top, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · right; right; simp only [dot_vec, v0, v1]; linarith
    · right; left; simp only [dot_vec, v0, v1]; linarith
    · left; rfl
  · intro k _ q hq μ hμ he
    obtain ⟨e0, e1⟩ := smul_coords he
    have hμg := mul_pos hμ (by linarith : (0 : ℝ) < τ.g j)
    rcases normal_cases hq with hax | hsl | ⟨c', rfl, h1, h2, rfl⟩ | ⟨c', rfl, h1, h2, rfl⟩ |
      ⟨c', i', rfl, h1, h2, rfl⟩ | ⟨c', i', rfl, h1, h2, rfl⟩ | ⟨c', i', rfl, h1, h2, rfl⟩ |
      ⟨c', i', rfl, h1, h2, rfl⟩ | ⟨c', j', rfl, h1, h2, rfl⟩ | ⟨c', j', rfl, h1, h2, rfl⟩ |
      ⟨i', rfl, hq1⟩ | ⟨i', rfl, hq1⟩ | ⟨j', rfl, hq1⟩
    · exfalso
      rcases hax with e | e
      · rw [e] at e0; linarith
      · rw [e] at e1; linarith
    · exfalso
      rcases hsl with e | e | e | e <;> rw [e] at e0 e1 <;> simp only [v0, v1] at e0 e1
      · linarith
      · linarith
      · have : μ = 7 := by linarith
        subst this; linarith
      · linarith
    · exfalso
      simp only [BL, v0, v1] at e0 e1
      linarith
    · exfalso
      simp only [TR, v0, v1] at e0 e1
      have := h.lam_pos _ _ (by omega) h1 (by omega) h2
      linarith
    · exfalso
      simp only [cutLlo, v0, v1] at e0 e1
      have := h.aL_le i'
      have : μ = τ.aL i' := by linarith
      subst this
      nlinarith
    · exfalso
      simp only [cutLup, v0, v1] at e0 e1
      have := h.aL_pos i'
      linarith
    · exfalso; simp only [cutRlo, v0, v1] at e0 e1; linarith
    · exfalso; simp only [cutRup, v0, v1] at e0 e1; linarith
    · exfalso
      simp only [cutTl, v0, v1] at e0 e1
      have := h.g_gt j'
      linarith
    · simp only [cutTr, v0, v1] at e0 e1
      have : μ = 1 := by linarith
      subst this
      have hj : j' = j := h.g_inj (by linarith)
      subst hj
      exact ⟨congrArg Pc.cell (cellEq (by omega) (by omega)), rfl⟩
    · exfalso
      rcases hq1 with e | e <;> rw [e] at e0 e1 <;> simp only [v0, v1] at e0 e1 <;> linarith
    · exfalso
      have := h.aR_le i'
      have := h.aR_pos i'
      rcases hq1 with e | e <;> rw [e] at e0 e1 <;> simp only [v0, v1] at e0 e1
      · linarith
      · have : μ = τ.aR i' := by linarith
        subst this
        nlinarith
    · exfalso
      have := h.g_gt j'
      rcases hq1 with e | e <;> rw [e] at e0 e1 <;> simp only [v0, v1] at e0 e1 <;> linarith
  · intro y hy he
    rw [L0] at hy
    have hf := cell_sub_full hy
    obtain ⟨f1, -, -, f4⟩ := full_rect hf
    have hc1' : (c 1 : ℕ) = τ.H - 1 := by omega
    rw [hc0, hc1'] at f1
    rw [hc1, h.YH] at f4
    simp only [cutTr, dot_vec] at he
    have hx := mul_le_mul_of_nonneg_left f1 (by linarith : (0 : ℝ) ≤ τ.g j)
    have hw : τ.g j * w * (y 0 - τ.X (τ.H - 1) (τ.tc j)) =
        1 / 5 * (y 0 - τ.X (τ.H - 1) (τ.tc j)) := by rw [hwg]
    rw [segment_eq_image']
    refine ⟨1 - 5 * τ.g j * (y 0 - τ.X (τ.H - 1) (τ.tc j)), ⟨by linarith, by linarith⟩, ?_⟩
    funext i
    fin_cases i <;> simp <;> linarith

/-! ## The first junction lines -/

theorem glue_diag {s r : ℕ} (c c'' : Cell τ.D) (hc0 : (c 0 : ℕ) = s) (hc1 : (c 1 : ℕ) = r)
    (hd0 : (c'' 0 : ℕ) = s + 1) (hd1 : (c'' 1 : ℕ) = r + 1) (hfirst : r = 0 ∨ s = 0) :
    t (.cell c) = t (.cell c'') := by
  have hsW : s + 1 < τ.W := by have := (cell_lt c'').1; omega
  have hrH : r + 1 < τ.H := by have := (cell_lt c'').2; omega
  have hβ := h.β_lt
  have hl := h.stag (r + 1) (s + 1) (by omega) hrH (by omega) hsW
  have hst := h.stagY (r + 1) (s + 1) (by omega) hrH (by omega) hsW
  have hlam := h.lam_pos (r + 1) (s + 1) (by omega) hrH (by omega) hsW
  have hlle := h.lam_le (r + 1) (s + 1) (by omega) hrH (by omega) hsW
  simp only [Nat.add_sub_cancel] at hl hst
  have hlaml := mul_pos hlam hl
  have e1 := h.nX (r := r) (s := s) (by omega)
  have e2 := h.nX (r := r) (s := s + 1) (by omega)
  have e3 := h.nX (r := r + 1) (s := s + 1) (by omega)
  have e4 := h.nY (r := r) (s := s) (by omega)
  have e5 := h.nY (r := r + 1) (s := s) (by omega)
  have e6 := h.nY (r := r + 1) (s := s + 1) (by omega)
  push_cast at e2 e3 e5 e6
  have hW : (s : ℝ) + 2 ≤ τ.W := by
    have : s + 2 ≤ τ.W := hsW
    exact_mod_cast this
  have hH : (r : ℝ) + 2 ≤ τ.H := by
    have : r + 2 ≤ τ.H := hrH
    exact_mod_cast this
  have hL : τ.L0 (.cell c) = τ.cell s r := by rw [L0, hc0, hc1]
  -- the lower left corner cut of the cell `(s, r)`
  have hBL : ∀ x y : ℝ, 1 ≤ r → 1 ≤ s → τ.X r s ≤ x → (r : ℝ) + 1 - 2 * β ≤ y →
      τ.lam r s * τ.X r s + τ.Y r (s - 1) < τ.lam r s * x + y := by
    intro x y hr1 hs1 hx hy
    have := h.lam_pos r s hr1 (by omega) hs1 (by omega)
    have := mul_le_mul_of_nonneg_left hx this.le
    have := h.nY (r := r) (s := s - 1) (by omega)
    linarith
  have hfull1 : (![τ.X (r + 1) (s + 1), τ.Y (r + 1) s] : P) ∈ HSet (τ.full s r) := by
    rw [mem_full]
    simp only [v0, v1]
    exact ⟨by linarith, by linarith, by linarith, le_rfl,
      fun hr1 hs1 => (hBL _ _ hr1 hs1 (by linarith) (by linarith)).le, fun _ _ => le_rfl⟩
  have hfull2 : (![τ.X r (s + 1), τ.Y (r + 1) (s + 1)] : P) ∈ HSet (τ.full s r) := by
    rw [mem_full]
    simp only [v0, v1]
    exact ⟨by linarith, le_rfl, by linarith, by linarith,
      fun hr1 hs1 => (hBL _ _ hr1 hs1 (by linarith) (by linarith)).le, fun _ _ => by linarith⟩
  have hp1 : (![τ.X (r + 1) (s + 1), τ.Y (r + 1) s] : P) ∈ HSet (τ.L0 (.cell c)) := by
    rw [hL]
    exact h.mem_cell_of_full hfull1 (by simp only [v0]; linarith) (by simp only [v0]; linarith)
      (by simp only [v1]; linarith)
  have hp2 : (![τ.X r (s + 1), τ.Y (r + 1) (s + 1)] : P) ∈ HSet (τ.L0 (.cell c)) := by
    rw [hL]
    exact h.mem_cell_of_full hfull2 (by simp only [v0]; linarith) (by simp only [v0]; linarith)
      (by simp only [v1]; linarith)
  have hqa : τ.TR s r ∈ τ.L0 (.cell c) := by
    rw [hL, cell, full]
    simp [hrH, hsW]
  refine glue (L0 := τ.L0) hp.disj (a := .cell c) (c := .cell c'') (qa := τ.TR s r)
    (qc := τ.BL (s + 1) (r + 1)) hqa (ne_zero_of_snd one_ne_zero) hp1 hp2
    (by simp only [TR, dot_vec, v0, v1]; ring) (by simp only [TR, dot_vec, v0, v1]; linarith)
    ?_ ?_ ?_ (h.hint hp (a := .cell c) trivial hp1 hp2 (by simp only [v1]; linarith))
  · intro q hq
    rw [hL, cell, List.mem_append] at hq
    rcases hq with hq | hq
    · simp only [full, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_ite_nil_right] at hq
      rcases hq with ((rfl | rfl | rfl | rfl) | ⟨⟨hr1, hs1⟩, rfl⟩ | ⟨-, rfl⟩)
      · right; left; simp only [dot_vec, v0, v1]; linarith
      · right; left; simp only [dot_vec, v0, v1]; linarith
      · right; left; simp only [dot_vec, v0, v1]; linarith
      · right; right; simp only [dot_vec, v0, v1]; linarith
      · right; left
        simp only [BL, dot_vec, v0, v1]
        linarith [hBL (τ.X (r + 1) (s + 1)) (τ.Y (r + 1) s) hr1 hs1 (by linarith) (by linarith)]
      · left; rfl
    · right; left
      exact h.extra_strict hfull1 (by simp only [v0]; linarith) (by simp only [v0]; linarith)
        (by simp only [v1]; linarith) q hq
  · intro k _ q hq μ hμ he
    obtain ⟨f0, f1⟩ := smul_coords he
    have hμl := mul_pos hμ hlam
    rcases normal_cases hq with hax | hsl | ⟨c', rfl, h1, h2, rfl⟩ | ⟨c', rfl, h1, h2, rfl⟩ |
      ⟨c', i', rfl, h1, h2, rfl⟩ | ⟨c', i', rfl, h1, h2, rfl⟩ | ⟨c', i', rfl, h1, h2, rfl⟩ |
      ⟨c', i', rfl, h1, h2, rfl⟩ | ⟨c', j', rfl, h1, h2, rfl⟩ | ⟨c', j', rfl, h1, h2, rfl⟩ |
      ⟨i', rfl, hq1⟩ | ⟨i', rfl, hq1⟩ | ⟨j', rfl, hq1⟩
    · exfalso
      rcases hax with e | e
      · rw [e] at f0; linarith
      · rw [e] at f1; linarith
    · exfalso
      have hne := h.lam_ne (r + 1) (s + 1) (by omega) hrH (by omega) hsW
      rcases hsl with e | e | e | e <;> rw [e] at f0 f1 <;> simp only [v0, v1] at f0 f1
      · have : μ = 5 := by linarith
        subst this
        exact hne.1 (by linarith)
      · linarith
      · linarith
      · linarith
    · simp only [BL, v0, v1] at f0 f1
      have : μ = 1 := by linarith
      subst this
      have hlq : τ.lam (c' 1) (c' 0) = τ.lam (r + 1) (s + 1) := by linarith
      have hjn : ((r + 1 : ℕ), (s + 1 : ℕ)) = ((c' 1 : ℕ), (c' 0 : ℕ)) := by
        by_contra hne
        exact h.lam_first (r + 1) (s + 1) (c' 1) (c' 0) (by omega) hrH (by omega) hsW h1
          (cell_lt c').2 h2 (cell_lt c').1 (by omega) hne hlq.symm
      simp only [Prod.mk.injEq] at hjn
      have hc' : c' = c'' := cellEq (by omega) (by omega)
      refine ⟨congrArg Pc.cell hc', ?_⟩
      rw [hc', hd0, hd1]
    · exfalso; simp only [TR, v0, v1] at f0 f1; linarith
    · exfalso
      simp only [cutLlo, v0, v1] at f0 f1
      have := h.aL_pos i'
      linarith
    · exfalso
      simp only [cutLup, v0, v1] at f0 f1
      have := h.aL_le i'
      have : μ = τ.aL i' := by linarith
      subst this
      nlinarith
    · exfalso; simp only [cutRlo, v0, v1] at f0 f1; linarith
    · exfalso; simp only [cutRup, v0, v1] at f0 f1; linarith
    · exfalso; simp only [cutTl, v0, v1] at f0 f1; linarith
    · exfalso; simp only [cutTr, v0, v1] at f0 f1; linarith
    · exfalso
      rcases hq1 with e | e <;> rw [e] at f0 f1 <;> simp only [v0, v1] at f0 f1 <;> linarith
    · exfalso
      have := h.aR_le i'
      have := h.aR_pos i'
      rcases hq1 with e | e <;> rw [e] at f0 f1 <;> simp only [v0, v1] at f0 f1
      · have : μ = τ.aR i' := by linarith
        subst this
        nlinarith
      · linarith
    · exfalso
      have hne := h.g_lam j' (r + 1) (s + 1) (by omega) hrH (by omega) hsW
      have := h.g_gt j'
      rcases hq1 with e | e <;> rw [e] at f0 f1 <;> simp only [v0, v1] at f0 f1
      · have : μ = 1 := by linarith
        subst this
        exact hne (by linarith)
      · linarith
  · intro y hy he
    rw [L0, hd0, hd1] at hy
    have hf := cell_sub_full hy
    obtain ⟨g1, -, g3, -⟩ := full_rect hf
    simp only [BL, dot_vec, Nat.add_sub_cancel] at he
    obtain ⟨v, hv0, hvl⟩ : ∃ v : ℝ, 0 < v ∧ v * (τ.X r (s + 1) - τ.X (r + 1) (s + 1)) = 1 :=
      ⟨1 / (τ.X r (s + 1) - τ.X (r + 1) (s + 1)), by positivity, by field_simp⟩
    have hle : y 0 - τ.X (r + 1) (s + 1) ≤ τ.X r (s + 1) - τ.X (r + 1) (s + 1) := by
      by_contra hc
      push Not at hc
      have := mul_lt_mul_of_pos_left hc hlam
      linarith
    have hθ1 := mul_le_mul_of_nonneg_left hle hv0.le
    have hid : (y 0 - τ.X (r + 1) (s + 1)) * v * (τ.X r (s + 1) - τ.X (r + 1) (s + 1)) =
        y 0 - τ.X (r + 1) (s + 1) := by
      rw [mul_assoc, hvl, mul_one]
    rw [segment_eq_image']
    refine ⟨(y 0 - τ.X (r + 1) (s + 1)) * v, ⟨mul_nonneg (by linarith) hv0.le, ?_⟩, ?_⟩
    · rw [hvl] at hθ1
      linarith
    funext i
    fin_cases i
    · simp; linarith
    · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, v1,
        smul_eq_mul]
      have hid2 : (y 0 - τ.X (r + 1) (s + 1)) * v * (τ.X r (s + 1) - τ.X (r + 1) (s + 1)) *
          τ.lam (r + 1) (s + 1) = (y 0 - τ.X (r + 1) (s + 1)) * τ.lam (r + 1) (s + 1) := by
        rw [hid]
      linear_combination (-(y 0 - τ.X (r + 1) (s + 1)) * v) * hst - hid2 + he

end OK

end Tmpl

end

end Hull.Cham
