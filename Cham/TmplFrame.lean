import Cham.TmplZero

/-!
# The frame hypotheses for the template

The template satisfies the hypotheses `FrameHyp` of the frame lemma: every piece has an interior
point and lies in `B₀`, the areas add up to at most that of `B₀` (the zero tiling), horizontal
cancellation leaves the top edge of `B₀` of width `W` (`cancel_ge` on the zero tiling, whose
lowest slice is the apex of the base), the pieces other than the base are lower than `T` in total,
and no piece has a normal opposite to one of the four reserved slopes.
-/

namespace Hull.Cham

open Set Matrix MeasureTheory

noncomputable section

/-! ## Heights of compact sets -/

/-- The top height of a set. -/
def topH (S : Set P) : ℝ := sSup ((fun y : P => y 1) '' S)

/-- The bottom height of a set. -/
def botH (S : Set P) : ℝ := sInf ((fun y : P => y 1) '' S)

theorem topH_spec {S : Set P} (hc : IsCompact S) (hne : S.Nonempty) :
    (∀ y ∈ S, y 1 ≤ topH S) ∧ ∃ y ∈ S, y 1 = topH S := by
  have hK : IsCompact ((fun y : P => y 1) '' S) := hc.image (continuous_apply 1)
  refine ⟨fun y hy => le_csSup hK.bddAbove ⟨y, hy, rfl⟩, ?_⟩
  obtain ⟨y, hy, e⟩ := hK.sSup_mem (hne.image _)
  exact ⟨y, hy, e⟩

theorem botH_spec {S : Set P} (hc : IsCompact S) (hne : S.Nonempty) :
    (∀ y ∈ S, botH S ≤ y 1) ∧ ∃ y ∈ S, y 1 = botH S := by
  have hK : IsCompact ((fun y : P => y 1) '' S) := hc.image (continuous_apply 1)
  refine ⟨fun y hy => csInf_le hK.bddBelow ⟨y, hy, rfl⟩, ?_⟩
  obtain ⟨y, hy, e⟩ := hK.sInf_mem (hne.image _)
  exact ⟨y, hy, e⟩

/-! ## Reserved slopes -/

/-- A normal not opposite to the four reserved slopes. -/
def GoodN (n : P) : Prop :=
  ∀ μ : ℝ, 0 < μ → n ≠ μ • ![1, 5] ∧ n ≠ μ • ![-1, 5] ∧ n ≠ μ • ![1, -7] ∧ n ≠ μ • ![-1, -7]

theorem good_of {a b : ℝ} (h1 : 0 < a → b ≠ 5 * a) (h2 : a < 0 → b ≠ -5 * a)
    (h3 : 0 < a → b ≠ -7 * a) (h4 : a < 0 → b ≠ 7 * a) : GoodN ![a, b] := by
  intro μ hμ
  have key : ∀ c d : ℝ, (![a, b] : P) = μ • ![c, d] → a = μ * c ∧ b = μ * d := fun c d e =>
    ⟨by simpa using congrFun e 0, by simpa using congrFun e 1⟩
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · obtain ⟨e1, e2⟩ := key _ _ e
    exact h1 (by rw [e1]; linarith) (by rw [e1, e2]; ring)
  · obtain ⟨e1, e2⟩ := key _ _ e
    exact h2 (by rw [e1]; linarith) (by rw [e1, e2]; ring)
  · obtain ⟨e1, e2⟩ := key _ _ e
    exact h3 (by rw [e1]; linarith) (by rw [e1, e2]; ring)
  · obtain ⟨e1, e2⟩ := key _ _ e
    exact h4 (by rw [e1]; linarith) (by rw [e1, e2]; ring)

theorem good_axis0 {a : ℝ} : GoodN ![a, 0] :=
  good_of (fun h e => by linarith) (fun h e => by linarith) (fun h e => by linarith)
    (fun h e => by linarith)

theorem good_axis1 {b : ℝ} : GoodN ![0, b] :=
  good_of (fun h => absurd h (lt_irrefl 0)) (fun h => absurd h (lt_irrefl 0))
    (fun h => absurd h (lt_irrefl 0)) (fun h => absurd h (lt_irrefl 0))

namespace Tmpl

variable {τ : Tmpl} {β γ : ℝ}

/-! ## The number of pieces -/

def toSum : Pc τ → (Fin 3 ⊕ Cell τ.D) ⊕ ((Fin τ.nA ⊕ Fin τ.nA) ⊕ Fin τ.nT)
  | .base => .inl (.inl 0)
  | .wl => .inl (.inl 1)
  | .wr => .inl (.inl 2)
  | .cell k => .inl (.inr k)
  | .ancL i => .inr (.inl (.inl i))
  | .ancR i => .inr (.inl (.inr i))
  | .top j => .inr (.inr j)

theorem toSum_injective : Function.Injective (toSum (τ := τ)) := by
  intro a b e
  cases a <;> cases b <;> simp_all [toSum]

theorem card_pc : (Fintype.card (Pc τ) : ℝ) ≤ 3 + τ.W * τ.H + 2 * τ.nA + τ.nT := by
  have h := Fintype.card_le_of_injective _ (toSum_injective (τ := τ))
  have hc : Fintype.card (Cell τ.D) = τ.W * τ.H := by
    rw [Fintype.card_pi, Fin.prod_univ_two]; simp only [Fintype.card_fin]; rfl
  simp only [Fintype.card_sum, Fintype.card_fin, hc] at h
  have : (Fintype.card (Pc τ) : ℝ) ≤ ((3 + τ.W * τ.H + (τ.nA + τ.nA + τ.nT) : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at this
  linarith

namespace OK

variable (h : τ.OK β γ)
include h

/-! ## Interior points -/

theorem interior_cell (k : Cell τ.D) :
    (![((k 0 : ℕ) : ℝ) + 1 / 2, ((k 1 : ℕ) : ℝ) + 1 / 2] : P) ∈ interior (HSet (τ.L0 (.cell k))) := by
  apply mem_interior_of_lt
  obtain ⟨hs, hr⟩ := cell_lt k
  set s : ℕ := (k 0 : ℕ)
  set r : ℕ := (k 1 : ℕ)
  have hβ := h.β_lt
  have hγ0 := h.γ0
  have e1 := h.nX (r := r) (s := s) hs.le
  have e2 := h.nX (r := r) (s := s + 1) hs
  have e3 := h.nY (r := r) (s := s) hr.le
  have e4 := h.nY (r := r + 1) (s := s) hr
  push_cast at e2 e4
  intro q hq
  rw [L0, cell, List.mem_append] at hq
  rcases hq with hq | hq
  · simp only [full, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_ite_nil_right] at hq
    rcases hq with ((rfl | rfl | rfl | rfl) | ⟨⟨hr1, hs1⟩, rfl⟩ | ⟨⟨hr1, hs1⟩, rfl⟩) <;>
      simp only [dot_vec, v0, v1, BL, TR]
    · linarith
    · linarith
    · linarith
    · linarith
    · have hl := h.lam_pos r s hr1 hr hs1 hs
      have e5 := h.nY (r := r) (s := s - 1) hr.le
      have := mul_pos hl (show 0 < (s : ℝ) + 1 / 2 - τ.X r s by linarith)
      nlinarith
    · have hl := h.lam_pos (r + 1) (s + 1) (by omega) hr1 (by omega) hs1
      have e5 := h.nX (r := r + 1) (s := s + 1) hs
      have e6 := h.nY (r := r + 1) (s := s) hr
      push_cast at e5 e6
      have := mul_pos hl (show 0 < τ.X (r + 1) (s + 1) - ((s : ℝ) + 1 / 2) by linarith)
      nlinarith
  · change q ∈ τ.extra s r at hq
    rcases mem_extra_iff.1 hq with ⟨i, hi⟩ | ⟨j, hj⟩
    · have ha := h.aL_pos i
      have ha' := h.aL_le i
      have hb := h.aR_pos i
      have hb' := h.aR_le i
      rcases hi with ⟨hs0, hri, rfl⟩ | ⟨hs0, hri, rfl⟩ | ⟨hs0, hri, rfl⟩ | ⟨hs0, hri, rfl⟩ <;>
        simp only [dot_vec, v0, v1, cutLlo, cutLup, cutRlo, cutRup]
      · rw [hri]
        have e := h.nY (r := r + 1) (s := 0) hr
        push_cast at e
        rw [hs0] at e1 ⊢
        nlinarith
      · rw [hri]
        have e := h.nY (r := r) (s := 0) hr.le
        rw [hs0] at e1 ⊢
        nlinarith
      · rw [hri]
        have e := h.nY (r := r + 1) (s := τ.W - 1) hr
        push_cast at e
        have : (s : ℝ) = τ.W - 1 := by rw [← hs0]; push_cast; ring
        rw [this]
        nlinarith
      · rw [hri]
        have e := h.nY (r := r) (s := τ.W - 1) hr.le
        have : (s : ℝ) = τ.W - 1 := by rw [← hs0]; push_cast; ring
        rw [this]
        nlinarith
    · have hg := h.g_gt j
      rcases hj with ⟨hr0, hsj, rfl⟩ | ⟨hr0, hsj, rfl⟩ <;> simp only [dot_vec, v0, v1, cutTl, cutTr]
      · rw [hsj]
        have e := h.nX (r := τ.H - 1) (s := s + 1) hs
        push_cast at e
        have : (r : ℝ) = τ.H - 1 := by rw [← hr0]; push_cast; ring
        rw [this]
        nlinarith
      · rw [hsj]
        have e := h.nX (r := τ.H - 1) (s := s) hs.le
        have : (r : ℝ) = τ.H - 1 := by rw [← hr0]; push_cast; ring
        rw [this]
        nlinarith

theorem interior_ne : ∀ k : Pc τ, (interior (HSet (τ.L0 k))).Nonempty := by
  have hT := h.T0
  have hW : (2 : ℝ) ≤ τ.W := by exact_mod_cast h.W2
  have hH : (3 : ℝ) ≤ τ.H := by exact_mod_cast h.H3
  intro k
  cases k with
  | base =>
    refine ⟨![τ.W / 2, -1], mem_interior_of_lt ?_⟩
    simp only [L0, baseRep, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, dot_vec, v0, v1]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  | wl =>
    refine ⟨![-1, 1 / 2], mem_interior_of_lt ?_⟩
    simp only [L0, wallLRep, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, dot_vec, v0, v1]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  | wr =>
    refine ⟨![τ.W + 1, 1 / 2], mem_interior_of_lt ?_⟩
    simp only [L0, wallRRep, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, dot_vec, v0, v1]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  | cell k => exact ⟨_, h.interior_cell k⟩
  | ancL i =>
    have ha := h.aL_pos i
    refine ⟨![τ.aL i / 10, τ.Y (τ.ar i) 0], mem_interior_of_lt ?_⟩
    simp only [L0, Tmpl.ancL, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, dot_vec, v0, v1]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  | ancR i =>
    have ha := h.aR_pos i
    refine ⟨![τ.W - τ.aR i / 10, τ.Y (τ.ar i) (τ.W - 1)], mem_interior_of_lt ?_⟩
    simp only [L0, Tmpl.ancR, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, dot_vec, v0, v1]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  | top j =>
    refine ⟨![τ.X (τ.H - 1) (τ.tc j), τ.H - 1 / 10], mem_interior_of_lt ?_⟩
    simp only [L0, Tmpl.top, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, dot_vec, v0, v1]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-! ## Normals -/

theorem good_normals : ∀ k : Pc τ, ∀ q ∈ τ.L0 k, GoodN q.1 := by
  have hW := h.W2
  intro k q hq
  cases k with
  | base =>
    simp only [L0, baseRep, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact good_axis0
    · exact good_axis0
    · exact good_axis1
    · exact good_of (fun h => by norm_num at h) (fun _ => by norm_num) (fun h => by norm_num at h)
        (fun _ => by norm_num)
    · exact good_of (fun _ => by norm_num) (fun h => by norm_num at h) (fun _ => by norm_num)
        (fun h => by norm_num at h)
  | wl =>
    simp only [L0, wallLRep, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact good_axis0
    · exact good_axis0
    · exact good_axis1
    · exact good_of (fun h => by norm_num at h) (fun _ => by norm_num) (fun h => by norm_num at h)
        (fun _ => by norm_num)
  | wr =>
    simp only [L0, wallRRep, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact good_axis0
    · exact good_axis0
    · exact good_axis1
    · exact good_of (fun _ => by norm_num) (fun h => by norm_num at h) (fun _ => by norm_num)
        (fun h => by norm_num at h)
  | cell k =>
    obtain ⟨hs, hr⟩ := cell_lt k
    rw [L0, cell, List.mem_append] at hq
    rcases hq with hq | hq
    · simp only [full, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_ite_nil_right] at hq
      rcases hq with ((rfl | rfl | rfl | rfl) | ⟨⟨hr1, hs1⟩, rfl⟩ | ⟨⟨hr1, hs1⟩, rfl⟩)
      · exact good_axis0
      · exact good_axis0
      · exact good_axis1
      · exact good_axis1
      · have hl := h.lam_pos _ _ hr1 hr hs1 hs
        have hn := h.lam_ne _ _ hr1 hr hs1 hs
        exact good_of (fun h => by linarith) (fun _ e => by linarith)
          (fun h => by linarith) (fun _ e => hn.2 (by linarith))
      · have hl := h.lam_pos _ _ (by omega) hr1 (by omega) hs1
        have hn := h.lam_ne _ _ (by omega) hr1 (by omega) hs1
        exact good_of (fun _ e => hn.1 (by linarith)) (fun h => by linarith)
          (fun _ e => by linarith) (fun h => by linarith)
    · rcases mem_extra_iff.1 hq with ⟨i, hi⟩ | ⟨j, hj⟩
      · have ha := h.aL_pos i
        have ha' := h.aL_le i
        have hb := h.aR_pos i
        have hb' := h.aR_le i
        rcases hi with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
        · exact good_of (fun h => by norm_num at h) (fun _ e => by linarith)
            (fun h => by norm_num at h) (fun _ e => by linarith)
        · exact good_of (fun h => by norm_num at h) (fun _ e => by linarith)
            (fun h => by norm_num at h) (fun _ e => by linarith)
        · exact good_of (fun _ e => by linarith) (fun h => by norm_num at h)
            (fun _ e => by linarith) (fun h => by norm_num at h)
        · exact good_of (fun _ e => by linarith) (fun h => by norm_num at h)
            (fun _ e => by linarith) (fun h => by norm_num at h)
      · have hg := h.g_gt j
        rcases hj with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
        · exact good_of (fun _ e => by linarith) (fun h => by linarith)
            (fun _ e => by linarith) (fun h => by linarith)
        · exact good_of (fun h => by linarith) (fun _ e => by linarith)
            (fun h => by linarith) (fun _ e => by linarith)
  | ancL i =>
    have ha := h.aL_pos i
    have ha' := h.aL_le i
    simp only [L0, Tmpl.ancL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact good_axis0
    · exact good_of (fun _ e => by linarith) (fun h => by norm_num at h)
        (fun _ e => by linarith) (fun h => by norm_num at h)
    · exact good_of (fun _ e => by linarith) (fun h => by norm_num at h)
        (fun _ e => by linarith) (fun h => by norm_num at h)
  | ancR i =>
    have ha := h.aR_pos i
    have ha' := h.aR_le i
    simp only [L0, Tmpl.ancR, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact good_axis0
    · exact good_of (fun h => by norm_num at h) (fun _ e => by linarith)
        (fun h => by norm_num at h) (fun _ e => by linarith)
    · exact good_of (fun h => by norm_num at h) (fun _ e => by linarith)
        (fun h => by norm_num at h) (fun _ e => by linarith)
  | top j =>
    have hg := h.g_gt j
    have hn := h.g_lt j
    simp only [L0, Tmpl.top, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact good_axis1
    · exact good_of (fun h => by linarith) (fun _ e => by linarith)
        (fun h => by linarith) (fun _ e => by linarith)
    · exact good_of (fun _ e => by linarith) (fun h => by linarith)
        (fun _ e => by linarith) (fun h => by linarith)

/-! ## Heights -/

theorem isCompact_piece (k : Pc τ) : IsCompact (HSet (τ.L0 k)) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_hSet _)
    ((isBounded_B0 _ _ _ (by positivity) (by positivity) h.T0.le).subset (h.sub_B0 k))

theorem nonempty_piece (k : Pc τ) : (HSet (τ.L0 k)).Nonempty :=
  (h.interior_ne k).mono interior_subset

/-- The height of the apex of the base. -/
def apex (τ : Tmpl) : ℝ := -τ.T - (τ.W + 14) / 10

omit h in
theorem apex_le {y : P} (hy : y ∈ HSet (τ.L0 .base)) : apex τ ≤ y 1 := by
  rw [L0, mem_base] at hy
  simp only [apex]
  linarith [hy.2.2.2.1, hy.2.2.2.2]

theorem apex_mem : (![(τ.W : ℝ) / 2, apex τ] : P) ∈ HSet (τ.L0 .base) := by
  have hT := h.T0
  have hW : (0 : ℝ) ≤ τ.W := by positivity
  rw [L0, mem_base]
  simp only [v0, v1, apex]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem botH_base : botH (HSet (τ.L0 .base)) = apex τ := by
  obtain ⟨hle, y, hy, e⟩ := botH_spec (h.isCompact_piece .base) (h.nonempty_piece .base)
  apply le_antisymm
  · exact hle _ h.apex_mem
  · rw [← e]; exact apex_le hy

omit h in
theorem slice_apex : volume (slice (HSet (B0Rep τ.W τ.H τ.T)) (apex τ)) = 0 := by
  refine measure_mono_null (t := {(τ.W : ℝ) / 2}) (fun s hs => ?_) (measure_singleton _)
  simp only [slice, mem_setOf_eq, mem_B0, v0, v1, apex] at hs
  obtain ⟨-, -, -, -, -, h6, h7⟩ := hs
  simp only [mem_singleton_iff]
  linarith

theorem slice_top : ENNReal.ofReal τ.W ≤ volume (slice (HSet (B0Rep τ.W τ.H τ.T)) τ.H) := by
  have hT := h.T0
  have hH : (0 : ℝ) ≤ τ.H := by positivity
  rw [show (τ.W : ℝ) = τ.W - 0 by ring, ← Real.volume_Icc]
  refine measure_mono fun s hs => ?_
  obtain ⟨h1, h2⟩ := hs
  simp only [slice, mem_setOf_eq, mem_B0, v0, v1]
  refine ⟨by linarith, by linarith, le_rfl, by linarith, by linarith, by linarith, by linarith⟩

/-- **The template satisfies the hypotheses of the frame lemma.** -/
theorem frameHyp : FrameHyp (τ.W : ℝ) τ.H τ.T τ.L0 .base .wl .wr
    (fun k => topH (HSet (τ.L0 k))) (fun k => botH (HSet (τ.L0 k))) := by
  have hT := h.T0
  have hW : (2 : ℝ) ≤ τ.W := by exact_mod_cast h.W2
  have hH : (3 : ℝ) ≤ τ.H := by exact_mod_cast h.H3
  have tops := fun k => topH_spec (h.isCompact_piece k) (h.nonempty_piece k)
  have bots := fun k => botH_spec (h.isCompact_piece k) (h.nonempty_piece k)
  have hU : Convex ℝ (Union τ.L0) := by rw [h.union_zero]; exact convex_hSet _
  -- heights of the pieces other than the base
  have hbnd : ∀ k : Pc τ, k ≠ .base → ∀ y ∈ HSet (τ.L0 k), 0 ≤ y 1 ∧ y 1 ≤ τ.H := by
    intro k hk y hy
    have hB := h.sub_B0 k hy
    rw [mem_B0] at hB
    refine ⟨?_, hB.2.2.1⟩
    cases k with
    | base => exact absurd rfl hk
    | wl => rw [L0, mem_wallL] at hy; exact hy.2.2.1
    | wr => rw [L0, mem_wallR] at hy; exact hy.2.2.1
    | cell a => exact (h.sub_R (k := .cell a) trivial hy).2.2.1
    | ancL i => exact (h.sub_R (k := .ancL i) trivial hy).2.2.1
    | ancR i => exact (h.sub_R (k := .ancR i) trivial hy).2.2.1
    | top j => exact (h.sub_R (k := .top j) trivial hy).2.2.1
  have hcan := cancel_ge h.disj_zero hU h.interior_ne (fun k => topH (HSet (τ.L0 k)))
    (fun k => botH (HSet (τ.L0 k))) (fun k => (tops k).1) (fun k => (tops k).2)
    (fun k => (bots k).1) (fun k => (bots k).2) τ.H
    (fun k => by
      obtain ⟨y, hy, e⟩ := (tops k).2
      rw [← e]
      have := h.sub_B0 k hy
      rw [mem_B0] at this
      exact this.2.2.1)
    (apex τ)
    (fun k => by
      obtain ⟨y, hy, e⟩ := (bots k).2
      rw [← e]
      by_cases hk : k = .base
      · subst hk; exact apex_le hy
      · have := (hbnd k hk y hy).1
        simp only [apex]
        linarith)
    ⟨.base, h.botH_base⟩
  rw [h.union_zero, slice_apex, add_zero] at hcan
  refine
    { W0 := by linarith
      H2 := by linarith
      T0 := hT
      hb := rfl
      hwl := rfl
      hwr := rfl
      bwl := by simp
      ne := h.interior_ne
      bdd := fun k => (h.isCompact_piece k).isBounded
      area := sum_volume_le h.disj_zero h.sub_B0
      top_le := fun k => (tops k).1
      top_eq := fun k => (tops k).2
      bot_le := fun k => (bots k).1
      bot_eq := fun k => (bots k).2
      cancel := (add_le_add_right h.slice_top _).trans hcan
      ext_sum := ?_
      normals := fun k q hq => h.good_normals k q hq }
  have hterm : ∀ k ∈ Finset.univ.erase (Pc.base (τ := τ)),
      topH (HSet (τ.L0 k)) - botH (HSet (τ.L0 k)) ≤ τ.H := by
    intro k hk
    have hk := Finset.ne_of_mem_erase hk
    obtain ⟨y, hy, e⟩ := (tops k).2
    obtain ⟨y', hy', e'⟩ := (bots k).2
    rw [← e, ← e']
    linarith [(hbnd k hk y hy).2, (hbnd k hk y' hy').1]
  calc ∑ k ∈ Finset.univ.erase Pc.base, (topH (HSet (τ.L0 k)) - botH (HSet (τ.L0 k)))
      ≤ ∑ _k ∈ Finset.univ.erase (Pc.base (τ := τ)), (τ.H : ℝ) := Finset.sum_le_sum hterm
    _ ≤ (Fintype.card (Pc τ) : ℝ) * τ.H := by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Finset.card_erase_le).trans (le_of_eq Finset.card_univ)
    _ ≤ (3 + τ.W * τ.H + 2 * τ.nA + τ.nT : ℝ) * τ.H :=
        mul_le_mul_of_nonneg_right card_pc (by positivity)
    _ < τ.T := h.T_big

end OK

end Tmpl

end

end Hull.Cham
