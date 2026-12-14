import Cham.Inst

/-!
# Closeness of the output to the zero tiling

Each output piece is within `δ` of its piece of the zero tiling in the Hausdorff sense (sup norm),
shown through vertices: every vertex of one is within `δ` of a point of the other.
-/

namespace Hull.Cham

open Matrix Set

theorem convex_thick {K : Set P} (hK : Convex ℝ K) (δ : ℝ) : Convex ℝ (Thick K δ) := by
  rintro x ⟨k, hk, hx⟩ y ⟨l, hl, hy⟩ a b ha hb hab
  refine ⟨a • k + b • l, hK hk hl ha hb hab, ?_⟩
  have e : a • x + b • y - (a • k + b • l) = a • (x - k) + b • (y - l) := by
    simp only [smul_sub]; abel
  rw [e]
  calc ‖a • (x - k) + b • (y - l)‖ ≤ a * ‖x - k‖ + b * ‖y - l‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * δ + b * δ := by gcongr
    _ = δ := by rw [← add_mul, hab, one_mul]

theorem norm_qp_le {a b : ℚ × ℚ} {δ : ℝ} (h1 : |(a.1 : ℝ) - b.1| ≤ δ) (h2 : |(a.2 : ℝ) - b.2| ≤ δ) :
    ‖qp a - qp b‖ ≤ δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h1
  refine (pi_norm_le_iff_of_nonneg hδ).2 fun c => ?_
  fin_cases c
  · simpa [qp, Real.norm_eq_abs] using h1
  · simpa [qp, Real.norm_eq_abs] using h2

/-- A piece is within `δ` of another if each of its vertices is. -/
theorem VL.subset_thick {V : VL} {K : Set P} (hK : Convex ℝ K) {δ : ℝ}
    (h : ∀ a ∈ V.L, ∃ y ∈ K, ‖qp a.1 - y‖ ≤ δ) : V.set ⊆ Thick K δ :=
  V.set_subset (convex_thick hK δ) fun a ha => h a ha

/-- A point between two vertices at the same height is in the piece. -/
theorem VL.mem_between (V : VL) {a b : (ℚ × ℚ) × ℕ} (ha : a ∈ V.L) (hb : b ∈ V.L)
    (hy : a.1.2 = b.1.2) {x : ℚ} (h1 : a.1.1 ≤ x) (h2 : x ≤ b.1.1) : qp (x, a.1.2) ∈ V.set := by
  have hab : a.1.1 < b.1.1 ∨ a.1.1 = b.1.1 := lt_or_eq_of_le (h1.trans h2)
  rcases hab with hlt | heq
  · set l : ℚ := (x - a.1.1) / (b.1.1 - a.1.1)
    have hd : (0 : ℚ) < b.1.1 - a.1.1 := by linarith
    have hl0 : 0 ≤ l := div_nonneg (by linarith) hd.le
    have hl1 : l ≤ 1 := by rw [div_le_one hd]; linarith
    have := V.convex (V.mem_set ha) (V.mem_set hb) (a := 1 - (l : ℝ)) (b := l)
      (by have : (l : ℝ) ≤ 1 := by exact_mod_cast hl1
          linarith) (by exact_mod_cast hl0) (by ring)
    convert this using 1
    funext c
    have ex : (x : ℝ) = (1 - (l : ℝ)) * a.1.1 + l * b.1.1 := by
      have : x = (1 - l) * a.1.1 + l * b.1.1 := by simp only [l]; field_simp; ring
      exact_mod_cast this
    fin_cases c
    · simp [qp, ex]
    · simp [qp, hy]; ring
  · have hx : x = a.1.1 := by linarith
    have : qp (x, a.1.2) = qp a.1 := by rw [hx]
    rw [this]; exact V.mem_set ha

/-! ## Close cells -/

/-- Two optional corners, both absent or both present and close. -/
def OClose (δ : ℝ) : Option (ℚ × ℚ) → Option (ℚ × ℚ) → Prop
  | none, none => True
  | some c, some c' => |(c.1 : ℝ) - c'.1| ≤ δ ∧ |(c.2 : ℝ) - c'.2| ≤ δ
  | _, _ => False

theorem OClose.symm {δ : ℝ} {o o' : Option (ℚ × ℚ)} (h : OClose δ o o') : OClose δ o' o := by
  rcases o with _ | c <;> rcases o' with _ | c' <;> simp only [OClose] at h ⊢
  exact ⟨by rw [abs_sub_comm]; exact h.1, by rw [abs_sub_comm]; exact h.2⟩

/-- Two cells of the same shape with close coordinates (roofs aside). -/
structure CellG.Close (g g' : CellG) (δ : ℝ) : Prop where
  xL : |(g.xL : ℝ) - g'.xL| ≤ δ
  xR : |(g.xR : ℝ) - g'.xR| ≤ δ
  yB : |(g.yB : ℝ) - g'.yB| ≤ δ
  yT : |(g.yT : ℝ) - g'.yT| ≤ δ
  sw : OClose δ g.sw g'.sw
  se : OClose δ g.se g'.se
  ne : OClose δ g.ne g'.ne
  nw : OClose δ g.nw g'.nw

theorem CellG.Close.symm {g g' : CellG} {δ : ℝ} (h : g.Close g' δ) : g'.Close g δ :=
  ⟨by rw [abs_sub_comm]; exact h.xL, by rw [abs_sub_comm]; exact h.xR,
    by rw [abs_sub_comm]; exact h.yB, by rw [abs_sub_comm]; exact h.yT,
    h.sw.symm, h.se.symm, h.ne.symm, h.nw.symm⟩

set_option maxHeartbeats 1000000 in
/-- Close cells without roofs have pointwise close vertex lists. -/
theorem CellG.Close.verts {g g' : CellG} {δ : ℝ} (h : g.Close g' δ) (hr : g.roof = none)
    (hr' : g'.roof = none) :
    List.Forall₂ (fun a b => ‖qp a.1 - qp b.1‖ ≤ δ) g.verts g'.verts := by
  obtain ⟨xL, xR, yB, yT, sw, se, ne, nw, roof⟩ := g
  obtain ⟨xL', xR', yB', yT', sw', se', ne', nw', roof'⟩ := g'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp only at hr hr' h1 h2 h3 h4 h5 h6 h7 h8
  subst hr hr'
  rcases sw with _ | ⟨a1, a2⟩ <;> rcases sw' with _ | ⟨a1', a2'⟩ <;> simp only [OClose] at h5 <;>
  rcases se with _ | ⟨b1, b2⟩ <;> rcases se' with _ | ⟨b1', b2'⟩ <;> simp only [OClose] at h6 <;>
  rcases ne with _ | ⟨c1, c2⟩ <;> rcases ne' with _ | ⟨c1', c2'⟩ <;> simp only [OClose] at h7 <;>
  rcases nw with _ | ⟨d1, d2⟩ <;> rcases nw' with _ | ⟨d1', d2'⟩ <;> simp only [OClose] at h8 <;>
  simp only [CellG.verts, List.cons_append, List.nil_append, List.forall₂_cons,
    List.Forall₂.nil, and_true] <;>
  (try obtain ⟨h5a, h5b⟩ := h5) <;> (try obtain ⟨h6a, h6b⟩ := h6) <;>
  (try obtain ⟨h7a, h7b⟩ := h7) <;> (try obtain ⟨h8a, h8b⟩ := h8) <;>
  split_ands <;> exact norm_qp_le (by assumption) (by assumption)

theorem forall₂_exists {α β : Type*} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → ∀ a ∈ l, ∃ b ∈ l', R a b
  | _, _, .cons hab h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, h'⟩ := forall₂_exists h a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h'⟩

/-- The vertices of the bottom corners. -/
def CellG.lower (g : CellG) : List ((ℚ × ℚ) × ℕ) :=
  (match g.sw with
    | some c => [((g.xL, c.2), 0), ((c.1, g.yB), 1)]
    | none => [((g.xL, g.yB), 1)]) ++
  (match g.se with
    | some c => [((c.1, g.yB), 2), ((g.xR, c.2), 3)]
    | none => [((g.xR, g.yB), 3)])

theorem CellG.verts_eq (g : CellG) : g.verts = g.lower ++
    (match g.roof with
    | some t => [((g.xR, g.yT), 4), (t, 6), ((g.xL, g.yT), 7)]
    | none =>
      (match g.ne with
        | some c => [((g.xR, c.1), 4), ((c.2, g.yT), 5)]
        | none => [((g.xR, g.yT), 5)]) ++
      (match g.nw with
        | some c => [((c.1, g.yT), 6), ((g.xL, c.2), 7)]
        | none => [((g.xL, g.yT), 7)])) := by
  rw [CellG.lower, List.append_assoc]; rfl

theorem CellG.Close.lower {g g' : CellG} {δ : ℝ} (h : g.Close g' δ) :
    List.Forall₂ (fun a b => ‖qp a.1 - qp b.1‖ ≤ δ) g.lower g'.lower := by
  obtain ⟨xL, xR, yB, yT, sw, se, ne, nw, roof⟩ := g
  obtain ⟨xL', xR', yB', yT', sw', se', ne', nw', roof'⟩ := g'
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := h
  simp only at h1 h2 h3 h4 h5 h6
  rcases sw with _ | ⟨a1, a2⟩ <;> rcases sw' with _ | ⟨a1', a2'⟩ <;> simp only [OClose] at h5 <;>
  rcases se with _ | ⟨b1, b2⟩ <;> rcases se' with _ | ⟨b1', b2'⟩ <;> simp only [OClose] at h6 <;>
  simp only [CellG.lower, List.cons_append, List.nil_append, List.forall₂_cons,
    List.Forall₂.nil, and_true] <;>
  (try obtain ⟨h5a, h5b⟩ := h5) <;> (try obtain ⟨h6a, h6b⟩ := h6) <;>
  split_ands <;> exact norm_qp_le (by assumption) (by assumption)

/-- **Close cells are close as sets**, also when the first one carries a roof over a flat top. -/
theorem CellG.Close.thick {g g' : CellG} {δ : ℝ} (hg : g.Good) (hg' : g'.Good) (h : g.Close g' δ)
    (hr' : g'.roof = none)
    (hroof : ∀ t, g.roof = some t → g'.ne = none ∧ g'.nw = none ∧ g'.xL ≤ t.1 ∧ t.1 ≤ g'.xR ∧
      |(t.2 : ℝ) - g'.yT| ≤ δ) :
    (g.vl hg).set ⊆ Thick (g'.vl hg').set δ ∧ (g'.vl hg').set ⊆ Thick (g.vl hg).set δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h.xL
  rcases hgr : g.roof with _ | t
  · have hv := h.verts hgr hr'
    have hv' := h.symm.verts hr' hgr
    constructor
    · refine VL.subset_thick (g'.vl hg').convex fun a ha => ?_
      obtain ⟨b, hb, hab⟩ := forall₂_exists hv a ha
      exact ⟨_, (g'.vl hg').mem_set hb, hab⟩
    · refine VL.subset_thick (g.vl hg).convex fun a ha => ?_
      obtain ⟨b, hb, hab⟩ := forall₂_exists hv' a ha
      exact ⟨_, (g.vl hg).mem_set hb, hab⟩
  · obtain ⟨hne, hnw, hx1, hx2, hy⟩ := hroof t hgr
    have hl := h.lower
    have hl' := h.symm.lower
    have e1 : g.verts = g.lower ++ [((g.xR, g.yT), 4), (t, 6), ((g.xL, g.yT), 7)] := by
      rw [CellG.verts_eq, hgr]
    have e2 : g'.verts = g'.lower ++ [((g'.xR, g'.yT), 5), ((g'.xL, g'.yT), 7)] := by
      rw [CellG.verts_eq, hr', hne, hnw]; rfl
    have m1 : ∀ a, a ∈ g.lower ++ [((g.xR, g.yT), 4), (t, 6), ((g.xL, g.yT), 7)] →
        qp a.1 ∈ (g.vl hg).set := fun a ha => (g.vl hg).mem_set (show a ∈ g.verts by rw [e1]; exact ha)
    have m2 : ∀ a, a ∈ g'.lower ++ [((g'.xR, g'.yT), 5), ((g'.xL, g'.yT), 7)] →
        qp a.1 ∈ (g'.vl hg').set :=
      fun a ha => (g'.vl hg').mem_set (show a ∈ g'.verts by rw [e2]; exact ha)
    constructor
    · refine VL.subset_thick (g'.vl hg').convex fun a ha => ?_
      change a ∈ g.verts at ha
      rw [e1, List.mem_append] at ha
      rcases ha with ha | ha
      · obtain ⟨b, hb, hab⟩ := forall₂_exists hl a ha
        exact ⟨_, m2 b (List.mem_append_left _ hb), hab⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · exact ⟨_, m2 ((g'.xR, g'.yT), 5) (by simp), norm_qp_le h.xR h.yT⟩
        · refine ⟨qp (t.1, g'.yT), ?_, norm_qp_le (by simpa using hδ) hy⟩
          have hm : ∀ a ∈ [((g'.xR, g'.yT), 5), ((g'.xL, g'.yT), 7)], a ∈ (g'.vl hg').L := by
            intro a ha; show a ∈ g'.verts; rw [e2]; exact List.mem_append_right _ ha
          exact (g'.vl hg').mem_between (a := ((g'.xL, g'.yT), 7)) (b := ((g'.xR, g'.yT), 5))
            (hm _ (by simp)) (hm _ (by simp)) rfl hx1 hx2
        · exact ⟨_, m2 ((g'.xL, g'.yT), 7) (by simp), norm_qp_le h.xL h.yT⟩
    · refine VL.subset_thick (g.vl hg).convex fun a ha => ?_
      change a ∈ g'.verts at ha
      rw [e2, List.mem_append] at ha
      rcases ha with ha | ha
      · obtain ⟨b, hb, hab⟩ := forall₂_exists hl' a ha
        exact ⟨_, m1 b (List.mem_append_left _ hb), hab⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact ⟨_, m1 ((g.xR, g.yT), 4) (by simp), norm_qp_le h.symm.xR h.symm.yT⟩
        · exact ⟨_, m1 ((g.xL, g.yT), 7) (by simp), norm_qp_le h.symm.xL h.symm.yT⟩

theorem forall₂_swap {α β : Type*} {R : α → β → Prop} {R' : β → α → Prop}
    (hR : ∀ a b, R a b → R' b a) : ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' →
      List.Forall₂ R' l' l
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (hR _ _ h) (forall₂_swap hR t)

/-- Pieces with pointwise close vertex lists are close. -/
theorem VL.thick_of_forall₂ {V V' : VL} {δ : ℝ}
    (h : List.Forall₂ (fun a b => ‖qp a.1 - qp b.1‖ ≤ δ) V.L V'.L) :
    V.set ⊆ Thick V'.set δ ∧ V'.set ⊆ Thick V.set δ := by
  constructor
  · refine VL.subset_thick V'.convex fun a ha => ?_
    obtain ⟨b, hb, hab⟩ := forall₂_exists h a ha
    exact ⟨_, V'.mem_set hb, hab⟩
  · have h' : List.Forall₂ (fun a b => ‖qp a.1 - qp b.1‖ ≤ δ) V'.L V.L :=
      forall₂_swap (fun a b hab => by rw [norm_sub_rev]; exact hab) h
    refine VL.subset_thick V.convex fun a ha => ?_
    obtain ⟨b, hb, hab⟩ := forall₂_exists h' a ha
    exact ⟨_, V.mem_set hb, hab⟩

theorem thick_refl {V : VL} {δ : ℝ} (hδ : 0 ≤ δ) : V.set ⊆ Thick V.set δ ∧ V.set ⊆ Thick V.set δ :=
  ⟨subset_thick hδ, subset_thick hδ⟩

namespace Pc'

theorem ancL_thick {Y Y' a : ℚ} {h : 0 < a} {δ : ℝ} (hY : |(Y : ℝ) - Y'| ≤ δ) :
    (ancL Y a h).set ⊆ Thick (ancL Y' a h).set δ ∧ (ancL Y' a h).set ⊆ Thick (ancL Y a h).set δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hY
  have z : |((0 : ℚ) : ℝ) - ((0 : ℚ) : ℝ)| ≤ δ := by simpa using hδ
  have z' : |((a / 5 : ℚ) : ℝ) - ((a / 5 : ℚ) : ℝ)| ≤ δ := by simpa using hδ
  apply VL.thick_of_forall₂
  simp only [ancL, List.forall₂_cons, List.Forall₂.nil, and_true]
  refine ⟨norm_qp_le z ?_, norm_qp_le z' hY, norm_qp_le z ?_⟩
  · push_cast; rw [show (Y : ℝ) - 1 / 5 - (Y' - 1 / 5) = Y - Y' by ring]; exact hY
  · push_cast; rw [show (Y : ℝ) + 1 / 5 - (Y' + 1 / 5) = Y - Y' by ring]; exact hY

theorem ancR_thick {Wq Y Y' a : ℚ} {h : 0 < a} {δ : ℝ} (hY : |(Y : ℝ) - Y'| ≤ δ) :
    (ancR Wq Y a h).set ⊆ Thick (ancR Wq Y' a h).set δ ∧
      (ancR Wq Y' a h).set ⊆ Thick (ancR Wq Y a h).set δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hY
  have z : |((Wq - a / 5 : ℚ) : ℝ) - ((Wq - a / 5 : ℚ) : ℝ)| ≤ δ := by simpa using hδ
  have z' : |((Wq : ℚ) : ℝ) - ((Wq : ℚ) : ℝ)| ≤ δ := by simpa using hδ
  apply VL.thick_of_forall₂
  simp only [ancR, List.forall₂_cons, List.Forall₂.nil, and_true]
  refine ⟨norm_qp_le z hY, norm_qp_le z' ?_, norm_qp_le z' ?_⟩
  · push_cast; rw [show (Y : ℝ) - 1 / 5 - (Y' - 1 / 5) = Y - Y' by ring]; exact hY
  · push_cast; rw [show (Y : ℝ) + 1 / 5 - (Y' + 1 / 5) = Y - Y' by ring]; exact hY

/-- A top piece with a tip is close to the flat top piece of the zero tiling. -/
theorem top_thick {X Hq e e0 hc : ℚ} {t : ℚ × ℚ} {he he0 hc5 hc50 ht ht0} {δ : ℝ}
    (hee : |(e : ℝ) - e0| ≤ δ) (hhc : |(hc : ℝ)| ≤ δ) (hx1 : X - e0 ≤ t.1) (hx2 : t.1 ≤ X + e0)
    (hty : |(t.2 : ℝ) - Hq| ≤ δ) :
    (top X Hq e hc (some t) he hc5 ht).set ⊆ Thick (top X Hq e0 0 none he0 hc50 ht0).set δ ∧
      (top X Hq e0 0 none he0 hc50 ht0).set ⊆ Thick (top X Hq e hc (some t) he hc5 ht).set δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hhc
  set V := top X Hq e hc (some t) he hc5 ht
  set V' := top X Hq e0 0 none he0 hc50 ht0
  have hy : |((Hq - hc : ℚ) : ℝ) - ((Hq - 0 : ℚ) : ℝ)| ≤ δ := by
    push_cast; rw [show (Hq : ℝ) - hc - (Hq - 0) = -hc by ring, abs_neg]; exact hhc
  have hy' : |((Hq - 0 : ℚ) : ℝ) - ((Hq - hc : ℚ) : ℝ)| ≤ δ := by rw [abs_sub_comm]; exact hy
  have hxl : |((X - e : ℚ) : ℝ) - ((X - e0 : ℚ) : ℝ)| ≤ δ := by
    push_cast; rw [show (X : ℝ) - e - (X - e0) = -(e - e0) by ring, abs_neg]; exact hee
  have hxr : |((X + e : ℚ) : ℝ) - ((X + e0 : ℚ) : ℝ)| ≤ δ := by
    push_cast; rw [show (X : ℝ) + e - (X + e0) = e - e0 by ring]; exact hee
  have hxl' : |((X - e0 : ℚ) : ℝ) - ((X - e : ℚ) : ℝ)| ≤ δ := by rw [abs_sub_comm]; exact hxl
  have hxr' : |((X + e0 : ℚ) : ℝ) - ((X + e : ℚ) : ℝ)| ≤ δ := by rw [abs_sub_comm]; exact hxr
  have z : ∀ q : ℚ, |(q : ℝ) - q| ≤ δ := fun q => by simpa using hδ
  have hV : V.L = [((X - e, Hq - hc), 0), ((X, Hq - 1 / 5), 2), ((X + e, Hq - hc), 4), (t, 6)] := rfl
  have hV' : V'.L = [((X - e0, Hq - 0), 0), ((X, Hq - 1 / 5), 2), ((X + e0, Hq - 0), 5)] := rfl
  constructor
  · refine VL.subset_thick V'.convex fun a ha => ?_
    rw [hV] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨_, V'.mem_set (a := ((X - e0, Hq - 0), 0)) (by rw [hV']; simp), norm_qp_le hxl hy⟩
    · exact ⟨_, V'.mem_set (a := ((X, Hq - 1 / 5), 2)) (by rw [hV']; simp), norm_qp_le (z _) (z _)⟩
    · exact ⟨_, V'.mem_set (a := ((X + e0, Hq - 0), 5)) (by rw [hV']; simp), norm_qp_le hxr hy⟩
    · refine ⟨qp (t.1, Hq - 0), V'.mem_between (a := ((X - e0, Hq - 0), 0))
        (b := ((X + e0, Hq - 0), 5)) (by rw [hV']; simp) (by rw [hV']; simp) rfl hx1 hx2,
        norm_qp_le (z _) ?_⟩
      push_cast; rw [sub_zero]; exact hty
  · refine VL.subset_thick V.convex fun a ha => ?_
    rw [hV'] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨_, V.mem_set (a := ((X - e, Hq - hc), 0)) (by rw [hV]; simp), norm_qp_le hxl' hy'⟩
    · exact ⟨_, V.mem_set (a := ((X, Hq - 1 / 5), 2)) (by rw [hV]; simp), norm_qp_le (z _) (z _)⟩
    · exact ⟨_, V.mem_set (a := ((X + e, Hq - hc), 4)) (by rw [hV]; simp), norm_qp_le hxr' hy'⟩

end Pc'

end Hull.Cham
