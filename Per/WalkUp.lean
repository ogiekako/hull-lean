import Cham.Conc
import Cham.PlaneBridge
import WidthUpper

/-!
# The perimeter of a hull between two polylines

A finite set `F` lies over `[xl, xr]`, below the line of every segment of an upper polyline `U`
(`Up`) and above the line of every segment of a lower polyline `Lo` (`Dn`); both polylines run from
`xl` to `xr`. Then the perimeter of the convex hull of `F` is at most the length of the closed
curve `U`, right bridge, `Lo` backwards, left bridge (`per_le_env`, `per_le_env_abs`).

The proof feeds the edge vectors of this closed curve to `Side.majorant`: for a linear functional
`l` with `l (0, 1) ≥ 0`, a point of `F` over `t` is below the segment of `U` over `t`, hence `l` at
it is at most `l` at an end of that segment; likewise `l` at a point of `F` is at least `l` at a
vertex of `Lo`. Two paths around the closed curve join a vertex of `U` to a vertex of `Lo`, and
each changes `l` by at least the difference (`pair_bound`).

No concavity is needed for the bound itself; concavity of `U` and convexity of `Lo` only serve
to check `Up` and `Dn` at their own vertices (`up_mem`, `dn_mem`).
-/

open ConnLean Schoenflies Set Hull.Cham

namespace Hull.Per

noncomputable section

/-! ## Lower polylines and lengths -/

/-- Above the line of every segment of `Lo`. -/
def Dn (Lo : List (ℝ × ℝ)) (x y : ℝ) : Prop := ∀ e ∈ segs Lo, lin2 e.1 e.2 x ≤ y

/-- A convex polyline: nondecreasing slopes. -/
def Cvx (L : List (ℝ × ℝ)) : Prop := List.Pairwise (· ≤ ·) (sls L)

/-- The Euclidean length of a polyline. -/
def plen (L : List (ℝ × ℝ)) : ℝ :=
  ((segs L).map fun e => √((e.2.1 - e.1.1) ^ 2 + (e.2.2 - e.1.2) ^ 2)).sum

@[simp] theorem plen_nil : plen [] = 0 := rfl

@[simp] theorem plen_single (a : ℝ × ℝ) : plen [a] = 0 := rfl

theorem plen_cons_cons (a b : ℝ × ℝ) (t : List (ℝ × ℝ)) :
    plen (a :: b :: t) = √((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) + plen (b :: t) := by
  simp [plen, segs]

/-- Reflection in the horizontal axis. -/
def flipY (L : List (ℝ × ℝ)) : List (ℝ × ℝ) := L.map fun v => (v.1, -v.2)

theorem segs_map (f : ℝ × ℝ → ℝ × ℝ) : ∀ L : List (ℝ × ℝ),
    segs (L.map f) = (segs L).map fun e => (f e.1, f e.2)
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    have ih := segs_map f (b :: t)
    simp only [List.map_cons] at ih ⊢
    rw [segs, segs, ih, List.map_cons]

theorem lin2_flip (a b : ℝ × ℝ) (x : ℝ) : lin2 (a.1, -a.2) (b.1, -b.2) x = -lin2 a b x := by
  unfold lin2; dsimp only; ring

theorem sl_flip (a b : ℝ × ℝ) : sl (a.1, -a.2) (b.1, -b.2) = -sl a b := by
  unfold sl; dsimp only; ring

theorem sls_flip (L : List (ℝ × ℝ)) : sls (flipY L) = (sls L).map Neg.neg := by
  unfold sls flipY
  rw [segs_map, List.map_map, List.map_map]
  exact List.map_congr_left fun e _ => sl_flip e.1 e.2

theorem conc_flip {L : List (ℝ × ℝ)} : Conc (flipY L) ↔ Cvx L := by
  unfold Conc Cvx
  rw [sls_flip, List.pairwise_map]
  simp only [ge_iff_le, neg_le_neg_iff]

theorem incr_flip {L : List (ℝ × ℝ)} : Incr (flipY L) ↔ Incr L := by
  unfold Incr flipY
  rw [List.isChain_map]

theorem dn_iff_up_flip {L : List (ℝ × ℝ)} {x y : ℝ} : Dn L x y ↔ Up (flipY L) x (-y) := by
  unfold Dn Up flipY
  rw [segs_map, List.forall_mem_map]
  refine forall₂_congr fun e _ => ?_
  rw [lin2_flip, neg_le_neg_iff]

theorem dn_mono {L : List (ℝ × ℝ)} {x y y' : ℝ} (h : Dn L x y) (hy : y ≤ y') : Dn L x y' :=
  fun e he => (h e he).trans hy

/-- A convex polyline lies above the line of each of its segments. -/
theorem dn_mem {L : List (ℝ × ℝ)} (hI : Incr L) (hC : Cvx L) {v : ℝ × ℝ} (hv : v ∈ L) :
    Dn L v.1 v.2 :=
  dn_iff_up_flip.2 (up_mem (incr_flip.2 hI) (conc_flip.2 hC)
    (List.mem_map_of_mem (f := fun v : ℝ × ℝ => (v.1, -v.2)) hv))

/-- **Above the chord of two points above the lines.** -/
theorem dn_chord {L : List (ℝ × ℝ)} {a b : ℝ × ℝ} (ha : Dn L a.1 a.2) (hb : Dn L b.1 b.2)
    (hab : a.1 < b.1) {x y : ℝ} (h1 : a.1 ≤ x) (h2 : x ≤ b.1) (hy : lin2 a b x ≤ y) :
    Dn L x y := by
  refine dn_iff_up_flip.2 (up_chord (a := (a.1, -a.2)) (b := (b.1, -b.2)) (dn_iff_up_flip.1 ha)
    (dn_iff_up_flip.1 hb) hab h1 h2 ?_)
  rw [lin2_flip]; linarith

theorem up_head {U : List (ℝ × ℝ)} (hI : Incr U) (hC : Conc U) {a : ℝ × ℝ}
    (h : U.head? = some a) : Up U a.1 a.2 :=
  up_mem hI hC (List.mem_of_mem_head? h)

theorem up_last {U : List (ℝ × ℝ)} (hI : Incr U) (hC : Conc U) {a : ℝ × ℝ}
    (h : U.getLast? = some a) : Up U a.1 a.2 :=
  up_mem hI hC (List.mem_of_getLast? h)

theorem dn_head {L : List (ℝ × ℝ)} (hI : Incr L) (hC : Cvx L) {a : ℝ × ℝ}
    (h : L.head? = some a) : Dn L a.1 a.2 :=
  dn_mem hI hC (List.mem_of_mem_head? h)

theorem dn_last {L : List (ℝ × ℝ)} (hI : Incr L) (hC : Cvx L) {a : ℝ × ℝ}
    (h : L.getLast? = some a) : Dn L a.1 a.2 :=
  dn_mem hI hC (List.mem_of_getLast? h)

/-! ## The value of the polyline -/

theorem lastX_of_getLast? : ∀ (a g : ℝ × ℝ) (L : List (ℝ × ℝ)),
    (a :: L).getLast? = some g → lastX (a :: L) = g.1
  | a, g, [], h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h; rfl
  | a, g, b :: L, h => by
    rw [List.getLast?_cons_cons] at h
    exact lastX_of_getLast? b g L h

/-- Over its range, a concave polyline is the region below the lines of its segments. -/
theorem up_iff_le_pl {U : List (ℝ × ℝ)} (hI : Incr U) (hC : Conc U) {a g : ℝ × ℝ}
    (h0 : U.head? = some a) (h1 : U.getLast? = some g) (hag : a.1 < g.1) {x y : ℝ}
    (hx1 : a.1 ≤ x) (hx2 : x ≤ g.1) : Up U x y ↔ y ≤ pl U x := by
  obtain ⟨U', rfl⟩ := List.head?_eq_some_iff.1 h0
  have hl := lastX_of_getLast? a g U' h1
  constructor
  · intro hy
    obtain ⟨b, U'', rfl⟩ : ∃ b U'', U' = b :: U'' := by
      cases U' with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at h1
        subst h1; exact absurd hag (lt_irrefl _)
      | cons b U'' => exact ⟨b, U'', rfl⟩
    obtain ⟨e, he, heq⟩ := pl_eq_seg a b U'' hI x (by rw [hl]; exact hx2)
    rw [heq]; exact hy e he
  · intro hy e he
    refine hy.trans ?_
    have := pl_le_aff (sl e.1 e.2) (e.1.2 - sl e.1 e.2 * e.1.1) a U' hI
      (fun v hv => by rw [← lin2_aff]; exact below_seg hI hC he v hv) x hx1 (by rw [hl]; exact hx2)
    rwa [← lin2_aff] at this

/-- Over its range, a convex polyline is the region above the lines of its segments. -/
theorem dn_iff_pl_le {L : List (ℝ × ℝ)} (hI : Incr L) (hC : Cvx L) {a g : ℝ × ℝ}
    (h0 : L.head? = some a) (h1 : L.getLast? = some g) (hag : a.1 < g.1) {x y : ℝ}
    (hx1 : a.1 ≤ x) (hx2 : x ≤ g.1) : Dn L x y ↔ pl L x ≤ y := by
  obtain ⟨L', rfl⟩ := List.head?_eq_some_iff.1 h0
  have hl := lastX_of_getLast? a g L' h1
  constructor
  · intro hy
    obtain ⟨b, L'', rfl⟩ : ∃ b L'', L' = b :: L'' := by
      cases L' with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at h1
        subst h1; exact absurd hag (lt_irrefl _)
      | cons b L'' => exact ⟨b, L'', rfl⟩
    obtain ⟨e, he, heq⟩ := pl_eq_seg a b L'' hI x (by rw [hl]; exact hx2)
    rw [heq]; exact hy e he
  · intro hy e he
    refine le_trans ?_ hy
    have := aff_le_pl (sl e.1 e.2) (e.1.2 - sl e.1 e.2 * e.1.1) a L' hI
      (fun v hv => by rw [← lin2_aff]; exact dn_mem hI hC hv e he) x hx1 (by rw [hl]; exact hx2)
    rwa [← lin2_aff] at this

/-! ## A segment over each abscissa -/

theorem cover {t : ℝ} : ∀ (a g : ℝ × ℝ) (L : List (ℝ × ℝ)), (a :: L).getLast? = some g →
    a.1 ≤ t → t ≤ g.1 → a.1 < g.1 → ∃ e ∈ segs (a :: L), e.1.1 ≤ t ∧ t ≤ e.2.1
  | a, g, [], h, _, _, hag => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h; exact absurd hag (lt_irrefl _)
  | a, g, b :: L, h, h1, h2, hag => by
    by_cases hb : t ≤ b.1
    · exact ⟨(a, b), by simp [segs], h1, hb⟩
    · rw [List.getLast?_cons_cons] at h
      obtain ⟨e, he, he1, he2⟩ := cover b g L h (not_le.1 hb).le h2 (by linarith [not_le.1 hb])
      exact ⟨e, show e ∈ (a, b) :: segs (b :: L) from List.mem_cons_of_mem _ he, he1, he2⟩

/-- **A segment over each abscissa** between the ends. -/
theorem cover_seg {L : List (ℝ × ℝ)} {a g : ℝ × ℝ} (h0 : L.head? = some a)
    (h1 : L.getLast? = some g) (hag : a.1 < g.1) {t : ℝ} (ht1 : a.1 ≤ t) (ht2 : t ≤ g.1) :
    ∃ e ∈ segs L, e.1.1 ≤ t ∧ t ≤ e.2.1 := by
  obtain ⟨L', rfl⟩ := List.head?_eq_some_iff.1 h0
  exact cover a g L' h1 ht1 ht2 hag

theorem seg_comb {a b : ℝ × ℝ} {t : ℝ} (h1 : a.1 ≤ t) (h2 : t ≤ b.1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ t = (1 - θ) * a.1 + θ * b.1 ∧
      lin2 a b t = (1 - θ) * a.2 + θ * b.2 := by
  rcases h1.eq_or_lt with h | h
  · subst h
    exact ⟨0, le_rfl, zero_le_one, by ring, by rw [lin2_left]; ring⟩
  · have hd : 0 < b.1 - a.1 := by linarith
    refine ⟨(t - a.1) / (b.1 - a.1), div_nonneg (by linarith) hd.le,
      (div_le_one hd).2 (by linarith), ?_, ?_⟩
    · field_simp; ring
    · unfold lin2; field_simp; ring

/-! ## Linear functionals on the plane -/

/-- A point of the plane. -/
abbrev ptw (a : ℝ × ℝ) : Plane := Plane.mk a.1 a.2

theorem ptw_eq (z : Plane) : z = ptw (z 0, z 1) := by
  ext i; fin_cases i <;> simp

theorem l_ptw (l : Plane →L[ℝ] ℝ) (a : ℝ × ℝ) :
    l (ptw a) = a.1 * l (ptw (1, 0)) + a.2 * l (ptw (0, 1)) := by
  have : ptw a = a.1 • ptw (1, 0) + a.2 • ptw (0, 1) := by
    ext i; fin_cases i <;> simp [ptw]
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem norm_ptw_sub (a b : ℝ × ℝ) :
    ‖ptw b - ptw a‖ = √((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [ptw, Real.norm_eq_abs, sq_abs]

theorem comb_le_max {θ p q : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : (1 - θ) * p + θ * q ≤ max p q := by
  have := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (le_max_left p q))
  have := mul_nonneg h0 (sub_nonneg.2 (le_max_right p q))
  linarith

theorem min_le_comb {θ p q : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : min p q ≤ (1 - θ) * p + θ * q := by
  have := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (min_le_left p q))
  have := mul_nonneg h0 (sub_nonneg.2 (min_le_right p q))
  linarith

/-- Below a segment, an upward-nondecreasing functional is at most its value at an end. -/
theorem seg_up (l : Plane →L[ℝ] ℝ) (hl : 0 ≤ l (ptw (0, 1))) {a b : ℝ × ℝ} {t y : ℝ}
    (h1 : a.1 ≤ t) (h2 : t ≤ b.1) (hy : y ≤ lin2 a b t) :
    l (ptw (t, y)) ≤ max (l (ptw a)) (l (ptw b)) := by
  obtain ⟨θ, h0, h1', ht, hlin⟩ := seg_comb h1 h2
  rw [l_ptw l (t, y), l_ptw l a, l_ptw l b]
  dsimp only
  have hm := mul_le_mul_of_nonneg_right hy hl
  have e : t * l (ptw (1, 0)) + lin2 a b t * l (ptw (0, 1)) =
      (1 - θ) * (a.1 * l (ptw (1, 0)) + a.2 * l (ptw (0, 1))) +
        θ * (b.1 * l (ptw (1, 0)) + b.2 * l (ptw (0, 1))) := by
    rw [hlin, ht]; ring
  have := comb_le_max (p := a.1 * l (ptw (1, 0)) + a.2 * l (ptw (0, 1)))
    (q := b.1 * l (ptw (1, 0)) + b.2 * l (ptw (0, 1))) h0 h1'
  linarith

/-- Above a segment, an upward-nondecreasing functional is at least its value at an end. -/
theorem seg_dn (l : Plane →L[ℝ] ℝ) (hl : 0 ≤ l (ptw (0, 1))) {a b : ℝ × ℝ} {t y : ℝ}
    (h1 : a.1 ≤ t) (h2 : t ≤ b.1) (hy : lin2 a b t ≤ y) :
    min (l (ptw a)) (l (ptw b)) ≤ l (ptw (t, y)) := by
  obtain ⟨θ, h0, h1', ht, hlin⟩ := seg_comb h1 h2
  rw [l_ptw l (t, y), l_ptw l a, l_ptw l b]
  dsimp only
  have hm := mul_le_mul_of_nonneg_right hy hl
  have e : t * l (ptw (1, 0)) + lin2 a b t * l (ptw (0, 1)) =
      (1 - θ) * (a.1 * l (ptw (1, 0)) + a.2 * l (ptw (0, 1))) +
        θ * (b.1 * l (ptw (1, 0)) + b.2 * l (ptw (0, 1))) := by
    rw [hlin, ht]; ring
  have := min_le_comb (p := a.1 * l (ptw (1, 0)) + a.2 * l (ptw (0, 1)))
    (q := b.1 * l (ptw (1, 0)) + b.2 * l (ptw (0, 1))) h0 h1'
  linarith

theorem up_vertex {U : List (ℝ × ℝ)} {a g : ℝ × ℝ} (h0 : U.head? = some a)
    (h1 : U.getLast? = some g) (hag : a.1 < g.1) (l : Plane →L[ℝ] ℝ) (hl : 0 ≤ l (ptw (0, 1)))
    {t y : ℝ} (ht1 : a.1 ≤ t) (ht2 : t ≤ g.1) (hy : Up U t y) :
    ∃ v ∈ U, l (ptw (t, y)) ≤ l (ptw v) := by
  obtain ⟨e, he, he1, he2⟩ := cover_seg h0 h1 hag ht1 ht2
  have := seg_up l hl he1 he2 (hy e he)
  rcases max_choice (l (ptw e.1)) (l (ptw e.2)) with h | h
  · exact ⟨e.1, (segs_mem he).1, h ▸ this⟩
  · exact ⟨e.2, (segs_mem he).2, h ▸ this⟩

theorem dn_vertex {L : List (ℝ × ℝ)} {a g : ℝ × ℝ} (h0 : L.head? = some a)
    (h1 : L.getLast? = some g) (hag : a.1 < g.1) (l : Plane →L[ℝ] ℝ) (hl : 0 ≤ l (ptw (0, 1)))
    {t y : ℝ} (ht1 : a.1 ≤ t) (ht2 : t ≤ g.1) (hy : Dn L t y) :
    ∃ v ∈ L, l (ptw v) ≤ l (ptw (t, y)) := by
  obtain ⟨e, he, he1, he2⟩ := cover_seg h0 h1 hag ht1 ht2
  have := seg_dn l hl he1 he2 (hy e he)
  rcases min_choice (l (ptw e.1)) (l (ptw e.2)) with h | h
  · exact ⟨e.1, (segs_mem he).1, h ▸ this⟩
  · exact ⟨e.2, (segs_mem he).2, h ▸ this⟩

/-! ## Around the closed curve -/

/-- The total variation of `f` along a polyline. -/
def varw (f : ℝ × ℝ → ℝ) (L : List (ℝ × ℝ)) : ℝ := ((segs L).map fun e => |f e.2 - f e.1|).sum

theorem varw_cons_cons (f : ℝ × ℝ → ℝ) (a b : ℝ × ℝ) (t : List (ℝ × ℝ)) :
    varw f (a :: b :: t) = |f b - f a| + varw f (b :: t) := by
  simp [varw, segs]

/-- A vertex is joined to both ends along the polyline. -/
theorem peak_list (f : ℝ × ℝ → ℝ) : ∀ (a g : ℝ × ℝ) (L : List (ℝ × ℝ)),
    (a :: L).getLast? = some g → ∀ v ∈ a :: L, |f v - f a| + |f v - f g| ≤ varw f (a :: L)
  | a, g, [], h, v, hv => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    rw [List.mem_singleton] at hv
    subst h; rw [hv]; simp [varw, segs]
  | a, g, b :: L, h, v, hv => by
    rw [List.getLast?_cons_cons] at h
    rw [varw_cons_cons]
    have ihb := peak_list f b g L h b List.mem_cons_self
    rcases List.mem_cons.1 hv with hv | hv
    · rw [hv]
      have := abs_sub_le (f a) (f b) (f g)
      have := abs_sub_comm (f a) (f b)
      simp only [sub_self, abs_zero, zero_add] at ihb ⊢
      linarith
    · have ih := peak_list f b g L h v hv
      have := abs_sub_le (f v) (f b) (f a)
      have := abs_sub_comm (f b) (f a)
      linarith

/-- **From a vertex of `U` to a vertex of `Lo`**, both ways around the closed curve. -/
theorem pair_bound (f : ℝ × ℝ → ℝ) {U L : List (ℝ × ℝ)} {a g c d : ℝ × ℝ}
    (hU0 : U.head? = some a) (hU1 : U.getLast? = some g) (hL0 : L.head? = some c)
    (hL1 : L.getLast? = some d) {v w : ℝ × ℝ} (hv : v ∈ U) (hw : w ∈ L) :
    2 * (f v - f w) ≤ varw f U + varw f L + |f a - f c| + |f g - f d| := by
  obtain ⟨U', rfl⟩ := List.head?_eq_some_iff.1 hU0
  obtain ⟨L', rfl⟩ := List.head?_eq_some_iff.1 hL0
  have p1 := peak_list f a g U' hU1 v hv
  have p2 := peak_list f c d L' hL1 w hw
  have := le_abs_self (f v - f a)
  have := le_abs_self (f a - f c)
  have := neg_abs_le (f w - f c)
  have := le_abs_self (f v - f g)
  have := le_abs_self (f g - f d)
  have := neg_abs_le (f w - f d)
  linarith

/-! ## The bound -/

/-- The edge vectors of the closed curve. -/
def edgesW (U L : List (ℝ × ℝ)) (a c g d : ℝ × ℝ) : List Plane :=
  (segs U).map (fun e => ptw e.2 - ptw e.1) ++ (segs L).map (fun e => ptw e.2 - ptw e.1) ++
    [ptw a - ptw c, ptw g - ptw d]

theorem sum_edgesW (h : Plane → ℝ) (U L : List (ℝ × ℝ)) (a c g d : ℝ × ℝ) :
    ((edgesW U L a c g d).map h).sum =
      ((segs U).map fun e => h (ptw e.2 - ptw e.1)).sum +
        ((segs L).map fun e => h (ptw e.2 - ptw e.1)).sum + h (ptw a - ptw c) +
          h (ptw g - ptw d) := by
  simp only [edgesW, List.map_append, List.sum_append, List.map_map, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Function.comp_def]
  ring

/-- **The perimeter of a hull between two polylines.** -/
theorem per_le_env_abs {F : Set P} (hF : F.Finite) (hn : (interior (convexHull ℝ F)).Nonempty)
    {U Lo : List (ℝ × ℝ)} {xl xr u0 u1 l0 l1 : ℝ}
    (hU0 : U.head? = some (xl, u0)) (hU1 : U.getLast? = some (xr, u1))
    (hL0 : Lo.head? = some (xl, l0)) (hL1 : Lo.getLast? = some (xr, l1))
    (hFx : ∀ x ∈ F, xl ≤ x 0 ∧ x 0 ≤ xr) (hFU : ∀ x ∈ F, Up U (x 0) (x 1))
    (hFL : ∀ x ∈ F, Dn Lo (x 0) (x 1)) :
    Cost.perimeter.measure (planeSet (convexHull ℝ F)) ≤
      ENNReal.ofReal (plen U + plen Lo + |u0 - l0| + |u1 - l1|) := by
  -- the hull has interior, so `xl < xr`
  have hlr : xl < xr := by
    by_contra hc
    replace hc := not_lt.1 hc
    obtain ⟨z, hz⟩ := hn
    let π : P →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    have hsub : convexHull ℝ F ⊆ π ⁻¹' {xl} := by
      refine convexHull_min (fun x hx => ?_) ((convex_singleton xl).linear_preimage π.toLinearMap)
      have := hFx x hx
      show x 0 = xl
      linarith
    have := interior_mono hsub hz
    rw [π.interior_preimage (fun r => ⟨fun _ => r, rfl⟩), interior_singleton] at this
    exact this
  rw [← convexHull_planeSet]
  have hv : (planeSet F).Finite := hF.preimage toP.injective.injOn
  have hn' : (interior (convexHull ℝ (planeSet F))).Nonempty := by
    rw [convexHull_planeSet, planeSet_interior]; exact hn.preimage toP.surjective
  set W := edgesW U Lo (xl, u0) (xl, l0) (xr, u1) (xr, l1) with hW
  -- the functional bound, for functionals nondecreasing upwards
  have proj : ∀ l : Plane →L[ℝ] ℝ, 0 ≤ l (ptw (0, 1)) → ∀ x ∈ planeSet F, ∀ y ∈ planeSet F,
      2 * (l x - l y) ≤ ∑ i : Fin W.length, |l W[i.1]| := by
    intro l hl x hx y hy
    rw [Fin.sum_univ_fun_getElem W (fun w => |l w|), hW, sum_edgesW]
    have hx' : toP x ∈ F := hx
    have hy' : toP y ∈ F := hy
    obtain ⟨v, hvU, hv⟩ := up_vertex hU0 hU1 hlr l hl (hFx _ hx').1 (hFx _ hx').2 (hFU _ hx')
    obtain ⟨w, hwL, hw⟩ := dn_vertex hL0 hL1 hlr l hl (hFx _ hy').1 (hFx _ hy').2 (hFL _ hy')
    simp only [toP_apply] at hv hw
    have ex : l x = l (ptw (x 0, x 1)) := by rw [← ptw_eq]
    have ey : l y = l (ptw (y 0, y 1)) := by rw [← ptw_eq]
    have hb := pair_bound (fun v => l (ptw v)) hU0 hU1 hL0 hL1 hvU hwL
    simp only [map_sub]
    unfold varw at hb
    linarith
  have key := Side.majorant hv hn' (fun i : Fin W.length => W[i.1]) (by
    intro l x hx y hy
    rcases le_total 0 (l (ptw (0, 1))) with h | h
    · exact proj l h x hx y hy
    · have t := proj (-l) (by simp [h]) y hy x hx
      simpa only [neg_apply, abs_neg, neg_sub_neg] using t)
  refine key.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [Fin.sum_univ_fun_getElem W (fun w => ‖w‖), hW, sum_edgesW]
  simp only [norm_ptw_sub, plen, sub_self]
  simp [Real.sqrt_sq_eq_abs]

/-- **The perimeter of a hull between two polylines**, with the upper ends above the lower
ends. -/
theorem per_le_env {F : Set P} (hF : F.Finite) (hn : (interior (convexHull ℝ F)).Nonempty)
    {U Lo : List (ℝ × ℝ)} {xl xr u0 u1 l0 l1 : ℝ}
    (hU0 : U.head? = some (xl, u0)) (hU1 : U.getLast? = some (xr, u1))
    (hL0 : Lo.head? = some (xl, l0)) (hL1 : Lo.getLast? = some (xr, l1))
    (h0 : l0 ≤ u0) (h1 : l1 ≤ u1)
    (hFx : ∀ x ∈ F, xl ≤ x 0 ∧ x 0 ≤ xr) (hFU : ∀ x ∈ F, Up U (x 0) (x 1))
    (hFL : ∀ x ∈ F, Dn Lo (x 0) (x 1)) :
    Cost.perimeter.measure (planeSet (convexHull ℝ F)) ≤
      ENNReal.ofReal (plen U + plen Lo + (u0 - l0) + (u1 - l1)) := by
  have := per_le_env_abs hF hn hU0 hU1 hL0 hL1 hFx hFU hFL
  rwa [abs_of_nonneg (sub_nonneg.2 h0), abs_of_nonneg (sub_nonneg.2 h1)] at this

end

end Hull.Per
