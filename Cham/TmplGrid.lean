import Cham.TmplGlue

/-!
# Uniqueness of the zero tiling

After the frame lemma and the gluing of anchors and top triangles to their cells, the full cells,
each translated by the translation of its cell, tile the grid rectangle. With the first junction
lines glued, they satisfy `GridHyp`, so no cell moves (`GridHyp.rigid`), and then no piece moves
(`unique`): this is `lem:uniquegrid` for the template with half-plane pieces.
-/

namespace Hull.Cham

open Set Matrix

noncomputable section

namespace Tmpl

variable {τ : Tmpl} {β γ : ℝ}

/-- The pieces cut from the full cell `k`. -/
def F (k : Cell τ.D) : Finset (Pc τ) :=
  Finset.univ.filter fun p => ((k 0 : ℕ), (k 1 : ℕ)) ∈ cells p

theorem nf_of_cells {p : Pc τ} {q : ℕ × ℕ} (hq : q ∈ cells p) : NF p := by
  cases p with
  | base | wl | wr => simp [cells] at hq
  | _ => trivial

/-- The grid rectangle as a polygon. -/
def RRepR (τ : Tmpl) : RRep := [(![-1, 0], 0), (![1, 0], τ.W), (![0, -1], 0), (![0, 1], τ.H)]

theorem R_eq : τ.R = HSet τ.RRepR := by
  ext y
  simp only [R, RRepR, HSet, mem_setOf_eq, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, dot_vec]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩; refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem isClosed_shift {S : Set P} (hS : IsClosed S) (v : P) : IsClosed (Shift S v) := by
  rw [shift_eq]; exact hS.preimage (by fun_prop)

theorem interior_shift (S : Set P) (v : P) : interior (Shift S v) = Shift (interior S) v := by
  rw [shift_eq, shift_eq]
  exact ((Homeomorph.addRight (-v)).preimage_interior _).symm

theorem cell_lo (k : Cell τ.D) : τ.lo k 0 = τ.X (k 1) (k 0) := rfl
theorem cell_lo1 (k : Cell τ.D) : τ.lo k 1 = τ.Y (k 1) (k 0) := rfl
theorem cell_hi (k : Cell τ.D) : τ.hi k 0 = τ.X (k 1) ((k 0 : ℕ) + 1) := rfl
theorem cell_hi1 (k : Cell τ.D) : τ.hi k 1 = τ.Y ((k 1 : ℕ) + 1) (k 0) := rfl

theorem rev0 : (0 : Fin 2).rev = 1 := rfl
theorem rev1 : (1 : Fin 2).rev = 0 := rfl

namespace OK

variable (h : τ.OK β γ)
include h

/-! ## Sums along a line -/

theorem sum_row (k : Cell τ.D) :
    ∑ k' ∈ Finset.univ.filter (fun k' : Cell τ.D => k' 1 = k 1 ∧ k' 0 < k 0),
      (τ.X (k' 1) ((k' 0 : ℕ) + 1) - τ.X (k' 1) (k' 0)) = τ.X (k 1) (k 0) := by
  rw [Finset.sum_nbij (fun k' : Cell τ.D => (k' 0 : ℕ)) (t := Finset.range (k 0))
    (g := fun s => τ.X (k 1) (s + 1) - τ.X (k 1) s)]
  · rw [Finset.sum_range_sub (fun s => τ.X (k 1) s), h.X0, sub_zero]
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact Finset.mem_range.2 ha.2
  · intro a ha b hb e
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_setOf_eq] at ha hb
    exact cellEq e (by rw [ha.1, hb.1])
  · intro s hs
    have hs' := Finset.mem_range.1 hs
    refine ⟨mk2 (D := τ.D) ⟨s, by have := (k 0).isLt; omega⟩ (k 1), ?_, rfl⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_setOf_eq]
    exact ⟨rfl, Fin.mk_lt_mk.2 hs'⟩
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [ha.1]

theorem sum_col (k : Cell τ.D) :
    ∑ k' ∈ Finset.univ.filter (fun k' : Cell τ.D => k' 0 = k 0 ∧ k' 1 < k 1),
      (τ.Y ((k' 1 : ℕ) + 1) (k' 0) - τ.Y (k' 1) (k' 0)) = τ.Y (k 1) (k 0) := by
  rw [Finset.sum_nbij (fun k' : Cell τ.D => (k' 1 : ℕ)) (t := Finset.range (k 1))
    (g := fun r => τ.Y (r + 1) (k 0) - τ.Y r (k 0))]
  · rw [Finset.sum_range_sub (fun r => τ.Y r (k 0)), h.Y0, sub_zero]
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact Finset.mem_range.2 ha.2
  · intro a ha b hb e
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_setOf_eq] at ha hb
    exact cellEq (by rw [ha.1, hb.1]) e
  · intro r hr
    have hr' := Finset.mem_range.1 hr
    refine ⟨mk2 (D := τ.D) (k 0) ⟨r, by have := (k 1).isLt; omega⟩, ?_, rfl⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_setOf_eq]
    exact ⟨rfl, Fin.mk_lt_mk.2 hr'⟩
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [ha.1]

/-! ## The band of a cell -/

theorem band (k : Cell τ.D) (c : Fin 2) :
    {x : P | τ.lo k c ≤ x c ∧ x c ≤ τ.hi k c ∧ τ.lo k c.rev + γ ≤ x c.rev ∧
      x c.rev ≤ τ.hi k c.rev - γ} ⊆ HSet (τ.full (k 0) (k 1)) := by
  obtain ⟨hs, hr⟩ := cell_lt k
  intro x hx
  rw [mem_full]
  have hγ0 := h.γ0
  fin_cases c
  · simp only [Fin.zero_eta, Fin.isValue, rev0, cell_lo, cell_lo1, cell_hi, cell_hi1,
      mem_setOf_eq] at hx
    obtain ⟨x1, x2, x3, x4⟩ := hx
    refine ⟨x1, x2, by linarith, by linarith, fun hr1 hs1 => ?_, fun hr1 hs1 => ?_⟩
    · have hl := h.lam_pos _ _ hr1 hr hs1 hs
      have hst := h.stagY _ _ hr1 hr hs1 hs
      have hlg := (h.lγ _ _ hr1 hr hs1 hs).2
      have := mul_le_mul_of_nonneg_left x1 hl.le
      linarith
    · have hl := h.lam_pos _ _ (by omega) hr1 (by omega) hs1
      have hlg := (h.lγ _ _ (by omega) hr1 (by omega) hs1).2
      simp only [Nat.add_sub_cancel] at hlg
      have := mul_le_mul_of_nonneg_left x2 hl.le
      linarith
  · simp only [Fin.mk_one, Fin.isValue, rev1, cell_lo, cell_lo1, cell_hi, cell_hi1,
      mem_setOf_eq] at hx
    obtain ⟨x1, x2, x3, x4⟩ := hx
    refine ⟨by linarith, by linarith, x1, x2, fun hr1 hs1 => ?_, fun hr1 hs1 => ?_⟩
    · have hl := h.lam_pos _ _ hr1 hr hs1 hs
      have hst := h.stagY _ _ hr1 hr hs1 hs
      have hlg := (h.lγ _ _ hr1 hr hs1 hs).1
      have := mul_le_mul_of_nonneg_left (show τ.X (k 1) (k 0) + γ ≤ x 0 by linarith) hl.le
      have := mul_le_mul_of_nonneg_left hlg hl.le
      linarith
    · have hl := h.lam_pos _ _ (by omega) hr1 (by omega) hs1
      have hlg := (h.lγ _ _ (by omega) hr1 (by omega) hs1).1
      simp only [Nat.add_sub_cancel] at hlg
      have := mul_le_mul_of_nonneg_left
        (show x 0 ≤ τ.X (k 1) ((k 0 : ℕ) + 1) - γ by linarith) hl.le
      have := mul_le_mul_of_nonneg_left hlg hl.le
      linarith

variable {t : Pc τ → P} (hp : Post τ t)
include hp

/-! ## Full cells and the pieces cut from them -/

theorem t_eq_of_mem_F {k : Cell τ.D} {p : Pc τ} (hpF : p ∈ F k) : t p = t (.cell k) := by
  simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hpF
  have hW := h.W2
  cases p with
  | base | wl | wr => simp [cells] at hpF
  | cell k' =>
    simp only [cells, Finset.mem_singleton, Prod.mk.injEq] at hpF
    rw [cellEq hpF.1.symm hpF.2.symm]
  | ancL i =>
    have := h.ar_ge i
    simp only [cells, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpF
    rcases hpF with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · exact h.glue_ancL_lo hp i k e0 (by omega)
    · exact h.glue_ancL_up hp i k e0 e1
  | ancR i =>
    have := h.ar_ge i
    simp only [cells, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpF
    rcases hpF with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · exact h.glue_ancR_lo hp i k (by omega) (by omega)
    · exact h.glue_ancR_up hp i k (by omega) e1
  | top j =>
    have := h.tc_ge j
    have := h.H3
    simp only [cells, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpF
    rcases hpF with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · exact h.glue_top_l hp j k (by omega) (by omega)
    · exact h.glue_top_r hp j k e0 (by omega)

theorem shift_full_sub (k : Cell τ.D) :
    Shift (HSet (τ.full (k 0) (k 1))) (t (.cell k)) ⊆ ⋃ p ∈ F k, HSet (place τ.L0 t p) := by
  intro y hy
  have hW := h.W2
  have mem : ∀ p ∈ F k, y - t (.cell k) ∈ HSet (τ.L0 p) → y ∈ ⋃ p ∈ F k, HSet (place τ.L0 t p) :=
    fun p hpF hy' => mem_iUnion₂.2 ⟨p, hpF, by
      rw [mem_place, h.t_eq_of_mem_F hp hpF]; exact hy'⟩
  have hF : ∀ p : Pc τ, ((k 0 : ℕ), (k 1 : ℕ)) ∈ cells p → p ∈ F k := fun p hq => by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; exact hq
  rcases h.full_sub hy with hc | ⟨i, hi, hs0, hri⟩ | ⟨i, hi, hsW, hri⟩ | ⟨j, hj, hrH, hsj⟩
  · exact mem (.cell k) (hF _ (by simp [cells])) hc
  · refine mem (.ancL i) (hF _ ?_) hi
    have := h.ar_ge i
    simp only [cells, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  · refine mem (.ancR i) (hF _ ?_) hi
    have := h.ar_ge i
    simp only [cells, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  · refine mem (.top j) (hF _ ?_) hj
    simp only [cells, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega

theorem placed_sub_shift_full {p : Pc τ} (hpn : NF p) :
    HSet (place τ.L0 t p) ⊆ ⋃ k : Cell τ.D, Shift (HSet (τ.full (k 0) (k 1))) (t (.cell k)) := by
  intro y hy
  rw [mem_place] at hy
  obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 (h.sub_cells p hpn hy)
  obtain ⟨hs, hr⟩ := h.cells_lt p q hq
  set k : Cell τ.D := mk2 (D := τ.D) ⟨q.1, hs⟩ ⟨q.2, hr⟩
  have hpF : p ∈ F k := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; exact hq
  refine mem_iUnion.2 ⟨k, ?_⟩
  show y - t (.cell k) ∈ HSet (τ.full (k 0) (k 1))
  rw [← h.t_eq_of_mem_F hp hpF]
  exact hyq

/-! ## The hypotheses of the grid rigidity lemma -/

theorem disj_shift_full {k k' : Cell τ.D} (hne : k ≠ k') :
    Disjoint (interior (Shift (HSet (τ.full (k 0) (k 1))) (t (.cell k))))
      (interior (Shift (HSet (τ.full (k' 0) (k' 1))) (t (.cell k')))) := by
  obtain ⟨hs, hr⟩ := cell_lt k
  obtain ⟨hs', hr'⟩ := cell_lt k'
  have hd0 := h.disj_full hs hr hs' hr' (fun e => hne (by
    simp only [Prod.mk.injEq] at e; exact cellEq e.1 e.2))
  by_cases ht : t (.cell k) = t (.cell k')
  · rw [interior_shift, interior_shift, ht, Set.disjoint_left]
    intro y h1 h2
    exact Set.disjoint_left.1 hd0 h1 h2
  · refine Disjoint.mono (interior_mono (h.shift_full_sub hp k))
      (interior_mono (h.shift_full_sub hp k'))
      (disjoint_interior_biUnion _ _ _ _ (fun _ => isClosed_hSet _) (fun _ => isClosed_hSet _)
        fun p hpk p' hpk' => hp.disj p p' fun e => ?_)
    subst e
    exact ht ((h.t_eq_of_mem_F hp hpk).symm.trans (h.t_eq_of_mem_F hp hpk'))

theorem cover_shift_full :
    ⋃ k : Cell τ.D, Shift (HSet (τ.full (k 0) (k 1))) (t (.cell k)) =
      {x : P | ∀ c, 0 ≤ x c ∧ x c ≤ (τ.D c : ℝ)} := by
  have hRe : {x : P | ∀ c, 0 ≤ x c ∧ x c ≤ (τ.D c : ℝ)} = τ.R := by
    ext x
    simp only [mem_setOf_eq, R, Fin.forall_fin_two]
    exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩
  rw [hRe]
  set U' := ⋃ k : Cell τ.D, Shift (HSet (τ.full (k 0) (k 1))) (t (.cell k))
  apply Subset.antisymm
  · refine iUnion_subset fun k => (h.shift_full_sub hp k).trans (iUnion₂_subset fun p hpF => ?_)
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hpF
    exact h.placed_sub_R hp (nf_of_cells hpF)
  -- the interior of `R` lies in `U'`, which is closed
  have hcl : IsClosed U' := isClosed_iUnion_of_finite fun k => isClosed_shift (isClosed_hSet _) _
  have hint : interior τ.R ⊆ U' := by
    intro y hy
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
    have hin : ∀ v : P, ‖v‖ < ε → y + v ∈ τ.R := fun v hv =>
      interior_subset (hb (by rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]))
    have hsmall : ∀ a b : ℝ, |a| < ε → |b| < ε → ‖(![a, b] : P)‖ < ε := fun a b ha hb' => by
      refine (pi_norm_lt_iff hε).2 fun i => ?_
      fin_cases i <;> simpa
    have h1 := hin ![0, -(ε / 2)] (hsmall _ _ (by simp [hε]) (by
      rw [abs_neg, abs_of_pos (by linarith)]; linarith))
    have h2 := hin ![-(ε / 2), 0] (hsmall _ _ (by
      rw [abs_neg, abs_of_pos (by linarith)]; linarith) (by simp [hε]))
    have h3 := hin ![ε / 2, 0] (hsmall _ _ (by
      rw [abs_of_pos (by linarith)]; linarith) (by simp [hε]))
    simp only [R, mem_setOf_eq, Pi.add_apply, v0, v1] at h1 h2 h3
    have hyB : y ∈ Union (place τ.L0 t) := by
      rw [hp.union]; exact h.R_sub_B0 (interior_subset hy)
    obtain ⟨p, hyp⟩ := mem_iUnion.1 hyB
    cases p with
    | base =>
      rw [hSet_place_zero hp.base, L0, mem_base] at hyp; linarith [hyp.2.2.1]
    | wl =>
      rw [hSet_place_zero hp.wl, L0, mem_wallL] at hyp; linarith [hyp.2.1]
    | wr =>
      rw [hSet_place_zero hp.wr, L0, mem_wallR] at hyp; linarith [hyp.2.1]
    | cell k => exact h.placed_sub_shift_full hp (p := .cell k) trivial hyp
    | ancL i => exact h.placed_sub_shift_full hp (p := .ancL i) trivial hyp
    | ancR i => exact h.placed_sub_shift_full hp (p := .ancR i) trivial hyp
    | top j => exact h.placed_sub_shift_full hp (p := .top j) trivial hyp
  have hne : (interior τ.R).Nonempty := by
    refine ⟨![(τ.W : ℝ) / 2, (τ.H : ℝ) / 2], ?_⟩
    rw [R_eq]
    apply mem_interior_of_lt
    have hW : (2 : ℝ) ≤ τ.W := by exact_mod_cast h.W2
    have hH : (3 : ℝ) ≤ τ.H := by exact_mod_cast h.H3
    simp only [RRepR, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true, dot_vec, v0, v1]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  calc τ.R = closure (interior τ.R) := by
        rw [R_eq, (convex_hSet _).closure_interior_eq_closure_of_nonempty_interior
          (by rw [← R_eq]; exact hne), (isClosed_hSet _).closure_eq]
    _ ⊆ closure U' := closure_mono hint
    _ = U' := hcl.closure_eq

theorem gridHyp : GridHyp τ.D τ.lo τ.hi β γ (fun k => HSet (τ.full (k 0) (k 1)))
    (fun k => t (.cell k)) where
  two := fun c => by
    fin_cases c
    · exact h.W2
    · exact (by have := h.H3; omega : 2 ≤ τ.H)
  β0 := h.β0
  γ0 := h.γ0
  small := h.small
  near_lo := fun k c => by
    obtain ⟨hs, hr⟩ := cell_lt k
    fin_cases c
    · exact h.nearX _ _ hs.le
    · exact h.nearY _ _ hr.le
  near_hi := fun k c => by
    obtain ⟨hs, hr⟩ := cell_lt k
    fin_cases c
    · have := h.nearX (k 1) ((k 0 : ℕ) + 1) hs
      push_cast at this
      exact this
    · have := h.nearY ((k 1 : ℕ) + 1) (k 0) hr
      push_cast at this
      exact this
  line := fun k c => by
    fin_cases c
    · exact (h.sum_row k).symm
    · exact (h.sum_col k).symm
  subset := h.subset
  band := fun k c => h.band k c
  box := fun k x hx => by
    obtain ⟨f1, f2, f3, f4⟩ := full_rect hx
    intro c
    fin_cases c
    · exact ⟨f1, f2⟩
    · exact ⟨f3, f4⟩
  disj := fun k k' hne => h.disj_shift_full hp hne
  cover := h.cover_shift_full hp
  mate := fun c a b ha hb hab => by
    fin_cases c
    · exact h.glue_diag hp a b rfl ha hab hb (Or.inl rfl)
    · exact h.glue_diag hp a b ha rfl hb hab (Or.inr rfl)

end OK

/-- **Uniqueness of the zero tiling** (`lem:uniquegrid`). If translates of the template pieces
have disjoint interiors and a convex union, and the base is fixed, then no piece moves. -/
theorem unique (h : τ.OK β γ) {t : Pc τ → P} (hd : Disj (place τ.L0 t))
    (hU : Convex ℝ (Union (place τ.L0 t))) (hb : t .base = 0) : ∀ k, t k = 0 := by
  obtain ⟨hwl, hwr, hU'⟩ := frame h.frameHyp hd hU hb
  have hp : Post τ t := ⟨hd, hU', hb, hwl, hwr⟩
  have hcell := (h.gridHyp hp).rigid
  have hW := h.W2
  have hH := h.H3
  intro k
  cases k with
  | base => exact hb
  | wl => exact hwl
  | wr => exact hwr
  | cell k => exact hcell k
  | ancL i =>
    have := h.ar_le i
    rw [h.glue_ancL_up hp i (mk2 (D := τ.D) ⟨0, by show 0 < τ.W; omega⟩
      ⟨τ.ar i, by show τ.ar i < τ.H; omega⟩) rfl rfl]
    exact hcell _
  | ancR i =>
    have := h.ar_le i
    rw [h.glue_ancR_up hp i (mk2 (D := τ.D) ⟨τ.W - 1, by show τ.W - 1 < τ.W; omega⟩
      ⟨τ.ar i, by show τ.ar i < τ.H; omega⟩) (by show τ.W - 1 + 1 = τ.W; omega) rfl]
    exact hcell _
  | top j =>
    have := h.tc_lt j
    rw [h.glue_top_r hp j (mk2 (D := τ.D) ⟨τ.tc j, by show τ.tc j < τ.W; omega⟩
      ⟨τ.H - 1, by show τ.H - 1 < τ.H; omega⟩) rfl (by show τ.H - 1 + 1 = τ.H; omega)]
    exact hcell _

end Tmpl

end

end Hull.Cham
