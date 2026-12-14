import Per.PCont

/-!
# The floor inequalities of the perimeter output

The field `floor` of `PIneqs`, in the adjusted vertical coordinates of `sec:alsbound` (vertical
translations of the upper pocket measured after subtracting `Δ = q - m σ`). The lower filler of the
upper pocket is translated by `(f₀, f₁)` with `0 ≤ f₀` and `Δ + (12/5) f₀ ≤ f₁` (its contacts
with the left frame and the sloping side of the right frame, proved elsewhere), so its top is at
adjusted height `f₁ - Δ ≥ 0`.

* **Generic contact with an offset** (`contact_rel`, `tri_contact_rel`, `qcontact`): two pieces
  whose edges lie on *parallel* lines `n ⬝ᵥ x = c` (the first piece on the side `≤ c`) and
  `n ⬝ᵥ x = c'` (the second on the side `≥ c'`) keep `c + n ⬝ᵥ ta ≤ c' + n ⬝ᵥ tb` after
  translations `ta`, `tb` with disjoint interiors; only the *relative* translation has to be small
  (`‖ta - tb‖ < r`), not the offset `c - c'` (unlike `Cham.contact`). This is needed because the
  bottom of a cell of the first row is at `-flo s`, not on the top `y = 0` of the lower filler,
  and the slot line of a slot cell is raised by `sh b e` while a tall plug is longer by `ht`.
* **The bottom row on the lower filler** (`PPlace.floor_low`): `flo s ≤ Y s 0 - Δ` for every
  column `s` (the cell's bottom edge at `-flo s` rests on the top of the lower filler).
* **The plug contacts** (`PPlace.plug_low`, `PPlace.plug_next`, `PPlace.plug_slot`): the plug of
  the slot `(b, e)` rests on the lower filler, its vertical side touches the left side of the next
  bottom cell, and the slot cell `(sc b e, 0)` rests on its hypotenuse of slope `sg b`.
* **The floor of a slot column** (`PPlace.floor_plug`):
  `[tall] ht - sh b e - sg b * rf ≤ Y (sc b e) 0 - Δ`, `rf` the horizontal translation of the right
  filler.
* `PPlace.ineqsAdj`: the structure `PIneqs` in adjusted coordinates, with floors
  `fl s = flo s + [tall] ht` (`[tall] ht` only in a slot column) and the loss `Mf * rf` in the slot
  columns, under the layout condition `flo (sc b e) + sh b e ≤ 0`. This condition is not proved
  here; by the definitions of `Per/Lay.lean` and `Per/LaySys.lean` the starting column `sc b e`
  of the bit test of the slot `(b, e)` has floor `16 ε c₀` with `c₀ = 0` (`e = 0`) or `-1`
  (`e = 1`), and the raise is `0` or `16 ε`, so it should hold with equality there.
-/

namespace Hull.Per

open Hull.Cham Set Matrix

noncomputable section

/-! ## Contacts along parallel edges with an offset -/

/-- **Contact with an offset.** As `Cham.contact`, but the smallness is only on the relative
translation `ta - tb`: the offset `c - c'` between the two supporting lines and the normal
components of the translations may be large. -/
theorem contact_rel {LA LB : RRep} {p n v : P} {c c' r : ℝ} (hv : n ⬝ᵥ v = 1)
    (hA : ∀ q ∈ LA, (∃ μ : ℝ, 0 < μ ∧ q.1 = μ • n ∧ q.2 = μ * c) ∨
      q.1 ⬝ᵥ p + r * (|q.1 0| + |q.1 1|) ≤ q.2)
    (hB : ∀ q ∈ LB, (∃ μ : ℝ, 0 < μ ∧ q.1 = μ • (-n) ∧ q.2 = μ * (-c')) ∨
      q.1 ⬝ᵥ p + r * (|q.1 0| + |q.1 1|) ≤ q.2)
    (hp : n ⬝ᵥ p = c) {ta tb : P} (hsmall : ‖ta - tb‖ < r)
    (hd : Disjoint (interior (HSet (LA.shift ta))) (interior (HSet (LB.shift tb)))) :
    c + n ⬝ᵥ ta ≤ c' + n ⬝ᵥ tb := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  set δ := c + n ⬝ᵥ ta - (c' + n ⬝ᵥ tb) with hδ
  have hδ0 : 0 < δ := by linarith
  set κ := r - ‖ta - tb‖ with hκ
  have hκ0 : 0 < κ := by linarith
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg _
  set θ := min (δ / 2) (κ / (2 * (‖v‖ + 1))) with hθ
  have hθ0 : 0 < θ := lt_min (by linarith) (by positivity)
  have hθδ : θ < δ := by
    have := min_le_left (δ / 2) (κ / (2 * (‖v‖ + 1))); linarith
  have hθv : θ * ‖v‖ < κ := by
    have h1 : θ ≤ κ / (2 * (‖v‖ + 1)) := min_le_right _ _
    have h2 : θ * ‖v‖ ≤ κ / (2 * (‖v‖ + 1)) * ‖v‖ := mul_le_mul_of_nonneg_right h1 hv0
    have h3 : κ / (2 * (‖v‖ + 1)) * ‖v‖ < κ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  set w : P := -θ • v with hw
  have hnw : n ⬝ᵥ w = -θ := by
    simp only [w, dotProduct_smul, smul_eq_mul, hv, mul_one]
  have hwn : ‖w‖ = θ * ‖v‖ := by
    simp only [w, norm_smul, norm_neg, Real.norm_of_nonneg hθ0.le]
  set y : P := p + ta + w
  have hya : y - ta ∈ interior (HSet LA) := by
    refine interior_maximal (fun x hx => mem_hSet_near hA hx.1 hx.2) (isOpen_near p n r c) ⟨?_, ?_⟩
    · rw [show y - ta - p = w by simp only [y]; abel, hwn]
      have := norm_nonneg (ta - tb)
      linarith
    · rw [show y - ta = p + w by simp only [y]; abel, dotProduct_add, hp, hnw]
      linarith
  have hyb : y - tb ∈ interior (HSet LB) := by
    refine interior_maximal (fun x hx => mem_hSet_near hB hx.1 hx.2) (isOpen_near p (-n) r (-c'))
      ⟨?_, ?_⟩
    · rw [show y - tb - p = (ta - tb) + w by simp only [y]; abel]
      have := norm_add_le (ta - tb) w
      linarith
    · rw [show y - tb = p + w + ta - tb by simp only [y]; abel, neg_dotProduct, dotProduct_sub,
        dotProduct_add, dotProduct_add, hp, hnw]
      linarith
  rw [Set.disjoint_left] at hd
  refine hd (a := y) ?_ ?_
  · rw [hSet_shift, Tmpl.interior_shift]; exact hya
  · rw [hSet_shift, Tmpl.interior_shift]; exact hyb

/-- **Contact from triangles with an offset** (`Cham.tri_contact` with `contact_rel`). -/
theorem tri_contact_rel {A B : Set P} (hA : Convex ℝ A) (hB : Convex ℝ B)
    {a1 a2 a3 b1 b2 b3 p n v ta tb : P} {c c' r : ℝ}
    (ha1 : a1 ∈ A) (ha2 : a2 ∈ A) (ha3 : a3 ∈ A) (hb1 : b1 ∈ B) (hb2 : b2 ∈ B) (hb3 : b3 ∈ B)
    (hDa : 0 < det2 (a2 - a1) (a3 - a1)) (hDb : 0 < det2 (b2 - b1) (b3 - b1))
    (hna : ∃ μ : ℝ, 0 < μ ∧ (segRow a1 a2).1 = μ • n ∧ (segRow a1 a2).2 = μ * c)
    (hnb : ∃ μ : ℝ, 0 < μ ∧ (segRow b1 b2).1 = μ • (-n) ∧ (segRow b1 b2).2 = μ * (-c'))
    (sa2 : r * (|a3 1 - a2 1| + |a3 0 - a2 0|) ≤
      (a3 0 - a2 0) * (p 1 - a2 1) - (a3 1 - a2 1) * (p 0 - a2 0))
    (sa3 : r * (|a1 1 - a3 1| + |a1 0 - a3 0|) ≤
      (a1 0 - a3 0) * (p 1 - a3 1) - (a1 1 - a3 1) * (p 0 - a3 0))
    (sb2 : r * (|b3 1 - b2 1| + |b3 0 - b2 0|) ≤
      (b3 0 - b2 0) * (p 1 - b2 1) - (b3 1 - b2 1) * (p 0 - b2 0))
    (sb3 : r * (|b1 1 - b3 1| + |b1 0 - b3 0|) ≤
      (b1 0 - b3 0) * (p 1 - b3 1) - (b1 1 - b3 1) * (p 0 - b3 0))
    (hv : n ⬝ᵥ v = 1) (hp : n ⬝ᵥ p = c) (hsmall : ‖ta - tb‖ < r)
    (hd : Disjoint (interior (Shift A ta)) (interior (Shift B tb))) :
    c + n ⬝ᵥ ta ≤ c' + n ⬝ᵥ tb := by
  set LA : RRep := [segRow a1 a2, segRow a2 a3, segRow a3 a1]
  set LB : RRep := [segRow b1 b2, segRow b2 b3, segRow b3 b1]
  have hLA : HSet LA ⊆ A := fun x hx => mem_of_tri hA ha1 ha2 ha3 hDa hx
  have hLB : HSet LB ⊆ B := fun x hx => mem_of_tri hB hb1 hb2 hb3 hDb hx
  refine contact_rel hv (LA := LA) (LB := LB) ?_ ?_ hp hsmall ?_
  · intro q hq
    simp only [LA, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Or.inl hna
    · exact Or.inr ((segRow_slack _ _ _ _).2 sa2)
    · exact Or.inr ((segRow_slack _ _ _ _).2 sa3)
  · intro q hq
    simp only [LB, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Or.inl hnb
    · exact Or.inr ((segRow_slack _ _ _ _).2 sb2)
    · exact Or.inr ((segRow_slack _ _ _ _).2 sb3)
  · rw [hSet_shift, hSet_shift]
    refine hd.mono (interior_mono ?_) (interior_mono ?_)
    · intro x hx; exact hLA hx
    · intro x hx; exact hLB hx

/-- **Contact along parallel edges with rational data.** The piece `A` contains the
counterclockwise triangle `a₁ a₂ a₃` with `a₂ = a₁ + ka d`, the piece `B` the counterclockwise
triangle `b₁ b₂ b₃` with `b₂ = b₁ - kb d`; so `A` lies on the left of the line through `a₁` in
the direction `d`, and `B` on the right of the parallel line through `b₁`. The point `p` on the
first line has slack `r` against the two other edges of each triangle. Then, after translations
bounded by `δ` with `2 δ < r` and with disjoint interiors, the first line (moved by `ta`) stays on
the left of the second (moved by `tb`), whatever the offset between the two lines. -/
theorem qcontact {A B : Set P} (hA : Convex ℝ A) (hB : Convex ℝ B)
    {a1 a2 a3 b1 b2 b3 p : ℚ × ℚ} {d0 d1 ka kb r : ℚ} {ta tb : P} {δ : ℝ}
    (h1A : qp a1 ∈ A) (h2A : qp a2 ∈ A) (h3A : qp a3 ∈ A)
    (h1B : qp b1 ∈ B) (h2B : qp b2 ∈ B) (h3B : qp b3 ∈ B)
    (hka : 0 < ka) (hkb : 0 < kb)
    (ea0 : a2.1 = a1.1 + ka * d0) (ea1 : a2.2 = a1.2 + ka * d1)
    (eb0 : b2.1 = b1.1 - kb * d0) (eb1 : b2.2 = b1.2 - kb * d1)
    (hp : d1 * p.1 - d0 * p.2 = d1 * a1.1 - d0 * a1.2)
    (hDa : 0 < (a2.1 - a1.1) * (a3.2 - a1.2) - (a2.2 - a1.2) * (a3.1 - a1.1))
    (hDb : 0 < (b2.1 - b1.1) * (b3.2 - b1.2) - (b2.2 - b1.2) * (b3.1 - b1.1))
    (sa2 : r * (|a3.2 - a2.2| + |a3.1 - a2.1|) ≤
      (a3.1 - a2.1) * (p.2 - a2.2) - (a3.2 - a2.2) * (p.1 - a2.1))
    (sa3 : r * (|a1.2 - a3.2| + |a1.1 - a3.1|) ≤
      (a1.1 - a3.1) * (p.2 - a3.2) - (a1.2 - a3.2) * (p.1 - a3.1))
    (sb2 : r * (|b3.2 - b2.2| + |b3.1 - b2.1|) ≤
      (b3.1 - b2.1) * (p.2 - b2.2) - (b3.2 - b2.2) * (p.1 - b2.1))
    (sb3 : r * (|b1.2 - b3.2| + |b1.1 - b3.1|) ≤
      (b1.1 - b3.1) * (p.2 - b3.2) - (b1.2 - b3.2) * (p.1 - b3.1))
    (hta : ∀ c, |ta c| ≤ δ) (htb : ∀ c, |tb c| ≤ δ) (hδ : 2 * δ < r)
    (hd : Disjoint (interior (Shift A ta)) (interior (Shift B tb))) :
    ((d1 * a1.1 - d0 * a1.2 : ℚ) : ℝ) + ((d1 : ℝ) * ta 0 - (d0 : ℝ) * ta 1) ≤
      ((d1 * b1.1 - d0 * b1.2 : ℚ) : ℝ) + ((d1 : ℝ) * tb 0 - (d0 : ℝ) * tb 1) := by
  set n : P := ![(d1 : ℝ), -(d0 : ℝ)] with hn
  have hn0 : n ≠ 0 := by
    intro h0
    have e0 : (d1 : ℝ) = 0 := by simpa [hn] using congrFun h0 0
    have e1 : (d0 : ℝ) = 0 := by simpa [hn] using congrFun h0 1
    have e0' : d1 = 0 := by exact_mod_cast e0
    have e1' : d0 = 0 := by exact_mod_cast e1
    rw [ea0, ea1, e0', e1'] at hDa
    simp at hDa
  obtain ⟨v, hv, -⟩ := dual_vec hn0
  have hcast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => Rat.cast_le.2 h
  have key := tri_contact_rel (n := n) (v := v) (p := qp p) (ta := ta) (tb := tb)
    (c := ((d1 * a1.1 - d0 * a1.2 : ℚ) : ℝ)) (c' := ((d1 * b1.1 - d0 * b1.2 : ℚ) : ℝ))
    (r := (r : ℝ)) hA hB h1A h2A h3A h1B h2B h3B
    (by rw [Lay.det2_qp]; exact_mod_cast hDa) (by rw [Lay.det2_qp]; exact_mod_cast hDb)
    ⟨ka, by exact_mod_cast hka, by
      funext i; fin_cases i <;> simp [segRow, hn, ea0, ea1],
      by simp [segRow, qp, ea0, ea1]; ring⟩
    ⟨kb, by exact_mod_cast hkb, by
      funext i; fin_cases i <;> simp [segRow, hn, eb0, eb1],
      by simp [segRow, qp, eb0, eb1]; ring⟩
    (by have := hcast sa2; push_cast at this; simpa using this)
    (by have := hcast sa3; push_cast at this; simpa using this)
    (by have := hcast sb2; push_cast at this; simpa using this)
    (by have := hcast sb3; push_cast at this; simpa using this)
    hv (by
      have : ((d1 * p.1 - d0 * p.2 : ℚ) : ℝ) = ((d1 * a1.1 - d0 * a1.2 : ℚ) : ℝ) := by rw [hp]
      push_cast at this ⊢
      simp only [hn, dot_two, qp0, qp1, cons_val_zero, cons_val_one]
      linarith)
    (by
      have h1 : ‖ta - tb‖ ≤ 2 * δ := by
        have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hta 0)
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_
        rw [Pi.sub_apply, Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by linarith [hta c, htb c])
      linarith)
    hd
  simp only [hn, dot_two, cons_val_zero, cons_val_one] at key
  linarith

/-! ## The plugs and the first row of the output -/

namespace PLay

variable {L : PLay}

theorem oset_fLow (hP : L.POK) (tall : Fin L.nB → Fin 2 → Bool) (hr : ℚ) (hr0 : 0 < hr) :
    L.oset hP tall hr hr0 .fLow = (L.fLowV hP).set := rfl

theorem oset_plug (hP : L.POK) (tall : Fin L.nB → Fin 2 → Bool) (hr : ℚ) (hr0 : 0 < hr)
    (b : Fin L.nB) (e : Fin 2) : L.oset hP tall hr hr0 (.plug b e) =
      (if tall b e then L.plugT hP b e else L.plugS hP b e).set := rfl

theorem convex_oplug (hP : L.POK) (tall : Fin L.nB → Fin 2 → Bool) (hr : ℚ) (hr0 : 0 < hr)
    (b : Fin L.nB) (e : Fin 2) : Convex ℝ (L.oset hP tall hr hr0 (.plug b e)) := by
  rw [oset_plug]; exact VL.convex _

theorem fLowV_L (hP : L.POK) : (L.fLowV hP).L =
    [((0, -(12 * (L.N : ℚ) / 5)), 2), (((L.N : ℚ), 0), 5), ((0, 0), 7)] := rfl

/-- The vertical leg of the plug placed in the slot `(b, e)`: `pl + ht` for the tall plug, `pl`
for the short one. -/
def pleg (tall : Fin L.nB → Fin 2 → Bool) (b : Fin L.nB) (e : Fin 2) : ℚ :=
  L.pl + if tall b e then L.ht else 0

theorem pl_le_pleg (hP : L.POK) (tall : Fin L.nB → Fin 2 → Bool) (b : Fin L.nB) (e : Fin 2) :
    L.pl ≤ L.pleg tall b e := by
  unfold pleg; have := hP.ht0; split_ifs <;> linarith

/-- **The points of the plug** in the slot `(b, e)`: above the floor `y = 0`, left of its vertical
side `x = px` and below its hypotenuse of slope `sg b` through `(px, pleg)`. -/
theorem mem_oplug (hP : L.POK) (tall : Fin L.nB → Fin 2 → Bool) (hr : ℚ) (hr0 : 0 < hr)
    (b : Fin L.nB) (e : Fin 2) {x y : ℚ} (h0 : 0 ≤ y) (h1 : x ≤ L.pxq b e)
    (h2 : y ≤ L.sg b * (x - L.pxq b e) + L.pleg tall b e) :
    qp (x, y) ∈ L.oset hP tall hr hr0 (.plug b e) := by
  have c0 := qle h0
  have c1 := qle h1
  rw [oset_plug]
  unfold pleg at h2
  split_ifs at h2 ⊢
  · rw [plugT, Pp.set_plug]
    have c2 := qle h2
    push_cast at c0 c1 c2
    simp only [HSet, mem_setOf_eq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, dot_vec, qp0, qp1]
    push_cast
    refine ⟨by linarith, by linarith, by linarith⟩
  · rw [plugS, Pp.set_plug]
    have c2 := qle h2
    push_cast at c0 c1 c2
    simp only [HSet, mem_setOf_eq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, dot_vec, qp0, qp1]
    refine ⟨by linarith, by linarith, by linarith⟩

section Row0

variable {η ρ M gm δ wm κ fm : ℚ}

/-- The cells of the first row have no lower left cut (the anchors are above the third row). -/
theorem sw_row0 (h : L.OK η ρ M gm δ wm κ) (s : ℕ) : (L.ocell true s 0).sw = none := by
  rcases L.osw (out := true) (s := s) (r := 0) with hE | ⟨h1, -⟩ | ⟨i, -, hi, -⟩
  · exact hE
  · omega
  · have := h.ar3 i; omega

theorem yB_row0 (s : ℕ) : (L.ocell true s 0).yB = -L.flo s := by
  rw [yB_fl rfl]; simp [ofl]

theorem b0_row0 (h : L.OK η ρ M gm δ wm κ) (s : ℕ) :
    (L.ocell true s 0).b0 = (L.ocell true s 0).xL := by
  simp [PCellG.b0, sw_row0 h s]

theorem l1_row0 (h : L.OK η ρ M gm δ wm κ) (s : ℕ) : (L.ocell true s 0).l1 = -L.flo s := by
  simp [PCellG.l1, sw_row0 h s, yB_row0]

/-- The left side of the cell right of a slot column is the right side of the slot cell. -/
theorem xL_next (b : Fin L.nB) (e : Fin 2) : (L.ocell true (L.sc b e + 1) 0).xL = L.pxq b e :=
  xL_of (fun hc => by omega)

/-- The right side of a slot cell. -/
theorem xR_slot (ho : L.OutOK wm fm) (b : Fin L.nB) (e : Fin 2) :
    (L.ocell true (L.sc b e) 0).xR = L.pxq b e :=
  xR_of (fun hc => by have := ho.scN b e; omega)

/-- The lower end of the slot line of a slot cell. -/
theorem b1_slot (ho : L.OutOK wm fm) (b : Fin L.nB) (e : Fin 2) :
    (L.ocell true (L.sc b e) 0).b1 =
      L.pxq b e - (L.pl + L.sh b e + L.flo (L.sc b e)) / L.sg b := by
  simp [PCellG.b1, se_slot ho b e, osh, ofl, pxq]

/-- The upper end of the slot line of a slot cell. -/
theorem r0_slot (ho : L.OutOK wm fm) (b : Fin L.nB) (e : Fin 2) :
    (L.ocell true (L.sc b e) 0).r0 = L.pl + L.sh b e := by
  simp [PCellG.r0, se_slot ho b e, osh]

/-- The extra height of the plug standing in the column `s`: `ht` under a tall plug, `0` under a
short plug and outside the slot columns. -/
def pbon (tall : Fin L.nB → Fin 2 → Bool) (s : ℕ) : ℚ :=
  match L.oSlot s with
  | some be => if tall be.1 be.2 then L.ht else 0
  | none => 0

/-- **The floor bound of the column `s`** in adjusted coordinates (`PPlace.ineqsAdj`): the floor
`flo s`, raised by `ht` in the column of a tall plug. -/
def pfl (tall : Fin L.nB → Fin 2 → Bool) (s : ℕ) : ℚ := L.flo s + L.pbon tall s

theorem pfl_none (tall : Fin L.nB → Fin 2 → Bool) {s : ℕ} (hs : L.oSlot s = none) :
    L.pfl tall s = L.flo s := by
  simp [pfl, pbon, hs]

theorem pfl_slot (ho : L.OutOK wm fm) (tall : Fin L.nB → Fin 2 → Bool) (b : Fin L.nB)
    (e : Fin 2) : L.pfl tall (L.sc b e) = L.flo (L.sc b e) + if tall b e then L.ht else 0 := by
  simp [pfl, pbon, ho.oSlot_eq b e]

end Row0

end PLay

/-- The smallness of the translations against the plug: `2 δt < pl / (4 sg b)`. -/
theorem sm_plug {η ρ M gm δ wm κ : ℚ} {L : PLay} (h : L.OK η ρ M gm δ wm κ) {δt : ℝ}
    (hδ : 0 ≤ δt) (hsP : 8 * (M : ℝ) * δt < L.pl) (b : Fin L.nB) :
    2 * δt < ((L.pl / L.sg b / 4 : ℚ) : ℝ) := by
  obtain ⟨g1, g2⟩ := h.sg b
  have hg := PLay.qle g1
  have hgM := PLay.qle g2
  push_cast at hg hgM ⊢
  have hg0 : (0 : ℝ) < L.sg b := by linarith
  rw [div_div, lt_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hgM hδ]

/-! ## The contacts of the first row -/

namespace PPlace

variable {L : PLay} {hP : L.POK} {tall : Fin L.nB → Fin 2 → Bool} {hr : ℚ} {hr0 : 0 < hr}
  {w δt : ℝ} (Q : PPlace L hP tall hr hr0 w δt)

section Floor

variable {η ρ M gm δ wm κ fm : ℚ} (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm)
include h ho

/-- **A cell of the first row rests on the lower filler**: its bottom edge, at `y = -flo s` in the
output, stays above the top `y = 0` of the lower filler. -/
theorem low_cell (hsA : 2400 * δt < δ) {s : ℕ} (hs : s < L.N) :
    (L.flo s : ℝ) + Q.T .fLow 1 ≤ Q.Y s 0 := by
  have h0N : 0 < L.N := by omega
  rw [Q.Y_eq hs h0N]
  have hd := Q.disj (L.pcell hs h0N) .fLow (fun hc => by cases hc)
  rw [PLay.oset_pcell, PLay.oset_fLow] at hd
  have hyB := PLay.yB_row0 (L := L) s
  obtain ⟨xl1, xl2⟩ := PLay.oxL h ho (out := true) (s := s) (r := 0) hs
  obtain ⟨hf1, hf2⟩ := abs_le.1 (ho.flo s)
  have h4 := ho.fm
  have hp1 := h.pl1
  have hsN : (s : ℚ) + 1 ≤ L.N := by exact_mod_cast hs
  have hN : (1 : ℚ) ≤ L.N := by exact_mod_cast h0N
  have hs0 : (0 : ℚ) ≤ s := by positivity
  set xL := (L.ocell true s 0).xL
  set f := L.flo s
  set N : ℚ := (L.N : ℚ) with hNdef
  have hDa : 0 < ((s : ℚ) + 9 / 10 - ((s : ℚ) + 1 / 10)) * (1 / 2 - -f) -
      (-f - -f) * (xL - ((s : ℚ) + 1 / 10)) := by linarith
  have hDb : 0 < (0 - N) * (-(12 * N / 5) - 0) - (0 - 0) * (0 - N) := by nlinarith
  have sa2 : 1 / 20 * (|1 / 2 - -f| + |xL - ((s : ℚ) + 9 / 10)|) ≤
      (xL - ((s : ℚ) + 9 / 10)) * (-f - -f) - (1 / 2 - -f) * ((s : ℚ) + 1 / 2 - ((s : ℚ) + 9 / 10)) := by
    have a1 : |1 / 2 - -f| ≤ 11 / 20 := abs_le.2 ⟨by linarith, by linarith⟩
    have a2 : |xL - ((s : ℚ) + 9 / 10)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have sa3 : 1 / 20 * (|-f - 1 / 2| + |(s : ℚ) + 1 / 10 - xL|) ≤
      ((s : ℚ) + 1 / 10 - xL) * (-f - 1 / 2) - (-f - 1 / 2) * ((s : ℚ) + 1 / 2 - xL) := by
    have a1 : |-f - 1 / 2| ≤ 11 / 20 := abs_le.2 ⟨by linarith, by linarith⟩
    have a2 : |(s : ℚ) + 1 / 10 - xL| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith
  have sb2 : 1 / 20 * (|-(12 * N / 5) - 0| + |(0 : ℚ) - 0|) ≤
      (0 - 0) * (-f - 0) - (-(12 * N / 5) - 0) * ((s : ℚ) + 1 / 2 - 0) := by
    have a1 : |-(12 * N / 5) - 0| ≤ 12 * N / 5 := abs_le.2 ⟨by linarith, by linarith⟩
    have : 0 ≤ N * s := by positivity
    simp only [sub_self, abs_zero, add_zero]
    nlinarith
  have sb3 : 1 / 20 * (|0 - -(12 * N / 5)| + |N - 0|) ≤
      (N - 0) * (-f - -(12 * N / 5)) - (0 - -(12 * N / 5)) * ((s : ℚ) + 1 / 2 - 0) := by
    have a1 : |0 - -(12 * N / 5)| ≤ 12 * N / 5 := abs_le.2 ⟨by linarith, by linarith⟩
    have a2 : |N - 0| ≤ N := abs_le.2 ⟨by linarith, by linarith⟩
    have k1 : 0 ≤ N * (N - s - 1) := mul_nonneg (by linarith) (by linarith)
    have k2 : N * f ≤ N * (1 / 40) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  have hδ : 2 * δt < ((1 / 20 : ℚ) : ℝ) := by
    have := PLay.qle h.δ8
    push_cast at this ⊢
    have := Q.δt0
    linarith
  have key := qcontact (convex_hSet _) (VL.convex _)
    (a1 := ((s : ℚ) + 1 / 10, -f)) (a2 := ((s : ℚ) + 9 / 10, -f)) (a3 := (xL, 1 / 2))
    (b1 := (N, 0)) (b2 := (0, 0)) (b3 := (0, -(12 * N / 5)))
    (p := ((s : ℚ) + 1 / 2, -f)) (d0 := 1) (d1 := 0) (ka := 4 / 5) (kb := N) (r := 1 / 20)
    (by rw [← hyB]; exact PLay.oB_mem h ho hs h0N (by linarith) (by linarith))
    (by rw [← hyB]; exact PLay.oB_mem h ho hs h0N (by linarith) (by linarith))
    (PLay.oL_mem h ho hs h0N (by norm_num) (by norm_num))
    ((L.fLowV hP).mem_set (a := ((N, 0), 5)) (by simp [PLay.fLowV_L, N]))
    ((L.fLowV hP).mem_set (a := ((0, 0), 7)) (by simp [PLay.fLowV_L]))
    ((L.fLowV hP).mem_set (a := ((0, -(12 * N / 5)), 2)) (by simp [PLay.fLowV_L, N]))
    (by norm_num) (by linarith) (by ring) (by ring) (by ring) (by ring) (by ring)
    hDa hDb sa2 sa3 sb2 sb3 (Q.small _) (Q.small _) hδ hd
  norm_num at key
  linarith

/-- **The floor of the first row in adjusted coordinates**: `flo s ≤ Y s 0 - Δ` in every column,
when the lower filler is lifted by at least `Δ` (`hLow`). -/
theorem floor_low (hsA : 2400 * δt < δ) {s : ℕ} (hs : s < L.N) (Δ : ℝ)
    (hLow : 0 ≤ Q.T .fLow 0 ∧ Δ + 12 / 5 * Q.T .fLow 0 ≤ Q.T .fLow 1) :
    (L.flo s : ℝ) ≤ Q.Y s 0 - Δ := by
  have := Q.low_cell h ho hsA hs
  obtain ⟨h1, h2⟩ := hLow
  linarith

/-- **A plug rests on the lower filler**: its bottom `y = 0` stays above the top `y = 0` of the
lower filler. -/
theorem plug_low (hsP : 8 * (M : ℝ) * δt < L.pl) (b : Fin L.nB) (e : Fin 2) :
    Q.T .fLow 1 ≤ Q.T (.plug b e) 1 := by
  have hd := Q.disj (.plug b e) .fLow (fun hc => by cases hc)
  rw [PLay.oset_fLow] at hd
  have hsN := ho.scN b e
  have h0N : 0 < L.N := by omega
  obtain ⟨g1, g2⟩ := h.sg b
  have hp0 := h.pl0
  have hp1 := h.pl1
  have hleg := PLay.pl_le_pleg hP tall b e
  have hx := h.nearXq 0 (s := L.sc b e + 1) (by omega)
  push_cast at hx
  have hsN' : (L.sc b e : ℚ) + 2 ≤ L.N := by exact_mod_cast hsN
  have hs0 : (0 : ℚ) ≤ L.sc b e := by positivity
  have hpx' : L.pxq b e = L.Xq 0 (L.sc b e + 1) := rfl
  rw [← hpx'] at hx
  set px := L.pxq b e with hpx
  set g := L.sg b
  set pl := L.pl
  set N : ℚ := (L.N : ℚ) with hNdef
  have hg0 : 0 < g := by linarith
  set k := pl / g with hk
  have hkg : g * k = pl := by rw [hk]; field_simp
  have hk0 : 0 < k := div_pos hp0 hg0
  have hk3 : 3 * k ≤ pl := by nlinarith
  have hDa : 0 < (px - (px - k)) * (pl - 0) - (0 - 0) * (px - (px - k)) := by
    have := mul_pos hk0 hp0; linarith
  have hDb : 0 < (0 - N) * (-(12 * N / 5) - 0) - (0 - 0) * (0 - N) := by nlinarith
  have sa2 : k / 4 * (|pl - 0| + |px - px|) ≤
      (px - px) * (0 - 0) - (pl - 0) * (px - k / 2 - px) := by
    rw [sub_zero, sub_self, abs_zero, add_zero, abs_of_pos hp0]
    have := mul_pos hk0 hp0; nlinarith
  have sa3 : k / 4 * (|0 - pl| + |px - k - px|) ≤
      (px - k - px) * (0 - pl) - (0 - pl) * (px - k / 2 - px) := by
    rw [show |0 - pl| = pl by rw [abs_sub_comm, sub_zero, abs_of_pos hp0],
      show |px - k - px| = k by rw [show px - k - px = -k by ring, abs_neg, abs_of_pos hk0]]
    nlinarith [mul_le_mul_of_nonneg_left hk3 hk0.le]
  have sb2 : k / 4 * (|-(12 * N / 5) - 0| + |(0 : ℚ) - 0|) ≤
      (0 - 0) * (0 - 0) - (-(12 * N / 5) - 0) * (px - k / 2 - 0) := by
    have a1 : |-(12 * N / 5) - 0| ≤ 12 * N / 5 := abs_le.2 ⟨by linarith, by linarith⟩
    simp only [sub_self, abs_zero, add_zero]
    have k1 : k / 4 * |-(12 * N / 5) - 0| ≤ k / 4 * (12 * N / 5) :=
      mul_le_mul_of_nonneg_left a1 (by positivity)
    have k2 : 0 ≤ (12 * N / 5) * (px - 3 * k / 4) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have sb3 : k / 4 * (|0 - -(12 * N / 5)| + |N - 0|) ≤
      (N - 0) * (0 - -(12 * N / 5)) - (0 - -(12 * N / 5)) * (px - k / 2 - 0) := by
    have a1 : |0 - -(12 * N / 5)| ≤ 12 * N / 5 := abs_le.2 ⟨by linarith, by linarith⟩
    have a2 : |N - 0| ≤ N := abs_le.2 ⟨by linarith, by linarith⟩
    have k1 : k / 4 * (|0 - -(12 * N / 5)| + |N - 0|) ≤ k / 4 * (17 * N / 5) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have k2 : 0 ≤ N * (N - px - 1 / 2) := mul_nonneg (by linarith) (by linarith)
    have k3 : N * k ≤ N * (1 / 30) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  have hδ : 2 * δt < ((k / 4 : ℚ) : ℝ) := sm_plug h Q.δt0 hsP b
  have m1 : (0 : ℚ) ≤ g * (px - k - px) + L.pleg tall b e := by linarith
  have m2 : (0 : ℚ) ≤ g * (px - px) + L.pleg tall b e := by linarith
  have m3 : pl ≤ g * (px - px) + L.pleg tall b e := by linarith
  have key := qcontact (L.convex_oplug hP tall hr hr0 b e) (VL.convex _)
    (a1 := (px - k, 0)) (a2 := (px, 0)) (a3 := (px, pl))
    (b1 := (N, 0)) (b2 := (0, 0)) (b3 := (0, -(12 * N / 5)))
    (p := (px - k / 2, 0)) (d0 := 1) (d1 := 0) (ka := k) (kb := N) (r := k / 4)
    (L.mem_oplug hP tall hr hr0 b e le_rfl (by linarith) m1)
    (L.mem_oplug hP tall hr hr0 b e le_rfl le_rfl m2)
    (L.mem_oplug hP tall hr hr0 b e hp0.le le_rfl m3)
    ((L.fLowV hP).mem_set (a := ((N, 0), 5)) (by simp [PLay.fLowV_L, N]))
    ((L.fLowV hP).mem_set (a := ((0, 0), 7)) (by simp [PLay.fLowV_L]))
    ((L.fLowV hP).mem_set (a := ((0, -(12 * N / 5)), 2)) (by simp [PLay.fLowV_L, N]))
    hk0 (by linarith) (by ring) (by ring) (by ring) (by ring) (by ring)
    hDa hDb sa2 sa3 sb2 sb3 (Q.small _) (Q.small _) hδ hd
  norm_num at key
  linarith

/-- **A plug touches the next bottom cell**: its vertical side `x = px` stays left of the left side
of the cell `(sc b e + 1, 0)`. -/
theorem plug_next (hsP : 8 * (M : ℝ) * δt < L.pl) (b : Fin L.nB) (e : Fin 2) :
    Q.T (.plug b e) 0 ≤ Q.X (L.sc b e + 1) 0 := by
  have hsN := ho.scN b e
  have h0N : 0 < L.N := by omega
  rw [Q.X_eq hsN h0N]
  have hd := Q.disj (.plug b e) (L.pcell hsN h0N) (fun hc => by cases hc)
  rw [PLay.oset_pcell] at hd
  obtain ⟨g1, g2⟩ := h.sg b
  have hp0 := h.pl0
  have hp1 := h.pl1
  have h4 := ho.fm
  obtain ⟨hf1, hf2⟩ := abs_le.1 (ho.flo (L.sc b e + 1))
  have hleg := PLay.pl_le_pleg hP tall b e
  have hx := h.nearXq 0 (s := L.sc b e + 1) (by omega)
  push_cast at hx
  obtain ⟨xr1, xr2⟩ := PLay.oxR h ho (out := true) (s := L.sc b e + 1) (r := 0) hsN
  push_cast at xr1 xr2
  have hpx' : L.pxq b e = L.Xq 0 (L.sc b e + 1) := rfl
  rw [← hpx'] at hx
  have hxL := PLay.xL_next (L := L) b e
  have hl1 := PLay.l1_row0 h (L.sc b e + 1)
  set px := L.pxq b e with hpx
  set g := L.sg b
  set pl := L.pl
  set f := L.flo (L.sc b e + 1)
  set xR := (L.ocell true (L.sc b e + 1) 0).xR
  have hg0 : 0 < g := by linarith
  set k := pl / g with hk
  have hkg : g * k = pl := by rw [hk]; field_simp
  have hk0 : 0 < k := div_pos hp0 hg0
  have hk3 : 3 * k ≤ pl := by nlinarith
  have hDa : 0 < (px - px) * (0 - 0) - (pl - 0) * (px - k - px) := by
    have := mul_pos hp0 hk0; linarith
  have hDb : 0 < (px - px) * (1 / 2 - 1 / 2) - (-f - 1 / 2) * (xR - px) := by
    have := mul_pos (show (0 : ℚ) < 1 / 2 + f by linarith) (show (0 : ℚ) < xR - px by linarith)
    linarith
  have sa2 : k / 4 * (|0 - pl| + |px - k - px|) ≤
      (px - k - px) * (pl / 2 - pl) - (0 - pl) * (px - px) := by
    rw [show |0 - pl| = pl by rw [abs_sub_comm, sub_zero, abs_of_pos hp0],
      show |px - k - px| = k by rw [show px - k - px = -k by ring, abs_neg, abs_of_pos hk0]]
    nlinarith [mul_le_mul_of_nonneg_left hk3 hk0.le]
  have sa3 : k / 4 * (|(0 : ℚ) - 0| + |px - (px - k)|) ≤
      (px - (px - k)) * (pl / 2 - 0) - (0 - 0) * (px - (px - k)) := by
    rw [sub_self, abs_zero, zero_add, show px - (px - k) = k by ring, abs_of_pos hk0]
    nlinarith [mul_le_mul_of_nonneg_left hk3 hk0.le]
  have sb2 : k / 4 * (|1 / 2 - -f| + |xR - px|) ≤
      (xR - px) * (pl / 2 - -f) - (1 / 2 - -f) * (px - px) := by
    have a1 : |1 / 2 - -f| ≤ 11 / 20 := abs_le.2 ⟨by linarith, by linarith⟩
    have a2 : |xR - px| ≤ 21 / 20 := abs_le.2 ⟨by linarith, by linarith⟩
    have k1 : k / 4 * (|1 / 2 - -f| + |xR - px|) ≤ k / 4 * (8 / 5) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have k2 : 9 / 10 * (pl / 4) ≤ (xR - px) * (pl / 2 - -f) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    nlinarith
  have sb3 : k / 4 * (|(1 : ℚ) / 2 - 1 / 2| + |px - xR|) ≤
      (px - xR) * (pl / 2 - 1 / 2) - (1 / 2 - 1 / 2) * (px - xR) := by
    rw [sub_self, abs_zero, zero_add, abs_of_neg (by linarith)]
    have : 0 ≤ (xR - px) * (1 / 2 - pl / 2 - k / 4) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hδ : 2 * δt < ((k / 4 : ℚ) : ℝ) := sm_plug h Q.δt0 hsP b
  have m1 : (0 : ℚ) ≤ g * (px - px) + L.pleg tall b e := by linarith
  have m2 : pl ≤ g * (px - px) + L.pleg tall b e := by linarith
  have m3 : (0 : ℚ) ≤ g * (px - k - px) + L.pleg tall b e := by linarith
  have hb2 : qp (px, -f) ∈ HSet (L.ocell true (L.sc b e + 1) 0).natRows := by
    have := PLay.overt h ho hsN h0N (PCellG.l0_mem (L.ocell true (L.sc b e + 1) 0))
    rwa [hxL, hl1] at this
  have key := qcontact (L.convex_oplug hP tall hr hr0 b e) (convex_hSet _)
    (a1 := (px, 0)) (a2 := (px, pl)) (a3 := (px - k, 0))
    (b1 := (px, 1 / 2)) (b2 := (px, -f)) (b3 := (xR, 1 / 2))
    (p := (px, pl / 2)) (d0 := 0) (d1 := 1) (ka := pl) (kb := 1 / 2 + f) (r := k / 4)
    (L.mem_oplug hP tall hr hr0 b e le_rfl le_rfl m1)
    (L.mem_oplug hP tall hr hr0 b e hp0.le le_rfl m2)
    (L.mem_oplug hP tall hr hr0 b e le_rfl (by linarith) m3)
    (by rw [← hxL]; exact PLay.oL_mem h ho hsN h0N (by norm_num) (by norm_num))
    hb2
    (PLay.oR_mem h ho hsN h0N (by norm_num) (by norm_num))
    hp0 (by linarith) (by ring) (by ring) (by ring) (by ring) (by ring)
    hDa hDb sa2 sa3 sb2 sb3 (Q.small _) (Q.small _) hδ hd
  norm_num at key
  linarith

/-- **A slot cell rests on its plug**: the slot line of the cell `(sc b e, 0)` (slope `sg b`
through `(px, pl + sh b e)`) stays above the hypotenuse of the plug (slope `sg b` through
`(px, pleg)`). The offset `pleg - pl - sh b e = [tall] ht - sh b e` of the two lines enters the
bound. -/
theorem plug_slot (hsP : 8 * (M : ℝ) * δt < L.pl) (b : Fin L.nB) (e : Fin 2) :
    (if tall b e then (L.ht : ℝ) else 0) - (L.sh b e : ℝ) +
      (L.sg b : ℝ) * (Q.X (L.sc b e) 0 - Q.T (.plug b e) 0) + Q.T (.plug b e) 1 ≤
      Q.Y (L.sc b e) 0 := by
  have hsN := ho.scN b e
  have hs : L.sc b e < L.N := by omega
  have h0N : 0 < L.N := by omega
  rw [Q.X_eq hs h0N, Q.Y_eq hs h0N]
  have hd := Q.disj (L.pcell hs h0N) (.plug b e) (fun hc => by cases hc)
  rw [PLay.oset_pcell] at hd
  obtain ⟨g1, g2⟩ := h.sg b
  have hp0 := h.pl0
  have hp1 := h.pl1
  have h4 := ho.fm
  obtain ⟨hf1, hf2⟩ := abs_le.1 (ho.flo (L.sc b e))
  obtain ⟨hh1, hh2⟩ := ho.sh b e
  have hleg := PLay.pl_le_pleg hP tall b e
  have hl' : ((L.pleg tall b e : ℚ) : ℝ) = L.pl + if tall b e then (L.ht : ℝ) else 0 := by
    unfold PLay.pleg; split_ifs <;> simp
  have hx := h.nearXq 0 (s := L.sc b e + 1) (by omega)
  push_cast at hx
  obtain ⟨xl1, xl2⟩ := PLay.oxL h ho (out := true) (s := L.sc b e) (r := 0) hs
  have hpx' : L.pxq b e = L.Xq 0 (L.sc b e + 1) := rfl
  rw [← hpx'] at hx
  have ha1 : qp (L.pxq b e - (L.pl + L.sh b e + L.flo (L.sc b e)) / L.sg b, -L.flo (L.sc b e)) ∈
      HSet (L.ocell true (L.sc b e) 0).natRows := by
    have := PLay.overt h ho hs h0N (PCellG.b1_mem (L.ocell true (L.sc b e) 0))
    rwa [PLay.b1_slot ho b e, PLay.yB_row0] at this
  have ha2 : qp (L.pxq b e, L.pl + L.sh b e) ∈ HSet (L.ocell true (L.sc b e) 0).natRows := by
    have := PLay.overt h ho hs h0N (PCellG.r0_mem (L.ocell true (L.sc b e) 0))
    rwa [PLay.xR_slot ho b e, PLay.r0_slot ho b e] at this
  have ha3 : qp ((L.ocell true (L.sc b e) 0).xL, -L.flo (L.sc b e)) ∈
      HSet (L.ocell true (L.sc b e) 0).natRows := by
    have := PLay.overt h ho hs h0N (PCellG.b0_mem (L.ocell true (L.sc b e) 0))
    rwa [PLay.b0_row0 h, PLay.yB_row0] at this
  set px := L.pxq b e with hpx
  set g := L.sg b
  set pl := L.pl
  set sh := L.sh b e
  set f := L.flo (L.sc b e)
  set l := L.pleg tall b e
  set xL := (L.ocell true (L.sc b e) 0).xL
  have hg0 : 0 < g := by linarith
  have hq0 : 0 < pl + sh + f := by linarith
  set q := (pl + sh + f) / g with hq
  have hqg : q * g = pl + sh + f := by rw [hq]; field_simp
  have hqpos : 0 < q := div_pos hq0 hg0
  have hq1 : q ≤ 1 / 20 := by
    have := mul_le_mul_of_nonneg_left g1 hqpos.le
    linarith
  set k := pl / g with hk
  have hkg : g * k = pl := by rw [hk]; field_simp
  have hk0 : 0 < k := div_pos hp0 hg0
  have hk3 : 3 * k ≤ pl := by
    have := mul_le_mul_of_nonneg_left g1 hk0.le
    linarith
  set j := (pl + sh) / g / 2 with hj
  have hjg : j * (2 * g) = pl + sh := by rw [hj]; field_simp
  have hkj : k ≤ 2 * j := by
    have : g * k ≤ g * (2 * j) := by linarith
    exact le_of_mul_le_mul_left this hg0
  have hl0 : 0 < l := by linarith
  set m := l / g with hm
  have hmg : g * m = l := by rw [hm]; field_simp
  have hm0 : 0 < m := div_pos hl0 hg0
  have hD : 9 / 10 ≤ px - q - xL := by linarith
  have hDa : 0 < (px - (px - q)) * (-f - -f) - (pl + sh - -f) * (xL - (px - q)) := by
    have := mul_pos hq0 (show (0 : ℚ) < px - q - xL by linarith)
    linarith
  have hDb : 0 < (px - m - px) * (0 - l) - (0 - l) * (px - px) := by
    have := mul_pos hm0 hl0
    linarith
  have sa2 : k / 4 * (|-f - (pl + sh)| + |xL - px|) ≤
      (xL - px) * ((pl + sh) / 2 - (pl + sh)) - (-f - (pl + sh)) * (px - j - px) := by
    have e : (xL - px) * ((pl + sh) / 2 - (pl + sh)) - (-f - (pl + sh)) * (px - j - px) =
        (pl + sh) / 2 * (px - q - xL) := by
      linear_combination (-q / 2) * hjg + j * hqg
    rw [e]
    have a1 : |-f - (pl + sh)| ≤ 3 / 20 := abs_le.2 ⟨by linarith, by linarith⟩
    have a2 : |xL - px| ≤ 21 / 20 := abs_le.2 ⟨by linarith, by linarith⟩
    have k1 : k / 4 * (|-f - (pl + sh)| + |xL - px|) ≤ k / 4 * (6 / 5) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have k2 : pl / 2 * (9 / 10) ≤ (pl + sh) / 2 * (px - q - xL) :=
      mul_le_mul (by linarith) hD (by norm_num) (by linarith)
    linarith
  have sa3 : k / 4 * (|-f - -f| + |px - q - xL|) ≤
      (px - q - xL) * ((pl + sh) / 2 - -f) - (-f - -f) * (px - j - xL) := by
    rw [sub_self, abs_zero, zero_mul, sub_zero, zero_add, abs_of_pos (by linarith)]
    have : k / 4 ≤ (pl + sh) / 2 - -f := by linarith
    linarith [mul_le_mul_of_nonneg_left this (show (0 : ℚ) ≤ px - q - xL by linarith)]
  have sb2 : k / 4 * (|(0 : ℚ) - 0| + |px - (px - m)|) ≤
      (px - (px - m)) * ((pl + sh) / 2 - 0) - (0 - 0) * (px - j - (px - m)) := by
    simp only [sub_self, abs_zero, zero_add, zero_mul, sub_zero, sub_sub_cancel]
    rw [abs_of_pos hm0]
    have : k / 4 ≤ (pl + sh) / 2 := by linarith
    linarith [mul_le_mul_of_nonneg_left this hm0.le]
  have sb3 : k / 4 * (|l - 0| + |px - px|) ≤
      (px - px) * ((pl + sh) / 2 - 0) - (l - 0) * (px - j - px) := by
    simp only [sub_self, sub_zero, abs_zero, add_zero, zero_mul, zero_sub, sub_sub_cancel_left]
    rw [abs_of_pos hl0]
    have : k / 4 ≤ j := by linarith
    linarith [mul_le_mul_of_nonneg_left this hl0.le]
  have hδ : 2 * δt < ((k / 4 : ℚ) : ℝ) := sm_plug h Q.δt0 hsP b
  have m1 : l ≤ g * (px - px) + l := by linarith
  have m2 : (0 : ℚ) ≤ g * (px - m - px) + l := by linarith
  have m3 : (0 : ℚ) ≤ g * (px - px) + l := by linarith
  have key := qcontact (convex_hSet _) (L.convex_oplug hP tall hr hr0 b e)
    (a1 := (px - q, -f)) (a2 := (px, pl + sh)) (a3 := (xL, -f))
    (b1 := (px, l)) (b2 := (px - m, 0)) (b3 := (px, 0))
    (p := (px - j, (pl + sh) / 2)) (d0 := 1) (d1 := g) (ka := q) (kb := m) (r := k / 4)
    ha1 ha2 ha3
    (L.mem_oplug hP tall hr hr0 b e hl0.le le_rfl m1)
    (L.mem_oplug hP tall hr hr0 b e le_rfl (by linarith) m2)
    (L.mem_oplug hP tall hr hr0 b e le_rfl le_rfl m3)
    hqpos hm0 (by ring) (by linarith) (by ring) (by linarith) (by linarith)
    hDa hDb sa2 sa3 sb2 sb3 (Q.small _) (Q.small _) hδ hd
  have hqg' : (q : ℝ) * g = pl + sh + f := by exact_mod_cast hqg
  push_cast at key
  linarith

/-- The cells of a row keep their order (`PPlace.row`, iterated). -/
theorem row_mono (hsA : 2400 * δt < δ) {s s' r : ℕ} (hss : s ≤ s') (hs' : s' < L.N)
    (hr' : r < L.N) : Q.X s r ≤ Q.X s' r := by
  induction s', hss using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (Q.row h ho hsA hs' hr')

/-- The right filler moves right when the first row is unpaired: `0 ≤ rf`. -/
theorem rf_nonneg (hw : 7 * (L.N : ℝ) ≤ w) (hsA : 2400 * δt < δ) (hp0 : L.paired 0 = false) :
    0 ≤ Q.T .fRight 0 := by
  have h0N : 0 < L.N := by have := h.N6; omega
  have w0 := Q.wl h ho hw hsA h0N hp0
  have w1 := Q.wr h ho hsA h0N hp0
  have := Q.row_mono h ho hsA (Nat.zero_le (L.N - 1)) (by omega) h0N
  linarith

/-- **The floor of a slot column in adjusted coordinates**: the plug in the slot `(b, e)` stands on
the lower filler (adjusted lift `≥ 0`), between the slot cell and the next bottom cell, whose
horizontal translations lie in `[0, rf]` (the first row is unpaired); the slot cell rests on its
hypotenuse of slope `sg b`. So the slot cell is lifted by at least `[tall] ht - sh b e`, up to the
loss `sg b * rf`. -/
theorem floor_plug (hw : 7 * (L.N : ℝ) ≤ w) (hsA : 2400 * δt < δ)
    (hsP : 8 * (M : ℝ) * δt < L.pl) (hp0 : L.paired 0 = false) (Δ : ℝ)
    (hLow : 0 ≤ Q.T .fLow 0 ∧ Δ + 12 / 5 * Q.T .fLow 0 ≤ Q.T .fLow 1) (b : Fin L.nB)
    (e : Fin 2) :
    (if tall b e then (L.ht : ℝ) else 0) - (L.sh b e : ℝ) - (L.sg b : ℝ) * Q.T .fRight 0 ≤
      Q.Y (L.sc b e) 0 - Δ := by
  have hsN := ho.scN b e
  have h0N : 0 < L.N := by omega
  have c1 := Q.plug_low h ho hsP b e
  have c2 := Q.plug_next h ho hsP b e
  have c3 := Q.plug_slot h ho hsP b e
  have w0 := Q.wl h ho hw hsA h0N hp0
  have w1 := Q.wr h ho hsA h0N hp0
  have r0 := Q.row_mono h ho hsA (Nat.zero_le (L.sc b e)) (by omega) h0N
  have r1 := Q.row_mono h ho hsA (show L.sc b e + 1 ≤ L.N - 1 by omega) (by omega) h0N
  have hg : (0 : ℝ) ≤ L.sg b := by
    have := PLay.qle (h.sg b).1; push_cast at this; linarith
  have := mul_le_mul_of_nonneg_left
    (show -Q.T .fRight 0 ≤ Q.X (L.sc b e) 0 - Q.T (.plug b e) 0 by linarith) hg
  obtain ⟨l1, l2⟩ := hLow
  linarith

end Floor

/-! ## The contact inequalities in adjusted coordinates -/

section Ineqs

variable {η ρ M gm δ wm κ fm : ℚ} (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm)

/-- **The contact inequalities of a placement in adjusted coordinates** (`PIneqs`): the vertical
translations of the cells and the anchors are measured after subtracting `Δ`, the lift of the lower
filler (`hLow`). The floor of the column `s` is `pfl tall s = flo s + [tall] ht` (the extra height
only in a slot column), with the loss `Mf * rf` in the slot columns, `Mf` a bound of the plug slopes;
this uses the layout condition `hfs` that the floor of a slot column is at most minus the raise of
its slot line (without it, the bound supplied by the plug is `[tall] ht - sh b e`, `floor_plug`).
The rows outside the signal pairs are not paired (`hpair`, as in `PPlace.ineqs`); in particular the
first row is unpaired, which puts the horizontal translations of its cells in `[0, rf]`. -/
def ineqsAdj (hw : 7 * (L.N : ℝ) ≤ w) (hsA : 2400 * δt < δ) (hsJ : 120 * δt < wm)
    (hsP : 8 * (M : ℝ) * δt < L.pl) {nS : ℕ} (A : AncMap L nS) {Mf : ℝ}
    (hMf : ∀ b, (L.sg b : ℝ) ≤ Mf) (Δ : ℝ)
    (hLow : 0 ≤ Q.T .fLow 0 ∧ Δ + 12 / 5 * Q.T .fLow 0 ≤ Q.T .fLow 1)
    (hfs : ∀ b e, L.flo (L.sc b e) + L.sh b e ≤ 0)
    (hpair : ∀ r, r < L.N → ¬(2 ≤ r ∧ r < 3 * nS + 2 ∧ r % 3 ≠ 1) → L.paired r = false) :
    PIneqs L nS A (fun s => (L.pfl tall s : ℝ)) (fun s => (L.oSlot s).isSome) Mf where
  X := Q.X
  Y s r := Q.Y s r - Δ
  rf := Q.T .fRight 0
  uL i := Q.T (.ancL i) 0
  vL i := Q.T (.ancL i) 1 - Δ
  uR i := Q.T (.ancR i) 0
  vR i := Q.T (.ancR i) 1 - Δ
  row _ _ hs hr' := Q.row h ho hsA hs hr'
  col _ _ hs hr' := sub_le_sub_right (Q.col h ho hsA hs hr') Δ
  diag _ _ hs hr' hd := by
    have := Q.diag h ho hsJ hs hr' hd
    linarith
  floor s hs := by
    have hp0 : L.paired 0 = false := hpair 0 (by omega) (by omega)
    show (L.pfl tall s : ℝ) - (if (L.oSlot s).isSome then Mf * Q.T .fRight 0 else 0) ≤
      Q.Y s 0 - Δ
    rcases hsl : L.oSlot s with _ | ⟨b, e⟩
    · rw [L.pfl_none tall hsl]
      simp only [Option.isSome_none, Bool.false_eq_true, if_false, sub_zero]
      exact Q.floor_low h ho hsA hs Δ hLow
    · have hs' : L.sc b e = s := PLay.oSlot_spec hsl
      subst hs'
      have hpfl : ((L.pfl tall (L.sc b e) : ℚ) : ℝ) =
          L.flo (L.sc b e) + (if tall b e then (L.ht : ℝ) else 0) := by
        rw [L.pfl_slot ho tall b e]; split_ifs <;> simp
      rw [hpfl]
      simp only [Option.isSome_some, if_true]
      have k1 := Q.floor_plug h ho hw hsA hsP hp0 Δ hLow b e
      have k2 := PLay.qle (hfs b e)
      push_cast at k2
      have hrf := Q.rf_nonneg h ho hw hsA hp0
      have k4 := mul_le_mul_of_nonneg_right (hMf b) hrf
      linarith
  wl r hr' hp := Q.wl h ho hw hsA hr' (hpair r hr' hp)
  wr r hr' hp := Q.wr h ho hsA hr' (hpair r hr' hp)
  aLw _ _ := Q.aLw h ho hw hsA _
  aLu a ha := by
    have := Q.aLu h ho hsA (A.idx a ha)
    rw [A.row a ha] at this
    linarith
  aLl a ha := by
    have := Q.aLl h ho hsA (A.idx a ha)
    rw [A.row a ha, show 3 * a + 3 - 1 = 3 * a + 2 by omega] at this
    linarith
  aRw _ _ := Q.aRw h ho hsA _
  aRu a ha := by
    have := Q.aRu h ho hsA (A.idx a ha)
    rw [A.row a ha] at this
    linarith
  aRl a ha := by
    have := Q.aRl h ho hsA (A.idx a ha)
    rw [A.row a ha, show 3 * a + 3 - 1 = 3 * a + 2 by omega] at this
    linarith

variable (hw : 7 * (L.N : ℝ) ≤ w) (hsA : 2400 * δt < δ) (hsJ : 120 * δt < wm)
  (hsP : 8 * (M : ℝ) * δt < L.pl) {nS : ℕ} (A : AncMap L nS) {Mf : ℝ}
  (hMf : ∀ b, (L.sg b : ℝ) ≤ Mf) (Δ : ℝ)
  (hLow : 0 ≤ Q.T .fLow 0 ∧ Δ + 12 / 5 * Q.T .fLow 0 ≤ Q.T .fLow 1)
  (hfs : ∀ b e, L.flo (L.sc b e) + L.sh b e ≤ 0)
  (hpair : ∀ r, r < L.N → ¬(2 ≤ r ∧ r < 3 * nS + 2 ∧ r % 3 ≠ 1) → L.paired r = false)

@[simp] theorem ineqsAdj_X :
    (Q.ineqsAdj h ho hw hsA hsJ hsP A hMf Δ hLow hfs hpair).X = Q.X := rfl
@[simp] theorem ineqsAdj_Y (s r : ℕ) :
    (Q.ineqsAdj h ho hw hsA hsJ hsP A hMf Δ hLow hfs hpair).Y s r = Q.Y s r - Δ := rfl
@[simp] theorem ineqsAdj_rf :
    (Q.ineqsAdj h ho hw hsA hsJ hsP A hMf Δ hLow hfs hpair).rf = Q.T .fRight 0 := rfl
@[simp] theorem ineqsAdj_vL (i : Fin L.nA) :
    (Q.ineqsAdj h ho hw hsA hsJ hsP A hMf Δ hLow hfs hpair).vL i = Q.T (.ancL i) 1 - Δ := rfl
@[simp] theorem ineqsAdj_vR (i : Fin L.nA) :
    (Q.ineqsAdj h ho hw hsA hsJ hsP A hMf Δ hLow hfs hpair).vR i = Q.T (.ancR i) 1 - Δ := rfl

end Ineqs

end PPlace

end

end Hull.Per
