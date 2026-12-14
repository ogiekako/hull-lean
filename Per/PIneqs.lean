import Per.PLay

/-!
# The contact inequalities of the perimeter grid, and reading the signals

The soundness argument after the contacts is algebra on the translations, in the adjusted
coordinates of `sec:alsbound` (vertical translations of the upper pocket measured after
subtracting `q - m σ`). `PIneqs` collects the translations `X s r, Y s r` of the cells, the
horizontal translation `rf` of the right filler, the anchors `(uL, vL)`, `(uR, vR)`, and the
contact inequalities between them:

* `row`, `col`: consecutive cells of a row (column) keep their order;
* `diag`: the designated diagonals;
* `floor`: the bottom row stands on its floor bounds `fl s` (for a slot column `fl` is the bound
  supplied by the plug, up to the loss `Mf * rf`);
* `wl`, `wr`: the unpaired rows lie between the left wall (the fixed frame, at `0`) and the right
  filler;
* the anchor contacts, as in the area reduction (`Cham/Ineqs`).

Reading (`read`): every horizontal translation is within `2 B` of its ideal value `xs`, where
`B = rf + α Z`, `Z` the lifts of the two posts and `α` a bound on the anchor slopes.
-/

namespace Hull.Per

/-- The ideal horizontal displacement of row `r` given the read displacements `U a` of the lower
rows of the pairs: `U a` on row `3a + 2`, `-U a` on row `3a + 3`, `0` elsewhere. -/
noncomputable def xs (nS : ℕ) (U : ℕ → ℝ) (r : ℕ) : ℝ :=
  if 2 ≤ r ∧ r < 3 * nS + 2 ∧ r % 3 ≠ 1 then (if r % 3 = 2 then U (r / 3) else -U (r / 3 - 1))
  else 0

theorem xs_lo {nS : ℕ} {U : ℕ → ℝ} {a : ℕ} (ha : a < nS) : xs nS U (3 * a + 2) = U a := by
  unfold xs
  rw [if_pos (by omega), if_pos (by omega)]
  congr 1; omega

theorem xs_hi {nS : ℕ} {U : ℕ → ℝ} {a : ℕ} (ha : a < nS) : xs nS U (3 * a + 3) = -U a := by
  unfold xs
  rw [if_pos (by omega), if_neg (by omega)]
  congr 2; omega

theorem xs_un {nS : ℕ} {U : ℕ → ℝ} {r : ℕ} (h : ¬(2 ≤ r ∧ r < 3 * nS + 2 ∧ r % 3 ≠ 1)) :
    xs nS U r = 0 := by
  unfold xs; rw [if_neg h]

/-- The anchor of signal `a`, if any: its index in the anchor list. -/
structure AncMap (L : PLay) (nS : ℕ) where
  idx : ∀ a, a < nS → Fin L.nA
  row : ∀ a (h : a < nS), L.ar (idx a h) = 3 * a + 3

/-- **The contact inequalities** of a placement of the perimeter grid, with `nS` signals. -/
structure PIneqs (L : PLay) (nS : ℕ) (A : AncMap L nS) (fl : ℕ → ℝ) (sl : ℕ → Bool) (Mf : ℝ) where
  X : ℕ → ℕ → ℝ
  Y : ℕ → ℕ → ℝ
  rf : ℝ
  uL : Fin L.nA → ℝ
  vL : Fin L.nA → ℝ
  uR : Fin L.nA → ℝ
  vR : Fin L.nA → ℝ
  row : ∀ s r, s + 1 < L.N → r < L.N → X s r ≤ X (s + 1) r
  col : ∀ s r, s < L.N → r + 1 < L.N → Y s r ≤ Y s (r + 1)
  diag : ∀ s r, s + 1 < L.N → r + 1 < L.N → L.des (r + 1) (s + 1) = true →
    (L.lam (r + 1) (s + 1) : ℝ) * X s r + Y s r ≤
      (L.lam (r + 1) (s + 1) : ℝ) * X (s + 1) (r + 1) + Y (s + 1) (r + 1)
  floor : ∀ s, s < L.N → fl s - (if sl s then Mf * rf else 0) ≤ Y s 0
  wl : ∀ r, r < L.N → ¬(2 ≤ r ∧ r < 3 * nS + 2 ∧ r % 3 ≠ 1) → 0 ≤ X 0 r
  wr : ∀ r, r < L.N → ¬(2 ≤ r ∧ r < 3 * nS + 2 ∧ r % 3 ≠ 1) → X (L.N - 1) r ≤ rf
  aLw : ∀ a (h : a < nS), 0 ≤ uL (A.idx a h)
  aLu : ∀ a (h : a < nS), uL (A.idx a h) + (L.aL (A.idx a h) : ℝ) * vL (A.idx a h) ≤
    X 0 (3 * a + 3) + (L.aL (A.idx a h) : ℝ) * Y 0 (3 * a + 3)
  aLl : ∀ a (h : a < nS), uL (A.idx a h) - (L.aL (A.idx a h) : ℝ) * vL (A.idx a h) ≤
    X 0 (3 * a + 2) - (L.aL (A.idx a h) : ℝ) * Y 0 (3 * a + 2)
  aRw : ∀ a (h : a < nS), uR (A.idx a h) ≤ rf
  aRu : ∀ a (h : a < nS), X (L.N - 1) (3 * a + 3) - (L.aR (A.idx a h) : ℝ) * Y (L.N - 1) (3 * a + 3) ≤
    uR (A.idx a h) - (L.aR (A.idx a h) : ℝ) * vR (A.idx a h)
  aRl : ∀ a (h : a < nS), X (L.N - 1) (3 * a + 2) + (L.aR (A.idx a h) : ℝ) * Y (L.N - 1) (3 * a + 2) ≤
    uR (A.idx a h) + (L.aR (A.idx a h) : ℝ) * vR (A.idx a h)

namespace PIneqs

variable {L : PLay} {nS : ℕ} {A : AncMap L nS} {fl : ℕ → ℝ} {sl : ℕ → Bool} {Mf : ℝ}
variable (I : PIneqs L nS A fl sl Mf)

/-- The lifts of the two posts. -/
def Z : ℝ := I.Y 0 (L.N - 1) + I.Y (L.N - 1) (L.N - 1)

/-- The reading error, for an anchor slope bound `α`. -/
def B (α : ℝ) : ℝ := I.rf + α * I.Z

/-- The read displacement of signal `a`. -/
def U (a : ℕ) : ℝ := I.X 0 (3 * a + 2)

theorem row_mono {s s' r : ℕ} (hs : s ≤ s') (hs' : s' < L.N) (hr : r < L.N) :
    I.X s r ≤ I.X s' r := by
  induction s', hs using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (I.row k r hs' hr)

theorem col_mono {s r r' : ℕ} (hr : r ≤ r') (hs : s < L.N) (hr' : r' < L.N) :
    I.Y s r ≤ I.Y s r' := by
  induction r', hr using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (I.col s k hs hr')

/-- The hypotheses of the reading lemma: the two outer columns have zero floors and no loss, an
unpaired row exists, and the anchor slopes are in `[0, α]`. -/
structure ReadOK (I : PIneqs L nS A fl sl Mf) (α : ℝ) : Prop where
  N2 : 2 ≤ L.N
  rows : 3 * nS + 2 ≤ L.N
  fl0 : fl 0 = 0
  flN : fl (L.N - 1) = 0
  sl0 : sl 0 = false
  slN : sl (L.N - 1) = false
  rf0 : 0 ≤ I.rf
  aL : ∀ a (h : a < nS), 0 ≤ (L.aL (A.idx a h) : ℝ) ∧ (L.aL (A.idx a h) : ℝ) ≤ α
  aR : ∀ a (h : a < nS), 0 ≤ (L.aR (A.idx a h) : ℝ) ∧ (L.aR (A.idx a h) : ℝ) ≤ α
  α0 : 0 ≤ α
  Mf0 : 0 ≤ Mf

variable {I}

theorem Y_edge {α : ℝ} (h : I.ReadOK α) {s r : ℕ} (hs : s = 0 ∨ s = L.N - 1) (hr : r < L.N) :
    0 ≤ I.Y s r ∧ I.Y s r ≤ I.Y s (L.N - 1) := by
  have hsN : s < L.N := by have := h.N2; omega
  have h0 := I.floor s hsN
  have hfl : fl s = 0 ∧ sl s = false := by
    rcases hs with rfl | rfl
    exacts [⟨h.fl0, h.sl0⟩, ⟨h.flN, h.slN⟩]
  rw [hfl.1, hfl.2, if_neg (by simp), sub_zero] at h0
  exact ⟨h0.trans (I.col_mono (Nat.zero_le _) hsN hr), I.col_mono (by omega) hsN (by omega)⟩

theorem Z_nonneg {α : ℝ} (h : I.ReadOK α) : 0 ≤ I.Z := by
  have hN := h.N2
  have h1 := (Y_edge h (s := 0) (r := L.N - 1) (Or.inl rfl) (by omega)).1
  have h2 := (Y_edge h (s := L.N - 1) (r := L.N - 1) (Or.inr rfl) (by omega)).1
  unfold Z; linarith

theorem B_nonneg {α : ℝ} (h : I.ReadOK α) : 0 ≤ I.B α := by
  have := Z_nonneg h
  have := h.α0
  have := h.rf0
  unfold B; positivity

/-- **Reading**: every horizontal displacement is within `2 B` of its ideal value. -/
theorem read {α : ℝ} (h : I.ReadOK α) {s r : ℕ} (hs : s < L.N) (hr : r < L.N) :
    |I.X s r - xs nS I.U r| ≤ 2 * I.B α := by
  have hN := h.N2
  have hZ := Z_nonneg h
  have hα := h.α0
  have hrf := h.rf0
  have hB : I.B α = I.rf + α * I.Z := rfl
  have hαZ : 0 ≤ α * I.Z := mul_nonneg hα hZ
  have hN1 : L.N - 1 < L.N := by omega
  by_cases hp : 2 ≤ r ∧ r < 3 * nS + 2 ∧ r % 3 ≠ 1
  · obtain ⟨a, ha, hra⟩ : ∃ a, a < nS ∧ (r = 3 * a + 2 ∨ r = 3 * a + 3) := by
      rcases Nat.lt_or_ge (r % 3) 1 with h' | h'
      · exact ⟨r / 3 - 1, by omega, Or.inr (by omega)⟩
      · exact ⟨r / 3, by omega, Or.inl (by omega)⟩
    have h2 : 3 * a + 2 < L.N := by have := h.rows; omega
    have h3 : 3 * a + 3 < L.N := by have := h.rows; omega
    have hA := I.row_mono (r := 3 * a + 2) (Nat.zero_le s) hs h2
    have hA' := I.row_mono (r := 3 * a + 2) (show s ≤ L.N - 1 by omega) hN1 h2
    have hB0 := I.row_mono (r := 3 * a + 3) (Nat.zero_le s) hs h3
    have hB1 := I.row_mono (r := 3 * a + 3) (show s ≤ L.N - 1 by omega) hN1 h3
    have hAA := I.row_mono (r := 3 * a + 2) (Nat.zero_le (L.N - 1)) hN1 h2
    have hBB := I.row_mono (r := 3 * a + 3) (Nat.zero_le (L.N - 1)) hN1 h3
    obtain ⟨y02, y02'⟩ := Y_edge h (s := 0) (Or.inl rfl) h2
    obtain ⟨y03, y03'⟩ := Y_edge h (s := 0) (Or.inl rfl) h3
    obtain ⟨yW2, yW2'⟩ := Y_edge h (s := L.N - 1) (Or.inr rfl) h2
    obtain ⟨yW3, yW3'⟩ := Y_edge h (s := L.N - 1) (Or.inr rfl) h3
    have c0 := I.col_mono (s := 0) (show 3 * a + 2 ≤ 3 * a + 3 by omega) (by omega) h3
    have cW := I.col_mono (s := L.N - 1) (show 3 * a + 2 ≤ 3 * a + 3 by omega) hN1 h3
    have hZd : I.Z = I.Y 0 (L.N - 1) + I.Y (L.N - 1) (L.N - 1) := rfl
    obtain ⟨hL0, hαL⟩ := h.aL a ha
    obtain ⟨hR0, hαR⟩ := h.aR a ha
    have k1 : (L.aL (A.idx a ha) : ℝ) * (I.Y 0 (3 * a + 3) - I.Y 0 (3 * a + 2)) ≤ α * I.Z :=
      mul_le_mul hαL (by linarith) (by linarith) hα
    have k2 : (L.aR (A.idx a ha) : ℝ) * (I.Y (L.N - 1) (3 * a + 3) - I.Y (L.N - 1) (3 * a + 2)) ≤
        α * I.Z := mul_le_mul hαR (by linarith) (by linarith) hα
    have e1 := I.aLu a ha
    have e2 := I.aLl a ha
    have e3 := I.aLw a ha
    have e4 := I.aRu a ha
    have e5 := I.aRl a ha
    have e6 := I.aRw a ha
    have hu : I.U a = I.X 0 (3 * a + 2) := rfl
    have lo : -(α * I.Z) ≤ I.X 0 (3 * a + 2) + I.X 0 (3 * a + 3) := by nlinarith
    have hi : I.X (L.N - 1) (3 * a + 2) + I.X (L.N - 1) (3 * a + 3) ≤ 2 * I.rf + α * I.Z := by
      nlinarith
    rcases hra with rfl | rfl
    · rw [xs_lo ha, abs_le]; constructor <;> linarith
    · rw [xs_hi ha, abs_le]; constructor <;> linarith
  · rw [xs_un hp]
    have h1 := I.wl r hr hp
    have h2 := I.wr r hr hp
    have h3 := I.row_mono (r := r) (Nat.zero_le s) hs hr
    have h4 := I.row_mono (r := r) (show s ≤ L.N - 1 by omega) hN1 hr
    rw [sub_zero, abs_le]; constructor <;> linarith

/-! ## Vertical paths -/

/-- The ideal path values: the floor, raised at every designated junction `(r, s)` to the value of
the lower-left cell plus `λ` times the lower-minus-upper ideal horizontal difference. -/
noncomputable def Vp (L : PLay) (nS : ℕ) (U : ℕ → ℝ) (fl : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, s => fl s
  | r + 1, s =>
    if L.des (r + 1) s then
      max (Vp L nS U fl r s) (Vp L nS U fl r (s - 1) +
        (L.lam (r + 1) s : ℝ) * (xs nS U r - xs nS U (r + 1)))
    else Vp L nS U fl r s

/-- The hypotheses of the path lemma: designated junctions are internal, never enter the first
column of a block of twelve, and have slopes in `[0, Ml]`. -/
structure PathOK (L : PLay) (Ml : ℝ) : Prop where
  des : ∀ r s, L.des r s = true → 1 ≤ r ∧ r < L.N ∧ 1 ≤ s ∧ s < L.N ∧ s % 12 ≠ 1
  lam : ∀ r s, L.des r s = true → 0 ≤ (L.lam r s : ℝ) ∧ (L.lam r s : ℝ) ≤ Ml
  Ml0 : 0 ≤ Ml

/-- The error of the path bound in column `s`. -/
def pe (α Ml : ℝ) (s : ℕ) : ℝ := (((s + 11) % 12 : ℕ) : ℝ) * (4 * Ml * I.B α) + Mf * I.rf

/-- **Paths**: `Y ≥ Vp - pe`. -/
theorem path {α Ml : ℝ} (h : I.ReadOK α) (hP : PathOK L Ml) {r : ℕ} (hr : r < L.N) {s : ℕ}
    (hs : s < L.N) : Vp L nS I.U fl r s - I.pe α Ml s ≤ I.Y s r := by
  have hB0 := B_nonneg h
  have hMl := hP.Ml0
  have hMf := h.Mf0
  have hrf := h.rf0
  have hMfr : 0 ≤ Mf * I.rf := mul_nonneg hMf hrf
  have hpe : ∀ s, Mf * I.rf ≤ I.pe α Ml s := fun s => by
    unfold pe
    have : 0 ≤ (((s + 11) % 12 : ℕ) : ℝ) * (4 * Ml * I.B α) := by positivity
    linarith
  induction r generalizing s with
  | zero =>
    have := I.floor s hs
    have hle : (if sl s then Mf * I.rf else 0) ≤ Mf * I.rf := by split_ifs <;> linarith
    simp only [Vp]
    linarith [hpe s]
  | succ r ih =>
    have hY := I.col s r hs hr
    have h1 := ih (by omega) hs
    simp only [Vp]
    split_ifs with hst
    · obtain ⟨-, -, hs1, -, hm⟩ := hP.des _ _ hst
      have h2 := ih (by omega) (s := s - 1) (by omega)
      have hd := I.diag (s - 1) r (by omega) hr (by rwa [Nat.sub_add_cancel hs1])
      rw [Nat.sub_add_cancel hs1] at hd
      obtain ⟨lb1, lb2⟩ := hP.lam _ _ hst
      have x1 := abs_le.1 (I.read h (s := s - 1) (r := r) (by omega) (by omega))
      have x2 := abs_le.1 (I.read h (s := s) (r := r + 1) hs hr)
      have hpe1 : I.pe α Ml s = I.pe α Ml (s - 1) + 4 * Ml * I.B α := by
        unfold pe
        rw [show (s + 11) % 12 = (s - 1 + 11) % 12 + 1 by omega]
        push_cast; ring
      generalize (L.lam (r + 1) s : ℝ) = lam at lb1 lb2 hd
      have e1 : lam * (I.X (s - 1) r - xs nS I.U r) ≥ -(lam * (2 * I.B α)) := by nlinarith
      have e2 : lam * (I.X s (r + 1) - xs nS I.U (r + 1)) ≤ lam * (2 * I.B α) := by nlinarith
      have e3 : lam * (2 * I.B α) ≤ Ml * (2 * I.B α) := by nlinarith
      rw [sub_le_iff_le_add, max_le_iff]
      constructor
      · linarith [hpe s]
      · linarith
    · linarith

end PIneqs

end Hull.Per
