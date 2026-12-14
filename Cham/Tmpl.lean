import Cham.TileEq
import Cham.GridRigid

/-!
# The zero tiling of the area reduction

The template of `sec:tileproof`, described by its seams. Columns `s < W` and rows `r < H` are
counted from `0`. `X r s` is the abscissa of the seam before column `s` in row `r` and `Y r s`
the height of the seam below row `r` in column `s`. At a junction `(r, s)` with `1 ≤ r < H`,
`1 ≤ s < W` the rows `r - 1, r` and the columns `s - 1, s` meet. The seams are staggered:
`X (r-1) s - X r s = l > 0` and `Y r (s-1) - Y r s = λ l`, and the overlap of the lower-left and
upper-right rectangles is cut along the line of slope `-λ` through `(X r s, Y r (s-1))`.

Anchors (triangles at both ends of the row seam `ar i`, of half-height `1/5` and width `a/5`) and
top triangles (below the top edge at the column seam `tc j`, of depth `1/5` and slopes `∓g`) are
cut out of the cells. Base and walls are those of `Cham.Frame`.
-/

namespace Hull.Cham

open Set Matrix

noncomputable section

/-- The data of the zero tiling. -/
structure Tmpl where
  W : ℕ
  H : ℕ
  X : ℕ → ℕ → ℝ
  Y : ℕ → ℕ → ℝ
  lam : ℕ → ℕ → ℝ
  T : ℝ
  nA : ℕ
  ar : Fin nA → ℕ
  aL : Fin nA → ℝ
  aR : Fin nA → ℝ
  nT : ℕ
  tc : Fin nT → ℕ
  g : Fin nT → ℝ

namespace Tmpl

variable (τ : Tmpl)

/-! ## The pieces -/

/-- The cut at the lower left corner of the cell `(s, r)`, at the junction `(r, s)`. -/
def BL (s r : ℕ) : P × ℝ := (![-τ.lam r s, -1], -(τ.lam r s * τ.X r s + τ.Y r (s - 1)))

/-- The cut at the upper right corner of the cell `(s, r)`, at the junction `(r+1, s+1)`. -/
def TR (s r : ℕ) : P × ℝ :=
  (![τ.lam (r + 1) (s + 1), 1], τ.lam (r + 1) (s + 1) * τ.X (r + 1) (s + 1) + τ.Y (r + 1) s)

/-- The cell `(s, r)` before the anchors and top triangles are cut out. -/
def full (s r : ℕ) : RRep :=
  [(![-1, 0], -τ.X r s), (![1, 0], τ.X r (s + 1)), (![0, -1], -τ.Y r s), (![0, 1], τ.Y (r + 1) s)] ++
    ((if 1 ≤ r ∧ 1 ≤ s then [τ.BL s r] else []) ++
      (if r + 1 < τ.H ∧ s + 1 < τ.W then [τ.TR s r] else []))

def cutLlo (i : Fin τ.nA) : P × ℝ := (![-1, τ.aL i], τ.aL i * (τ.Y (τ.ar i) 0 - 1 / 5))
def cutLup (i : Fin τ.nA) : P × ℝ := (![-1, -τ.aL i], -(τ.aL i * (τ.Y (τ.ar i) 0 + 1 / 5)))
def cutRlo (i : Fin τ.nA) : P × ℝ :=
  (![1, τ.aR i], τ.W + τ.aR i * (τ.Y (τ.ar i) (τ.W - 1) - 1 / 5))
def cutRup (i : Fin τ.nA) : P × ℝ :=
  (![1, -τ.aR i], τ.W - τ.aR i * (τ.Y (τ.ar i) (τ.W - 1) + 1 / 5))
def cutTl (j : Fin τ.nT) : P × ℝ := (![τ.g j, 1], τ.g j * τ.X (τ.H - 1) (τ.tc j) + τ.H - 1 / 5)
def cutTr (j : Fin τ.nT) : P × ℝ := (![-τ.g j, 1], -(τ.g j * τ.X (τ.H - 1) (τ.tc j)) + τ.H - 1 / 5)

/-- The cuts of the anchors and top triangles in the cell `(s, r)`. -/
def extra (s r : ℕ) : RRep :=
  (List.finRange τ.nA).flatMap (fun i =>
    (if s = 0 ∧ τ.ar i = r + 1 then [τ.cutLlo i] else []) ++
    ((if s = 0 ∧ τ.ar i = r then [τ.cutLup i] else []) ++
    ((if s + 1 = τ.W ∧ τ.ar i = r + 1 then [τ.cutRlo i] else []) ++
    (if s + 1 = τ.W ∧ τ.ar i = r then [τ.cutRup i] else [])))) ++
  (List.finRange τ.nT).flatMap (fun j =>
    (if r + 1 = τ.H ∧ τ.tc j = s + 1 then [τ.cutTl j] else []) ++
    (if r + 1 = τ.H ∧ τ.tc j = s then [τ.cutTr j] else []))

def cell (s r : ℕ) : RRep := τ.full s r ++ τ.extra s r

def ancL (i : Fin τ.nA) : RRep :=
  [(![-1, 0], 0), (![1, -τ.aL i], -(τ.aL i * (τ.Y (τ.ar i) 0 - 1 / 5))),
    (![1, τ.aL i], τ.aL i * (τ.Y (τ.ar i) 0 + 1 / 5))]

def ancR (i : Fin τ.nA) : RRep :=
  [(![1, 0], τ.W), (![-1, -τ.aR i], -τ.W - τ.aR i * (τ.Y (τ.ar i) (τ.W - 1) - 1 / 5)),
    (![-1, τ.aR i], -τ.W + τ.aR i * (τ.Y (τ.ar i) (τ.W - 1) + 1 / 5))]

def top (j : Fin τ.nT) : RRep :=
  [(![0, 1], τ.H), (![-τ.g j, -1], -(τ.g j * τ.X (τ.H - 1) (τ.tc j) + τ.H - 1 / 5)),
    (![τ.g j, -1], τ.g j * τ.X (τ.H - 1) (τ.tc j) - τ.H + 1 / 5)]

/-- The dimensions of the grid. -/
def D : Fin 2 → ℕ := ![τ.W, τ.H]

end Tmpl

/-- The pieces of the zero tiling. -/
inductive Pc (τ : Tmpl) where
  | base
  | wl
  | wr
  | cell (k : Cell τ.D)
  | ancL (i : Fin τ.nA)
  | ancR (i : Fin τ.nA)
  | top (j : Fin τ.nT)
  deriving DecidableEq, Fintype

namespace Tmpl

variable (τ : Tmpl)

/-- The half-plane representations of the pieces. -/
def L0 : Pc τ → RRep
  | .base => baseRep τ.W τ.T
  | .wl => wallLRep τ.H
  | .wr => wallRRep τ.W τ.H
  | .cell k => τ.cell (k 0) (k 1)
  | .ancL i => τ.ancL i
  | .ancR i => τ.ancR i
  | .top j => τ.top j

/-- The box of the cell `k`: its ends along each axis. -/
def lo (k : Cell τ.D) : Fin 2 → ℝ := ![τ.X (k 1) (k 0), τ.Y (k 1) (k 0)]

def hi (k : Cell τ.D) : Fin 2 → ℝ := ![τ.X (k 1) ((k 0 : ℕ) + 1), τ.Y ((k 1 : ℕ) + 1) (k 0)]

/-! ## The assumptions -/

/-- The conditions on the numbers. `β` bounds the offsets of the seams from the integers and
`γ` the sizes of the corner cuts. -/
structure OK (β γ : ℝ) : Prop where
  W2 : 2 ≤ τ.W
  H3 : 3 ≤ τ.H
  X0 : ∀ r, τ.X r 0 = 0
  XW : ∀ r, τ.X r τ.W = τ.W
  Y0 : ∀ s, τ.Y 0 s = 0
  YH : ∀ s, τ.Y τ.H s = τ.H
  nearX : ∀ r s, s ≤ τ.W → |τ.X r s - s| ≤ β
  nearY : ∀ r s, r ≤ τ.H → |τ.Y r s - r| ≤ β
  β0 : 0 ≤ β
  γ0 : 0 ≤ γ
  βγ : β + γ ≤ 1 / 1000
  small : 20 * (((τ.W : ℝ) + 1) * ((τ.H : ℝ) + 1)) * (β + γ) < 1
  stag : ∀ r s, 1 ≤ r → r < τ.H → 1 ≤ s → s < τ.W → 0 < τ.X (r - 1) s - τ.X r s
  stagY : ∀ r s, 1 ≤ r → r < τ.H → 1 ≤ s → s < τ.W →
    τ.Y r (s - 1) - τ.Y r s = τ.lam r s * (τ.X (r - 1) s - τ.X r s)
  lγ : ∀ r s, 1 ≤ r → r < τ.H → 1 ≤ s → s < τ.W →
    τ.X (r - 1) s - τ.X r s ≤ γ ∧ τ.lam r s * (τ.X (r - 1) s - τ.X r s) ≤ γ
  lam_pos : ∀ r s, 1 ≤ r → r < τ.H → 1 ≤ s → s < τ.W → 0 < τ.lam r s
  lam_le : ∀ r s, 1 ≤ r → r < τ.H → 1 ≤ s → s < τ.W → τ.lam r s ≤ 100
  lam_ne : ∀ r s, 1 ≤ r → r < τ.H → 1 ≤ s → s < τ.W → τ.lam r s ≠ 1 / 5 ∧ τ.lam r s ≠ 1 / 7
  lam_first : ∀ r s r' s', 1 ≤ r → r < τ.H → 1 ≤ s → s < τ.W → 1 ≤ r' → r' < τ.H → 1 ≤ s' →
    s' < τ.W → (r = 1 ∨ s = 1) → (r, s) ≠ (r', s') → τ.lam r s ≠ τ.lam r' s'
  T0 : 0 < τ.T
  T_big : (3 + τ.W * τ.H + 2 * τ.nA + τ.nT : ℝ) * τ.H < τ.T
  ar_ge : ∀ i, 1 ≤ τ.ar i
  ar_le : ∀ i, τ.ar i + 2 ≤ τ.H
  ar_sep : ∀ i i', i ≠ i' → τ.ar i + 2 ≤ τ.ar i' ∨ τ.ar i' + 2 ≤ τ.ar i
  aL_pos : ∀ i, 0 < τ.aL i
  aR_pos : ∀ i, 0 < τ.aR i
  aL_le : ∀ i, τ.aL i ≤ 1 / 1000
  aR_le : ∀ i, τ.aR i ≤ 1 / 1000
  aL_inj : Function.Injective τ.aL
  aR_inj : Function.Injective τ.aR
  aLR : ∀ i i', τ.aL i ≠ τ.aR i'
  tc_ge : ∀ j, 1 ≤ τ.tc j
  tc_lt : ∀ j, τ.tc j < τ.W
  tc_sep : ∀ j j', j ≠ j' → τ.tc j + 2 ≤ τ.tc j' ∨ τ.tc j' + 2 ≤ τ.tc j
  g_gt : ∀ j, 1 < τ.g j
  g_lt : ∀ j, τ.g j < 6 / 5
  g_inj : Function.Injective τ.g
  g_lam : ∀ j r s, 1 ≤ r → r < τ.H → 1 ≤ s → s < τ.W → τ.g j ≠ τ.lam r s
  /-- The subset property of the seams (`Cham.Seams`): cells whose widths (heights) add up to the
  width (height) of the grid form one row (column). -/
  subset : ∀ c (S : Finset (Cell τ.D)), ∑ k ∈ S, (τ.hi k c - τ.lo k c) = τ.D c →
    ∃ m, S = Finset.univ.filter (fun k : Cell τ.D => k c.rev = m)

variable {τ} {β γ : ℝ}

/-! ## Membership -/

theorem hSet_append (L L' : RRep) : HSet (L ++ L') = HSet L ∩ HSet L' := by
  ext y
  simp only [HSet, List.mem_append, mem_setOf_eq, mem_inter_iff]
  exact ⟨fun h => ⟨fun q hq => h q (Or.inl hq), fun q hq => h q (Or.inr hq)⟩,
    fun h q hq => hq.elim (h.1 q) (h.2 q)⟩

theorem forall_mem_ite {c : Prop} [Decidable c] {a : P × ℝ} {p : P × ℝ → Prop} :
    (∀ q ∈ (if c then [a] else []), p q) ↔ (c → p a) := by
  split_ifs with h <;> simp [h]

theorem mem_full {s r : ℕ} {y : P} : y ∈ HSet (τ.full s r) ↔
    τ.X r s ≤ y 0 ∧ y 0 ≤ τ.X r (s + 1) ∧ τ.Y r s ≤ y 1 ∧ y 1 ≤ τ.Y (r + 1) s ∧
    (1 ≤ r → 1 ≤ s → τ.lam r s * τ.X r s + τ.Y r (s - 1) ≤ τ.lam r s * y 0 + y 1) ∧
    (r + 1 < τ.H → s + 1 < τ.W →
      τ.lam (r + 1) (s + 1) * y 0 + y 1 ≤
        τ.lam (r + 1) (s + 1) * τ.X (r + 1) (s + 1) + τ.Y (r + 1) s) := by
  simp only [HSet, full, mem_setOf_eq, List.forall_mem_append, List.forall_mem_cons,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_mem_ite, BL, TR, dot_vec]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith, fun a b => ?_, fun a b => ?_⟩
    · have := h5 ⟨a, b⟩; linarith
    · have := h6 ⟨a, b⟩; linarith
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, fun ⟨a, b⟩ => ?_,
      fun ⟨a, b⟩ => ?_⟩
    · have := h5 a b; linarith
    · have := h6 a b; linarith

theorem mem_cell {s r : ℕ} {y : P} :
    y ∈ HSet (τ.cell s r) ↔ y ∈ HSet (τ.full s r) ∧ y ∈ HSet (τ.extra s r) := by
  rw [cell, hSet_append]; rfl

theorem mem_extra_iff {s r : ℕ} {q : P × ℝ} : q ∈ τ.extra s r ↔
    (∃ i, (s = 0 ∧ τ.ar i = r + 1 ∧ q = τ.cutLlo i) ∨ (s = 0 ∧ τ.ar i = r ∧ q = τ.cutLup i) ∨
      (s + 1 = τ.W ∧ τ.ar i = r + 1 ∧ q = τ.cutRlo i) ∨
      (s + 1 = τ.W ∧ τ.ar i = r ∧ q = τ.cutRup i)) ∨
    (∃ j, (r + 1 = τ.H ∧ τ.tc j = s + 1 ∧ q = τ.cutTl j) ∨
      (r + 1 = τ.H ∧ τ.tc j = s ∧ q = τ.cutTr j)) := by
  simp only [extra, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_ite_nil_right, List.mem_singleton, and_assoc]

theorem mem_ancL {i : Fin τ.nA} {y : P} : y ∈ HSet (τ.ancL i) ↔
    0 ≤ y 0 ∧ y 0 - τ.aL i * y 1 ≤ -(τ.aL i * (τ.Y (τ.ar i) 0 - 1 / 5)) ∧
      y 0 + τ.aL i * y 1 ≤ τ.aL i * (τ.Y (τ.ar i) 0 + 1 / 5) := by
  simp only [HSet, ancL, mem_setOf_eq, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, dot_vec]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩

theorem mem_ancR {i : Fin τ.nA} {y : P} : y ∈ HSet (τ.ancR i) ↔
    y 0 ≤ τ.W ∧ -y 0 - τ.aR i * y 1 ≤ -τ.W - τ.aR i * (τ.Y (τ.ar i) (τ.W - 1) - 1 / 5) ∧
      -y 0 + τ.aR i * y 1 ≤ -τ.W + τ.aR i * (τ.Y (τ.ar i) (τ.W - 1) + 1 / 5) := by
  simp only [HSet, ancR, mem_setOf_eq, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, dot_vec]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩

theorem mem_top {j : Fin τ.nT} {y : P} : y ∈ HSet (τ.top j) ↔
    y 1 ≤ τ.H ∧ τ.g j * τ.X (τ.H - 1) (τ.tc j) + τ.H - 1 / 5 ≤ τ.g j * y 0 + y 1 ∧
      τ.g j * y 0 - y 1 ≤ τ.g j * τ.X (τ.H - 1) (τ.tc j) - τ.H + 1 / 5 := by
  simp only [HSet, top, mem_setOf_eq, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, dot_vec]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩

/-! ## Order of the seams -/

namespace OK

variable (h : τ.OK β γ)
include h

theorem β_lt : β < 1 / 100 := by linarith [h.βγ, h.γ0]

theorem γ_lt : γ < 1 / 100 := by linarith [h.βγ, h.β0]

theorem X_lt {r s s' : ℕ} (hss : s < s') (hs' : s' ≤ τ.W) : τ.X r s + 1 - 3 * β ≤ τ.X r s' := by
  have h1 := abs_le.1 (h.nearX r s (by omega))
  have h2 := abs_le.1 (h.nearX r s' hs')
  have : (s : ℝ) + 1 ≤ s' := by exact_mod_cast hss
  linarith [h.β0]

theorem X_le {r s s' : ℕ} (hss : s ≤ s') (hs' : s' ≤ τ.W) : τ.X r s ≤ τ.X r s' := by
  rcases hss.lt_or_eq with hss | rfl
  · linarith [h.X_lt (r := r) hss hs', h.β_lt]
  · exact le_rfl

theorem Y_lt {r r' s : ℕ} (hrr : r < r') (hr' : r' ≤ τ.H) : τ.Y r s + 1 - 3 * β ≤ τ.Y r' s := by
  have h1 := abs_le.1 (h.nearY r s (by omega))
  have h2 := abs_le.1 (h.nearY r' s hr')
  have : (r : ℝ) + 1 ≤ r' := by exact_mod_cast hrr
  linarith [h.β0]

theorem Y_le {r r' s : ℕ} (hrr : r ≤ r') (hr' : r' ≤ τ.H) : τ.Y r s ≤ τ.Y r' s := by
  rcases hrr.lt_or_eq with hrr | rfl
  · linarith [h.Y_lt (s := s) hrr hr', h.β_lt]
  · exact le_rfl

theorem X_nonneg {r s : ℕ} (hs : s ≤ τ.W) : 0 ≤ τ.X r s := by
  rw [← h.X0 r]; exact h.X_le (Nat.zero_le _) hs

theorem X_leW {r s : ℕ} (hs : s ≤ τ.W) : τ.X r s ≤ τ.W := by
  rw [← h.XW r]; exact h.X_le hs le_rfl

theorem Y_nonneg {r s : ℕ} (hr : r ≤ τ.H) : 0 ≤ τ.Y r s := by
  rw [← h.Y0 s]; exact h.Y_le (Nat.zero_le _) hr

theorem Y_leH {r s : ℕ} (hr : r ≤ τ.H) : τ.Y r s ≤ τ.H := by
  rw [← h.YH s]; exact h.Y_le hr le_rfl

/-- Consecutive rows: the seam of the upper row is to the left. -/
theorem X_succ_le (r s : ℕ) (hr : r + 1 < τ.H) (hs : s ≤ τ.W) : τ.X (r + 1) s ≤ τ.X r s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · rw [h.X0, h.X0]
  rcases hs.lt_or_eq with hs | rfl
  · have := h.stag (r + 1) s (by omega) hr hs0 hs
    simp only [Nat.add_sub_cancel] at this
    linarith
  · rw [h.XW, h.XW]

end OK

end Tmpl

end

end Hull.Cham
