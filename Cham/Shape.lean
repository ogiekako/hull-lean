import Cham.Poly

/-!
# Slotted polygons from vertex lists

A polygon of the reduction is written as a list of vertices, each with the direction class of the
edge leaving it. The conditions of `Slotted` become a chain of sign conditions along the list,
which unfold by `simp` for explicit lists. The half-plane rows of the edges are the rows of
consecutive pairs.
-/

namespace Hull.Cham

open Set

noncomputable section

variable {α : Type*} (f : α → P)

/-- Edge classes along a vertex list, the last edge closing at `first`. -/
def EdgesOK (first : P) : List (α × ℕ) → Prop
  | [] => True
  | [a] => Slot a.2 (first - f a.1)
  | a :: b :: l => Slot a.2 (f b.1 - f a.1) ∧ EdgesOK first (b :: l)

/-- Classes increase by one to three along the list and around its end. -/
def SlotsOK (s0 : ℕ) : List (α × ℕ) → Prop
  | [] => True
  | [a] => s0 + 8 ≤ a.2 + 3
  | a :: b :: l => a.2 < b.2 ∧ b.2 ≤ a.2 + 3 ∧ SlotsOK s0 (b :: l)

/-- The row of the segment from `a` to `b`, with the polygon on its left. -/
def segRow (a b : P) : P × ℝ := (![b 1 - a 1, -(b 0 - a 0)], ![b 1 - a 1, -(b 0 - a 0)] ⬝ᵥ a)

/-- The rows of the consecutive pairs, closing at `first`. -/
def ListRows (first : P) : List (α × ℕ) → RRep
  | [] => []
  | [a] => [segRow (f a.1) first]
  | a :: b :: l => segRow (f a.1) (f b.1) :: ListRows first (b :: l)

variable {f}

theorem edgesOK_idx {first : P} :
    ∀ (L : List (α × ℕ)), EdgesOK f first L →
      ∀ i (h : i + 1 < L.length), Slot L[i].2 (f L[i + 1].1 - f L[i].1)
  | [], _, i, h => by simp at h
  | [a], _, i, h => by simp at h
  | a :: b :: l, hL, i, h => by
    obtain ⟨h1, h2⟩ := hL
    rcases i with _ | i
    · exact h1
    · exact edgesOK_idx (b :: l) h2 i (by simp at h ⊢; omega)

theorem edgesOK_last {first : P} :
    ∀ (L : List (α × ℕ)) (hne : L ≠ []), EdgesOK f first L →
      Slot (L.getLast hne).2 (first - f (L.getLast hne).1)
  | [], hne, _ => absurd rfl hne
  | [a], _, hL => hL
  | a :: b :: l, _, hL => by
    rw [List.getLast_cons (List.cons_ne_nil _ _)]
    exact edgesOK_last (b :: l) (List.cons_ne_nil _ _) hL.2

theorem slotsOK_idx {s0 : ℕ} :
    ∀ (L : List (α × ℕ)), SlotsOK s0 L →
      ∀ i (h : i + 1 < L.length), L[i].2 < L[i + 1].2 ∧ L[i + 1].2 ≤ L[i].2 + 3
  | [], _, i, h => by simp at h
  | [a], _, i, h => by simp at h
  | a :: b :: l, hL, i, h => by
    obtain ⟨h1, h2, h3⟩ := hL
    rcases i with _ | i
    · exact ⟨h1, h2⟩
    · exact slotsOK_idx (b :: l) h3 i (by simp at h ⊢; omega)

theorem slotsOK_last {s0 : ℕ} :
    ∀ (L : List (α × ℕ)) (hne : L ≠ []), SlotsOK s0 L → s0 + 8 ≤ (L.getLast hne).2 + 3
  | [], hne, _ => absurd rfl hne
  | [a], _, hL => hL
  | a :: b :: l, _, hL => by
    rw [List.getLast_cons (List.cons_ne_nil _ _)]
    exact slotsOK_last (b :: l) (List.cons_ne_nil _ _) hL.2.2

theorem slotsOK_mono {s0 : ℕ} {L : List (α × ℕ)} (hL : SlotsOK s0 L) :
    ∀ i j (hj : j < L.length) (hij : i < j), (L[i]'(by omega)).2 < L[j].2 := by
  intro i j hj hij
  induction j with
  | zero => omega
  | succ j ih =>
    have h1 := (slotsOK_idx L hL j hj).1
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | h
    · exact (ih (by omega) h).trans h1
    · subst h; exact h1

/-- The vertex function of a list of length `m + 3`. -/
def lv (f : α → P) (d : α) (L : List (α × ℕ)) (m : ℕ) : ZMod (m + 3) → P :=
  fun i => f (L.getD i.val (d, 0)).1

/-- The class function of a list. -/
def ls (d : α) (L : List (α × ℕ)) (m : ℕ) : ZMod (m + 3) → ℕ :=
  fun i => (L.getD i.val (d, 0)).2

theorem zmod_val_lt {m : ℕ} (i : ZMod (m + 3)) : i.val < m + 3 := ZMod.val_lt i

theorem val_succ {m : ℕ} (i : ZMod (m + 3)) :
    (i + 1).val = if i.val + 1 < m + 3 then i.val + 1 else 0 := by
  haveI : Fact (1 < m + 3) := ⟨by omega⟩
  rw [ZMod.val_add, ZMod.val_one]
  have := zmod_val_lt i
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i.val + 1 = m + 3 := by omega
    rw [this, Nat.mod_self]

theorem getD_eq {L : List (α × ℕ)} {i : ℕ} (h : i < L.length) (d : α × ℕ) :
    L.getD i d = L[i] := by
  rw [List.getD_eq_getElem]

/-- **A list with chained classes is slotted.** -/
theorem slotted_of_list (d : α) {m : ℕ} (L : List (α × ℕ)) (hL : L.length = m + 3)
    (he : EdgesOK f (f (L.headD (d, 0)).1) L) (hs : SlotsOK (L.headD (d, 0)).2 L) :
    Slotted (lv f d L m) (ls d L m) := by
  have hne : L ≠ [] := by intro h; rw [h] at hL; simp at hL
  have h0 : 0 < L.length := by omega
  have hhead : L.headD (d, 0) = L[0] := by
    cases L with
    | nil => exact absurd rfl hne
    | cons a l => rfl
  have hlast : L.getLast hne = L[m + 2]'(by omega) := by
    rw [List.getLast_eq_getElem]; congr 1; omega
  -- edges and classes by index
  have hedge : ∀ i : ZMod (m + 3), Slot (ls d L m i) (edge (lv f d L m) i) := by
    intro i
    have hi := zmod_val_lt i
    simp only [edge, lv, ls]
    rw [val_succ]
    split_ifs with h
    · rw [getD_eq (by omega), getD_eq (by omega)]
      exact edgesOK_idx L he i.val (by omega)
    · have hi2 : i.val = m + 2 := by omega
      rw [getD_eq (by omega), getD_eq (by omega)]
      have := edgesOK_last L hne he
      rw [hlast, hhead] at this
      simp only [hi2]
      exact this
  refine ⟨hedge, fun i j hij => ?_, fun i => ?_⟩
  · simp only [ls]
    rw [getD_eq (by have := zmod_val_lt i; omega), getD_eq (by have := zmod_val_lt j; omega)]
    exact slotsOK_mono hs i.val j.val (by have := zmod_val_lt j; omega) hij
  · have hp := hedge i
    have hq := hedge (i + 1)
    have hi := zmod_val_lt i
    have hlt := slot_lt hp
    have hlt' := slot_lt hq
    have key : (ls d L m (i + 1) + 8 - ls d L m i) % 8 ∈ ({1, 2, 3} : Finset ℕ) := by
      simp only [ls] at hlt hlt' ⊢
      by_cases h : i.val + 1 < m + 3
      · have e : (i + 1).val = i.val + 1 := by rw [val_succ, if_pos h]
        rw [e] at hlt' ⊢
        simp only [getD_eq (show i.val < L.length by omega),
          getD_eq (show i.val + 1 < L.length by omega)] at hlt hlt' ⊢
        obtain ⟨a, b⟩ := slotsOK_idx L hs i.val (by omega)
        have : (L[i.val + 1].2 + 8 - L[i.val].2) % 8 = L[i.val + 1].2 - L[i.val].2 := by omega
        rw [this]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      · have hi2 : i.val = m + 2 := by omega
        have e : (i + 1).val = 0 := by rw [val_succ, if_neg h]
        rw [e] at hlt' ⊢
        rw [hi2] at hlt ⊢
        simp only [getD_eq (show m + 2 < L.length by omega),
          getD_eq (show 0 < L.length by omega)] at hlt hlt' ⊢
        have := slotsOK_last L hne hs
        rw [hlast, hhead] at this
        have : (L[0].2 + 8 - L[m + 2].2) % 8 = L[0].2 + 8 - L[m + 2].2 := by omega
        rw [this]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
    exact (det2_sign hp hq).1 key

theorem edgeRow_lv (d : α) {m : ℕ} (L : List (α × ℕ)) (i : ZMod (m + 3)) :
    edgeRow (lv f d L m) i = segRow (lv f d L m i) (lv f d L m (i + 1)) := rfl

theorem mem_listRows {first : P} :
    ∀ (L : List (α × ℕ)) (q : P × ℝ), q ∈ ListRows f first L ↔
      ∃ i, ∃ h : i < L.length,
        q = segRow (f L[i].1) (if h' : i + 1 < L.length then f L[i + 1].1 else first)
  | [], q => by simp [ListRows]
  | [a], q => by simp [ListRows]
  | a :: b :: l, q => by
    simp only [ListRows, List.mem_cons]
    rw [mem_listRows (b :: l) q]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by simp, by simp⟩
      · exact ⟨i + 1, by simp at hi ⊢; omega, by simp⟩
    · rintro ⟨i, hi, rfl⟩
      rcases i with _ | i
      · left; simp
      · right; exact ⟨i, by simp at hi ⊢; omega, by simp⟩

/-- **The edge rows of a list are the rows of its consecutive pairs.** -/
theorem mem_edgeRows_lv (d : α) {m : ℕ} (L : List (α × ℕ)) (hL : L.length = m + 3) (q : P × ℝ) :
    q ∈ edgeRows (lv f d L m) ↔ q ∈ ListRows f (f (L.headD (d, 0)).1) L := by
  have hne : L ≠ [] := by intro h; rw [h] at hL; simp at hL
  have hhead : L.headD (d, 0) = L[0]'(by omega) := by
    cases L with
    | nil => exact absurd rfl hne
    | cons a l => rfl
  rw [mem_edgeRows, mem_listRows]
  constructor
  · rintro ⟨i, rfl⟩
    have hi := zmod_val_lt i
    refine ⟨i.val, by omega, ?_⟩
    rw [edgeRow_lv]
    simp only [lv]
    rw [val_succ, getD_eq (by omega)]
    split_ifs with h h'
    · rw [getD_eq (by omega)]
    · omega
    · omega
    · rw [getD_eq (by omega), hhead]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(i : ZMod (m + 3)), ?_⟩
    have hv : ((i : ZMod (m + 3))).val = i := ZMod.val_cast_of_lt (by omega)
    rw [edgeRow_lv]
    simp only [lv]
    rw [val_succ, hv, getD_eq (by omega)]
    split_ifs with h h'
    · rw [getD_eq (by omega)]
    · omega
    · omega
    · rw [getD_eq (by omega), hhead]

theorem hSet_lv (d : α) {m : ℕ} (L : List (α × ℕ)) (hL : L.length = m + 3) :
    HSet (edgeRows (lv f d L m)) = HSet (ListRows f (f (L.headD (d, 0)).1) L) := by
  ext x
  simp only [HSet, mem_setOf_eq]
  constructor
  · intro h q hq; exact h q ((mem_edgeRows_lv d L hL q).2 hq)
  · intro h q hq; exact h q ((mem_edgeRows_lv d L hL q).1 hq)

theorem range_lv (d : α) {m : ℕ} (L : List (α × ℕ)) (hL : L.length = m + 3) :
    range (lv f d L m) = {x | ∃ a ∈ L, x = f a.1} := by
  ext x
  simp only [mem_range, mem_setOf_eq, lv]
  constructor
  · rintro ⟨i, rfl⟩
    have hi := zmod_val_lt i
    rw [getD_eq (by omega)]
    exact ⟨_, List.getElem_mem _, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    refine ⟨(i : ZMod (m + 3)), ?_⟩
    have hv : ((i : ZMod (m + 3))).val = i := ZMod.val_cast_of_lt (by omega)
    rw [hv, getD_eq hi]

/-- **The region of a slotted list** is the convex hull of its vertices and is cut out by the rows
of its consecutive pairs. -/
theorem hull_lv (d : α) {m : ℕ} (L : List (α × ℕ)) (hL : L.length = m + 3)
    (he : EdgesOK f (f (L.headD (d, 0)).1) L) (hs : SlotsOK (L.headD (d, 0)).2 L) :
    HSet (ListRows f (f (L.headD (d, 0)).1) L) = convexHull ℝ {x | ∃ a ∈ L, x = f a.1} := by
  rw [← hSet_lv d L hL, (slotted_of_list d L hL he hs).hSet_eq, range_lv d L hL]

end

end Hull.Cham
