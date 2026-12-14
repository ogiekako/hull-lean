import Cham.Contact
import Quad

/-!
# Convex polygons from edge directions

A cyclic list of vertices whose edge directions run once through the eight direction classes
(the four open quadrants and the four half-axes), in order, and turn left at every vertex, is a
strictly convex polygon: every vertex off an edge lies strictly inside the line of that edge.
All pieces of the area reduction are of this kind (cells with cut corners, anchors, top pieces,
base and walls), so their convexity reduces to sign conditions on the coordinates of their edges.

The vertex not on an edge `i` even has slack at least the smaller of the two turns at the ends of
the edge (`slack_of_slots`).
-/

namespace Hull.Cham

open Set

noncomputable section

/-- The determinant of two vectors. -/
def det2 (a b : P) : ℝ := a 0 * b 1 - a 1 * b 0

theorem det2_sub_right (a b c : P) : det2 a (b - c) = det2 a b - det2 a c := by
  simp only [det2, Pi.sub_apply]; ring

theorem det2_add_right (a b c : P) : det2 a (b + c) = det2 a b + det2 a c := by
  simp only [det2, Pi.add_apply]; ring

theorem det2_self (a : P) : det2 a a = 0 := by
  simp only [det2]; ring

theorem det2_neg_comm (a b : P) : det2 b a = -det2 a b := by
  simp only [det2]; ring

/-- The eight direction classes, counterclockwise from the fourth quadrant. -/
def Slot : ℕ → P → Prop
  | 0, d => 0 < d 0 ∧ d 1 < 0
  | 1, d => 0 < d 0 ∧ d 1 = 0
  | 2, d => 0 < d 0 ∧ 0 < d 1
  | 3, d => d 0 = 0 ∧ 0 < d 1
  | 4, d => d 0 < 0 ∧ 0 < d 1
  | 5, d => d 0 < 0 ∧ d 1 = 0
  | 6, d => d 0 < 0 ∧ d 1 < 0
  | 7, d => d 0 = 0 ∧ d 1 < 0
  | _, _ => False

theorem slot_lt {p : ℕ} {d : P} (h : Slot p d) : p < 8 := by
  match p, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => omega

set_option maxHeartbeats 1000000 in
/-- Signs of determinants of two classes a quarter to three quarters of a turn apart. -/
theorem det2_sign {p q : ℕ} {a b : P} (ha : Slot p a) (hb : Slot q b) :
    ((q + 8 - p) % 8 ∈ ({1, 2, 3} : Finset ℕ) → 0 < det2 a b) ∧
    ((q + 8 - p) % 8 ∈ ({5, 6, 7} : Finset ℕ) → det2 a b < 0) := by
  have hp := slot_lt ha
  have hq := slot_lt hb
  unfold det2
  interval_cases p <;> interval_cases q <;> simp only [Slot] at ha hb <;>
    obtain ⟨a1, a2⟩ := ha <;> obtain ⟨b1, b2⟩ := hb <;> norm_num <;>
    (try rw [a1]) <;> (try rw [a2]) <;> (try rw [b1]) <;> (try rw [b2]) <;> (try simp only [mul_zero, zero_mul]) <;>
    nlinarith

/-! ## Strict convexity -/

section Convexity

variable {m : ℕ} (v : ZMod (m + 3) → P)

/-- The edge from vertex `i` to vertex `i + 1`. -/
def edge (i : ZMod (m + 3)) : P := v (i + 1) - v i

/-- Edge directions in strictly increasing classes along the vertex order, turning left. -/
structure Slotted (s : ZMod (m + 3) → ℕ) : Prop where
  slot : ∀ i, Slot (s i) (edge v i)
  mono : ∀ i j : ZMod (m + 3), i.val < j.val → s i < s j
  turn : ∀ i, 0 < det2 (edge v i) (edge v (i + 1))

variable {v}

theorem val_add_one_add (i : ZMod (m + 3)) (k : ℕ) :
    (i + 1 + (k : ZMod (m + 3))).val = (i.val + 1 + k) % (m + 3) := by
  haveI : Fact (1 < m + 3) := ⟨by omega⟩
  rw [ZMod.val_add, ZMod.val_add, ZMod.val_one, ZMod.val_natCast, Nat.add_mod (i.val + 1) k]

/-- **Slack of a vertex off an edge.** -/
theorem Slotted.slack {s : ZMod (m + 3) → ℕ} (h : Slotted v s) (i j : ZMod (m + 3)) (hj : j ≠ i)
    (hj1 : j ≠ i + 1) :
    min (det2 (edge v i) (edge v (i + 1))) (det2 (edge v (i - 1)) (edge v i)) ≤
      det2 (edge v i) (v j - v i) := by
  set e := edge v i with he
  set F : ℕ → ℝ := fun k => det2 e (v (i + 1 + (k : ZMod (m + 3))) - v (i + 1)) with hFdef
  set t : ℕ → ℝ := fun k => det2 e (edge v (i + 1 + (k : ZMod (m + 3)))) with htdef
  have hFs : ∀ k, F (k + 1) = F k + t k := by
    intro k
    simp only [hFdef, htdef, edge]
    rw [← det2_add_right]
    congr 1
    push_cast
    rw [show i + 1 + ((k : ZMod (m + 3)) + 1) = i + 1 + (k : ZMod (m + 3)) + 1 by ring]
    abel
  have hcastM1 : (((m + 3) - 1 : ℕ) : ZMod (m + 3)) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
  have hcastM2 : (((m + 3) - 2 : ℕ) : ZMod (m + 3)) = -2 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_ofNat]
  have hFM : F ((m + 3) - 1) = 0 := by
    simp only [hFdef]
    rw [hcastM1, show i + 1 + -1 = i by ring, show v i - v (i + 1) = -e by simp [he, edge],
      show -e = (-1 : ℝ) • e by simp]
    simp only [det2, Pi.smul_apply, smul_eq_mul]; ring
  have ht0 : t 0 = det2 (edge v i) (edge v (i + 1)) := by simp [htdef, he]
  have htM : t ((m + 3) - 2) = -det2 (edge v (i - 1)) (edge v i) := by
    simp only [htdef]
    rw [hcastM2, show i + 1 + -2 = i - 1 by ring, det2_neg_comm]
  have hturn0 := h.turn i
  have hturn1 : 0 < det2 (edge v (i - 1)) (edge v i) := by
    have := h.turn (i - 1); rwa [sub_add_cancel] at this
  -- classes of the edges after `i`, unwrapped
  have hsi := slot_lt (h.slot i)
  set cd : ℕ → ℕ := fun k => (s (i + 1 + (k : ZMod (m + 3))) + 8 - s i) % 8 with hcd
  have hival := ZMod.val_lt i
  have hcd_spec : ∀ k, k ≤ (m + 3) - 2 →
      cd k = (if i.val + 1 + k < (m + 3) then s (i + 1 + (k : ZMod (m + 3))) else
        s (i + 1 + (k : ZMod (m + 3))) + 8) - s i ∧ 1 ≤ cd k ∧ cd k ≤ 7 := by
    intro k hk
    have hv := val_add_one_add i k
    have hsj := slot_lt (h.slot (i + 1 + (k : ZMod (m + 3))))
    split_ifs with hw
    · have hlt : i.val < (i + 1 + (k : ZMod (m + 3))).val := by
        rw [hv, Nat.mod_eq_of_lt hw]; omega
      have := h.mono _ _ hlt
      simp only [hcd]
      refine ⟨?_, ?_, ?_⟩ <;> omega
    · have hlt : (i + 1 + (k : ZMod (m + 3))).val < i.val := by
        rw [hv, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have := h.mono _ _ hlt
      simp only [hcd]
      refine ⟨?_, ?_, ?_⟩ <;> omega
  have hcd_mono : ∀ k k', k < k' → k' ≤ (m + 3) - 2 → cd k < cd k' := by
    intro k k' hkk hk'
    obtain ⟨e1, c1, c1'⟩ := hcd_spec k (by omega)
    obtain ⟨e2, c2, c2'⟩ := hcd_spec k' hk'
    rw [e1] at c1 c1'
    rw [e2] at c2 c2'
    have hv1 := val_add_one_add i k
    have hv2 := val_add_one_add i k'
    have hs1 := slot_lt (h.slot (i + 1 + (k : ZMod (m + 3))))
    have hs2 := slot_lt (h.slot (i + 1 + (k' : ZMod (m + 3))))
    rw [e1, e2]
    by_cases w1 : i.val + 1 + k < m + 3 <;> by_cases w2 : i.val + 1 + k' < m + 3 <;>
      simp only [w1, w2, if_true, if_false] at c1 c1' c2 c2' ⊢
    · have := h.mono (i + 1 + (k : ZMod (m + 3))) (i + 1 + (k' : ZMod (m + 3))) (by
        rw [hv1, hv2, Nat.mod_eq_of_lt w1, Nat.mod_eq_of_lt w2]; omega)
      omega
    · omega
    · omega
    · have := h.mono (i + 1 + (k : ZMod (m + 3))) (i + 1 + (k' : ZMod (m + 3))) (by
        rw [hv1, hv2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
      omega
  have htsign : ∀ k, k ≤ (m + 3) - 2 → (cd k ≤ 3 → 0 < t k) ∧ (5 ≤ cd k → t k < 0) := by
    intro k hk
    obtain ⟨-, c1, c7⟩ := hcd_spec k hk
    obtain ⟨hpos, hneg⟩ := det2_sign (h.slot i) (h.slot (i + 1 + (k : ZMod (m + 3))))
    refine ⟨fun h3 => hpos ?_, fun h5 => hneg ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      change cd k = 1 ∨ cd k = 2 ∨ cd k = 3; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      change cd k = 5 ∨ cd k = 6 ∨ cd k = 7; omega
  -- the vertex `j` is `i + 1 + k`
  set k := (j - (i + 1)).val with hk
  have hjk : j = i + 1 + (k : ZMod (m + 3)) := by rw [hk, ZMod.natCast_zmod_val]; ring
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso; apply hj1; rw [hjk, h0]; simp
    · exact h0
  have hkM : k ≤ (m + 3) - 2 := by
    have : k < (m + 3) := ZMod.val_lt _
    by_contra hc
    apply hj
    have : k = (m + 3) - 1 := by omega
    rw [hjk, this, hcastM1]; ring
  have hgoal : det2 (edge v i) (v j - v i) = F k := by
    simp only [hFdef]
    rw [← hjk, show v j - v i = (v j - v (i + 1)) + e by simp [he, edge], det2_add_right, det2_self,
      add_zero]
  rw [hgoal]
  by_cases hA : ∀ l, l < k → cd l ≤ 3
  · -- increasing part
    have : ∀ k', 1 ≤ k' → k' ≤ k → t 0 ≤ F k' := by
      intro k' h1 h2
      induction k' with
      | zero => omega
      | succ k' ih =>
        rcases Nat.eq_zero_or_pos k' with h0 | h0
        · subst h0; rw [hFs, show F 0 = 0 by simp [hFdef, det2]]; simp
        · rw [hFs]
          have := (htsign k' (by omega)).1 (hA k' (by omega))
          linarith [ih h0 (by omega)]
    have := this k hk1 le_rfl
    rw [ht0] at this
    exact (min_le_left _ _).trans this
  · push Not at hA
    obtain ⟨l, hl, hl4⟩ := hA
    have hneg : ∀ k', k ≤ k' → k' ≤ (m + 3) - 2 → t k' < 0 := fun k' h1 h2 =>
      (htsign k' h2).2 (by have := hcd_mono l k' (by omega) h2; omega)
    have : ∀ d, d ≤ (m + 3) - 2 - k → -t ((m + 3) - 2) ≤ F ((m + 3) - 2 - d) := by
      intro d hd
      induction d with
      | zero =>
        have := hFs ((m + 3) - 2)
        rw [show (m + 3) - 2 + 1 = (m + 3) - 1 by omega, hFM] at this
        simp only [Nat.sub_zero]; linarith
      | succ d ih =>
        have := hFs ((m + 3) - 2 - (d + 1))
        rw [show (m + 3) - 2 - (d + 1) + 1 = (m + 3) - 2 - d by omega] at this
        have := hneg ((m + 3) - 2 - (d + 1)) (by omega) (by omega)
        linarith [ih (by omega)]
    have := this ((m + 3) - 2 - k) le_rfl
    rw [show (m + 3) - 2 - ((m + 3) - 2 - k) = k by omega, htM, neg_neg] at this
    exact (min_le_right _ _).trans this

theorem Slotted.strict {s : ZMod (m + 3) → ℕ} (h : Slotted v s) (i j : ZMod (m + 3)) (hj : j ≠ i)
    (hj1 : j ≠ i + 1) : 0 < det2 (edge v i) (v j - v i) :=
  lt_of_lt_of_le (lt_min (h.turn i) (by have := h.turn (i - 1); rwa [sub_add_cancel] at this))
    (h.slack i j hj hj1)

/-! ## The rows of the edges -/

/-- The row of edge `i`: its outward normal and the value on the edge. -/
def edgeRow (v : ZMod (m + 3) → P) (i : ZMod (m + 3)) : P × ℝ :=
  (![edge v i 1, -edge v i 0], ![edge v i 1, -edge v i 0] ⬝ᵥ v i)

/-- The rows of all edges. -/
def edgeRows (v : ZMod (m + 3) → P) : RRep := (List.finRange (m + 3)).map (edgeRow v)

theorem mem_edgeRows {q : P × ℝ} : q ∈ edgeRows v ↔ ∃ i, q = edgeRow v i := by
  simp only [edgeRows, List.mem_map]
  exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, List.mem_finRange _, hi.symm⟩⟩

theorem edgeRow_le_iff (i : ZMod (m + 3)) (x : P) :
    (edgeRow v i).1 ⬝ᵥ x ≤ (edgeRow v i).2 ↔ 0 ≤ det2 (edge v i) (x - v i) := by
  simp only [edgeRow, dot_two, det2, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply]
  constructor <;> intro h <;> nlinarith

theorem edgeRow_lt_iff (i : ZMod (m + 3)) (x : P) :
    (edgeRow v i).1 ⬝ᵥ x < (edgeRow v i).2 ↔ 0 < det2 (edge v i) (x - v i) := by
  simp only [edgeRow, dot_two, det2, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply]
  constructor <;> intro h <;> nlinarith

theorem edgeRow_eq_left (i : ZMod (m + 3)) : (edgeRow v i).1 ⬝ᵥ v i = (edgeRow v i).2 := rfl

theorem edgeRow_eq_right (i : ZMod (m + 3)) : (edgeRow v i).1 ⬝ᵥ v (i + 1) = (edgeRow v i).2 := by
  have : det2 (edge v i) (v (i + 1) - v i) = 0 := det2_self _
  simp only [edgeRow, dot_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [det2, edge, Pi.sub_apply] at this ⊢
  linarith

theorem Slotted.mem {s : ZMod (m + 3) → ℕ} (h : Slotted v s) (j : ZMod (m + 3)) :
    v j ∈ HSet (edgeRows v) := by
  intro q hq
  obtain ⟨i, rfl⟩ := mem_edgeRows.1 hq
  by_cases h1 : j = i
  · subst h1; exact (edgeRow_eq_left _).le
  by_cases h2 : j = i + 1
  · subst h2; exact (edgeRow_eq_right _).le
  exact ((edgeRow_lt_iff i _).2 (h.strict i j h1 h2)).le

theorem Slotted.lt {s : ZMod (m + 3) → ℕ} (h : Slotted v s) {i j : ZMod (m + 3)} (h1 : j ≠ i)
    (h2 : j ≠ i + 1) : (edgeRow v i).1 ⬝ᵥ v j < (edgeRow v i).2 :=
  (edgeRow_lt_iff i _).2 (h.strict i j h1 h2)

theorem stride (i : ZMod (m + 3)) : i + 1 ≠ i ∧ i + 1 ≠ i - 1 := by
  haveI : Fact (1 < m + 3) := ⟨by omega⟩
  constructor
  · intro e
    have : (1 : ZMod (m + 3)) = 0 := by linear_combination e
    exact one_ne_zero this
  · intro e
    have h2 : ((2 : ℕ) : ZMod (m + 3)) = 0 := by push_cast; linear_combination e
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := Nat.le_of_dvd (by norm_num) h2
    omega

/-- The smaller turn at the two ends of edge `k`. -/
def minTurn (v : ZMod (m + 3) → P) (k : ZMod (m + 3)) : ℝ :=
  min (det2 (edge v k) (edge v (k + 1))) (det2 (edge v (k - 1)) (edge v k))

theorem edgeRow_slack (k : ZMod (m + 3)) (x : P) :
    (edgeRow v k).2 - (edgeRow v k).1 ⬝ᵥ x = det2 (edge v k) (x - v k) := by
  simp only [edgeRow, dot_two, det2, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply]
  ring

/-- **Slack at the midpoint of an edge.** Every other edge row holds there with slack at least
half its smaller turn. -/
theorem Slotted.mid_slack {s : ZMod (m + 3) → ℕ} (h : Slotted v s) {i k : ZMod (m + 3)}
    (hki : k ≠ i) :
    (edgeRow v k).1 ⬝ᵥ ((1 / 2 : ℝ) • (v i + v (i + 1))) + minTurn v k / 2 ≤ (edgeRow v k).2 := by
  have e := edgeRow_slack (v := v) k ((1 / 2 : ℝ) • (v i + v (i + 1)))
  have hsplit : det2 (edge v k) ((1 / 2 : ℝ) • (v i + v (i + 1)) - v k) =
      (det2 (edge v k) (v i - v k) + det2 (edge v k) (v (i + 1) - v k)) / 2 := by
    simp only [det2, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have hnn : ∀ j, 0 ≤ det2 (edge v k) (v j - v k) := fun j =>
    (edgeRow_le_iff k _).1 (h.mem j _ (mem_edgeRows.2 ⟨k, rfl⟩))
  have hk2 : k + 1 + 1 ≠ k := by
    intro e2
    have := (stride (m := m) (k + 1)).2
    apply this
    rw [e2]; ring
  have key : minTurn v k ≤ det2 (edge v k) (v i - v k) ∨
      minTurn v k ≤ det2 (edge v k) (v (i + 1) - v k) := by
    by_cases h1 : i = k + 1
    · right
      subst h1
      exact h.slack k _ hk2 (by intro e3; exact (stride (m := m) (k + 1)).1 e3)
    · left; exact h.slack k i (Ne.symm hki) h1
  have h0 := hnn i
  have h1 := hnn (i + 1)
  rcases key with key | key <;> linarith

end Convexity

/-! ## Polygons in the plane of `ConnLean` -/

section Plane

open ConnLean Schoenflies Hull.Cuts

/-- Coordinates of a point of the Euclidean plane. -/
abbrev toP : Plane ≃L[ℝ] P := EuclideanSpace.equiv (Fin 2) ℝ

/-- A set of `P` as a set of the Euclidean plane. -/
def planeSet (S : Set P) : Set Plane := toP ⁻¹' S

theorem toP_symm_apply (x : P) (c : Fin 2) : toP.symm x c = x c := rfl

theorem toP_apply (x : Plane) (c : Fin 2) : toP x c = x c := rfl

variable {m : ℕ} {v : ZMod (m + 3) → P}

/-- **A slotted vertex list bounds its edge rows.** -/
theorem Slotted.border {s : ZMod (m + 3) → ℕ} (h : Slotted v s) :
    Border (fun i => toP.symm (v i)) (planeSet (HSet (edgeRows v))) := by
  refine ⟨stride, ?_, fun i => ?_, fun i => ?_⟩
  · exact (convex_hSet _).linear_preimage toP.toLinearMap
  · show toP (toP.symm (v i)) ∈ HSet (edgeRows v)
    rw [ContinuousLinearEquiv.apply_symm_apply]; exact h.mem i
  · set n := (edgeRow v i).1
    refine ⟨(n 0) • EuclideanSpace.proj 0 + (n 1) • EuclideanSpace.proj 1, (edgeRow v i).2,
      fun x hx => ?_, ?_, ?_, fun j h1 h2 => ?_⟩
    · have := hx _ (mem_edgeRows.2 ⟨i, rfl⟩)
      rw [dot_two] at this
      simpa [toP_apply, mul_comm] using this
    · have := edgeRow_eq_left (v := v) i
      rw [dot_two] at this
      simpa [toP_symm_apply, mul_comm] using this
    · have := edgeRow_eq_right (v := v) i
      rw [dot_two] at this
      simpa [toP_symm_apply, mul_comm] using this
    · have := h.lt h1 h2
      rw [dot_two] at this
      simpa [toP_symm_apply, mul_comm] using this

/-- The polygon of a slotted vertex list. -/
def Slotted.simple {s : ZMod (m + 3) → ℕ} (h : Slotted v s) : SimplePolygon := ⟨m, h.border.poly⟩

theorem Slotted.region {s : ZMod (m + 3) → ℕ} (h : Slotted v s) :
    h.simple.polyRegion = planeSet (HSet (edgeRows v)) := by
  apply region_of_boundary h.simple h.border.convex
  · rintro _ ⟨i, rfl⟩; exact h.border.mem i
  · show Disjoint _ h.border.poly.carrier
    rw [ClosedPolygon.carrier, disjoint_iUnion_right]
    exact h.border.avoids

/-- **A slotted polygon is the convex hull of its vertices.** -/
theorem Slotted.hSet_eq {s : ZMod (m + 3) → ℕ} (h : Slotted v s) :
    HSet (edgeRows v) = convexHull ℝ (range v) := by
  apply Subset.antisymm
  · intro x hx
    have hx' : toP.symm x ∈ h.simple.polyRegion := by
      rw [h.region]; show toP (toP.symm x) ∈ HSet (edgeRows v); rwa [ContinuousLinearEquiv.apply_symm_apply]
    have := polyRegion_subset_convexHull_vertices h.simple hx'
    have himg := (toP.toLinearMap.image_convexHull h.simple.vertices).symm ▸
      Set.mem_image_of_mem toP this
    rw [ContinuousLinearEquiv.apply_symm_apply] at himg
    convert himg using 2
    ext y
    simp only [SimplePolygon.vertices, mem_range, mem_image]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, by
        show toP (h.border.poly.vertex i) = v i
        exact ContinuousLinearEquiv.apply_symm_apply toP (v i)⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (ContinuousLinearEquiv.apply_symm_apply toP (v i)).symm⟩
  · exact convexHull_min (fun _ ⟨i, hi⟩ => hi ▸ h.mem i) (convex_hSet _)

/-- The rational polygon of a slotted list of rational vertices. -/
def ratPoly (q : ZMod (m + 3) → ℚ × ℚ) {s : ZMod (m + 3) → ℕ}
    (h : Slotted (fun i => ![((q i).1 : ℝ), ((q i).2 : ℝ)]) s) : RatSimplePolygon :=
  ⟨m, q, h.border.poly, fun _ => rfl⟩

theorem ratPoly_region (q : ZMod (m + 3) → ℚ × ℚ) {s : ZMod (m + 3) → ℕ}
    (h : Slotted (fun i => ![((q i).1 : ℝ), ((q i).2 : ℝ)]) s) :
    (ratPoly q h).region = planeSet (HSet (edgeRows fun i => ![((q i).1 : ℝ), ((q i).2 : ℝ)])) := by
  have e : (ratPoly q h).poly = h.border.poly := (ratPoly q h).poly_eq _ (fun _ => rfl)
  show (⟨m, (ratPoly q h).poly⟩ : SimplePolygon).polyRegion = _
  rw [e]
  exact h.region

end Plane

end

end Hull.Cham
