import Per.RigAnc
import Per.RigErr

/-!
# Notches of the template cells

A full cell `full k` minus the cell `cell k` consists of the parts violating the extra rows
(`viol`). For a cut, the two notches of the left triangle (in the cells `cc - 1` and `cc - 2` of
the top row) and those of the right triangle (in the cells `cc` and `cc + 1`) make up the
triangle, up to three lines (`triL_decomp`, `triR_decomp`). These are the template facts behind
gluing the triangles back into their cells in the `L¹` count.
-/

namespace Hull.Per

open Hull.Cham MeasureTheory Set Matrix

noncomputable section

theorem ind_one {A : Set P} {y : P} (h : y ∈ A) : ind A y = 1 := indicator_of_mem h _

theorem ind_zero {A : Set P} {y : P} (h : y ∉ A) : ind A y = 0 := indicator_of_notMem h _

theorem ind_nonneg' (A : Set P) (y : P) : 0 ≤ ind A y :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) y

/-- The points of `X` strictly violating the row `q`. -/
def viol (X : Set P) (q : P × ℝ) : Set P := X ∩ {x | q.2 < q.1 ⬝ᵥ x}

namespace PT

variable {π : PT} {β gm δ : ℝ}

/-- The full cell as a set. -/
abbrev fullS (π : PT) (k : Cell π.g.D) : Set P := HSet (π.g.full (k 0) (k 1))

theorem dL_le (hG : GridOK π.g β) (hK : π.CutOK gm δ) (c : Fin π.nC) :
    0 < π.dL c ∧ π.dL c ≤ 1 / 2 := by
  have hgap := π.XT_gap hG (s := π.cc c) (by have := hK.cc2 c; omega)
    (by have := hK.ccW c; omega)
  have hβ := hG.β_lt; have hβ0 := hG.β0
  obtain ⟨g0, g1⟩ := hK.gL c
  have := hK.δ0; have := hK.δg
  show 0 < π.gL c * (π.XT (π.cc c) - π.XT (π.cc c - 1)) ∧
    π.gL c * (π.XT (π.cc c) - π.XT (π.cc c - 1)) ≤ 1 / 2
  constructor
  · apply mul_pos (by linarith); linarith [hgap.1]
  · nlinarith [hgap.2]

theorem dR_le (hG : GridOK π.g β) (hK : π.CutOK gm δ) (c : Fin π.nC) :
    0 < π.dR c ∧ π.dR c ≤ 1 / 2 := by
  have hgap := π.XT_gap hG (s := π.cc c + 1) (by omega) (by have := hK.ccW c; omega)
  simp only [Nat.add_sub_cancel] at hgap
  have hβ := hG.β_lt; have hβ0 := hG.β0
  obtain ⟨g0, g1⟩ := hK.gR c
  have := hK.δ0; have := hK.δg
  show 0 < π.gR c * (π.XT (π.cc c + 1) - π.XT (π.cc c)) ∧
    π.gR c * (π.XT (π.cc c + 1) - π.XT (π.cc c)) ≤ 1 / 2
  constructor
  · apply mul_pos (by linarith); linarith [hgap.1]
  · nlinarith [hgap.2]

/-- A point near the top of the top row, between two seams, lies in the full cell. -/
theorem top_full (hG : GridOK π.g β) {k : Cell π.g.D} (hk1 : (k 1 : ℕ) + 1 = π.g.H) {x : P}
    (h0 : π.XT (k 0) ≤ x 0) (h1 : x 0 ≤ π.XT ((k 0 : ℕ) + 1)) (hy0 : π.H - 1 / 2 ≤ x 1)
    (hy1 : x 1 ≤ π.H) : x ∈ π.fullS k := by
  have e1 : (k 1 : ℕ) = π.g.H - 1 := by omega
  have hβ := hG.β_lt; have hβ0 := hG.β0
  have hk0 : (k 0 : ℕ) < π.g.W := (k 0).isLt
  have hH := hG.H3
  rw [fullS, Tmpl.mem_full]
  have hY : ∀ s, π.g.Y (k 1) s ≤ π.H - 1 / 2 := fun s => by
    have := abs_le.1 (hG.nearY (k 1) s (by omega))
    have e : ((k 1 : ℕ) : ℝ) = π.H - 1 := by
      rw [e1, Nat.cast_sub (by omega), Nat.cast_one]; rfl
    linarith [this.2]
  refine ⟨?_, ?_, ?_, ?_, fun hr hs => ?_, fun hr _ => ?_⟩
  · rw [e1]; exact h0
  · rw [e1]; exact h1
  · linarith [hY (k 0)]
  · rw [hk1, hG.YH]; exact hy1
  · have hl := hG.lam_pos (k 1) (k 0) hr (by omega) hs hk0
    have hx0 : π.g.X (k 1) (k 0) ≤ x 0 := by rw [e1]; exact h0
    have := hY ((k 0 : ℕ) - 1)
    nlinarith
  · omega

theorem full_box (hG : GridOK π.g β) {k : Cell π.g.D} (hk1 : (k 1 : ℕ) + 1 = π.g.H) {x : P}
    (hx : x ∈ π.fullS k) :
    π.XT (k 0) ≤ x 0 ∧ x 0 ≤ π.XT ((k 0 : ℕ) + 1) ∧ x 1 ≤ π.H := by
  have e1 : (k 1 : ℕ) = π.g.H - 1 := by omega
  rw [fullS, Tmpl.mem_full] at hx
  obtain ⟨a1, a2, -, a4, -, -⟩ := hx
  rw [hk1, hG.YH] at a4
  rw [e1] at a1 a2
  exact ⟨a1, a2, a4⟩

/-! ## The left triangle -/

section Left

variable (hG : GridOK π.g β) (hK : π.CutOK gm δ) (c : Fin π.nC) {a b : Cell π.g.D}
  (ha0 : (a 0 : ℕ) + 1 = π.cc c) (ha1 : (a 1 : ℕ) + 1 = π.g.H)
  (hb0 : (b 0 : ℕ) + 2 = π.cc c) (hb1 : (b 1 : ℕ) + 1 = π.g.H)
include hG hK

include ha0 ha1 hb0 hb1 in
theorem triL_sub : HSet (π.triL c) ⊆ π.fullS a ∪ π.fullS b := by
  intro x hx
  rw [mem_triL] at hx
  obtain ⟨t1, t2, t3⟩ := hx
  obtain ⟨d0, d1⟩ := dL_le hG hK c
  have hgap := π.XT_gap hG (s := π.cc c) (by have := hK.cc2 c; omega)
    (by have := hK.ccW c; omega)
  have hgap' := π.XT_gap hG (s := π.cc c - 1) (by have := hK.cc2 c; omega)
    (by have := hK.ccW c; omega)
  have hβ := hG.β_lt; have hβ0 := hG.β0
  obtain ⟨g0, g1⟩ := hK.gL c
  obtain ⟨f0, f1⟩ := hK.fL c
  have := hK.δ0; have := hK.δg
  have hdL : π.dL c = π.gL c * (π.XT (π.cc c) - π.XT (π.cc c - 1)) := rfl
  set X := π.XT (π.cc c - 1) with hX
  have ea : (a 0 : ℕ) = π.cc c - 1 := by omega
  have ea' : (a 0 : ℕ) + 1 = π.cc c := ha0
  have eb : (b 0 : ℕ) + 1 = π.cc c - 1 := by omega
  have eb' : π.cc c - 1 - 1 = (b 0 : ℕ) := by omega
  rcases le_total X (x 0) with h | h
  · left
    refine top_full hG ha1 (by rw [ea]; exact h) (by rw [ea']; nlinarith) (by nlinarith) t1
  · right
    have hfar : π.dL c ≤ π.fL c * (X - π.XT (π.cc c - 1 - 1)) := by nlinarith
    refine top_full hG hb1 ?_ (by rw [eb]; exact h) (by nlinarith) t1
    rw [← eb']
    nlinarith

include ha0 ha1 in
theorem notchLi_sub : viol (π.fullS a) (π.cutLi c) ⊆ HSet (π.triL c) := by
  rintro x ⟨hx, hv⟩
  obtain ⟨b0, -, b2⟩ := full_box hG ha1 hx
  have ea : (a 0 : ℕ) = π.cc c - 1 := by omega
  rw [ea] at b0
  simp only [mem_setOf_eq, cutLi, dot_vec] at hv
  obtain ⟨d0, -⟩ := dL_le hG hK c
  obtain ⟨f0, -⟩ := hK.fL c
  obtain ⟨g0, -⟩ := hK.gL c
  have := hK.δ0; have := hK.δg
  rw [mem_triL]
  refine ⟨b2, by linarith, ?_⟩
  nlinarith

include hb0 hb1 in
theorem notchLo_sub : viol (π.fullS b) (π.cutLo c) ⊆ HSet (π.triL c) := by
  rintro x ⟨hx, hv⟩
  obtain ⟨-, b1, b2⟩ := full_box hG hb1 hx
  have eb : (b 0 : ℕ) + 1 = π.cc c - 1 := by omega
  rw [eb] at b1
  simp only [mem_setOf_eq, cutLo, dot_vec] at hv
  obtain ⟨d0, -⟩ := dL_le hG hK c
  obtain ⟨f0, -⟩ := hK.fL c
  obtain ⟨g0, -⟩ := hK.gL c
  have := hK.δ0; have := hK.δg
  rw [mem_triL]
  refine ⟨b2, ?_, by linarith⟩
  nlinarith

include ha0 ha1 hb0 hb1 in
/-- **The left triangle is the union of its two notches**, off three lines. -/
theorem triL_decomp (x : P)
    (hx : x ∉ {x : P | (π.cutLi c).1 ⬝ᵥ x = (π.cutLi c).2} ∪
      {x : P | (π.cutLo c).1 ⬝ᵥ x = (π.cutLo c).2} ∪
      {x : P | (![1, 0] : P) ⬝ᵥ x = π.XT (π.cc c - 1)}) :
    (HSet (π.triL c)).indicator (fun _ => (1 : ℝ)) x =
      (viol (π.fullS a) (π.cutLi c)).indicator (fun _ => (1 : ℝ)) x +
        (viol (π.fullS b) (π.cutLo c)).indicator (fun _ => (1 : ℝ)) x := by
  simp only [mem_union, mem_setOf_eq, not_or] at hx
  obtain ⟨⟨hli, hlo⟩, hv⟩ := hx
  have hsubL := notchLi_sub hG hK c ha0 ha1
  have hsubR := notchLo_sub hG hK c hb0 hb1
  by_cases ht : x ∈ HSet (π.triL c)
  · rw [indicator_of_mem ht]
    rcases triL_sub hG hK c ha0 ha1 hb0 hb1 ht with h | h
    · -- in the inner notch
      have hva : x ∈ viol (π.fullS a) (π.cutLi c) := by
        refine ⟨h, ?_⟩
        rw [mem_triL] at ht
        simp only [mem_setOf_eq, cutLi, dot_vec] at hli ⊢
        have := ht.2.1
        rcases lt_or_eq_of_le (show π.H - π.dL c - π.gL c * π.XT (π.cc c - 1) ≤
            -π.gL c * x 0 + 1 * x 1 by linarith) with h' | h'
        · exact h'
        · exact absurd h'.symm hli
      have hvb : x ∉ viol (π.fullS b) (π.cutLo c) := by
        rintro ⟨hb, -⟩
        obtain ⟨a0, -, -⟩ := full_box hG ha1 h
        obtain ⟨-, b1, -⟩ := full_box hG hb1 hb
        have ea : (a 0 : ℕ) = π.cc c - 1 := by omega
        have eb : (b 0 : ℕ) + 1 = π.cc c - 1 := by omega
        rw [ea] at a0; rw [eb] at b1
        apply hv
        rw [dot_vec]; linarith
      rw [indicator_of_mem hva, indicator_of_notMem hvb, add_zero]
    · have hvb : x ∈ viol (π.fullS b) (π.cutLo c) := by
        refine ⟨h, ?_⟩
        rw [mem_triL] at ht
        simp only [mem_setOf_eq, cutLo, dot_vec] at hlo ⊢
        have := ht.2.2
        rcases lt_or_eq_of_le (show π.H - π.dL c + π.fL c * π.XT (π.cc c - 1) ≤
            π.fL c * x 0 + 1 * x 1 by linarith) with h' | h'
        · exact h'
        · exact absurd h'.symm hlo
      have hva : x ∉ viol (π.fullS a) (π.cutLi c) := by
        rintro ⟨ha, -⟩
        obtain ⟨a0, -, -⟩ := full_box hG ha1 ha
        obtain ⟨-, b1, -⟩ := full_box hG hb1 h
        have ea : (a 0 : ℕ) = π.cc c - 1 := by omega
        have eb : (b 0 : ℕ) + 1 = π.cc c - 1 := by omega
        rw [ea] at a0; rw [eb] at b1
        apply hv
        rw [dot_vec]; linarith
      rw [indicator_of_mem hvb, indicator_of_notMem hva, zero_add]
  · rw [indicator_of_notMem ht, indicator_of_notMem (fun h => ht (hsubL h)),
      indicator_of_notMem (fun h => ht (hsubR h)), add_zero]

end Left

/-! ## The right triangle -/

section Right

variable (hG : GridOK π.g β) (hK : π.CutOK gm δ) (c : Fin π.nC) {a b : Cell π.g.D}
  (ha0 : (a 0 : ℕ) = π.cc c) (ha1 : (a 1 : ℕ) + 1 = π.g.H)
  (hb0 : (b 0 : ℕ) = π.cc c + 1) (hb1 : (b 1 : ℕ) + 1 = π.g.H)
include hG hK

include ha0 ha1 hb0 hb1 in
theorem triR_sub : HSet (π.triR c) ⊆ π.fullS a ∪ π.fullS b := by
  intro x hx
  rw [mem_triR] at hx
  obtain ⟨t1, t2, t3⟩ := hx
  obtain ⟨d0, d1⟩ := dR_le hG hK c
  have hgap := π.XT_gap hG (s := π.cc c + 1) (by omega) (by have := hK.ccW c; omega)
  have hgap' := π.XT_gap hG (s := π.cc c + 2) (by omega) (by have := hK.ccW c; omega)
  simp only [Nat.add_sub_cancel] at hgap
  have e2 : π.cc c + 2 - 1 = π.cc c + 1 := by omega
  rw [e2] at hgap'
  have hβ := hG.β_lt; have hβ0 := hG.β0
  obtain ⟨g0, g1⟩ := hK.gR c
  obtain ⟨f0, f1⟩ := hK.fR c
  have := hK.δ0; have := hK.δg
  have hdR : π.dR c = π.gR c * (π.XT (π.cc c + 1) - π.XT (π.cc c)) := rfl
  set X' := π.XT (π.cc c + 1) with hX'
  have ea' : (a 0 : ℕ) + 1 = π.cc c + 1 := by omega
  have eb' : (b 0 : ℕ) + 1 = π.cc c + 2 := by omega
  rcases le_total (x 0) X' with h | h
  · left
    refine top_full hG ha1 (by rw [ha0]; nlinarith) (by rw [ea']; exact h) (by nlinarith) t1
  · right
    have hfar : π.dR c ≤ π.fR c * (π.XT (π.cc c + 2) - X') := by nlinarith
    exact top_full hG hb1 (by rw [hb0]; exact h) (by rw [eb']; nlinarith) (by nlinarith) t1

include ha0 ha1 in
theorem notchRi_sub : viol (π.fullS a) (π.cutRi c) ⊆ HSet (π.triR c) := by
  rintro x ⟨hx, hv⟩
  obtain ⟨-, b1, b2⟩ := full_box hG ha1 hx
  have ea' : (a 0 : ℕ) + 1 = π.cc c + 1 := by omega
  rw [ea'] at b1
  simp only [mem_setOf_eq, cutRi, dot_vec] at hv
  obtain ⟨d0, -⟩ := dR_le hG hK c
  obtain ⟨f0, -⟩ := hK.fR c
  obtain ⟨g0, -⟩ := hK.gR c
  have := hK.δ0; have := hK.δg
  rw [mem_triR]
  refine ⟨b2, by linarith, ?_⟩
  nlinarith

include hb0 hb1 in
theorem notchRo_sub : viol (π.fullS b) (π.cutRo c) ⊆ HSet (π.triR c) := by
  rintro x ⟨hx, hv⟩
  obtain ⟨b0, -, b2⟩ := full_box hG hb1 hx
  rw [hb0] at b0
  simp only [mem_setOf_eq, cutRo, dot_vec] at hv
  obtain ⟨d0, -⟩ := dR_le hG hK c
  obtain ⟨f0, -⟩ := hK.fR c
  obtain ⟨g0, -⟩ := hK.gR c
  have := hK.δ0; have := hK.δg
  rw [mem_triR]
  refine ⟨b2, ?_, by linarith⟩
  nlinarith

include ha0 ha1 hb0 hb1 in
/-- **The right triangle is the union of its two notches**, off three lines. -/
theorem triR_decomp (x : P)
    (hx : x ∉ {x : P | (π.cutRi c).1 ⬝ᵥ x = (π.cutRi c).2} ∪
      {x : P | (π.cutRo c).1 ⬝ᵥ x = (π.cutRo c).2} ∪
      {x : P | (![1, 0] : P) ⬝ᵥ x = π.XT (π.cc c + 1)}) :
    (HSet (π.triR c)).indicator (fun _ => (1 : ℝ)) x =
      (viol (π.fullS a) (π.cutRi c)).indicator (fun _ => (1 : ℝ)) x +
        (viol (π.fullS b) (π.cutRo c)).indicator (fun _ => (1 : ℝ)) x := by
  simp only [mem_union, mem_setOf_eq, not_or] at hx
  obtain ⟨⟨hli, hlo⟩, hv⟩ := hx
  have hsubL := notchRi_sub hG hK c ha0 ha1
  have hsubR := notchRo_sub hG hK c hb0 hb1
  have ea' : (a 0 : ℕ) + 1 = π.cc c + 1 := by omega
  by_cases ht : x ∈ HSet (π.triR c)
  · rw [indicator_of_mem ht]
    rcases triR_sub hG hK c ha0 ha1 hb0 hb1 ht with h | h
    · have hva : x ∈ viol (π.fullS a) (π.cutRi c) := by
        refine ⟨h, ?_⟩
        rw [mem_triR] at ht
        simp only [mem_setOf_eq, cutRi, dot_vec] at hli ⊢
        have := ht.2.1
        rcases lt_or_eq_of_le (show π.H - π.dR c + π.gR c * π.XT (π.cc c + 1) ≤
            π.gR c * x 0 + 1 * x 1 by linarith) with h' | h'
        · exact h'
        · exact absurd h'.symm hli
      have hvb : x ∉ viol (π.fullS b) (π.cutRo c) := by
        rintro ⟨hb, -⟩
        obtain ⟨-, a1, -⟩ := full_box hG ha1 h
        obtain ⟨b0, -, -⟩ := full_box hG hb1 hb
        rw [ea'] at a1; rw [hb0] at b0
        apply hv
        rw [dot_vec]; linarith
      rw [indicator_of_mem hva, indicator_of_notMem hvb, add_zero]
    · have hvb : x ∈ viol (π.fullS b) (π.cutRo c) := by
        refine ⟨h, ?_⟩
        rw [mem_triR] at ht
        simp only [mem_setOf_eq, cutRo, dot_vec] at hlo ⊢
        have := ht.2.2
        rcases lt_or_eq_of_le (show π.H - π.dR c - π.fR c * π.XT (π.cc c + 1) ≤
            -π.fR c * x 0 + 1 * x 1 by linarith) with h' | h'
        · exact h'
        · exact absurd h'.symm hlo
      have hva : x ∉ viol (π.fullS a) (π.cutRi c) := by
        rintro ⟨ha, -⟩
        obtain ⟨-, a1, -⟩ := full_box hG ha1 ha
        obtain ⟨b0, -, -⟩ := full_box hG hb1 h
        rw [ea'] at a1; rw [hb0] at b0
        apply hv
        rw [dot_vec]; linarith
      rw [indicator_of_mem hvb, indicator_of_notMem hva, zero_add]
  · rw [indicator_of_notMem ht, indicator_of_notMem (fun h => ht (hsubL h)),
      indicator_of_notMem (fun h => ht (hsubR h)), add_zero]

end Right

/-! ## The notches of a cell -/

/-- The four sides of a cut: inner and outer side of the left and of the right triangle. -/
inductive Side where
  | li
  | lo
  | ri
  | ro
  deriving DecidableEq, Fintype

namespace Side

/-- The column `s` of the cell of the side satisfies `cc + add = s + off`. -/
def off : Side → ℕ
  | li => 1
  | lo => 2
  | ri => 0
  | ro => 0

def add : Side → ℕ
  | ro => 1
  | _ => 0

end Side

/-- The row of the cell cut by the side `i` of the cut `c`. -/
def row (π : PT) (c : Fin π.nC) : Side → P × ℝ
  | .li => π.cutLi c
  | .lo => π.cutLo c
  | .ri => π.cutRi c
  | .ro => π.cutRo c

/-- The triangle carrying the side `i` of the cut `c`. -/
def pc (π : PT) (c : Fin π.nC) : Side → PPc π
  | .li => .triL c
  | .lo => .triL c
  | .ri => .triR c
  | .ro => .triR c

/-- The cell `k` is cut by the side `i` of the cut `c`. -/
abbrev IsCut (π : PT) (k : Cell π.g.D) (c : Fin π.nC) (i : Side) : Prop :=
  (k 1 : ℕ) + 1 = π.g.H ∧ π.cc c + i.add = (k 0 : ℕ) + i.off

/-- The notch of the side `i` of the cut `c` in the cell `k`. -/
abbrev nt (π : PT) (k : Cell π.g.D) (c : Fin π.nC) (i : Side) : Set P :=
  viol (π.fullS k) (π.row c i)

/-- The small pieces: the plugs. -/
def _root_.Hull.Per.PPc.isSmall {π : PT} : PPc π → Bool
  | .plug _ _ => true
  | _ => false

/-- The union of the small template pieces. -/
def small (π : PT) : Set P := {y | ∃ j : PPc π, j.isSmall ∧ y ∈ HSet (π.L0 j)}

theorem cut_uniq (hK : π.CutOK gm δ) {k : Cell π.g.D} {c c' : Fin π.nC} {i i' : Side}
    (h : π.IsCut k c i) (h' : π.IsCut k c' i') : c = c' ∧ i = i' := by
  obtain ⟨-, h⟩ := h
  obtain ⟨-, h'⟩ := h'
  have hc : c = c' := by
    by_contra hne
    rcases hK.sepc c c' hne with e | e <;> cases i <;> cases i' <;>
      simp only [Side.add, Side.off] at h h' <;> omega
  subst hc
  refine ⟨rfl, ?_⟩
  cases i <;> cases i' <;> simp only [Side.add, Side.off] at h h' ⊢ <;> omega

theorem row_mem {k : Cell π.g.D} {c : Fin π.nC} {i : Side} (h : π.IsCut k c i) :
    π.row c i ∈ π.extraP (k 0) (k 1) := by
  obtain ⟨h1, h0⟩ := h
  rw [mem_extraP_iff]
  right
  refine ⟨c, ?_⟩
  cases i <;> simp only [Side.add, Side.off, row] at h0 ⊢
  · exact Or.inr (Or.inl ⟨h1, by omega, trivial⟩)
  · exact Or.inl ⟨h1, by omega, trivial⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h1, by omega, trivial⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, by omega, trivial⟩))

theorem cell_sub_full (k : Cell π.g.D) : HSet (π.L0 (.cell k)) ⊆ π.fullS k := by
  intro y hy
  rw [L0, mem_cell, Tmpl.mem_cell] at hy
  exact hy.1.1

/-! ## The notches of the anchors -/

/-- The four sides of an anchor index: the lower and upper halves of the left and of the right
anchor. -/
inductive ASide where
  | llo
  | lup
  | rlo
  | rup
  deriving DecidableEq, Fintype

/-- The cell `(s, r)` is cut by the side `z` of the anchor index `a`. -/
def ACut (π : PT) (s r : ℕ) (a : Fin π.g.nA) : ASide → Prop
  | .llo => s = 0 ∧ r + 1 = π.g.ar a
  | .lup => s = 0 ∧ r = π.g.ar a
  | .rlo => s + 1 = π.g.W ∧ r + 1 = π.g.ar a
  | .rup => s + 1 = π.g.W ∧ r = π.g.ar a

instance (π : PT) (s r : ℕ) (a : Fin π.g.nA) (z : ASide) : Decidable (π.ACut s r a z) := by
  cases z <;> unfold ACut <;> infer_instance

/-- The cut row of the side `z` of the anchor index `a`. -/
def arow (π : PT) (a : Fin π.g.nA) : ASide → P × ℝ
  | .llo => π.g.cutLlo a
  | .lup => π.g.cutLup a
  | .rlo => π.g.cutRlo a
  | .rup => π.g.cutRup a

/-- The anchor carrying the side `z`. -/
def apc (π : PT) (a : Fin π.g.nA) : ASide → PPc π
  | .llo => .ancL a
  | .lup => .ancL a
  | .rlo => .ancR a
  | .rup => .ancR a

/-- All notches: four sides per cut and four per anchor index. -/
abbrev NtI (π : PT) := (Fin π.nC × Side) ⊕ (Fin π.g.nA × ASide)

/-- The cell `(s, r)` carries the notch `z`. -/
def IsNsr (π : PT) (s r : ℕ) : NtI π → Prop
  | .inl z => r + 1 = π.g.H ∧ π.cc z.1 + z.2.add = s + z.2.off
  | .inr z => π.ACut s r z.1 z.2

instance (π : PT) (s r : ℕ) : (z : NtI π) → Decidable (π.IsNsr s r z)
  | .inl _ => inferInstanceAs (Decidable (_ ∧ _))
  | .inr z => inferInstanceAs (Decidable (π.ACut s r z.1 z.2))

/-- The cell `k` carries the notch `z`. -/
abbrev IsN (π : PT) (k : Cell π.g.D) (z : NtI π) : Prop := π.IsNsr (k 0) (k 1) z

def rowN (π : PT) : NtI π → P × ℝ
  | .inl z => π.row z.1 z.2
  | .inr z => π.arow z.1 z.2

def pcN (π : PT) : NtI π → PPc π
  | .inl z => π.pc z.1 z.2
  | .inr z => π.apc z.1 z.2

/-- The notch `z` of the cell `k`. -/
abbrev ntN (π : PT) (k : Cell π.g.D) (z : NtI π) : Set P := viol (π.fullS k) (π.rowN z)

theorem isN_inl {k : Cell π.g.D} {c : Fin π.nC} {i : Side} :
    π.IsN k (.inl (c, i)) ↔ π.IsCut k c i := Iff.rfl

/-- **At most one notch per cell.** -/
theorem nt_uniq (hK : π.CutOK gm δ) {M δa : ℝ} (hAn : π.AncOK M δa) (hW : 2 ≤ π.g.W)
    {s r : ℕ} {z z' : NtI π} (h : π.IsNsr s r z) (h' : π.IsNsr s r z') : z = z' := by
  rcases z with ⟨c, i⟩ | ⟨a, w⟩ <;> rcases z' with ⟨c', i'⟩ | ⟨a', w'⟩
  · obtain ⟨h1, h0⟩ := h
    obtain ⟨h1', h0'⟩ := h'
    have hc : c = c' := by
      by_contra hne
      rcases hK.sepc c c' hne with e | e <;> cases i <;> cases i' <;>
        simp only [Side.add, Side.off] at h0 h0' <;> omega
    subst hc
    have : i = i' := by
      cases i <;> cases i' <;> simp only [Side.add, Side.off] at h0 h0' ⊢ <;> omega
    rw [this]
  · obtain ⟨h1, -⟩ := h
    have := hAn.arH a'
    cases w' <;> simp only [IsNsr, ACut] at h' <;> omega
  · obtain ⟨h1, -⟩ := h'
    have := hAn.arH a
    cases w <;> simp only [IsNsr, ACut] at h <;> omega
  · have hsame : a = a' := by
      by_contra hne
      rcases hAn.sepa a a' hne with e | e <;> cases w <;> cases w' <;>
        simp only [IsNsr, ACut] at h h' <;> omega
    subst hsame
    have : w = w' := by
      cases w <;> cases w' <;> simp only [IsNsr, ACut] at h h' ⊢ <;> omega
    rw [this]

theorem rowN_mem {s r : ℕ} {z : NtI π} (h : π.IsNsr s r z) :
    π.rowN z ∈ π.g.extra s r ++ π.extraP s r := by
  rcases z with ⟨c, i⟩ | ⟨a, w⟩
  · apply List.mem_append_right
    obtain ⟨h1, h0⟩ := h
    rw [mem_extraP_iff]
    right
    refine ⟨c, ?_⟩
    cases i <;> simp only [Side.add, Side.off, rowN, row] at h0 ⊢
    · exact Or.inr (Or.inl ⟨h1, by omega, trivial⟩)
    · exact Or.inl ⟨h1, by omega, trivial⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h1, by omega, trivial⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, by omega, trivial⟩))
  · apply List.mem_append_left
    rw [Tmpl.mem_extra_iff]
    left
    refine ⟨a, ?_⟩
    cases w <;> simp only [IsNsr, ACut] at h <;> obtain ⟨h1, h2⟩ := h
    · exact Or.inl ⟨h1, h2.symm, rfl⟩
    · exact Or.inr (Or.inl ⟨h1, h2.symm, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2.symm, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2.symm, rfl⟩))

theorem not_mem_ntN {k : Cell π.g.D} {z : NtI π} (h : π.IsN k z) {y : P}
    (hy : y ∈ HSet (π.L0 (.cell k))) : y ∉ π.ntN k z := by
  rintro ⟨-, hv⟩
  rw [L0, PT.cell, Tmpl.cell, List.append_assoc] at hy
  have := hy _ (List.mem_append_right _ (rowN_mem h))
  simp only [mem_setOf_eq] at hv
  linarith

/-- A point of a full cell violating an extra row lies in a small piece or in a notch. -/
theorem CoverOK.mem_extra_small (h : π.CoverOK β) {s r : ℕ} {y : P}
    (hy : y ∈ HSet (π.g.full s r)) {q : P × ℝ} (hq : q ∈ π.g.extra s r ++ π.extraP s r)
    (hv : q.2 < q.1 ⬝ᵥ y) :
    y ∈ π.small ∨ ∃ z : NtI π, π.IsNsr s r z ∧ q = π.rowN z := by
  have hf := Tmpl.mem_full.1 hy
  obtain ⟨-, h2, h3, -, -, -⟩ := hf
  rcases List.mem_append.1 hq with hq | hq
  · rcases Tmpl.mem_extra_iff.1 hq with ⟨i, hi⟩ | ⟨j, -⟩
    · right
      rcases hi with ⟨hs, hr, rfl⟩ | ⟨hs, hr, rfl⟩ | ⟨hs, hr, rfl⟩ | ⟨hs, hr, rfl⟩
      · exact ⟨.inr (i, .llo), ⟨hs, hr.symm⟩, rfl⟩
      · exact ⟨.inr (i, .lup), ⟨hs, hr.symm⟩, rfl⟩
      · exact ⟨.inr (i, .rlo), ⟨hs, hr.symm⟩, rfl⟩
      · exact ⟨.inr (i, .rup), ⟨hs, hr.symm⟩, rfl⟩
    · have := j.2; have := h.nT; omega
  · rcases mem_extraP_iff.1 hq with ⟨b, e, hr, hs, rfl⟩ | ⟨c, hc⟩
    · left
      refine ⟨.plug b e, by simp [PPc.isSmall], mem_plug.2 ?_⟩
      simp only [slot, dot_vec] at hv
      subst hr
      rw [h.grid.Y0] at h3
      have : π.g.X 0 (s + 1) = π.px b e := by rw [px, hs]
      rw [this] at h2
      exact ⟨h3, h2, by linarith⟩
    · right
      rcases hc with ⟨hr, hs, rfl⟩ | ⟨hr, hs, rfl⟩ | ⟨hr, hs, rfl⟩ | ⟨hr, hs, rfl⟩
      · exact ⟨.inl (c, .lo), ⟨hr, by simp only [Side.add, Side.off]; omega⟩, rfl⟩
      · exact ⟨.inl (c, .li), ⟨hr, by simp only [Side.add, Side.off]; omega⟩, rfl⟩
      · exact ⟨.inl (c, .ri), ⟨hr, by simp only [Side.add, Side.off]; omega⟩, rfl⟩
      · exact ⟨.inl (c, .ro), ⟨hr, by simp only [Side.add, Side.off]; omega⟩, rfl⟩

/-- **A full cell is its cell, its notch and a part of the small pieces.** -/
theorem cell_split (h : π.CoverOK β) (hK : π.CutOK gm δ) {M δa : ℝ} (hAn : π.AncOK M δa)
    (k : Cell π.g.D) (y : P) :
    ind (HSet (π.L0 (.cell k))) y +
        ∑ z : NtI π, (if π.IsN k z then ind (π.ntN k z) y else 0) ≤
      ind (π.fullS k) y ∧
    ind (π.fullS k) y ≤ ind (HSet (π.L0 (.cell k))) y +
        ∑ z : NtI π, (if π.IsN k z then ind (π.ntN k z) y else 0) +
      ind π.small y := by
  classical
  have hW : 2 ≤ π.g.W := h.grid.W2
  have hS0 : 0 ≤ ind π.small y := ind_nonneg' _ y
  have hnn : 0 ≤ ∑ z : NtI π, (if π.IsN k z then ind (π.ntN k z) y else 0) :=
    Finset.sum_nonneg fun z _ => by
      split_ifs
      · exact ind_nonneg' _ y
      · exact le_rfl
  by_cases hC : y ∈ HSet (π.L0 (.cell k))
  · have hF := cell_sub_full k hC
    have h0 : ∑ z : NtI π, (if π.IsN k z then ind (π.ntN k z) y else 0) = 0 :=
      Finset.sum_eq_zero fun z _ => by
        split_ifs with hz
        · exact indicator_of_notMem (not_mem_ntN hz hC) _
        · rfl
    rw [h0, ind_one hC, ind_one hF]
    constructor <;> linarith
  · rw [ind_zero hC]
    by_cases hF : y ∈ π.fullS k
    · rw [ind_one hF]
      constructor
      · -- at most one notch
        by_cases hz : ∃ z : NtI π, π.IsN k z
        · obtain ⟨z, hz⟩ := hz
          rw [Finset.sum_eq_single z (fun z' _ hne => by
            rw [if_neg]
            intro hz'
            exact hne (nt_uniq hK hAn hW hz' hz)) (fun h => absurd (Finset.mem_univ z) h),
            if_pos hz]
          have := ind_le_one (π.ntN k z) y
          linarith
        · push Not at hz
          rw [Finset.sum_eq_zero fun z _ => if_neg (hz z)]
          norm_num
      · -- a violated row
        have hC' : y ∉ HSet (π.g.full (k 0) (k 1) ++ (π.g.extra (k 0) (k 1) ++
            π.extraP (k 0) (k 1))) := by
          intro hy
          apply hC
          rw [L0, PT.cell, Tmpl.cell, List.append_assoc]
          exact hy
        obtain ⟨q, hq, hv⟩ := not_mem_hSet hC'
        rcases List.mem_append.1 hq with hq | hq
        · exact absurd (hF q hq) (not_le.2 hv)
        rcases h.mem_extra_small hF hq hv with hs | ⟨z, hz, rfl⟩
        · rw [ind_one hs]
          linarith
        · have hle := Finset.single_le_sum (f := fun z : NtI π =>
              (if π.IsN k z then ind (π.ntN k z) y else 0))
            (fun z _ => by
              split_ifs
              · exact ind_nonneg' _ y
              · exact le_rfl) (Finset.mem_univ z)
          simp only [if_pos (show π.IsN k z from hz)] at hle
          rw [ind_one (show y ∈ π.ntN k z from ⟨hF, hv⟩)] at hle
          linarith
    · rw [ind_zero hF]
      have h0 : ∑ z : NtI π, (if π.IsN k z then ind (π.ntN k z) y else 0) = 0 :=
        Finset.sum_eq_zero fun z _ => by
          split_ifs
          · exact indicator_of_notMem (fun h => hF h.1) _
          · rfl
      rw [h0]
      constructor <;> linarith

theorem Side.sum (f : Side → ℝ) : ∑ i, f i = f .li + f .lo + f .ri + f .ro := by
  have : (Finset.univ : Finset Side) = {.li, .lo, .ri, .ro} := by decide
  rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

theorem cut_cell_uniq {k k' : Cell π.g.D} {c : Fin π.nC} {i : Side} (h : π.IsCut k c i)
    (h' : π.IsCut k' c i) : k = k' := by
  obtain ⟨h1, h0⟩ := h
  obtain ⟨h1', h0'⟩ := h'
  refine cell_ext 0 (Fin.ext (by omega)) (Fin.ext ?_)
  show (k (Fin.rev 0) : ℕ) = k' (Fin.rev 0)
  have : (Fin.rev (0 : Fin 2)) = 1 := rfl
  rw [this]; omega

theorem exists_cut (hK : π.CutOK gm δ) (hH : 1 ≤ π.g.H) (c : Fin π.nC) (i : Side) :
    ∃ a, π.IsCut a c i := by
  have h2 := hK.cc2 c
  have hW := hK.ccW c
  refine ⟨mk2 ⟨π.cc c + i.add - i.off, ?_⟩ ⟨π.g.H - 1, ?_⟩, ?_, ?_⟩
  · show _ < π.g.W
    cases i <;> simp only [Side.add, Side.off] <;> omega
  · show _ < π.g.H
    omega
  · show π.g.H - 1 + 1 = π.g.H
    omega
  · show π.cc c + i.add = π.cc c + i.add - i.off + i.off
    cases i <;> simp only [Side.add, Side.off] <;> omega

theorem sum_ite_cut {a : Cell π.g.D} {c : Fin π.nC} {i : Side} (ha : π.IsCut a c i)
    (f : Cell π.g.D → ℝ) : ∑ k, (if π.IsCut k c i then f k else 0) = f a := by
  classical
  rw [Finset.sum_eq_single a (fun k _ hk => if_neg fun hk' => hk (cut_cell_uniq hk' ha))
    (fun h => absurd (Finset.mem_univ a) h), if_pos ha]

/-- The three lines of the left triangle of a cut. -/
def ZL (π : PT) (c : Fin π.nC) : Set P :=
  {x : P | (π.cutLi c).1 ⬝ᵥ x = (π.cutLi c).2} ∪ {x : P | (π.cutLo c).1 ⬝ᵥ x = (π.cutLo c).2} ∪
    {x : P | (![1, 0] : P) ⬝ᵥ x = π.XT (π.cc c - 1)}

/-- The three lines of the right triangle of a cut. -/
def ZR (π : PT) (c : Fin π.nC) : Set P :=
  {x : P | (π.cutRi c).1 ⬝ᵥ x = (π.cutRi c).2} ∪ {x : P | (π.cutRo c).1 ⬝ᵥ x = (π.cutRo c).2} ∪
    {x : P | (![1, 0] : P) ⬝ᵥ x = π.XT (π.cc c + 1)}

theorem ne_zero_of_one {a : P} (h : a 1 ≠ 0) : a ≠ 0 := fun e => h (by rw [e]; rfl)

theorem ne_zero_of_zero {a : P} (h : a 0 ≠ 0) : a ≠ 0 := fun e => h (by rw [e]; rfl)

theorem volume_ZL (c : Fin π.nC) : volume (π.ZL c) = 0 := by
  refine measure_union_null (measure_union_null ?_ ?_) ?_ <;> refine volume_line ?_ _
  · exact ne_zero_of_one (by simp [cutLi])
  · exact ne_zero_of_one (by simp [cutLo])
  · exact ne_zero_of_zero (by simp)

theorem volume_ZR (c : Fin π.nC) : volume (π.ZR c) = 0 := by
  refine measure_union_null (measure_union_null ?_ ?_) ?_ <;> refine volume_line ?_ _
  · exact ne_zero_of_one (by simp [cutRi])
  · exact ne_zero_of_one (by simp [cutRo])
  · exact ne_zero_of_zero (by simp)

theorem triL_sum (hG : GridOK π.g β) (hK : π.CutOK gm δ) (c : Fin π.nC) {y : P}
    (hy : y ∉ π.ZL c) :
    ind (HSet (π.triL c)) y = ∑ k, ((if π.IsCut k c .li then ind (π.nt k c .li) y else 0) +
      (if π.IsCut k c .lo then ind (π.nt k c .lo) y else 0)) := by
  have hH : 1 ≤ π.g.H := by have := hG.H3; omega
  obtain ⟨a, ha⟩ := exists_cut hK hH c .li
  obtain ⟨b, hb⟩ := exists_cut hK hH c .lo
  rw [Finset.sum_add_distrib, sum_ite_cut ha, sum_ite_cut hb]
  obtain ⟨ha1, ha0⟩ := ha
  obtain ⟨hb1, hb0⟩ := hb
  simp only [Side.add, Side.off] at ha0 hb0
  exact triL_decomp hG hK c (by omega) ha1 (by omega) hb1 y hy

theorem triR_sum (hG : GridOK π.g β) (hK : π.CutOK gm δ) (c : Fin π.nC) {y : P}
    (hy : y ∉ π.ZR c) :
    ind (HSet (π.triR c)) y = ∑ k, ((if π.IsCut k c .ri then ind (π.nt k c .ri) y else 0) +
      (if π.IsCut k c .ro then ind (π.nt k c .ro) y else 0)) := by
  have hH : 1 ≤ π.g.H := by have := hG.H3; omega
  obtain ⟨a, ha⟩ := exists_cut hK hH c .ri
  obtain ⟨b, hb⟩ := exists_cut hK hH c .ro
  rw [Finset.sum_add_distrib, sum_ite_cut ha, sum_ite_cut hb]
  obtain ⟨ha1, ha0⟩ := ha
  obtain ⟨hb1, hb0⟩ := hb
  simp only [Side.add, Side.off] at ha0 hb0
  exact triR_decomp hG hK c (by omega) ha1 (by omega) hb1 y hy

/-! ## The anchors as unions of two notches -/

theorem ASide.sum (f : ASide → ℝ) : ∑ i, f i = f .llo + f .lup + f .rlo + f .rup := by
  have : (Finset.univ : Finset ASide) = {.llo, .lup, .rlo, .rup} := by decide
  rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- A point near the left side of a cell of the first column lies in the full cell. -/
theorem left_full (hG : GridOK π.g β) {k : Cell π.g.D} (hk0 : (k 0 : ℕ) = 0) {x : P}
    (h0 : 0 ≤ x 0) (h0' : x 0 ≤ 1 / 2) (h1 : π.g.Y (k 1) 0 ≤ x 1)
    (h1' : x 1 ≤ π.g.Y ((k 1 : ℕ) + 1) 0) : x ∈ π.fullS k := by
  show x ∈ HSet (π.g.full (k 0) (k 1))
  rw [Tmpl.mem_full, hk0, hG.X0]
  have hX1 := abs_le.1 (hG.nearX ((k 1 : ℕ) + 1) 1 (by have := hG.W2; omega))
  have hX1' := abs_le.1 (hG.nearX (k 1) 1 (by have := hG.W2; omega))
  have hβ := hG.β_lt
  refine ⟨h0, ?_, h1, h1', fun _ h => absurd h (by omega), fun hr hs => ?_⟩
  · simp only [zero_add, Nat.cast_one] at hX1' ⊢; linarith
  · have hl := hG.lam_pos ((k 1 : ℕ) + 1) 1 (by omega) hr le_rfl hs
    simp only [zero_add, Nat.cast_one] at hX1 ⊢
    have : x 0 ≤ π.g.X ((k 1 : ℕ) + 1) 1 := by linarith
    nlinarith

/-- A point near the right side of a cell of the last column lies in the full cell. -/
theorem right_full (hG : GridOK π.g β) {k : Cell π.g.D} (hk0 : (k 0 : ℕ) + 1 = π.g.W) {x : P}
    (h0 : (π.g.W : ℝ) - 1 / 2 ≤ x 0) (h0' : x 0 ≤ π.g.W) (h1 : π.g.Y (k 1) (π.g.W - 1) ≤ x 1)
    (h1' : x 1 ≤ π.g.Y ((k 1 : ℕ) + 1) (π.g.W - 1)) : x ∈ π.fullS k := by
  show x ∈ HSet (π.g.full (k 0) (k 1))
  have hk0' : (k 0 : ℕ) = π.g.W - 1 := by omega
  rw [Tmpl.mem_full, hk0', Nat.sub_add_cancel (by omega : 1 ≤ π.g.W), hG.XW]
  have hW2 := hG.W2
  have hβ := hG.β_lt
  have hβ0 := hG.β0
  have hcast : ((π.g.W - 1 : ℕ) : ℝ) = (π.g.W : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hXa := abs_le.1 (hG.nearX (k 1) (π.g.W - 1) (by omega))
  rw [hcast] at hXa
  refine ⟨by linarith, h0', h1, h1', fun hr hs => ?_, fun _ h => absurd h (by omega)⟩
  have hst := hG.stagY (k 1) (π.g.W - 1) hr (k 1).isLt hs (by omega)
  have hl := hG.lam_pos (k 1) (π.g.W - 1) hr (k 1).isLt hs (by omega)
  have hXb := abs_le.1 (hG.nearX ((k 1 : ℕ) - 1) (π.g.W - 1) (by omega))
  rw [hcast] at hXb
  have : π.g.X ((k 1 : ℕ) - 1) (π.g.W - 1) ≤ x 0 := by linarith
  nlinarith

section Anchor

variable (hG : GridOK π.g β) {M δa : ℝ} (hAn : π.AncOK M δa)
include hG hAn

omit hAn in
/-- Cells of consecutive rows are at least `1/5` apart in height. -/
theorem Y_step (r s : ℕ) (hr : r + 1 ≤ π.g.H) : π.g.Y r s + 1 / 5 ≤ π.g.Y (r + 1) s := by
  have h1 := abs_le.1 (hG.nearY r s (by omega))
  have h2 := abs_le.1 (hG.nearY (r + 1) s hr)
  have hβ := hG.β_lt
  push_cast at h2
  linarith

/-- The three lines of the left anchor. -/
def ZAL (π : PT) (a : Fin π.g.nA) : Set P :=
  {x : P | (π.g.cutLlo a).1 ⬝ᵥ x = (π.g.cutLlo a).2} ∪
    {x : P | (π.g.cutLup a).1 ⬝ᵥ x = (π.g.cutLup a).2} ∪
    {x : P | (![0, 1] : P) ⬝ᵥ x = π.g.Y (π.g.ar a) 0}

/-- The three lines of the right anchor. -/
def ZAR (π : PT) (a : Fin π.g.nA) : Set P :=
  {x : P | (π.g.cutRlo a).1 ⬝ᵥ x = (π.g.cutRlo a).2} ∪
    {x : P | (π.g.cutRup a).1 ⬝ᵥ x = (π.g.cutRup a).2} ∪
    {x : P | (![0, 1] : P) ⬝ᵥ x = π.g.Y (π.g.ar a) (π.g.W - 1)}

omit hG hAn in
theorem volume_ZAL (a : Fin π.g.nA) : volume (ZAL π a) = 0 := by
  refine measure_union_null (measure_union_null ?_ ?_) ?_ <;> refine volume_line ?_ _
  · exact ne_zero_of_zero (by simp [Tmpl.cutLlo])
  · exact ne_zero_of_zero (by simp [Tmpl.cutLup])
  · exact ne_zero_of_one (by simp)

omit hG hAn in
theorem volume_ZAR (a : Fin π.g.nA) : volume (ZAR π a) = 0 := by
  refine measure_union_null (measure_union_null ?_ ?_) ?_ <;> refine volume_line ?_ _
  · exact ne_zero_of_zero (by simp [Tmpl.cutRlo])
  · exact ne_zero_of_zero (by simp [Tmpl.cutRup])
  · exact ne_zero_of_one (by simp)

/-- **The left anchor is the union of its two notches**, off three lines. -/
theorem ancL_decomp (a : Fin π.g.nA) {kl ku : Cell π.g.D} (hl0 : (kl 0 : ℕ) = 0)
    (hl1 : (kl 1 : ℕ) + 1 = π.g.ar a) (hu0 : (ku 0 : ℕ) = 0) (hu1 : (ku 1 : ℕ) = π.g.ar a)
    (x : P) (hx : x ∉ ZAL π a) :
    ind (HSet (π.g.ancL a)) x = ind (viol (π.fullS kl) (π.g.cutLlo a)) x +
      ind (viol (π.fullS ku) (π.g.cutLup a)) x := by
  simp only [ZAL, mem_union, mem_setOf_eq, not_or] at hx
  obtain ⟨⟨hlo, hup⟩, hY⟩ := hx
  set Y := π.g.Y (π.g.ar a) 0 with hYd
  set α := π.g.aL a with hα
  obtain ⟨a0, -, a5⟩ := hAn.aL a
  have hδ := hAn.δ0
  have hα0 : 0 < α := by linarith
  simp only [Tmpl.cutLlo, Tmpl.cutLup, dot_vec, ← hα, ← hYd]
    at hlo hup hY
  have hstep := Y_step hG (kl 1) 0 (by have := hAn.arH a; omega)
  rw [hl1, ← hYd] at hstep
  -- the notches lie in the anchor
  have sl : ∀ y, y ∈ viol (π.fullS kl) (π.g.cutLlo a) → y ∈ HSet (π.g.ancL a) := by
    rintro y ⟨hy, hv⟩
    have hf := Tmpl.mem_full.1 hy
    rw [hl0, hG.X0] at hf
    obtain ⟨b0, -, -, b3, -, -⟩ := hf
    rw [hl1] at b3
    simp only [mem_setOf_eq, Tmpl.cutLlo, dot_vec, ← hα, ← hYd]
      at hv
    rw [Tmpl.mem_ancL, ← hα, ← hYd]
    refine ⟨b0, by linarith, by nlinarith⟩
  have su : ∀ y, y ∈ viol (π.fullS ku) (π.g.cutLup a) → y ∈ HSet (π.g.ancL a) := by
    rintro y ⟨hy, hv⟩
    have hf := Tmpl.mem_full.1 hy
    rw [hu0, hG.X0] at hf
    obtain ⟨b0, -, b2, -, -, -⟩ := hf
    rw [hu1] at b2
    simp only [mem_setOf_eq, Tmpl.cutLup, dot_vec, ← hα, ← hYd]
      at hv
    rw [Tmpl.mem_ancL, ← hα, ← hYd]
    refine ⟨b0, by nlinarith, by linarith⟩
  by_cases hA : x ∈ HSet (π.g.ancL a)
  · rw [ind_one hA]
    have hA' := Tmpl.mem_ancL.1 hA
    rw [← hα, ← hYd] at hA'
    obtain ⟨c0, c1, c2⟩ := hA'
    rcases lt_or_gt_of_ne hY with hlt | hgt
    · -- lower half
      have hmem : x ∈ viol (π.fullS kl) (π.g.cutLlo a) := by
        refine ⟨left_full hG hl0 c0 ?_ ?_ ?_, ?_⟩
        · nlinarith
        · have : Y - 1 / 5 ≤ x 1 := by
            by_contra hc; push Not at hc; nlinarith
          linarith
        · rw [hl1]; linarith
        · simp only [mem_setOf_eq, Tmpl.cutLlo, dot_vec, ← hα,
            ← hYd]
          rcases lt_or_eq_of_le (show -1 * x 0 + α * x 1 ≥ α * (Y - 1 / 5) by linarith) with
            h' | h'
          · exact h'
          · exact absurd h'.symm hlo
      have hnot : x ∉ viol (π.fullS ku) (π.g.cutLup a) := by
        rintro ⟨hy, -⟩
        have hf := Tmpl.mem_full.1 hy
        obtain ⟨-, -, b2, -⟩ := hf
        rw [hu0, hu1, ← hYd] at b2
        linarith
      rw [ind_one hmem, ind_zero hnot, add_zero]
    · -- upper half
      have hmem : x ∈ viol (π.fullS ku) (π.g.cutLup a) := by
        refine ⟨left_full hG hu0 c0 ?_ ?_ ?_, ?_⟩
        · nlinarith
        · rw [hu1]; linarith
        · have : x 1 ≤ Y + 1 / 5 := by
            by_contra hc; push Not at hc; nlinarith
          have hs2 := Y_step hG (ku 1) 0 (by have := hAn.arH a; omega)
          rw [hu1, ← hYd] at hs2
          rw [hu1]; linarith
        · simp only [mem_setOf_eq, Tmpl.cutLup, dot_vec, ← hα,
            ← hYd]
          rcases lt_or_eq_of_le (show -1 * x 0 + -α * x 1 ≥ -(α * (Y + 1 / 5)) by linarith) with
            h' | h'
          · exact h'
          · exact absurd h'.symm hup
      have hnot : x ∉ viol (π.fullS kl) (π.g.cutLlo a) := by
        rintro ⟨hy, -⟩
        have hf := Tmpl.mem_full.1 hy
        obtain ⟨-, -, -, b3, -⟩ := hf
        rw [hl0, hl1, ← hYd] at b3
        linarith
      rw [ind_one hmem, ind_zero hnot, zero_add]
  · rw [ind_zero hA, ind_zero (fun h => hA (sl x h)), ind_zero (fun h => hA (su x h)), add_zero]

/-- **The right anchor is the union of its two notches**, off three lines. -/
theorem ancR_decomp (a : Fin π.g.nA) {kl ku : Cell π.g.D} (hl0 : (kl 0 : ℕ) + 1 = π.g.W)
    (hl1 : (kl 1 : ℕ) + 1 = π.g.ar a) (hu0 : (ku 0 : ℕ) + 1 = π.g.W)
    (hu1 : (ku 1 : ℕ) = π.g.ar a) (x : P) (hx : x ∉ ZAR π a) :
    ind (HSet (π.g.ancR a)) x = ind (viol (π.fullS kl) (π.g.cutRlo a)) x +
      ind (viol (π.fullS ku) (π.g.cutRup a)) x := by
  simp only [ZAR, mem_union, mem_setOf_eq, not_or] at hx
  obtain ⟨⟨hlo, hup⟩, hY⟩ := hx
  set Y := π.g.Y (π.g.ar a) (π.g.W - 1) with hYd
  set α := π.g.aR a with hα
  set W : ℝ := (π.g.W : ℝ) with hWd
  obtain ⟨a0, -, a5⟩ := hAn.aR a
  have hδ := hAn.δ0
  have hα0 : 0 < α := by linarith
  have hl0' : (kl 0 : ℕ) = π.g.W - 1 := by omega
  have hu0' : (ku 0 : ℕ) = π.g.W - 1 := by omega
  simp only [Tmpl.cutRlo, Tmpl.cutRup, dot_vec, ← hα, ← hYd, ← hWd]
    at hlo hup hY
  have hstep := Y_step hG (kl 1) (π.g.W - 1) (by have := hAn.arH a; omega)
  rw [hl1, ← hYd] at hstep
  have sl : ∀ y, y ∈ viol (π.fullS kl) (π.g.cutRlo a) → y ∈ HSet (π.g.ancR a) := by
    rintro y ⟨hy, hv⟩
    have hf := Tmpl.mem_full.1 hy
    obtain ⟨-, b1, -, b3, -, -⟩ := hf
    rw [hl0, hG.XW, ← hWd] at b1
    rw [hl1, hl0', ← hYd] at b3
    simp only [mem_setOf_eq, Tmpl.cutRlo, dot_vec, ← hα, ← hYd,
      ← hWd] at hv
    rw [Tmpl.mem_ancR, ← hα, ← hYd, ← hWd]
    refine ⟨b1, by linarith, by nlinarith⟩
  have su : ∀ y, y ∈ viol (π.fullS ku) (π.g.cutRup a) → y ∈ HSet (π.g.ancR a) := by
    rintro y ⟨hy, hv⟩
    have hf := Tmpl.mem_full.1 hy
    obtain ⟨-, b1, b2, -, -, -⟩ := hf
    rw [hu0, hG.XW, ← hWd] at b1
    rw [hu1, hu0', ← hYd] at b2
    simp only [mem_setOf_eq, Tmpl.cutRup, dot_vec, ← hα, ← hYd,
      ← hWd] at hv
    rw [Tmpl.mem_ancR, ← hα, ← hYd, ← hWd]
    refine ⟨b1, by nlinarith, by linarith⟩
  by_cases hA : x ∈ HSet (π.g.ancR a)
  · rw [ind_one hA]
    have hA' := Tmpl.mem_ancR.1 hA
    rw [← hα, ← hYd, ← hWd] at hA'
    obtain ⟨c0, c1, c2⟩ := hA'
    rcases lt_or_gt_of_ne hY with hlt | hgt
    · have hmem : x ∈ viol (π.fullS kl) (π.g.cutRlo a) := by
        refine ⟨right_full hG hl0 ?_ c0 ?_ ?_, ?_⟩
        · nlinarith
        · have : Y - 1 / 5 ≤ x 1 := by
            by_contra hc; push Not at hc; nlinarith
          linarith
        · rw [hl1]; linarith
        · simp only [mem_setOf_eq, Tmpl.cutRlo, dot_vec, ← hα,
            ← hYd, ← hWd]
          rcases lt_or_eq_of_le (show 1 * x 0 + α * x 1 ≥ W + α * (Y - 1 / 5) by linarith) with
            h' | h'
          · exact h'
          · exact absurd h'.symm hlo
      have hnot : x ∉ viol (π.fullS ku) (π.g.cutRup a) := by
        rintro ⟨hy, -⟩
        have hf := Tmpl.mem_full.1 hy
        obtain ⟨-, -, b2, -⟩ := hf
        rw [hu0', hu1, ← hYd] at b2
        linarith
      rw [ind_one hmem, ind_zero hnot, add_zero]
    · have hmem : x ∈ viol (π.fullS ku) (π.g.cutRup a) := by
        refine ⟨right_full hG hu0 ?_ c0 ?_ ?_, ?_⟩
        · nlinarith
        · rw [hu1]; linarith
        · have : x 1 ≤ Y + 1 / 5 := by
            by_contra hc; push Not at hc; nlinarith
          have hs2 := Y_step hG (ku 1) (π.g.W - 1) (by have := hAn.arH a; omega)
          rw [hu1, ← hYd] at hs2
          rw [hu1]; linarith
        · simp only [mem_setOf_eq, Tmpl.cutRup, dot_vec, ← hα,
            ← hYd, ← hWd]
          rcases lt_or_eq_of_le (show 1 * x 0 + -α * x 1 ≥ W - α * (Y + 1 / 5) by linarith) with
            h' | h'
          · exact h'
          · exact absurd h'.symm hup
      have hnot : x ∉ viol (π.fullS kl) (π.g.cutRlo a) := by
        rintro ⟨hy, -⟩
        have hf := Tmpl.mem_full.1 hy
        obtain ⟨-, -, -, b3, -⟩ := hf
        rw [hl0', hl1, ← hYd] at b3
        linarith
      rw [ind_one hmem, ind_zero hnot, zero_add]
  · rw [ind_zero hA, ind_zero (fun h => hA (sl x h)), ind_zero (fun h => hA (su x h)), add_zero]

end Anchor

/-! ## Each notch has one cell -/

theorem ncut_cell_uniq {k k' : Cell π.g.D} {z : NtI π} (h : π.IsN k z) (h' : π.IsN k' z) :
    k = k' := by
  rcases z with ⟨c, i⟩ | ⟨a, w⟩
  · exact cut_cell_uniq h h'
  · cases w <;> simp only [IsN, IsNsr, ACut] at h h' <;>
      exact cell_ext 0 (Fin.ext (by omega)) (Fin.ext (by
        show (k (Fin.rev 0) : ℕ) = k' (Fin.rev 0)
        have : (Fin.rev (0 : Fin 2)) = 1 := rfl
        rw [this]; omega))

theorem exists_ncut (hK : π.CutOK gm δ) {M δa : ℝ} (hAn : π.AncOK M δa) (hH : 1 ≤ π.g.H)
    (hW : 1 ≤ π.g.W) (z : NtI π) : ∃ k, π.IsN k z := by
  rcases z with ⟨c, i⟩ | ⟨a, w⟩
  · exact exists_cut hK hH c i
  · have h1 := hAn.ar1 a
    have h2 := hAn.arH a
    cases w
    · exact ⟨mk2 ⟨0, by show 0 < π.g.W; omega⟩ ⟨π.g.ar a - 1, by show _ < π.g.H; omega⟩, rfl,
        show π.g.ar a - 1 + 1 = π.g.ar a by omega⟩
    · exact ⟨mk2 ⟨0, by show 0 < π.g.W; omega⟩ ⟨π.g.ar a, by show _ < π.g.H; omega⟩, rfl, rfl⟩
    · exact ⟨mk2 ⟨π.g.W - 1, by show _ < π.g.W; omega⟩ ⟨π.g.ar a - 1, by show _ < π.g.H; omega⟩,
        show π.g.W - 1 + 1 = π.g.W by omega, show π.g.ar a - 1 + 1 = π.g.ar a by omega⟩
    · exact ⟨mk2 ⟨π.g.W - 1, by show _ < π.g.W; omega⟩ ⟨π.g.ar a, by show _ < π.g.H; omega⟩,
        show π.g.W - 1 + 1 = π.g.W by omega, rfl⟩

theorem sum_ite_ncut {a : Cell π.g.D} {z : NtI π} (ha : π.IsN a z) (f : Cell π.g.D → ℝ) :
    ∑ k, (if π.IsN k z then f k else 0) = f a := by
  classical
  rw [Finset.sum_eq_single a (fun k _ hk => if_neg fun hk' => hk (ncut_cell_uniq hk' ha))
    (fun h => absurd (Finset.mem_univ a) h), if_pos ha]

theorem ancL_sum (hG : GridOK π.g β) (hK : π.CutOK gm δ) {M δa : ℝ} (hAn : π.AncOK M δa)
    (a : Fin π.g.nA) {y : P} (hy : y ∉ ZAL π a) :
    ind (HSet (π.g.ancL a)) y = ∑ k, ((if π.IsN k (.inr (a, .llo)) then
      ind (π.ntN k (.inr (a, .llo))) y else 0) +
      (if π.IsN k (.inr (a, .lup)) then ind (π.ntN k (.inr (a, .lup))) y else 0)) := by
  have hH : 1 ≤ π.g.H := by have := hG.H3; omega
  have hW : 1 ≤ π.g.W := by have := hG.W2; omega
  obtain ⟨kl, hkl⟩ := exists_ncut hK hAn hH hW (.inr (a, .llo))
  obtain ⟨ku, hku⟩ := exists_ncut hK hAn hH hW (.inr (a, .lup))
  rw [Finset.sum_add_distrib, sum_ite_ncut hkl, sum_ite_ncut hku]
  obtain ⟨hl0, hl1⟩ := hkl
  obtain ⟨hu0, hu1⟩ := hku
  exact ancL_decomp hG hAn a hl0 hl1 hu0 hu1 y hy

theorem ancR_sum (hG : GridOK π.g β) (hK : π.CutOK gm δ) {M δa : ℝ} (hAn : π.AncOK M δa)
    (a : Fin π.g.nA) {y : P} (hy : y ∉ ZAR π a) :
    ind (HSet (π.g.ancR a)) y = ∑ k, ((if π.IsN k (.inr (a, .rlo)) then
      ind (π.ntN k (.inr (a, .rlo))) y else 0) +
      (if π.IsN k (.inr (a, .rup)) then ind (π.ntN k (.inr (a, .rup))) y else 0)) := by
  have hH : 1 ≤ π.g.H := by have := hG.H3; omega
  have hW : 1 ≤ π.g.W := by have := hG.W2; omega
  obtain ⟨kl, hkl⟩ := exists_ncut hK hAn hH hW (.inr (a, .rlo))
  obtain ⟨ku, hku⟩ := exists_ncut hK hAn hH hW (.inr (a, .rup))
  rw [Finset.sum_add_distrib, sum_ite_ncut hkl, sum_ite_ncut hku]
  obtain ⟨hl0, hl1⟩ := hkl
  obtain ⟨hu0, hu1⟩ := hku
  exact ancR_decomp hG hAn a hl0 hl1 hu0 hu1 y hy

end PT

end

end Hull.Per
