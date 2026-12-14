import Per.Tiling

/-!
# Local terms of the perimeter accounting

The calibration by windows (`twt_le_W`) charges each chain point `z` with the turn
`w = direction θ - direction θ'` of its window. For the roof windows the turns are small:
`(θ - θ') / 2 ≤ w₁ ≤ θ - θ'` and `|w₀| ≤ (|θ| + |θ'|) w₁` (`turn_bounds`). This file bounds the
contribution `w · d` of the displacement `d` of a chain point:

* a **tip** with horizontal displacement in `[0, rf]` and lift at least `A - e` contributes at least
  `(θ - θ') / 2 · A - (θ - θ') (e + (|θ| + |θ'|) rf)` (`tip_bd`, for `A ≥ 0`);
* a **cut piece** whose two support inequalities `y + f x ≥ y* + f x* - e`, `y - g x ≥ y* - g x* - e`
  hold with `f, g ≥ g₀ ≥ |θ| + |θ'|` contributes at least `w · (x*, y*) - (θ - θ') e` (`cut_bd`,
  from `y - y* ≥ g₀ |x - x*| - e`, which is `eq:perV`); for the intended displacements
  `-8 ε u · direction α` and `8 ε v · direction β` of the two pieces of a cut the main terms are
  `8 ε u (cos (φ - α) - 1)` and `8 ε v (cos (φ - β) - 1)` (`cut_main_L`, `cut_main_R`).
-/

open ConnLean Schoenflies Real

namespace Hull.Per

noncomputable section

/-- The point with coordinates `x`, `y`. -/
abbrev ptc (x y : ℝ) : Plane := Plane.mk x y

@[simp] theorem ptc_zero (x y : ℝ) : ptc x y 0 = x := rfl
@[simp] theorem ptc_one (x y : ℝ) : ptc x y 1 = y := rfl

theorem dir_zero (θ : ℝ) : direction θ 0 = cos θ := rfl
theorem dir_one (θ : ℝ) : direction θ 1 = sin θ := rfl

theorem dotp_ptc (u : Plane) (x y : ℝ) : dotp u (ptc x y) = u 0 * x + u 1 * y := rfl

/-- The turn of a small window. -/
theorem turn_bounds {θ θ' : ℝ} (h : θ' ≤ θ) (hθ : |θ| ≤ 1 / 2) (hθ' : |θ'| ≤ 1 / 2) :
    (θ - θ') / 2 ≤ (direction θ - direction θ') 1 ∧ (direction θ - direction θ') 1 ≤ θ - θ' ∧
      |(direction θ - direction θ') 0| ≤ (|θ| + |θ'|) * (direction θ - direction θ') 1 :=
  ⟨turn_one_ge h hθ hθ', turn_one_le h hθ hθ', abs_turn_zero_le h hθ hθ'⟩

/-- **A tip.** -/
theorem tip_bd {θ θ' : ℝ} (h : θ' ≤ θ) (hθ : |θ| ≤ 1 / 2) (hθ' : |θ'| ≤ 1 / 2) {x y rf A e : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ rf) (hA : 0 ≤ A) (he : 0 ≤ e) (hy : A - e ≤ y) :
    (θ - θ') / 2 * A - (θ - θ') * (e + (|θ| + |θ'|) * rf) ≤
      dotp (direction θ - direction θ') (ptc x y) := by
  obtain ⟨w1, w2, w3⟩ := turn_bounds h hθ hθ'
  rw [dotp_ptc]
  set a := (direction θ - direction θ') 0
  set b := (direction θ - direction θ') 1
  have hT : 0 ≤ |θ| + |θ'| := by positivity
  have hb : 0 ≤ b := by linarith
  have h1 : -((|θ| + |θ'|) * b * rf) ≤ a * x := by
    have := abs_le.1 w3
    have hrf : 0 ≤ rf := hx0.trans hx1
    nlinarith [mul_le_mul_of_nonneg_left hx1 (by positivity : 0 ≤ (|θ| + |θ'|) * b)]
  have h2 : b * (A - e) ≤ b * y := mul_le_mul_of_nonneg_left hy hb
  have hrf : 0 ≤ rf := hx0.trans hx1
  nlinarith [mul_le_mul_of_nonneg_right w1 hA, mul_le_mul_of_nonneg_right w2 he,
    mul_le_mul_of_nonneg_right w2 (mul_nonneg hT hrf)]

/-- `eq:perV`: two support inequalities with slopes at least `g₀` bound the lift by the
horizontal error. -/
theorem perV {x y xs ys f g g₀ e : ℝ} (hf : g₀ ≤ f) (hg : g₀ ≤ g)
    (h1 : ys + f * xs - e ≤ y + f * x) (h2 : ys - g * xs - e ≤ y - g * x) :
    ys + g₀ * |x - xs| - e ≤ y := by
  rcases le_total x xs with hx | hx
  · rw [abs_of_nonpos (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hf (by linarith : 0 ≤ xs - x)]
  · rw [abs_of_nonneg (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hg (by linarith : 0 ≤ x - xs)]

/-- **A cut piece.** -/
theorem cut_bd {θ θ' : ℝ} (h : θ' ≤ θ) (hθ : |θ| ≤ 1 / 2) (hθ' : |θ'| ≤ 1 / 2)
    {x y xs ys f g g₀ e : ℝ} (hg₀ : |θ| + |θ'| ≤ g₀) (hf : g₀ ≤ f) (hg : g₀ ≤ g) (he : 0 ≤ e)
    (h1 : ys + f * xs - e ≤ y + f * x) (h2 : ys - g * xs - e ≤ y - g * x) :
    dotp (direction θ - direction θ') (ptc xs ys) - (θ - θ') * e ≤
      dotp (direction θ - direction θ') (ptc x y) := by
  obtain ⟨w1, w2, w3⟩ := turn_bounds h hθ hθ'
  have hv := perV hf hg h1 h2
  rw [dotp_ptc, dotp_ptc]
  set a := (direction θ - direction θ') 0
  set b := (direction θ - direction θ') 1
  have hb : 0 ≤ b := by linarith
  have ha : |a| ≤ g₀ * b := w3.trans (mul_le_mul_of_nonneg_right hg₀ hb)
  have h3 : -(g₀ * b * |x - xs|) ≤ a * (x - xs) := by
    have := neg_abs_le (a * (x - xs))
    rw [abs_mul] at this
    nlinarith [mul_le_mul_of_nonneg_right ha (abs_nonneg (x - xs))]
  have h4 : b * (ys + g₀ * |x - xs| - e) ≤ b * y := mul_le_mul_of_nonneg_left hv hb
  nlinarith [mul_le_mul_of_nonneg_right w2 he]

theorem dotp_dir_self (α : ℝ) : dotp (direction α) (direction α) = 1 := by
  rw [dotp_dir_dir, sub_self, cos_zero]

/-- The main term of the left piece of a cut: `w = direction α - direction φ` against
`-8 ε u · direction α`. -/
theorem cut_main_L (α φ ε u : ℝ) :
    dotp (direction α - direction φ) (-(8 * ε * u) • direction α) =
      8 * ε * u * (cos (φ - α) - 1) := by
  rw [dotp_comm, dotp_smul_left, dotp_comm, dotp_sub_left, dotp_dir_self, dotp_dir_dir]
  ring

/-- The main term of the right piece of a cut: `w = direction φ - direction β` against
`8 ε v · direction β`. -/
theorem cut_main_R (φ β ε v : ℝ) :
    dotp (direction φ - direction β) ((8 * ε * v) • direction β) =
      8 * ε * v * (cos (φ - β) - 1) := by
  rw [dotp_comm, dotp_smul_left, dotp_comm, dotp_sub_left, dotp_dir_self, dotp_dir_dir]

/-! ## Windows with named points -/

/-- The points of the chain: the six corners of the frame copies, the extra vertex of the bottom
filler, the raised corner of the right filler, the two posts, the tips of the blocks, and the two
pieces of each cut. -/
inductive CI
  | V1 | V2 | V3 | V4 | V5 | V6 | BF | RF | post1 | post2
  | blk (j : ℕ) | cL (j : ℕ) | cR (j : ℕ)

/-- `twt` of windows with points given by `ζ`. -/
def twtI {I : Type} (l : List (ℝ × ℝ × I)) (ζ : I → Plane) : ℝ :=
  twt (l.map fun e => (e.1, e.2.1, ζ e.2.2))

theorem twtI_cons {I : Type} (e : ℝ × ℝ × I) (l : List (ℝ × ℝ × I)) (ζ : I → Plane) :
    twtI (e :: l) ζ = dotp (direction e.1 - direction e.2.1) (ζ e.2.2) + twtI l ζ := by
  simp [twtI, twt_cons]

theorem twtI_nil {I : Type} (ζ : I → Plane) : twtI [] ζ = 0 := rfl

theorem twtI_append {I : Type} (l l' : List (ℝ × ℝ × I)) (ζ : I → Plane) :
    twtI (l ++ l') ζ = twtI l ζ + twtI l' ζ := by
  simp [twtI, twt_append]

theorem twtI_add {I : Type} (l : List (ℝ × ℝ × I)) (ζ ζ' : I → Plane) :
    twtI l (ζ + ζ') = twtI l ζ + twtI l ζ' := by
  induction l with
  | nil => simp [twtI_nil]
  | cons e l ih => rw [twtI_cons, twtI_cons, twtI_cons, ih, Pi.add_apply, dotp_add]; ring

/-- Chaining only depends on the windows. -/
def ChainedI {I : Type} (a : ℝ) (l : List (ℝ × ℝ × I)) (b : ℝ) : Prop :=
  ∀ ζ : I → Plane, Chained a (l.map fun e => (e.1, e.2.1, ζ e.2.2)) b

theorem chainedI_cons {I : Type} {a b : ℝ} {e : ℝ × ℝ × I} {l : List (ℝ × ℝ × I)}
    (h1 : e.1 = a) (h2 : e.2.1 ≤ e.1) (h3 : ChainedI e.2.1 l b) : ChainedI a (e :: l) b :=
  fun ζ => ⟨h1, h2, h3 ζ⟩

theorem chainedI_nil {I : Type} (a : ℝ) : ChainedI (I := I) a [] a := fun _ => rfl

theorem chainedI_append {I : Type} {a b c : ℝ} {l l' : List (ℝ × ℝ × I)} (h : ChainedI a l b)
    (h' : ChainedI b l' c) : ChainedI a (l ++ l') c := fun ζ => by
  rw [List.map_append]; exact chained_append (h ζ) (h' ζ)

/-- A chained list with all points equal to `c`. -/
theorem twtI_const {I : Type} (c : Plane) :
    ∀ {a : ℝ} {l : List (ℝ × ℝ × I)} {b : ℝ}, ChainedI a l b →
      twtI l (fun _ => c) = dotp (direction a - direction b) c
  | a, [], b, h => by
    have : a = b := h (fun _ => 0)
    rw [twtI_nil, this, sub_self]; simp [dotp]
  | a, e :: l, b, h => by
    have h' := h (fun _ => 0)
    obtain ⟨h1, -, -⟩ := h'
    have ih := twtI_const c (a := e.2.1) (l := l) (b := b) (fun ζ => (h ζ).2.2)
    rw [twtI_cons, ih, ← h1, dotp_sub_left, dotp_sub_left, dotp_sub_left]
    ring

/-- The windows of the blocks of the roof: block `j < nc` is a cut, split at `φ j` between its
two pieces; the other blocks have one tip. -/
def blkW (θ φ : ℕ → ℝ) (nc : ℕ) (j : ℕ) : List (ℝ × ℝ × CI) :=
  if j < nc then [(θ j, φ j, .cL j), (φ j, θ (j + 1), .cR j)] else [(θ j, θ (j + 1), .blk j)]

/-- The windows of all blocks. -/
def blocksW (θ φ : ℕ → ℝ) (nc : ℕ) (nb : ℕ) : List (ℝ × ℝ × CI) :=
  (List.range nb).flatMap (blkW θ φ nc)

theorem blocksW_succ (θ φ : ℕ → ℝ) (nc nb : ℕ) :
    blocksW θ φ nc (nb + 1) = blocksW θ φ nc nb ++ blkW θ φ nc nb := by
  simp [blocksW, List.range_succ, List.flatMap_append]

theorem blocksW_chained {θ φ : ℕ → ℝ} {nc : ℕ} (hθ : ∀ j, θ (j + 1) ≤ θ j)
    (hφ : ∀ j < nc, θ (j + 1) ≤ φ j ∧ φ j ≤ θ j) : ∀ nb, ChainedI (θ 0) (blocksW θ φ nc nb) (θ nb)
  | 0 => chainedI_nil _
  | nb + 1 => by
    rw [blocksW_succ]
    refine chainedI_append (blocksW_chained hθ hφ nb) ?_
    unfold blkW
    split_ifs with hj
    · exact chainedI_cons rfl (hφ nb hj).2 (chainedI_cons rfl (hφ nb hj).1 (chainedI_nil _))
    · exact chainedI_cons rfl (hθ nb) (chainedI_nil _)

theorem twtI_blocksW (θ φ : ℕ → ℝ) (nc : ℕ) (ζ : CI → Plane) :
    ∀ nb, twtI (blocksW θ φ nc nb) ζ = ∑ j ∈ Finset.range nb, twtI (blkW θ φ nc j) ζ
  | 0 => rfl
  | nb + 1 => by
    rw [blocksW_succ, twtI_append, twtI_blocksW θ φ nc ζ nb, Finset.sum_range_succ]

theorem twtI_blkW (θ φ : ℕ → ℝ) (nc j : ℕ) (ζ : CI → Plane) :
    twtI (blkW θ φ nc j) ζ = if j < nc then
      dotp (direction (θ j) - direction (φ j)) (ζ (.cL j)) +
        dotp (direction (φ j) - direction (θ (j + 1))) (ζ (.cR j))
    else dotp (direction (θ j) - direction (θ (j + 1))) (ζ (.blk j)) := by
  unfold blkW
  split_ifs <;> simp [twtI_cons, twtI_nil]

/-- The windows of the roof: the first post, the blocks, the last post and the right filler. -/
def roofW (θa θR1 θb : ℝ) (θ φ : ℕ → ℝ) (nc nb : ℕ) : List (ℝ × ℝ × CI) :=
  [(θa, θ 0, .post1)] ++ blocksW θ φ nc nb ++ [(θ nb, θR1, .post2), (θR1, -θb, .RF)]

/-- The full clockwise chain, from the upper left corner `V2` of the left copy. -/
def chainW (κ θa θR1 θb : ℝ) (θ φ : ℕ → ℝ) (nc nb : ℕ) : List (ℝ × ℝ × CI) :=
  [(κ, θa, .V2)] ++ roofW θa θR1 θb θ φ nc nb ++
    [(-θb, -(π / 2), .V3), (-(π / 2), θb - π, .V4), (θb - π, -π - θa, .BF), (-π - θa, -π - κ, .V5),
      (-π - κ, -(3 * π / 2), .V6), (-(3 * π / 2), κ - 2 * π, .V1)]

/-- The order of the angles of the chain. -/
structure ChainOrd (κ θa θR1 θb : ℝ) (θ φ : ℕ → ℝ) (nc nb : ℕ) : Prop where
  θ_succ : ∀ j, θ (j + 1) ≤ θ j
  φ_mem : ∀ j < nc, θ (j + 1) ≤ φ j ∧ φ j ≤ θ j
  a0 : θ 0 ≤ θa
  aκ : θa ≤ κ
  R1 : θR1 ≤ θ nb
  R2 : -θb ≤ θR1
  b0 : 0 ≤ θb
  b1 : θb ≤ π / 2
  ab : 0 ≤ θa + θb
  κ1 : κ ≤ π / 2

theorem roofW_chained {κ θa θR1 θb : ℝ} {θ φ : ℕ → ℝ} {nc nb : ℕ}
    (h : ChainOrd κ θa θR1 θb θ φ nc nb) : ChainedI θa (roofW θa θR1 θb θ φ nc nb) (-θb) := by
  unfold roofW
  refine chainedI_append (chainedI_append (chainedI_cons rfl h.a0 (chainedI_nil _))
    (blocksW_chained h.θ_succ h.φ_mem nb)) ?_
  exact chainedI_cons rfl h.R1 (chainedI_cons rfl h.R2 (chainedI_nil _))

theorem chainW_chained {κ θa θR1 θb : ℝ} {θ φ : ℕ → ℝ} {nc nb : ℕ}
    (h : ChainOrd κ θa θR1 θb θ φ nc nb) :
    ChainedI κ (chainW κ θa θR1 θb θ φ nc nb) (κ - 2 * π) := by
  have hπ := pi_pos
  have b0 := h.b0; have b1 := h.b1; have ab := h.ab; have κ1 := h.κ1; have aκ := h.aκ
  unfold chainW
  refine chainedI_append (chainedI_append (chainedI_cons rfl h.aκ (chainedI_nil _))
    (roofW_chained h)) ?_
  refine chainedI_cons rfl (by dsimp only; linarith) (chainedI_cons rfl (by dsimp only; linarith)
    (chainedI_cons rfl (by dsimp only; linarith) (chainedI_cons rfl (by dsimp only; linarith)
    (chainedI_cons rfl (by dsimp only; linarith) (chainedI_cons rfl (by dsimp only; linarith)
    (chainedI_nil _))))))

/-- **The calibration along the chain.** -/
theorem chain_le_W {ι : Type} [Fintype ι] [Nonempty ι] (q : ι → Plane) {κ θa θR1 θb : ℝ}
    {θ φ : ℕ → ℝ} {nc nb : ℕ} (h : ChainOrd κ θa θR1 θb θ φ nc nb) (ζ : CI → Plane)
    (hq : ∀ e ∈ chainW κ θa θR1 θb θ φ nc nb, ∃ i, q i = ζ e.2.2) :
    twtI (chainW κ θa θR1 θb θ φ nc nb) ζ ≤ W q := by
  refine twt_le_W q (chainW_chained h ζ) ?_
  intro e he
  rw [List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  exact hq e' he'

/-! ## The displacements of the chain points -/

theorem twtI_congr {I : Type} {ζ ζ' : I → Plane} :
    ∀ {l : List (ℝ × ℝ × I)}, (∀ e ∈ l, ζ e.2.2 = ζ' e.2.2) → twtI l ζ = twtI l ζ'
  | [], _ => rfl
  | e :: l, h => by
    rw [twtI_cons, twtI_cons, h e (by simp), twtI_congr fun e' he' => h e' (by simp [he'])]

/-- The roof points. -/
def CI.roof : CI → Bool
  | .post1 | .post2 | .RF | .blk _ | .cL _ | .cR _ => true
  | _ => false

theorem roofW_roof {θa θR1 θb : ℝ} {θ φ : ℕ → ℝ} {nc nb : ℕ} :
    ∀ e ∈ roofW θa θR1 θb θ φ nc nb, e.2.2.roof = true := by
  intro e he
  simp only [roofW, blocksW, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range,
    List.not_mem_nil, or_false] at he
  rcases he with (rfl | ⟨j, -, hj⟩) | rfl | rfl
  · rfl
  · unfold blkW at hj
    split_ifs at hj <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hj <;>
      rcases hj with rfl | rfl <;> rfl
  · rfl
  · rfl

/-- The displacements of the chain points, relative to the left copy of the frame: the right copy
moves by `(σ, q)`; the pieces of the top pocket are given by their horizontal translations and
their *adjusted* lifts (the lift minus `Δ = q - m σ`, the shift of the sloping line of the right
copy); the bottom filler by its horizontal translation `xB` and its adjusted *outward* lift `yB`
(its lift is `q + m σ - yB`). -/
structure Dsp where
  σ : ℝ
  q : ℝ
  xB : ℝ
  yB : ℝ
  rf : ℝ
  yRF : ℝ
  X0 : ℝ
  Y0 : ℝ
  X1 : ℝ
  Y1 : ℝ
  x : ℕ → ℝ
  y : ℕ → ℝ
  xL : ℕ → ℝ
  yL : ℕ → ℝ
  xR : ℕ → ℝ
  yR : ℕ → ℝ

namespace Dsp

variable (d : Dsp) (m : ℝ)

/-- The adjusted displacements of the roof points (zero elsewhere). -/
def adj : CI → Plane
  | .post1 => ptc d.X0 d.Y0
  | .post2 => ptc d.X1 d.Y1
  | .RF => ptc d.rf d.yRF
  | .blk j => ptc (d.x j) (d.y j)
  | .cL j => ptc (d.xL j) (d.yL j)
  | .cR j => ptc (d.xR j) (d.yR j)
  | _ => 0

/-- The actual displacements. -/
def vec : CI → Plane
  | .V3 | .V4 => ptc d.σ d.q
  | .BF => ptc d.xB (d.q + m * d.σ - d.yB)
  | .V1 | .V2 | .V5 | .V6 => 0
  | i => d.adj i + ptc 0 (d.q - m * d.σ)

/-- **The displacement terms of the chain.** The vertical shift `q` cancels between the roof, the
right copy and the bottom filler. -/
theorem twtI_vec (κ θa θR1 θb : ℝ) (θ φ : ℕ → ℝ) (nc nb : ℕ)
    (h : ChainOrd κ θa θR1 θb θ φ nc nb) :
    twtI (chainW κ θa θR1 θb θ φ nc nb) (d.vec m) =
      (2 * cos θb - 2 * m * (sin θa + sin θb)) * d.σ + (cos θa - cos θb) * d.xB +
        (sin θa + sin θb) * d.yB + twtI (roofW θa θR1 θb θ φ nc nb) d.adj := by
  have hroof : twtI (roofW θa θR1 θb θ φ nc nb) (d.vec m) =
      twtI (roofW θa θR1 θb θ φ nc nb) (d.adj + fun _ => ptc 0 (d.q - m * d.σ)) := by
    refine twtI_congr fun e he => ?_
    have := roofW_roof e he
    rcases e with ⟨_, _, i⟩
    cases i <;> simp_all [CI.roof, vec]
  have hc := twtI_const (ptc 0 (d.q - m * d.σ)) (roofW_chained h)
  unfold chainW
  rw [twtI_append, twtI_append, hroof, twtI_add, hc]
  simp only [twtI_cons, twtI_nil, vec, dotp_zero, dotp_ptc, PiLp.sub_apply, dir_zero, dir_one]
  have e1 : cos (-π - θa) = -cos θa := by
    rw [show -π - θa = -(θa + π) by ring, cos_neg, cos_add_pi]
  have e2 : sin (-π - θa) = sin θa := by
    rw [show -π - θa = -(θa + π) by ring, sin_neg, sin_add_pi, neg_neg]
  simp only [e1, e2, cos_neg, sin_neg, cos_sub_pi, sin_sub_pi, cos_pi_div_two,
    sin_pi_div_two]
  ring

/-! ## The roof -/

/-- The hypotheses on the roof: small angles (all at most `g₀ / 2 ≤ 1/4` in absolute value), the
two posts and the right filler, the tips (lift at least `A j - e j`, `A j ≥ 0`) and the support
inequalities of the cut pieces against the intended displacements `-8 ε u · e(θ j)` and
`8 ε v · e(θ (j + 1))`, with slopes at least `g₀` and error `e j`. -/
structure RoofHyp (κ θa θR1 θb : ℝ) (θ φ : ℕ → ℝ) (nc nb : ℕ) (m ε g₀ : ℝ)
    (A e u v fL gL gR fR : ℕ → ℝ) : Prop where
  ord : ChainOrd κ θa θR1 θb θ φ nc nb
  ncb : nc ≤ nb
  g₀4 : g₀ ≤ 1 / 2
  sθ : ∀ j ≤ nb, |θ j| ≤ g₀ / 2
  sφ : ∀ j < nc, |φ j| ≤ g₀ / 2
  sa : |θa| ≤ 1 / 4
  sR1 : |θR1| ≤ 1 / 4
  sb : |θb| ≤ 1 / 4
  rf0 : 0 ≤ d.rf
  X0 : 0 ≤ d.X0 ∧ d.X0 ≤ d.rf
  X1 : 0 ≤ d.X1 ∧ d.X1 ≤ d.rf
  Y0 : 0 ≤ d.Y0
  Y1 : 0 ≤ d.Y1
  m0 : 0 ≤ m
  yRF : m * d.rf ≤ d.yRF
  blk : ∀ j < nb, nc ≤ j → 0 ≤ d.x j ∧ d.x j ≤ d.rf ∧ A j - e j ≤ d.y j ∧ 0 ≤ A j ∧ 0 ≤ e j
  cut : ∀ j < nc, 0 ≤ e j ∧ g₀ ≤ fL j ∧ g₀ ≤ gL j ∧ g₀ ≤ gR j ∧ g₀ ≤ fR j ∧
    (let xs := -(8 * ε * u j) * cos (θ j); let ys := -(8 * ε * u j) * sin (θ j)
     ys + fL j * xs - e j ≤ d.yL j + fL j * d.xL j ∧ ys - gL j * xs - e j ≤ d.yL j - gL j * d.xL j) ∧
    (let xs := 8 * ε * v j * cos (θ (j + 1)); let ys := 8 * ε * v j * sin (θ (j + 1))
     ys + gR j * xs - e j ≤ d.yR j + gR j * d.xR j ∧ ys - fR j * xs - e j ≤ d.yR j - fR j * d.xR j)

/-- The contribution of block `j` in the roof bound. -/
def blkLow (θ φ : ℕ → ℝ) (nc : ℕ) (ε rf : ℝ) (A e u v : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j < nc then
    8 * ε * u j * (cos (φ j - θ j) - 1) + 8 * ε * v j * (cos (φ j - θ (j + 1)) - 1) -
      (θ j - θ (j + 1)) * e j
  else (θ j - θ (j + 1)) / 2 * A j - (θ j - θ (j + 1)) * (e j + (|θ j| + |θ (j + 1)|) * rf)

/-- **The roof bound.** -/
theorem roof_bd {κ θa θR1 θb : ℝ} {θ φ : ℕ → ℝ} {nc nb : ℕ} {m ε g₀ : ℝ}
    {A e u v fL gL gR fR : ℕ → ℝ}
    (h : d.RoofHyp κ θa θR1 θb θ φ nc nb m ε g₀ A e u v fL gL gR fR) :
    (θa - θ 0) / 2 * d.Y0 + (θ nb - θR1) / 2 * d.Y1 + (θR1 + θb) / 2 * (m * d.rf) -
        ((θa - θ 0) * (|θa| + |θ 0|) + (θ nb - θR1) * (|θ nb| + |θR1|) +
          (θR1 + θb) * (|θR1| + |θb|)) * d.rf +
        ∑ j ∈ Finset.range nb, blkLow θ φ nc ε d.rf A e u v j ≤
      twtI (roofW θa θR1 θb θ φ nc nb) d.adj := by
  have hg := h.g₀4
  have sθ : ∀ j ≤ nb, |θ j| ≤ 1 / 2 := fun j hj => by linarith [h.sθ j hj]
  have hb : |θb| ≤ 1 / 2 := by linarith [h.sb]
  have hnb : |-θb| ≤ 1 / 2 := by rw [abs_neg]; exact hb
  have ha : |θa| ≤ 1 / 2 := by linarith [h.sa]
  have hR1 : |θR1| ≤ 1 / 2 := by linarith [h.sR1]
  unfold roofW
  rw [twtI_append, twtI_append, twtI_blocksW]
  simp only [twtI_cons, twtI_nil, adj, add_zero]
  -- the posts and the right filler
  have p1 := tip_bd h.ord.a0 ha (sθ 0 (Nat.zero_le _)) h.X0.1 h.X0.2 h.Y0 le_rfl
    (by linarith : d.Y0 - 0 ≤ d.Y0)
  have p2 := tip_bd h.ord.R1 (sθ nb le_rfl) hR1 h.X1.1 h.X1.2 h.Y1 le_rfl
    (by linarith : d.Y1 - 0 ≤ d.Y1)
  have p3 := tip_bd h.ord.R2 hR1 hnb h.rf0 le_rfl (mul_nonneg h.m0 h.rf0) le_rfl
    (by linarith [h.yRF] : m * d.rf - 0 ≤ d.yRF)
  rw [abs_neg] at p3
  -- the blocks
  have hblk : ∀ j ∈ Finset.range nb, blkLow θ φ nc ε d.rf A e u v j ≤
      twtI (blkW θ φ nc j) d.adj := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [twtI_blkW]
    unfold blkLow
    simp only [adj]
    split_ifs with hc
    · obtain ⟨he, hfL, hgL, hgR, hfR, ⟨l1, l2⟩, ⟨r1, r2⟩⟩ := h.cut j hc
      obtain ⟨φ1, φ2⟩ := h.ord.φ_mem j hc
      have sj := h.sθ j hj.le
      have sj1 := h.sθ (j + 1) hj
      have sφ := h.sφ j hc
      have cL := cut_bd φ2 (sθ j hj.le) (by linarith) (by linarith) hfL hgL he l1 l2
      have cR := cut_bd φ1 (by linarith) (sθ (j + 1) hj) (by linarith) hgR hfR he r1 r2
      have mL := cut_main_L (θ j) (φ j) ε (u j)
      have mR := cut_main_R (φ j) (θ (j + 1)) ε (v j)
      have eL : ptc (-(8 * ε * u j) * cos (θ j)) (-(8 * ε * u j) * sin (θ j)) =
          -(8 * ε * u j) • direction (θ j) := by
        ext i; fin_cases i <;> simp [dir_zero, dir_one]
      have eR : ptc (8 * ε * v j * cos (θ (j + 1))) (8 * ε * v j * sin (θ (j + 1))) =
          (8 * ε * v j) • direction (θ (j + 1)) := by
        ext i; fin_cases i <;> simp [dir_zero, dir_one]
      rw [eL, mL] at cL
      rw [eR, mR] at cR
      have hθφ : (θ j - θ (j + 1)) * e j = (θ j - φ j) * e j + (φ j - θ (j + 1)) * e j := by ring
      linarith
    · obtain ⟨x0, x1, hy, hA, he⟩ := h.blk j hj (not_lt.1 hc)
      exact tip_bd (h.ord.θ_succ j) (sθ j hj.le) (sθ (j + 1) hj) x0 x1 hA he hy
  have hsum := Finset.sum_le_sum hblk
  nlinarith

/-- The lower bound of the roof. -/
def roofLow (θa θR1 θb : ℝ) (θ φ : ℕ → ℝ) (nc nb : ℕ) (m ε : ℝ) (A e u v : ℕ → ℝ) : ℝ :=
  (θa - θ 0) / 2 * d.Y0 + (θ nb - θR1) / 2 * d.Y1 + (θR1 + θb) / 2 * (m * d.rf) -
    ((θa - θ 0) * (|θa| + |θ 0|) + (θ nb - θR1) * (|θ nb| + |θR1|) +
      (θR1 + θb) * (|θR1| + |θb|)) * d.rf +
    ∑ j ∈ Finset.range nb, blkLow θ φ nc ε d.rf A e u v j

end Dsp

/-- The nominal sum does not depend on the split directions of the cuts when the two pieces of
each cut have the same nominal point. -/
theorem twtI_chainW_φ {κ θa θR1 θb : ℝ} {θ : ℕ → ℝ} (φ φ' : ℕ → ℝ) {nc nb : ℕ} (ζ : CI → Plane)
    (hζ : ∀ j, ζ (.cL j) = ζ (.cR j)) :
    twtI (chainW κ θa θR1 θb θ φ nc nb) ζ = twtI (chainW κ θa θR1 θb θ φ' nc nb) ζ := by
  unfold chainW roofW
  simp only [twtI_append, twtI_blocksW, twtI_blkW, hζ]
  congr 2
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp only [dotp_sub_left]; ring
  · rfl

/-- **The perimeter accounting.** For chain points at the nominal positions `ζ₀` moved by the
displacements of `d`, all in the family `q`, `W q` is at least the nominal sum plus the frame
terms, the bottom filler and the roof bound. -/
theorem acct {ι : Type} [Fintype ι] [Nonempty ι] (q : ι → Plane) (ζ₀ : CI → Plane) (d : Dsp)
    {κ θa θR1 θb : ℝ} {θ φ : ℕ → ℝ} {nc nb : ℕ} {m ε g₀ : ℝ} {A e u v fL gL gR fR : ℕ → ℝ}
    (h : d.RoofHyp κ θa θR1 θb θ φ nc nb m ε g₀ A e u v fL gL gR fR)
    (hq : ∀ e ∈ chainW κ θa θR1 θb θ φ nc nb, ∃ i, q i = ζ₀ e.2.2 + d.vec m e.2.2) :
    twtI (chainW κ θa θR1 θb θ φ nc nb) ζ₀ +
        (2 * cos θb - 2 * m * (sin θa + sin θb)) * d.σ + (cos θa - cos θb) * d.xB +
        (sin θa + sin θb) * d.yB + d.roofLow θa θR1 θb θ φ nc nb m ε A e u v ≤ W q := by
  have hW := chain_le_W q h.ord (ζ₀ + d.vec m) hq
  rw [twtI_add, d.twtI_vec m κ θa θR1 θb θ φ nc nb h.ord] at hW
  have hr := d.roof_bd h
  unfold Dsp.roofLow
  linarith

/-- The bottom filler contributes nonnegatively. -/
theorem bf_nonneg {θa θb m xB yB : ℝ} (hc : |cos θa - cos θb| ≤ m * (sin θa + sin θb))
    (hs : 0 ≤ sin θa + sin θb) (hx : 0 ≤ xB) (hy : m * xB ≤ yB) :
    0 ≤ (cos θa - cos θb) * xB + (sin θa + sin θb) * yB := by
  have h1 := neg_abs_le (cos θa - cos θb)
  nlinarith [mul_le_mul_of_nonneg_right hc hx, mul_le_mul_of_nonneg_left hy hs]

end

end Hull.Per
