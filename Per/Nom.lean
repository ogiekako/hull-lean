import Per.RoofAng
import Per.CutSupp

/-!
# The nominal points of the chain and the nominal perimeter

The nominal points `ζ0` of the windows of the chain `chainW` (Per/Acct.lean) for the layout of
`G` with parameters `P`, frame width `w`, bottom filler vertex `(xb, N - 10 w - hb)` and right
filler raise `hr`:

* the six vertices of the two frames (the left one at the origin, the right one moved by `(w, 0)`),
  the vertex of the bottom filler and the raised corner of the right filler;
* the tips of the two posts, of the test and unused blocks, and the common corner of the two
  triangles of each cut.

All are rational, and so are the directions of the windows (`4 arctan t` for rational `t`, the
side `(5, 12)/13` of the frame and the axes). The nominal sum `twtI chainW ζ0` is the rational
`P0q` (`P0q_cast`), for every choice of the split directions of the cuts.
-/

namespace Hull.Per

open ConnLean Schoenflies Real

noncomputable section

namespace GSys

variable (G : GSys) (P : LPar)

/-- The nominal points of the chain, as rationals. -/
def ζq (w xb hb hr : ℚ) : CI → ℚ × ℚ
  | .V1 => (-w, P.N - 17 * P.N / 5)
  | .V2 => (-w + 17 * P.N / 12, P.N)
  | .V3 => (w, P.N)
  | .V4 => (w, P.N - 10 * w)
  | .V5 => (-w + 17 * P.N / 12, P.N - 10 * w)
  | .V6 => (-w, P.N - 10 * w + 17 * P.N / 5)
  | .BF => (xb, P.N - 10 * w - hb)
  | .RF => (P.N, P.N + hr)
  | .post1 => (1 / 2, P.N + G.h₀ P)
  | .post2 => (P.N - 1 / 2, P.N + G.h₀ P + G.gPost P)
  | .blk j => (G.xC P j, P.N + G.h₀ P + G.gC P j)
  | .cL j => (G.xC P j, P.N + G.h₀ P + G.gC P j)
  | .cR j => (G.xC P j, P.N + G.h₀ P + G.gC P j)

/-- The nominal points of the chain. -/
def ζ0 (w xb hb hr : ℚ) (e : CI) : Plane :=
  ptc ((G.ζq P w xb hb hr e).1 : ℝ) ((G.ζq P w xb hb hr e).2 : ℝ)

/-- A rational dot product. -/
def dq (a b : ℚ × ℚ) : ℚ := a.1 * b.1 + a.2 * b.2

/-- The rational direction `direction (4 arctan t)`. -/
def eq4 (t : ℚ) : ℚ × ℚ := (edc t, eds t)

/-- The nominal perimeter: the weighted sum of the nominal points. -/
def P0q (w xb hb hr : ℚ) : ℚ :=
  let z := G.ζq P w xb hb hr
  let eκ : ℚ × ℚ := (5 / 13, 12 / 13)
  let ea := eq4 (21 * P.p / 80)
  let eb := eq4 (P.p / 4)
  let eR := eq4 (-(P.p / 8))
  let eθ := fun j => eq4 (G.tIn P.D j)
  dq (eκ - ea) (z .V2) + dq (ea - eθ 0) (z .post1) +
    ∑ j ∈ Finset.range P.m, dq (eθ j - eθ (j + 1)) (z (.blk j)) +
    dq (eθ P.m - eR) (z .post2) + dq (eR - (eb.1, -eb.2)) (z .RF) +
    dq ((eb.1, -eb.2) - (0, -1)) (z .V3) + dq ((0, -1) - (-eb.1, -eb.2)) (z .V4) +
    dq ((-eb.1, -eb.2) - (-ea.1, ea.2)) (z .BF) + dq ((-ea.1, ea.2) - (-eκ.1, eκ.2)) (z .V5) +
    dq ((-eκ.1, eκ.2) - (0, 1)) (z .V6) + dq ((0, 1) - eκ) (z .V1)

theorem zero_dotp (x : Plane) : dotp 0 x = 0 := by rw [dotp_comm, dotp_zero]

theorem dotp_cast (u : Plane) (a b : ℚ × ℚ) (h0 : u 0 = a.1) (h1 : u 1 = a.2) :
    dotp u (ptc (b.1 : ℝ) (b.2 : ℝ)) = (dq a b : ℝ) := by
  rw [dotp_ptc, h0, h1]; unfold dq; push_cast; ring

theorem dir4 (t : ℚ) : direction (4 * arctan (t : ℝ)) 0 = ((eq4 t).1 : ℝ) ∧
    direction (4 * arctan (t : ℝ)) 1 = ((eq4 t).2 : ℝ) :=
  ⟨by rw [dir_zero, cos_cut]; rfl, by rw [dir_one, sin_cut]; rfl⟩

/-- **The nominal perimeter is rational.** -/
theorem P0q_cast (w xb hb hr : ℚ) (φ : ℕ → ℝ) :
    twtI (chainW κF (θa P) (θR1 P) (θb P) (θr G P) φ G.cuts.length P.m) (G.ζ0 P w xb hb hr) =
      (G.P0q P w xb hb hr : ℝ) := by
  rw [twtI_chainW_φ φ (fun j => θr G P (j + 1)) _ (fun j => rfl)]
  unfold chainW roofW
  simp only [twtI_append, twtI_cons, twtI_nil, twtI_blocksW, twtI_blkW, sub_self, zero_dotp,
    add_zero]
  have hblk : ∀ j ∈ Finset.range P.m,
      (if j < G.cuts.length then
        dotp (direction (θr G P j) - direction (θr G P (j + 1))) (G.ζ0 P w xb hb hr (.cL j))
      else dotp (direction (θr G P j) - direction (θr G P (j + 1))) (G.ζ0 P w xb hb hr (.blk j))) =
        (dq (eq4 (G.tIn P.D j) - eq4 (G.tIn P.D (j + 1))) (G.ζq P w xb hb hr (.blk j)) : ℝ) := by
    intro j _
    have e : ∀ e' : CI, e' = .cL j ∨ e' = .blk j →
        dotp (direction (θr G P j) - direction (θr G P (j + 1))) (G.ζ0 P w xb hb hr e') =
          (dq (eq4 (G.tIn P.D j) - eq4 (G.tIn P.D (j + 1))) (G.ζq P w xb hb hr (.blk j)) : ℝ) := by
      rintro e' (rfl | rfl) <;>
      · refine dotp_cast _ _ _ ?_ ?_ <;>
        simp only [θr, PiLp.sub_apply, (dir4 _).1, (dir4 _).2, Prod.fst_sub, Prod.snd_sub,
          Rat.cast_sub]
    split_ifs
    · exact e _ (Or.inl rfl)
    · exact e _ (Or.inr rfl)
  rw [Finset.sum_congr rfl hblk]
  have c1 : cos (-(π / 2)) = 0 := by rw [cos_neg, cos_pi_div_two]
  have s1 : sin (-(π / 2)) = -1 := by rw [sin_neg, sin_pi_div_two]
  have c2 : cos (-(3 * π / 2)) = 0 := by
    rw [cos_neg, show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]
  have s2 : sin (-(3 * π / 2)) = 1 := by
    rw [sin_neg, show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two, neg_neg]
  have c3 : ∀ x, cos (-π - x) = -cos x := fun x => by
    rw [show -π - x = -(x + π) by ring, cos_neg, cos_add_pi]
  have s3 : ∀ x, sin (-π - x) = sin x := fun x => by
    rw [show -π - x = -(x + π) by ring, sin_neg, sin_add_pi, neg_neg]
  have ha := dir4 (21 * P.p / 80)
  have hb := dir4 (P.p / 4)
  have hR := dir4 (-(P.p / 8))
  have h0 := dir4 (G.tIn P.D 0)
  have hm := dir4 (G.tIn P.D P.m)
  simp only [dir_zero, dir_one] at ha hb hR h0 hm
  simp only [ζ0, dotp_ptc, PiLp.sub_apply, dir_zero, dir_one, cos_neg, sin_neg, c1, s1, c2, s2,
    c3, s3, cos_sub_pi, sin_sub_pi, cos_sub_two_pi, sin_sub_two_pi, cos_κF, sin_κF, θa, θb, θR1,
    θr, ha.1, ha.2, hb.1, hb.2, hR.1, hR.2, h0.1, h0.2, hm.1, hm.2]
  unfold P0q dq ζq eq4
  simp only [Prod.mk_sub_mk]
  push_cast
  ring

end GSys

end

end Hull.Per
