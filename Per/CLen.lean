import Per.WalkUp
import Per.Nom

/-!
# The length of the clipped nominal outline (completeness of the perimeter reduction)

The outline of the completeness placement: an upper concave polyline `Uc` through the frame
vertices `V1, V2`, the first post, the corners of the blocks, the last post, the raised corner `RF`
of the right filler and `V3`, and a lower convex polyline `Lc = [V6, V5, BF, V4]`. At a cut block
`j` with amounts `X j, Y j` (not both zero) the corner `z j` is replaced by the two points
`z j - κ X j d j` and `z j + κ Y j d (j + 1)`, where `d j` is the unit roof direction entering
block `j`. The amounts satisfy `ClipOK`: `0 < κ` (so that the two clip points are distinct),
`0 ≤ X j, Y j` and `κ X j, κ Y j ≤ 1` at the cuts; the closing parameters are those of
`Per/LayRoof.lean` (`w = wF`, `xb`, `hb`, `hr = h₀ + J`) under `RoofPar`.

* `incr_Uc`, `conc_Uc`, `incr_Lc`, `cvx_Lc`: the polylines are strictly increasing in `x`, the
  upper one concave and the lower one convex.
* **The length identity** (`len_eq`): the two polylines and the two vertical sides have total
  length `P0q + κ ∑ clip σ (X j) (Y j)`. Every nominal edge is a nonnegative multiple of a unit
  rational direction, so its length is the dot product with that direction, and the nominal sum
  is `P0q` by summation by parts; a clip replaces the two pieces `κ X`, `κ Y` of the edges at the
  corner by the segment `κ (X d j + Y d (j + 1))` of length `κ (X + Y + clip σ X Y)` (the turn at
  a cut has cosine `ec σ`).
* The envelope: `Up Uc` at its points and below `N + 5 N p` over `[0, A]` (`up_rim5`, `up_rim`);
  `Dn Lc` at its points, above `V6` over `[-w, w]` (`dn_high`) and above the base over
  `[-w + A, w]` (`dn_base`); the ends of both polylines.
* `per_le`: with `per_le_env` (Per/WalkUp.lean), the hull of a finite set between the two
  polylines has perimeter at most `P0q + κ ∑ clip σ (X j) (Y j)`.
-/

open Real Hull.Cham

namespace Hull.Per

noncomputable section

namespace CLen

/-! ## Appending a point to a polyline -/

theorem segs_concat : ∀ (L : List (ℝ × ℝ)) (q b : ℝ × ℝ), L.getLast? = some q →
    segs (L ++ [b]) = segs L ++ [(q, b)]
  | [], _, _, h => by simp at h
  | [a], q, b, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h; rfl
  | a :: c :: t, q, b, h => by
    rw [List.getLast?_cons_cons] at h
    have ih := segs_concat (c :: t) q b h
    show (a, c) :: segs (c :: t ++ [b]) = (a, c) :: segs (c :: t) ++ [(q, b)]
    rw [ih]; rfl

theorem plen_concat {L : List (ℝ × ℝ)} {q : ℝ × ℝ} (h : L.getLast? = some q) (b : ℝ × ℝ) :
    plen (L ++ [b]) = plen L + √((b.1 - q.1) ^ 2 + (b.2 - q.2) ^ 2) := by
  unfold plen; rw [segs_concat L q b h]; simp

theorem sls_concat {L : List (ℝ × ℝ)} {q : ℝ × ℝ} (h : L.getLast? = some q) (b : ℝ × ℝ) :
    sls (L ++ [b]) = sls L ++ [sl q b] := by
  unfold sls; rw [segs_concat L q b h]; simp

/-- A concave increasing polyline ending at `q`, all of whose slopes are at least `c`. -/
structure Inv (L : List (ℝ × ℝ)) (q : ℝ × ℝ) (c : ℝ) : Prop where
  last : L.getLast? = some q
  incr : Incr L
  conc : Conc L
  lb : ∀ s ∈ sls L, c ≤ s

theorem inv_single (a : ℝ × ℝ) (c : ℝ) : Inv [a] a c :=
  ⟨rfl, List.isChain_singleton _, by simp [Conc, sls, segs], by simp [sls, segs]⟩

theorem Inv.mono {L : List (ℝ × ℝ)} {q : ℝ × ℝ} {c c' : ℝ} (h : Inv L q c) (hc : c' ≤ c) :
    Inv L q c' :=
  ⟨h.last, h.incr, h.conc, fun s hs => hc.trans (h.lb s hs)⟩

theorem Inv.snoc {L : List (ℝ × ℝ)} {q : ℝ × ℝ} {c : ℝ} (h : Inv L q c) {b : ℝ × ℝ}
    (hx : q.1 < b.1) (hs : sl q b ≤ c) : Inv (L ++ [b]) b (sl q b) := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rw [Incr, List.isChain_append]
    refine ⟨h.incr, List.isChain_singleton _, fun x hx' y hy => ?_⟩
    rw [h.last, Option.mem_def, Option.some.injEq] at hx'
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hx' hy; exact hx
  · unfold Conc
    rw [sls_concat h.last, List.pairwise_append]
    refine ⟨h.conc, List.pairwise_singleton _ _, fun s hs' t ht => ?_⟩
    rw [List.mem_singleton] at ht; subst ht
    exact hs.trans (h.lb s hs')
  · intro s hs'
    rw [sls_concat h.last, List.mem_append, List.mem_singleton] at hs'
    rcases hs' with hs' | rfl
    · exact hs.trans (h.lb _ hs')
    · exact le_rfl

/-! ## Edges along a unit direction -/

/-- An edge `(dx, dy)` along the unit direction `(c, s)`, `c > 0`, has length `c dx + s dy`. -/
theorem edge_len {c s dx dy : ℝ} (hu : c ^ 2 + s ^ 2 = 1) (hc : 0 < c) (hdx : 0 ≤ dx)
    (hdy : dy = dx * (s / c)) : √(dx ^ 2 + dy ^ 2) = c * dx + s * dy := by
  have e1 : dx ^ 2 + dy ^ 2 = (dx / c) ^ 2 := by
    rw [hdy]; field_simp; linear_combination dx ^ 2 * hu
  have e2 : c * dx + s * dy = dx / c := by
    rw [hdy]; field_simp; linear_combination dx * hu
  rw [e1, e2, Real.sqrt_sq (div_nonneg hdx hc.le)]

theorem edge_sl {q b : ℝ × ℝ} {m : ℝ} (hx : q.1 < b.1) (hy : b.2 - q.2 = (b.1 - q.1) * m) :
    sl q b = m := by
  unfold sl; rw [hy, mul_div_cancel_left₀ _ (sub_ne_zero.2 hx.ne')]

/-- The mediant of two slopes lies between them. -/
theorem mediant {a1 a2 b1 b2 X Y : ℝ} (ha : 0 < a1) (hb : 0 < b1) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hXY : 0 < X * a1 + Y * b1) (hab : b2 / b1 ≤ a2 / a1) :
    b2 / b1 ≤ (X * a2 + Y * b2) / (X * a1 + Y * b1) ∧
      (X * a2 + Y * b2) / (X * a1 + Y * b1) ≤ a2 / a1 := by
  rw [div_le_div_iff₀ hb ha] at hab
  constructor
  · rw [div_le_div_iff₀ hb hXY]; nlinarith [mul_le_mul_of_nonneg_left hab hX]
  · rw [div_le_div_iff₀ hXY ha]; nlinarith [mul_le_mul_of_nonneg_left hab hY]

/-- An edge along the unit direction `(c, s)`: its slope and length. -/
theorem edge {q b : ℝ × ℝ} {c s : ℝ} (hu : c ^ 2 + s ^ 2 = 1) (hc : 0 < c) (hx : q.1 < b.1)
    (hy : b.2 - q.2 = (b.1 - q.1) * (s / c)) :
    sl q b = s / c ∧ √((b.1 - q.1) ^ 2 + (b.2 - q.2) ^ 2) = c * (b.1 - q.1) + s * (b.2 - q.2) :=
  ⟨edge_sl hx hy, edge_len hu hc (sub_nonneg.2 hx.le) hy⟩

/-- A nominal edge `Z → Z'` along the unit direction `(c, s)`, shortened by `a1` at the start and
by `a2` at the end. -/
theorem shorten {q b Z Z' : ℝ × ℝ} {c s a1 a2 : ℝ} (hu : c ^ 2 + s ^ 2 = 1) (hc : 0 < c)
    (hpar : Z'.2 - Z.2 = (Z'.1 - Z.1) * (s / c))
    (hq1 : q.1 = Z.1 + a1 * c) (hq2 : q.2 = Z.2 + a1 * s)
    (hb1 : b.1 = Z'.1 - a2 * c) (hb2 : b.2 = Z'.2 - a2 * s)
    (hpos : (a1 + a2) * c < Z'.1 - Z.1) :
    q.1 < b.1 ∧ sl q b = s / c ∧
      √((b.1 - q.1) ^ 2 + (b.2 - q.2) ^ 2) = c * (Z'.1 - Z.1) + s * (Z'.2 - Z.2) - (a1 + a2) := by
  have hx : q.1 < b.1 := by rw [hq1, hb1]; linarith
  have hy : b.2 - q.2 = (b.1 - q.1) * (s / c) := by
    rw [hq1, hq2, hb1, hb2]
    have : Z'.2 = Z.2 + (Z'.1 - Z.1) * (s / c) := by linarith
    rw [this]; field_simp; ring
  obtain ⟨e1, e2⟩ := edge hu hc hx hy
  refine ⟨hx, e1, ?_⟩
  rw [e2, hq1, hq2, hb1, hb2]
  linear_combination (-(a1 + a2)) * hu

/-- The segment `κ (x (c, s) + y (c', s'))` between two unit directions at an angle of cosine
`e`. -/
theorem inner_seg {q b : ℝ × ℝ} {c s c' s' e es κ x y : ℝ} (hu : c ^ 2 + s ^ 2 = 1)
    (hu' : c' ^ 2 + s' ^ 2 = 1) (hdot : c * c' + s * s' = e) (he : e ^ 2 + es ^ 2 = 1)
    (hc : 0 < c) (hc' : 0 < c') (hκ : 0 < κ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x + y)
    (hb1 : b.1 - q.1 = κ * (x * c + y * c')) (hb2 : b.2 - q.2 = κ * (x * s + y * s'))
    (hsl : s' / c' ≤ s / c) :
    q.1 < b.1 ∧ s' / c' ≤ sl q b ∧ sl q b ≤ s / c ∧
      √((b.1 - q.1) ^ 2 + (b.2 - q.2) ^ 2) = κ * √((x + y * e) ^ 2 + (y * es) ^ 2) := by
  have hm : 0 < min c c' := lt_min hc hc'
  have hpos : 0 < x * c + y * c' := by
    have := mul_le_mul_of_nonneg_left (min_le_left c c') hx
    have := mul_le_mul_of_nonneg_left (min_le_right c c') hy
    nlinarith
  have hsl' : sl q b = (x * s + y * s') / (x * c + y * c') := by
    unfold sl; rw [hb1, hb2, mul_div_mul_left _ _ hκ.ne']
  obtain ⟨m1, m2⟩ := mediant hc hc' hx hy hpos hsl
  refine ⟨by nlinarith, by rw [hsl']; exact m1, by rw [hsl']; exact m2, ?_⟩
  have e1 : (b.1 - q.1) ^ 2 + (b.2 - q.2) ^ 2 = κ ^ 2 * ((x + y * e) ^ 2 + (y * es) ^ 2) := by
    rw [hb1, hb2]
    linear_combination κ ^ 2 * (x ^ 2 * hu + y ^ 2 * hu' + 2 * x * y * hdot - y ^ 2 * he)
  rw [e1, Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ.le]

/-! ## The unit roof directions -/

theorem edc_sq_add_eds_sq (t : ℚ) : edc t ^ 2 + eds t ^ 2 = 1 := by
  rw [edc_eq, eds_eq, neg_sq]; exact Core.ec_sq_add_es_sq t

theorem edc_sq_add_eds_sq_real (t : ℚ) : (edc t : ℝ) ^ 2 + (eds t : ℝ) ^ 2 = 1 := by
  exact_mod_cast edc_sq_add_eds_sq t

theorem edc_pos {t : ℚ} (ht : |t| ≤ 1 / 10) : (0 : ℝ) < edc t := by
  have h1 := slope_den_ge ht
  have h2 : (0 : ℚ) < (1 + t ^ 2) ^ 2 := by positivity
  have : (0 : ℚ) < edc t := div_pos (by linarith) h2
  exact_mod_cast this

theorem edc_le_one (t : ℚ) : (edc t : ℝ) ≤ 1 := by
  nlinarith [edc_sq_add_eds_sq_real t, sq_nonneg (eds t : ℝ), sq_nonneg ((edc t : ℝ) - 1)]

theorem slope_cast (t : ℚ) : ((slope t : ℚ) : ℝ) = (eds t : ℝ) / (edc t : ℝ) := by
  simp [slope]

/-! ## The points -/

variable (G : GSys) (Pa : LPar)

/-- The nominal points of the chain for the closing parameters `w = wF`, `xb`, `hb`,
`hr = h₀ + J`, as real pairs. -/
def zr (e : CI) : ℝ × ℝ :=
  (((G.ζq Pa (G.wF Pa) (G.xb Pa) (G.hb Pa) (G.h₀ Pa + G.J Pa) e).1 : ℝ),
    ((G.ζq Pa (G.wF Pa) (G.xb Pa) (G.hb Pa) (G.h₀ Pa + G.J Pa) e).2 : ℝ))

@[simp] theorem zr_V1 : zr G Pa .V1 = (-(G.wF Pa : ℝ), (Pa.N : ℝ) - 17 * Pa.N / 5) := by
  simp [zr, GSys.ζq]
@[simp] theorem zr_V2 : zr G Pa .V2 = (-(G.wF Pa : ℝ) + 17 * Pa.N / 12, (Pa.N : ℝ)) := by
  simp [zr, GSys.ζq]
@[simp] theorem zr_V3 : zr G Pa .V3 = ((G.wF Pa : ℝ), (Pa.N : ℝ)) := by
  simp [zr, GSys.ζq]
@[simp] theorem zr_V4 : zr G Pa .V4 = ((G.wF Pa : ℝ), (Pa.N : ℝ) - 10 * G.wF Pa) := by
  simp [zr, GSys.ζq]
@[simp] theorem zr_V5 :
    zr G Pa .V5 = (-(G.wF Pa : ℝ) + 17 * Pa.N / 12, (Pa.N : ℝ) - 10 * G.wF Pa) := by
  simp [zr, GSys.ζq]
@[simp] theorem zr_V6 :
    zr G Pa .V6 = (-(G.wF Pa : ℝ), (Pa.N : ℝ) - 10 * G.wF Pa + 17 * Pa.N / 5) := by
  simp [zr, GSys.ζq]
@[simp] theorem zr_BF :
    zr G Pa .BF = ((G.xb Pa : ℝ), (Pa.N : ℝ) - 10 * G.wF Pa - G.hb Pa) := by
  simp [zr, GSys.ζq]
@[simp] theorem zr_RF : zr G Pa .RF = ((Pa.N : ℝ), (Pa.N : ℝ) + (G.h₀ Pa + G.J Pa)) := by
  simp [zr, GSys.ζq]
@[simp] theorem zr_post1 : zr G Pa .post1 = (1 / 2, (Pa.N : ℝ) + G.h₀ Pa) := by
  simp [zr, GSys.ζq]
@[simp] theorem zr_post2 :
    zr G Pa .post2 = ((Pa.N : ℝ) - 1 / 2, (Pa.N : ℝ) + G.h₀ Pa + G.gPost Pa) := by
  simp [zr, GSys.ζq]
@[simp] theorem zr_blk (j : ℕ) :
    zr G Pa (.blk j) = ((G.xC Pa j : ℝ), (Pa.N : ℝ) + G.h₀ Pa + G.gC Pa j) := by
  simp [zr, GSys.ζq]

/-- The unit roof direction entering block `j` (the angle `θr G Pa j`). -/
def dr (j : ℕ) : ℝ × ℝ := ((edc (G.tIn Pa.D j) : ℝ), (eds (G.tIn Pa.D j) : ℝ))

/-- The slope of the roof entering block `j`. -/
def sT (j : ℕ) : ℝ := (dr G Pa j).2 / (dr G Pa j).1

/-- The amount at block `j`: `X j` at a cut block, `0` elsewhere. -/
def eff (X : ℕ → ℝ) (j : ℕ) : ℝ := if j < G.cuts.length then X j else 0

/-- The first clip point of block `j`, `z j - κ X j d j` (the corner itself away from cuts). -/
def pM (κ : ℝ) (X : ℕ → ℝ) (j : ℕ) : ℝ × ℝ :=
  ((zr G Pa (.blk j)).1 - κ * eff G X j * (dr G Pa j).1,
    (zr G Pa (.blk j)).2 - κ * eff G X j * (dr G Pa j).2)

/-- The second clip point of block `j`, `z j + κ Y j d (j + 1)`. -/
def pP (κ : ℝ) (Y : ℕ → ℝ) (j : ℕ) : ℝ × ℝ :=
  ((zr G Pa (.blk j)).1 + κ * eff G Y j * (dr G Pa (j + 1)).1,
    (zr G Pa (.blk j)).2 + κ * eff G Y j * (dr G Pa (j + 1)).2)

/-- The points of block `j` on the upper polyline. -/
def blkPts (κ : ℝ) (X Y : ℕ → ℝ) (j : ℕ) : List (ℝ × ℝ) :=
  if j < G.cuts.length ∧ ¬ (X j = 0 ∧ Y j = 0) then [pM G Pa κ X j, pP G Pa κ Y j]
  else [zr G Pa (.blk j)]

/-- **The clipped upper polyline.** -/
def Uc (κ : ℝ) (X Y : ℕ → ℝ) : List (ℝ × ℝ) :=
  [zr G Pa .V1, zr G Pa .V2, zr G Pa .post1] ++ (List.range Pa.m).flatMap (blkPts G Pa κ X Y) ++
    [zr G Pa .post2, zr G Pa .RF, zr G Pa .V3]

/-- **The lower polyline.** -/
def Lc : List (ℝ × ℝ) := [zr G Pa .V6, zr G Pa .V5, zr G Pa .BF, zr G Pa .V4]

/-- The hypotheses on the clip: a positive scale, nonnegative amounts at the cuts, scaled by at
most `1`. -/
structure ClipOK (κ : ℝ) (X Y : ℕ → ℝ) : Prop where
  κ0 : 0 < κ
  X0 : ∀ j < G.cuts.length, 0 ≤ X j
  Y0 : ∀ j < G.cuts.length, 0 ≤ Y j
  X1 : ∀ j < G.cuts.length, κ * X j ≤ 1
  Y1 : ∀ j < G.cuts.length, κ * Y j ≤ 1

/-! ## The roof, block by block -/

/-- The upper polyline up to block `k`. -/
def R (κ : ℝ) (X Y : ℕ → ℝ) (k : ℕ) : List (ℝ × ℝ) :=
  [zr G Pa .V1, zr G Pa .V2, zr G Pa .post1] ++ (List.range k).flatMap (blkPts G Pa κ X Y)

/-- The nominal corner before block `k`. -/
def Zp : ℕ → ℝ × ℝ
  | 0 => zr G Pa .post1
  | j + 1 => zr G Pa (.blk j)

/-- The last point of `R k`. -/
def lastR (κ : ℝ) (Y : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => zr G Pa .post1
  | j + 1 => pP G Pa κ Y j

/-- The amount clipped from the start of the edge into block `k`. -/
def tailY (Y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => eff G Y j

/-- The nominal length of the edge into block `k`. -/
def nomE (k : ℕ) : ℝ :=
  (dr G Pa k).1 * ((Zp G Pa (k + 1)).1 - (Zp G Pa k).1) +
    (dr G Pa k).2 * ((Zp G Pa (k + 1)).2 - (Zp G Pa k).2)

/-- The clip increment at block `k`. -/
def clipT (X Y : ℕ → ℝ) (k : ℕ) : ℝ := Core.clip G.σ (eff G X k) (eff G Y k)

theorem R_succ (κ : ℝ) (X Y : ℕ → ℝ) (k : ℕ) :
    R G Pa κ X Y (k + 1) = R G Pa κ X Y k ++ blkPts G Pa κ X Y k := by
  simp only [R, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]

theorem Uc_eq (κ : ℝ) (X Y : ℕ → ℝ) :
    Uc G Pa κ X Y = R G Pa κ X Y Pa.m ++ [zr G Pa .post2] ++ [zr G Pa .RF] ++ [zr G Pa .V3] := by
  simp only [Uc, R, List.append_assoc, List.cons_append, List.nil_append]

/-! ## Numeric facts -/

variable {G Pa}

section Facts

theorem N6 : (6 : ℝ) ≤ Pa.N := by exact_mod_cast Pa.N_ge_six

theorem h0_eq : (G.h₀ Pa : ℝ) = Pa.a₀ * ((G.wF Pa : ℝ) - 17 * Pa.N / 12 + 1 / 2) := by
  simp [GSys.h₀, LPar.A]

theorem J_eq : (G.J Pa : ℝ) = G.gPost Pa + slope (-(Pa.p / 8)) * (1 / 2) := by
  simp [GSys.J]

theorem lastR_fst (κ : ℝ) (Y : ℕ → ℝ) (k : ℕ) :
    (lastR G Pa κ Y k).1 = (Zp G Pa k).1 + κ * tailY G Y k * (dr G Pa k).1 := by
  cases k <;> simp [lastR, Zp, tailY, pP]

theorem lastR_snd (κ : ℝ) (Y : ℕ → ℝ) (k : ℕ) :
    (lastR G Pa κ Y k).2 = (Zp G Pa k).2 + κ * tailY G Y k * (dr G Pa k).2 := by
  cases k <;> simp [lastR, Zp, tailY, pP]

/-- The nominal edge into block `k` has the slope of the roof direction. -/
theorem blk_par (k : ℕ) : (zr G Pa (.blk k)).2 - (Zp G Pa k).2 =
    ((zr G Pa (.blk k)).1 - (Zp G Pa k).1) * sT G Pa k := by
  cases k with
  | zero =>
    simp only [zr_blk, Zp, zr_post1, sT, dr, GSys.gC]
    push_cast [slope_cast]; ring
  | succ j =>
    simp only [zr_blk, Zp, sT, dr, GSys.gC]
    push_cast [slope_cast]; ring

/-- The nominal edge into the last post has the slope of the last roof direction. -/
theorem post2_par : (zr G Pa .post2).2 - (Zp G Pa Pa.m).2 =
    ((zr G Pa .post2).1 - (Zp G Pa Pa.m).1) * sT G Pa Pa.m := by
  rcases Nat.eq_zero_or_eq_succ_pred Pa.m with hm | hm
  · rw [hm]
    simp only [zr_post2, Zp, zr_post1, sT, dr, GSys.gPost, hm, Nat.zero_sub, GSys.gC]
    push_cast [slope_cast]; ring
  · rw [hm]
    simp only [zr_post2, Zp, zr_blk, sT, dr, GSys.gPost]
    rw [← hm, Nat.sub_one]
    push_cast [slope_cast]; ring

theorem dr_unit (j : ℕ) : (dr G Pa j).1 ^ 2 + (dr G Pa j).2 ^ 2 = 1 :=
  edc_sq_add_eds_sq_real _

theorem dr_le (j : ℕ) : (dr G Pa j).1 ≤ 1 := edc_le_one _

theorem sT_cast (j : ℕ) : sT G Pa j = ((slope (G.tIn Pa.D j) : ℚ) : ℝ) := by
  rw [slope_cast]; rfl

theorem sT_zero : sT G Pa 0 = 0 := by
  rw [sT_cast, GSys.tIn_zero, slope_zero, Rat.cast_zero]

variable (h : RoofPar G Pa)
include h

theorem p0 : (0 : ℝ) < Pa.p := h.angP_pos

theorem Np_le : (Pa.N : ℝ) * Pa.p ≤ 1 / 1000 := by
  have := Rat.cast_le (K := ℝ) |>.2 h.pN; push_cast at this; linarith

theorem w_gt : 7 * (Pa.N : ℝ) < G.wF Pa := by exact_mod_cast h.wF_bounds.1

theorem A_lt_w : 17 * (Pa.N : ℝ) / 12 + 1 < G.wF Pa := by
  have := Rat.cast_lt (K := ℝ) |>.2 h.A_lt_wF; unfold LPar.A at this; push_cast at this; linarith

theorem h0_ge : 5 * (Pa.N : ℝ) * Pa.p ≤ G.h₀ Pa := by exact_mod_cast h.h₀_bounds.1

theorem a0_ge : 104 * (Pa.p : ℝ) / 100 ≤ Pa.a₀ := by exact_mod_cast h.a₀_bounds.1

theorem a0_le : (Pa.a₀ : ℝ) ≤ 106 * Pa.p / 100 := by exact_mod_cast h.a₀_bounds.2

theorem b0_ge : 99 * (Pa.p : ℝ) / 100 ≤ Pa.b₀ := by exact_mod_cast h.b₀_bounds.1

theorem b0_le : (Pa.b₀ : ℝ) ≤ 101 * Pa.p / 100 := by exact_mod_cast h.b₀_bounds.2

theorem tIn_small {j : ℕ} (hj : j ≤ Pa.m) : |G.tIn Pa.D j| ≤ 1 / 10 := by
  have := h.abs_tIn_le hj; have := h.p_le; linarith

theorem dr_pos {j : ℕ} (hj : j ≤ Pa.m) : 0 < (dr G Pa j).1 := edc_pos (tIn_small h hj)

theorem sT_succ_le {j : ℕ} (hj : j < Pa.m) : sT G Pa (j + 1) ≤ sT G Pa j := by
  rw [sT_cast, sT_cast]
  exact_mod_cast slope_le_slope (tIn_small h hj) (tIn_small h hj.le)
    (GSys.tIn_succ_le h.σ0 h.cσ_half h.D0 h.γ1 j)

/-- At a cut the two roof directions make the angle of `e(σ)`. -/
theorem dr_dot_cut {j : ℕ} (hj : j < G.cuts.length) :
    (dr G Pa j).1 * (dr G Pa (j + 1)).1 + (dr G Pa j).2 * (dr G Pa (j + 1)).2 =
      (Core.ec G.σ : ℝ) := by
  have hc : ∀ i, cos (θr G Pa i) = (dr G Pa i).1 := fun i => by
    simp only [θr, cos_four_arctan, dr, edc]; push_cast; ring
  have hs : ∀ i, sin (θr G Pa i) = (dr G Pa i).2 := fun i => by
    simp only [θr, sin_four_arctan, dr, eds]; push_cast; ring
  rw [← h.cos_θr_cut hj, cos_sub, hc, hc, hs, hs]

theorem blk_dx (k : ℕ) : 5 ≤ (zr G Pa (.blk k)).1 - (Zp G Pa k).1 := by
  cases k with
  | zero =>
    have := (h.xC_mem 0).1
    simp only [zr_blk, Zp, zr_post1]
    have : (6 : ℝ) < G.xC Pa 0 := by exact_mod_cast (by simpa using this)
    linarith
  | succ j =>
    have h1 := (h.xC_mem (j + 1)).1
    have h2 := (h.xC_mem j).2
    simp only [zr_blk, Zp]
    have h1' : (12 * ((j + 1 : ℕ) : ℝ) + 6) < G.xC Pa (j + 1) := by exact_mod_cast h1
    have h2' : (G.xC Pa j : ℝ) < 12 * (j : ℝ) + 8 := by exact_mod_cast h2
    push_cast at h1'
    linarith

theorem post2_dx : 5 ≤ (zr G Pa .post2).1 - (Zp G Pa Pa.m).1 := by
  have hN : (Pa.N : ℝ) = 12 * Pa.m + 6 := by exact_mod_cast Pa.N_cast
  rcases Nat.eq_zero_or_pos Pa.m with hm | hm
  · rw [hm]; rw [hm] at hN; simp only [zr_post2, Zp, zr_post1]; push_cast at hN; linarith
  · obtain ⟨j, hj⟩ : ∃ j, Pa.m = j + 1 := ⟨Pa.m - 1, by omega⟩
    rw [hj]; rw [hj] at hN
    simp only [zr_post2, Zp, zr_blk]
    have h2' : (G.xC Pa j : ℝ) < 12 * (j : ℝ) + 8 := by exact_mod_cast (h.xC_mem j).2
    push_cast at hN; linarith

end Facts

/-! ## The clip amounts -/

section Clip

variable {κ : ℝ} {X Y : ℕ → ℝ}

theorem eff_nn {Z : ℕ → ℝ} (hZ : ∀ j < G.cuts.length, 0 ≤ Z j) (j : ℕ) : 0 ≤ eff G Z j := by
  unfold eff; split_ifs with hj
  · exact hZ j hj
  · exact le_rfl

theorem eff_le {Z : ℕ → ℝ} (hZ : ∀ j < G.cuts.length, κ * Z j ≤ 1) (j : ℕ) :
    κ * eff G Z j ≤ 1 := by
  unfold eff; split_ifs with hj
  · exact hZ j hj
  · simp

theorem tailY_nn (hc : ClipOK G κ X Y) (k : ℕ) : 0 ≤ tailY G Y k := by
  cases k
  · exact le_rfl
  · exact eff_nn hc.Y0 _

theorem tailY_le (hc : ClipOK G κ X Y) (k : ℕ) : κ * tailY G Y k ≤ 1 := by
  cases k
  · simp [tailY]
  · exact eff_le hc.Y1 _

theorem eff_of_lt {Z : ℕ → ℝ} {j : ℕ} (hj : j < G.cuts.length) : eff G Z j = Z j := if_pos hj

/-- **The edge into block `k`**, shortened at both ends. -/
theorem first_pt (h : RoofPar G Pa) (hc : ClipOK G κ X Y) {k : ℕ} (hk : k < Pa.m) :
    (lastR G Pa κ Y k).1 < (pM G Pa κ X k).1 ∧
      sl (lastR G Pa κ Y k) (pM G Pa κ X k) = sT G Pa k ∧
      √(((pM G Pa κ X k).1 - (lastR G Pa κ Y k).1) ^ 2 +
          ((pM G Pa κ X k).2 - (lastR G Pa κ Y k).2) ^ 2) =
        nomE G Pa k - (κ * tailY G Y k + κ * eff G X k) := by
  have hc0 := dr_pos h hk.le
  have hc1 := dr_le (G := G) (Pa := Pa) k
  have ht1 := tailY_le hc k
  have ht0 := tailY_nn hc k
  have he1 := eff_le hc.X1 k
  have he0 := eff_nn hc.X0 k
  have hdx := blk_dx h k
  have := mul_nonneg hc.κ0.le ht0
  have := mul_nonneg hc.κ0.le he0
  have hpos : (κ * tailY G Y k + κ * eff G X k) * (dr G Pa k).1 <
      (zr G Pa (.blk k)).1 - (Zp G Pa k).1 := by nlinarith
  obtain ⟨r1, r2, r3⟩ := shorten (q := lastR G Pa κ Y k) (b := pM G Pa κ X k) (dr_unit k) hc0
    (blk_par k) (lastR_fst κ Y k) (lastR_snd κ Y k) (by simp only [pM])
    (by simp only [pM]) hpos
  exact ⟨r1, r2, by rw [r3]; rfl⟩

/-- **The clip segment of a cut block.** -/
theorem inner_pt (h : RoofPar G Pa) (hc : ClipOK G κ X Y) {k : ℕ}
    (hk : k < G.cuts.length ∧ ¬ (X k = 0 ∧ Y k = 0)) :
    (pM G Pa κ X k).1 < (pP G Pa κ Y k).1 ∧
      sT G Pa (k + 1) ≤ sl (pM G Pa κ X k) (pP G Pa κ Y k) ∧
      sl (pM G Pa κ X k) (pP G Pa κ Y k) ≤ sT G Pa k ∧
      √(((pP G Pa κ Y k).1 - (pM G Pa κ X k).1) ^ 2 +
          ((pP G Pa κ Y k).2 - (pM G Pa κ X k).2) ^ 2) =
        κ * eff G X k + κ * eff G Y k + κ * clipT G X Y k := by
  have hkm : k + 1 ≤ Pa.m := lt_of_lt_of_le hk.1 h.cuts
  have hx := hc.X0 k hk.1
  have hy := hc.Y0 k hk.1
  have hxy : 0 < X k + Y k := by
    rcases hx.lt_or_eq with hx' | hx'
    · linarith
    · rcases hy.lt_or_eq with hy' | hy'
      · linarith
      · exact absurd ⟨hx'.symm, hy'.symm⟩ hk.2
  have hec : (Core.ec G.σ : ℝ) ^ 2 + (Core.es G.σ : ℝ) ^ 2 = 1 := by
    exact_mod_cast Core.ec_sq_add_es_sq G.σ
  obtain ⟨r1, r2, r3, r4⟩ := inner_seg (q := pM G Pa κ X k) (b := pP G Pa κ Y k)
    (dr_unit k) (dr_unit (k + 1)) (dr_dot_cut h hk.1) hec (dr_pos h (by omega)) (dr_pos h hkm)
    hc.κ0 hx hy hxy (by simp only [pM, pP, eff_of_lt hk.1]; ring)
    (by simp only [pM, pP, eff_of_lt hk.1]; ring) (sT_succ_le h (by omega))
  refine ⟨r1, r2, r3, ?_⟩
  rw [r4, clipT, eff_of_lt hk.1, eff_of_lt hk.1, Core.clip]
  ring

end Clip

/-! ## The fixed edges -/

section Fixed

variable (h : RoofPar G Pa)
include h

theorem small_a : |21 * Pa.p / 80| ≤ 1 / 10 := by
  have := h.p0; have := h.p_le
  rw [abs_of_pos (by positivity)]; linarith

theorem small_b : |Pa.p / 4| ≤ 1 / 10 := by
  have := h.p0; have := h.p_le
  rw [abs_of_pos (by positivity)]; linarith

theorem small_R : |-(Pa.p / 8)| ≤ 1 / 10 := by
  have := h.p0; have := h.p_le
  rw [abs_neg, abs_of_pos (by positivity)]; linarith

omit h in
theorem a0_cast : (Pa.a₀ : ℝ) = (eds (21 * Pa.p / 80) : ℝ) / (edc (21 * Pa.p / 80) : ℝ) :=
  slope_cast _

omit h in
theorem b0_cast : (Pa.b₀ : ℝ) = (eds (Pa.p / 4) : ℝ) / (edc (Pa.p / 4) : ℝ) :=
  slope_cast _

omit h in
theorem N_pos : (0 : ℝ) < Pa.N := by linarith [N6 (Pa := Pa)]

omit h in
theorem e_V1V2 : (zr G Pa .V1).1 < (zr G Pa .V2).1 ∧
    sl (zr G Pa .V1) (zr G Pa .V2) = (12 / 13) / (5 / 13) ∧
    √(((zr G Pa .V2).1 - (zr G Pa .V1).1) ^ 2 + ((zr G Pa .V2).2 - (zr G Pa .V1).2) ^ 2) =
      5 / 13 * ((zr G Pa .V2).1 - (zr G Pa .V1).1) +
        12 / 13 * ((zr G Pa .V2).2 - (zr G Pa .V1).2) := by
  have hN := N_pos (Pa := Pa)
  have hx : (zr G Pa .V1).1 < (zr G Pa .V2).1 := by simp only [zr_V1, zr_V2]; linarith
  exact ⟨hx, edge (by norm_num) (by norm_num) hx (by simp only [zr_V1, zr_V2]; ring)⟩

theorem e_V2post1 : (zr G Pa .V2).1 < (zr G Pa .post1).1 ∧
    sl (zr G Pa .V2) (zr G Pa .post1) = (eds (21 * Pa.p / 80) : ℝ) / (edc (21 * Pa.p / 80) : ℝ) ∧
    √(((zr G Pa .post1).1 - (zr G Pa .V2).1) ^ 2 + ((zr G Pa .post1).2 - (zr G Pa .V2).2) ^ 2) =
      (edc (21 * Pa.p / 80) : ℝ) * ((zr G Pa .post1).1 - (zr G Pa .V2).1) +
        (eds (21 * Pa.p / 80) : ℝ) * ((zr G Pa .post1).2 - (zr G Pa .V2).2) := by
  have hA := A_lt_w h
  have hx : (zr G Pa .V2).1 < (zr G Pa .post1).1 := by simp only [zr_V2, zr_post1]; linarith
  refine ⟨hx, edge (edc_sq_add_eds_sq_real _) (edc_pos (small_a h)) hx ?_⟩
  simp only [zr_V2, zr_post1]
  rw [h0_eq, a0_cast]; ring

theorem e_post2RF : (zr G Pa .post2).1 < (zr G Pa .RF).1 ∧
    sl (zr G Pa .post2) (zr G Pa .RF) = (eds (-(Pa.p / 8)) : ℝ) / (edc (-(Pa.p / 8)) : ℝ) ∧
    √(((zr G Pa .RF).1 - (zr G Pa .post2).1) ^ 2 + ((zr G Pa .RF).2 - (zr G Pa .post2).2) ^ 2) =
      (edc (-(Pa.p / 8)) : ℝ) * ((zr G Pa .RF).1 - (zr G Pa .post2).1) +
        (eds (-(Pa.p / 8)) : ℝ) * ((zr G Pa .RF).2 - (zr G Pa .post2).2) := by
  have hx : (zr G Pa .post2).1 < (zr G Pa .RF).1 := by simp only [zr_post2, zr_RF]; linarith
  refine ⟨hx, edge (edc_sq_add_eds_sq_real _) (edc_pos (small_R h)) hx ?_⟩
  simp only [zr_post2, zr_RF]
  rw [J_eq, slope_cast]; ring

theorem close_real : (G.h₀ Pa : ℝ) + G.J Pa = Pa.b₀ * ((G.wF Pa : ℝ) - Pa.N) := by
  have hcl := congrArg (fun q : ℚ => (q : ℝ)) h.wF_close
  simp only [LPar.A] at hcl
  push_cast at hcl
  rw [h0_eq]; linarith

theorem e_RFV3 : (zr G Pa .RF).1 < (zr G Pa .V3).1 ∧
    sl (zr G Pa .RF) (zr G Pa .V3) = (-(eds (Pa.p / 4) : ℝ)) / (edc (Pa.p / 4) : ℝ) ∧
    √(((zr G Pa .V3).1 - (zr G Pa .RF).1) ^ 2 + ((zr G Pa .V3).2 - (zr G Pa .RF).2) ^ 2) =
      (edc (Pa.p / 4) : ℝ) * ((zr G Pa .V3).1 - (zr G Pa .RF).1) +
        (-(eds (Pa.p / 4) : ℝ)) * ((zr G Pa .V3).2 - (zr G Pa .RF).2) := by
  have hw := w_gt h
  have hN := N_pos (Pa := Pa)
  have hx : (zr G Pa .RF).1 < (zr G Pa .V3).1 := by simp only [zr_RF, zr_V3]; linarith
  refine ⟨hx, edge (by rw [neg_sq]; exact edc_sq_add_eds_sq_real _) (edc_pos (small_b h)) hx ?_⟩
  simp only [zr_RF, zr_V3]
  have := close_real h
  rw [b0_cast] at this
  linear_combination -this

omit h in
theorem e_V6V5 : (zr G Pa .V6).1 < (zr G Pa .V5).1 ∧
    sl (zr G Pa .V6) (zr G Pa .V5) = (-(12 / 13)) / (5 / 13) ∧
    √(((zr G Pa .V5).1 - (zr G Pa .V6).1) ^ 2 + ((zr G Pa .V5).2 - (zr G Pa .V6).2) ^ 2) =
      5 / 13 * ((zr G Pa .V5).1 - (zr G Pa .V6).1) +
        (-(12 / 13)) * ((zr G Pa .V5).2 - (zr G Pa .V6).2) := by
  have hN := N_pos (Pa := Pa)
  have hx : (zr G Pa .V6).1 < (zr G Pa .V5).1 := by simp only [zr_V6, zr_V5]; linarith
  exact ⟨hx, edge (by norm_num) (by norm_num) hx (by simp only [zr_V6, zr_V5]; ring)⟩

theorem xb_pos' : (0 : ℝ) < G.xb Pa := by exact_mod_cast h.xb_pos

theorem xb_lt' : (G.xb Pa : ℝ) < 17 * Pa.N / 12 := by
  have := Rat.cast_lt (K := ℝ) |>.2 h.xb_lt; unfold LPar.A at this; push_cast at this; linarith

theorem e_V5BF : (zr G Pa .V5).1 < (zr G Pa .BF).1 ∧
    sl (zr G Pa .V5) (zr G Pa .BF) = (-(eds (21 * Pa.p / 80) : ℝ)) / (edc (21 * Pa.p / 80) : ℝ) ∧
    √(((zr G Pa .BF).1 - (zr G Pa .V5).1) ^ 2 + ((zr G Pa .BF).2 - (zr G Pa .V5).2) ^ 2) =
      (edc (21 * Pa.p / 80) : ℝ) * ((zr G Pa .BF).1 - (zr G Pa .V5).1) +
        (-(eds (21 * Pa.p / 80) : ℝ)) * ((zr G Pa .BF).2 - (zr G Pa .V5).2) := by
  have hA := A_lt_w h
  have hb := xb_pos' h
  have hx : (zr G Pa .V5).1 < (zr G Pa .BF).1 := by simp only [zr_V5, zr_BF]; linarith
  refine ⟨hx, edge (by rw [neg_sq]; exact edc_sq_add_eds_sq_real _) (edc_pos (small_a h)) hx ?_⟩
  simp only [zr_V5, zr_BF]
  have e : (G.hb Pa : ℝ) = Pa.a₀ * ((G.xb Pa : ℝ) + G.wF Pa - 17 * Pa.N / 12) := by
    simp [GSys.hb, LPar.A]
  rw [e, a0_cast]; ring

theorem e_BFV4 : (zr G Pa .BF).1 < (zr G Pa .V4).1 ∧
    sl (zr G Pa .BF) (zr G Pa .V4) = (eds (Pa.p / 4) : ℝ) / (edc (Pa.p / 4) : ℝ) ∧
    √(((zr G Pa .V4).1 - (zr G Pa .BF).1) ^ 2 + ((zr G Pa .V4).2 - (zr G Pa .BF).2) ^ 2) =
      (edc (Pa.p / 4) : ℝ) * ((zr G Pa .V4).1 - (zr G Pa .BF).1) +
        (eds (Pa.p / 4) : ℝ) * ((zr G Pa .V4).2 - (zr G Pa .BF).2) := by
  have hA := A_lt_w h
  have hb := xb_lt' h
  have hx : (zr G Pa .BF).1 < (zr G Pa .V4).1 := by simp only [zr_BF, zr_V4]; linarith
  refine ⟨hx, edge (edc_sq_add_eds_sq_real _) (edc_pos (small_b h)) hx ?_⟩
  simp only [zr_BF, zr_V4]
  have e : (G.hb Pa : ℝ) = Pa.b₀ * ((G.wF Pa : ℝ) - G.xb Pa) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) h.hb_eq; push_cast at this; exact this
  rw [e, b0_cast]; ring

theorem base_inv : Inv [zr G Pa .V1, zr G Pa .V2, zr G Pa .post1] (zr G Pa .post1) (sT G Pa 0) := by
  obtain ⟨x1, s1, -⟩ := e_V1V2 (G := G) (Pa := Pa)
  obtain ⟨x2, s2, -⟩ := e_V2post1 h
  have ha1 := a0_le h
  have ha0 := a0_ge h
  have hp := h.angP_pos
  have hp1 := h.angP_le
  rw [← a0_cast] at s2
  have I1 := (inv_single (zr G Pa .V1) (sl (zr G Pa .V1) (zr G Pa .V2))).snoc x1 le_rfl
  have I2 := I1.snoc x2 (by rw [s1, s2]; norm_num; linarith)
  refine I2.mono ?_
  rw [sT_zero, s2]; linarith

end Fixed

/-! ## The roof -/

section Roof

variable {κ : ℝ} {X Y : ℕ → ℝ}

/-- **The roof up to block `k`**: concave, increasing, with slopes at least that of the roof
entering block `k`, and of length the nominal one plus the clip increments, plus the piece
`κ Y` of the last clip. -/
theorem roof (h : RoofPar G Pa) (hc : ClipOK G κ X Y) : ∀ k, k ≤ Pa.m →
    Inv (R G Pa κ X Y k) (lastR G Pa κ Y k) (sT G Pa k) ∧
    plen (R G Pa κ X Y k) = plen [zr G Pa .V1, zr G Pa .V2, zr G Pa .post1] +
      ∑ j ∈ Finset.range k, nomE G Pa j + κ * ∑ j ∈ Finset.range k, clipT G X Y j +
        κ * tailY G Y k
  | 0, _ => by
    have e : R G Pa κ X Y 0 = [zr G Pa .V1, zr G Pa .V2, zr G Pa .post1] := by simp [R]
    rw [e]
    exact ⟨base_inv h, by simp [tailY]⟩
  | k + 1, hk => by
    obtain ⟨hI, hL⟩ := roof h hc k (by omega)
    have hk' : k < Pa.m := by omega
    obtain ⟨f1, f2, f3⟩ := first_pt h hc hk'
    rw [R_succ]
    have I1 := hI.snoc f1 (by rw [f2])
    rw [f2] at I1
    by_cases hcl : k < G.cuts.length ∧ ¬ (X k = 0 ∧ Y k = 0)
    · have hb : blkPts G Pa κ X Y k = [pM G Pa κ X k] ++ [pP G Pa κ Y k] := by
        simp [blkPts, hcl]
      rw [hb, ← List.append_assoc]
      obtain ⟨g1, g2, g3, g4⟩ := inner_pt h hc hcl
      have I2 := I1.snoc g1 g3
      refine ⟨I2.mono g2, ?_⟩
      rw [plen_concat I1.last, plen_concat hI.last, hL, f3, g4, Finset.sum_range_succ,
        Finset.sum_range_succ]
      simp only [tailY]
      ring
    · have h0 : eff G X k = 0 ∧ eff G Y k = 0 := by
        unfold eff
        by_cases hk2 : k < G.cuts.length
        · have : X k = 0 ∧ Y k = 0 := by
            by_contra hn; exact hcl ⟨hk2, hn⟩
          simp [hk2, this.1, this.2]
        · simp [hk2]
      have hpM : pM G Pa κ X k = zr G Pa (.blk k) := by simp [pM, h0.1]
      have hpP : pP G Pa κ Y k = zr G Pa (.blk k) := by simp [pP, h0.2]
      have hb : blkPts G Pa κ X Y k = [pM G Pa κ X k] := by
        unfold blkPts; rw [if_neg hcl, hpM]
      rw [hb]
      refine ⟨?_, ?_⟩
      · have : lastR G Pa κ Y (k + 1) = pM G Pa κ X k := by
          show pP G Pa κ Y k = _; rw [hpM, hpP]
        rw [this]; exact I1.mono (sT_succ_le h hk')
      · rw [plen_concat hI.last, hL, f3, Finset.sum_range_succ, Finset.sum_range_succ]
        have hcT : clipT G X Y k = 0 := by simp [clipT, h0.1, h0.2, Core.clip]
        simp only [tailY, hcT, h0.1, h0.2]; ring

/-- The edge from the last block into the last post. -/
theorem e_last (h : RoofPar G Pa) (hc : ClipOK G κ X Y) :
    (lastR G Pa κ Y Pa.m).1 < (zr G Pa .post2).1 ∧
      sl (lastR G Pa κ Y Pa.m) (zr G Pa .post2) = sT G Pa Pa.m ∧
      √(((zr G Pa .post2).1 - (lastR G Pa κ Y Pa.m).1) ^ 2 +
          ((zr G Pa .post2).2 - (lastR G Pa κ Y Pa.m).2) ^ 2) =
        (dr G Pa Pa.m).1 * ((zr G Pa .post2).1 - (Zp G Pa Pa.m).1) +
          (dr G Pa Pa.m).2 * ((zr G Pa .post2).2 - (Zp G Pa Pa.m).2) -
            (κ * tailY G Y Pa.m + 0) := by
  have hc0 := dr_pos h (le_refl Pa.m)
  have hc1 := dr_le (G := G) (Pa := Pa) Pa.m
  have ht1 := tailY_le hc Pa.m
  have ht0 := tailY_nn hc Pa.m
  have hdx := post2_dx h
  have := mul_nonneg hc.κ0.le ht0
  have hpos : (κ * tailY G Y Pa.m + 0) * (dr G Pa Pa.m).1 <
      (zr G Pa .post2).1 - (Zp G Pa Pa.m).1 := by nlinarith
  obtain ⟨r1, r2, r3⟩ := shorten (q := lastR G Pa κ Y Pa.m) (b := zr G Pa .post2)
    (dr_unit Pa.m) hc0 post2_par (lastR_fst κ Y Pa.m) (lastR_snd κ Y Pa.m) (by ring) (by ring)
    hpos
  exact ⟨r1, r2, r3⟩

/-- **Summation by parts** along the roof. -/
theorem nomE_sum (k : ℕ) : ∑ j ∈ Finset.range k, nomE G Pa j =
    ∑ x ∈ Finset.range k,
      (((edc (G.tIn Pa.D x) : ℝ) - (edc (G.tIn Pa.D (x + 1)) : ℝ)) * (G.xC Pa x : ℝ) +
        ((eds (G.tIn Pa.D x) : ℝ) - (eds (G.tIn Pa.D (x + 1)) : ℝ)) *
          ((Pa.N : ℝ) + (G.h₀ Pa : ℝ) + (G.gC Pa x : ℝ))) +
      ((dr G Pa k).1 * (Zp G Pa k).1 + (dr G Pa k).2 * (Zp G Pa k).2) -
        ((dr G Pa 0).1 * (1 / 2) + (dr G Pa 0).2 * ((Pa.N : ℝ) + G.h₀ Pa)) := by
  induction k with
  | zero => simp [Zp]
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [nomE, Zp, zr_blk, dr]
    ring

theorem clip_sum (h : RoofPar G Pa) :
    ∑ j ∈ Finset.range Pa.m, clipT G X Y j =
      ∑ j ∈ Finset.range G.cuts.length, Core.clip G.σ (X j) (Y j) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h.cuts
  rw [hd, Finset.sum_range_add]
  have h2 : ∑ x ∈ Finset.range d, clipT G X Y (G.cuts.length + x) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    simp [clipT, eff, Core.clip]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [clipT, eff_of_lt (Finset.mem_range.1 hj), eff_of_lt (Finset.mem_range.1 hj)]

/-- The upper polyline, point by point. -/
theorem inv_Uc (h : RoofPar G Pa) (hc : ClipOK G κ X Y) :
    Inv (Uc G Pa κ X Y) (zr G Pa .V3)
      ((-(eds (Pa.p / 4) : ℝ)) / (edc (Pa.p / 4) : ℝ)) := by
  obtain ⟨hI, -⟩ := roof h hc Pa.m le_rfl
  obtain ⟨x3, s3, -⟩ := e_last h hc
  obtain ⟨x4, s4, -⟩ := e_post2RF h
  obtain ⟨x5, s5, -⟩ := e_RFV3 h
  have I3 := hI.snoc x3 s3.le
  rw [s3] at I3
  have hp := h.p0
  have hp1 := h.p_le
  have l4 : sl (zr G Pa .post2) (zr G Pa .RF) ≤ sT G Pa Pa.m := by
    rw [s4, sT_cast, ← slope_cast]
    have := abs_le.1 (h.abs_tIn_le (j := Pa.m) le_rfl)
    exact_mod_cast slope_le_slope (small_R h) (tIn_small h le_rfl) (by linarith)
  have I4 := I3.snoc x4 l4
  have l5 : sl (zr G Pa .RF) (zr G Pa .V3) ≤ sl (zr G Pa .post2) (zr G Pa .RF) := by
    rw [s4, s5, neg_div, ← slope_cast, ← slope_cast]
    have e : -(slope (Pa.p / 4) : ℝ) = ((slope (-(Pa.p / 4)) : ℚ) : ℝ) := by
      rw [slope_neg]; push_cast; ring
    rw [e]
    have : |-(Pa.p / 4)| ≤ 1 / 10 := by rw [abs_neg]; exact small_b h
    exact_mod_cast slope_le_slope this (small_R h) (by linarith)
  have I5 := I4.snoc x5 l5
  rw [s5] at I5
  rw [Uc_eq]; exact I5

theorem incr_Uc (h : RoofPar G Pa) (hc : ClipOK G κ X Y) : Incr (Uc G Pa κ X Y) :=
  (inv_Uc h hc).incr

theorem conc_Uc (h : RoofPar G Pa) (hc : ClipOK G κ X Y) : Conc (Uc G Pa κ X Y) :=
  (inv_Uc h hc).conc

theorem plen_Uc (h : RoofPar G Pa) (hc : ClipOK G κ X Y) :
    plen (Uc G Pa κ X Y) =
      √(((zr G Pa .V2).1 - (zr G Pa .V1).1) ^ 2 + ((zr G Pa .V2).2 - (zr G Pa .V1).2) ^ 2) +
      √(((zr G Pa .post1).1 - (zr G Pa .V2).1) ^ 2 + ((zr G Pa .post1).2 - (zr G Pa .V2).2) ^ 2) +
      ∑ j ∈ Finset.range Pa.m, nomE G Pa j + κ * ∑ j ∈ Finset.range Pa.m, clipT G X Y j +
      ((dr G Pa Pa.m).1 * ((zr G Pa .post2).1 - (Zp G Pa Pa.m).1) +
          (dr G Pa Pa.m).2 * ((zr G Pa .post2).2 - (Zp G Pa Pa.m).2)) +
      √(((zr G Pa .RF).1 - (zr G Pa .post2).1) ^ 2 + ((zr G Pa .RF).2 - (zr G Pa .post2).2) ^ 2) +
      √(((zr G Pa .V3).1 - (zr G Pa .RF).1) ^ 2 + ((zr G Pa .V3).2 - (zr G Pa .RF).2) ^ 2) := by
  obtain ⟨hI, hL⟩ := roof h hc Pa.m le_rfl
  obtain ⟨-, -, l3⟩ := e_last h hc
  rw [Uc_eq, plen_concat (q := zr G Pa .RF) (by simp), plen_concat (q := zr G Pa .post2) (by simp),
    plen_concat hI.last, hL, l3, plen_cons_cons, plen_cons_cons, plen_single]
  ring

end Roof

/-! ## The lower polyline and the length identity -/

section Length

variable {κ : ℝ} {X Y : ℕ → ℝ}

theorem incr_Lc (h : RoofPar G Pa) : Incr (Lc G Pa) :=
  List.isChain_cons_cons.2 ⟨(e_V6V5 (G := G) (Pa := Pa)).1,
    List.isChain_cons_cons.2 ⟨(e_V5BF h).1,
      List.isChain_cons_cons.2 ⟨(e_BFV4 h).1, List.isChain_singleton _⟩⟩⟩

theorem cvx_Lc (h : RoofPar G Pa) : Cvx (Lc G Pa) := by
  have e : sls (Lc G Pa) = [sl (zr G Pa .V6) (zr G Pa .V5), sl (zr G Pa .V5) (zr G Pa .BF),
      sl (zr G Pa .BF) (zr G Pa .V4)] := rfl
  have s1 := (e_V6V5 (G := G) (Pa := Pa)).2.1
  have s2 := (e_V5BF h).2.1
  have s3 := (e_BFV4 h).2.1
  rw [neg_div, ← a0_cast] at s2
  rw [← b0_cast] at s3
  have ha1 := a0_le h
  have ha0 := a0_ge h
  have hb0 := b0_ge h
  have hp := h.angP_pos
  have hp1 := h.angP_le
  unfold Cvx
  rw [e, s1, s2, s3]
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> norm_num <;> linarith

theorem plen_Lc : plen (Lc G Pa) =
    √(((zr G Pa .V5).1 - (zr G Pa .V6).1) ^ 2 + ((zr G Pa .V5).2 - (zr G Pa .V6).2) ^ 2) +
    √(((zr G Pa .BF).1 - (zr G Pa .V5).1) ^ 2 + ((zr G Pa .BF).2 - (zr G Pa .V5).2) ^ 2) +
    √(((zr G Pa .V4).1 - (zr G Pa .BF).1) ^ 2 + ((zr G Pa .V4).2 - (zr G Pa .BF).2) ^ 2) := by
  rw [Lc, plen_cons_cons, plen_cons_cons, plen_cons_cons, plen_single]; ring

/-- **The length identity**: the clipped outline is as long as the nominal perimeter `P0q` plus
`κ` times the clip increments of the cuts. -/
theorem len_eq (h : RoofPar G Pa) (hc : ClipOK G κ X Y) :
    plen (Uc G Pa κ X Y) + plen (Lc G Pa) + ((zr G Pa .V1).2 - (zr G Pa .V6).2) +
        ((zr G Pa .V3).2 - (zr G Pa .V4).2) =
      (G.P0q Pa (G.wF Pa) (G.xb Pa) (G.hb Pa) (G.h₀ Pa + G.J Pa) : ℝ) +
        κ * ∑ j ∈ Finset.range G.cuts.length, Core.clip G.σ (X j) (Y j) := by
  rw [plen_Uc h hc, plen_Lc, (e_V1V2 (G := G) (Pa := Pa)).2.2, (e_V2post1 h).2.2,
    (e_post2RF h).2.2, (e_RFV3 h).2.2, (e_V6V5 (G := G) (Pa := Pa)).2.2, (e_V5BF h).2.2,
    (e_BFV4 h).2.2, nomE_sum, clip_sum h]
  simp only [GSys.P0q, GSys.dq, GSys.eq4, GSys.ζq, Prod.mk_sub_mk]
  push_cast
  simp only [zr_V1, zr_V2, zr_V3, zr_V4, zr_V5, zr_V6, zr_BF, zr_RF, zr_post1, zr_post2, dr]
  ring

end Length

/-! ## The envelope -/

section Envelope

variable {κ : ℝ} {X Y : ℕ → ℝ}

theorem mem_Uc_iff {v : ℝ × ℝ} : v ∈ Uc G Pa κ X Y ↔
    v = zr G Pa .V1 ∨ v = zr G Pa .V2 ∨ v = zr G Pa .post1 ∨
      (∃ j < Pa.m, v ∈ blkPts G Pa κ X Y j) ∨
        v = zr G Pa .post2 ∨ v = zr G Pa .RF ∨ v = zr G Pa .V3 := by
  simp only [Uc, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range,
    List.not_mem_nil, or_false, or_assoc]

theorem V1_mem : zr G Pa .V1 ∈ Uc G Pa κ X Y := mem_Uc_iff.2 (Or.inl rfl)
theorem V2_mem : zr G Pa .V2 ∈ Uc G Pa κ X Y := mem_Uc_iff.2 (Or.inr (Or.inl rfl))
theorem post1_mem : zr G Pa .post1 ∈ Uc G Pa κ X Y := mem_Uc_iff.2 (Or.inr (Or.inr (Or.inl rfl)))
theorem post2_mem : zr G Pa .post2 ∈ Uc G Pa κ X Y :=
  mem_Uc_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
theorem RF_mem : zr G Pa .RF ∈ Uc G Pa κ X Y :=
  mem_Uc_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
theorem V3_mem : zr G Pa .V3 ∈ Uc G Pa κ X Y :=
  mem_Uc_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

/-- Away from the clipped cuts, the points of a block are its corner. -/
theorem pM_eq_of_not {j : ℕ} (hcl : ¬ (j < G.cuts.length ∧ ¬ (X j = 0 ∧ Y j = 0))) :
    pM G Pa κ X j = zr G Pa (.blk j) ∧ pP G Pa κ Y j = zr G Pa (.blk j) := by
  have h0 : eff G X j = 0 ∧ eff G Y j = 0 := by
    unfold eff
    by_cases hk2 : j < G.cuts.length
    · have : X j = 0 ∧ Y j = 0 := by
        by_contra hn; exact hcl ⟨hk2, hn⟩
      simp [hk2, this.1, this.2]
    · simp [hk2]
  exact ⟨by simp [pM, h0.1], by simp [pP, h0.2]⟩

/-- Both clip points of every block `j < m` are on the upper polyline (at an unclipped block both
are its corner). -/
theorem pM_mem {j : ℕ} (hj : j < Pa.m) : pM G Pa κ X j ∈ Uc G Pa κ X Y := by
  refine mem_Uc_iff.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, ?_⟩))))
  unfold blkPts
  split_ifs with hcl
  · exact List.mem_cons_self
  · rw [(pM_eq_of_not hcl).1]; exact List.mem_singleton_self _

theorem pP_mem {j : ℕ} (hj : j < Pa.m) : pP G Pa κ Y j ∈ Uc G Pa κ X Y := by
  refine mem_Uc_iff.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, ?_⟩))))
  unfold blkPts
  split_ifs with hcl
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · rw [(pM_eq_of_not (Y := Y) hcl).2]; exact List.mem_singleton_self _

/-- The corner of an unclipped block (a test or unused block, or a cut with `X = Y = 0`) is on
the upper polyline. -/
theorem blk_mem {j : ℕ} (hj : j < Pa.m) (hcl : ¬ (j < G.cuts.length ∧ ¬ (X j = 0 ∧ Y j = 0))) :
    zr G Pa (.blk j) ∈ Uc G Pa κ X Y := by
  rw [← (pM_eq_of_not (κ := κ) (Pa := Pa) hcl).1]; exact pM_mem hj

theorem blk_mem_of_le {j : ℕ} (hj1 : G.cuts.length ≤ j) (hj : j < Pa.m) :
    zr G Pa (.blk j) ∈ Uc G Pa κ X Y :=
  blk_mem hj (fun h => absurd h.1 (not_lt.2 hj1))

/-- The clip points of a cut block. -/
theorem pM_cut {j : ℕ} (hj : j < G.cuts.length) :
    pM G Pa κ X j = ((G.xC Pa j : ℝ) - κ * X j * (edc (G.tIn Pa.D j) : ℝ),
      (Pa.N : ℝ) + G.h₀ Pa + G.gC Pa j - κ * X j * (eds (G.tIn Pa.D j) : ℝ)) := by
  simp [pM, eff_of_lt hj, dr]

theorem pP_cut {j : ℕ} (hj : j < G.cuts.length) :
    pP G Pa κ Y j = ((G.xC Pa j : ℝ) + κ * Y j * (edc (G.tIn Pa.D (j + 1)) : ℝ),
      (Pa.N : ℝ) + G.h₀ Pa + G.gC Pa j + κ * Y j * (eds (G.tIn Pa.D (j + 1)) : ℝ)) := by
  simp [pP, eff_of_lt hj, dr]

variable (h : RoofPar G Pa) (hc : ClipOK G κ X Y)
include h hc

/-- **Below the upper polyline** at each of its points. -/
theorem up_Uc {v : ℝ × ℝ} (hv : v ∈ Uc G Pa κ X Y) : Up (Uc G Pa κ X Y) v.1 v.2 :=
  up_mem (incr_Uc h hc) (conc_Uc h hc) hv

theorem up_V1 : Up (Uc G Pa κ X Y) (zr G Pa .V1).1 (zr G Pa .V1).2 := up_Uc h hc V1_mem
theorem up_V2 : Up (Uc G Pa κ X Y) (zr G Pa .V2).1 (zr G Pa .V2).2 := up_Uc h hc V2_mem
theorem up_V3 : Up (Uc G Pa κ X Y) (zr G Pa .V3).1 (zr G Pa .V3).2 := up_Uc h hc V3_mem
theorem up_post1 : Up (Uc G Pa κ X Y) (zr G Pa .post1).1 (zr G Pa .post1).2 :=
  up_Uc h hc post1_mem
theorem up_post2 : Up (Uc G Pa κ X Y) (zr G Pa .post2).1 (zr G Pa .post2).2 :=
  up_Uc h hc post2_mem
theorem up_RF : Up (Uc G Pa κ X Y) (zr G Pa .RF).1 (zr G Pa .RF).2 := up_Uc h hc RF_mem

theorem up_pM {j : ℕ} (hj : j < Pa.m) : Up (Uc G Pa κ X Y) (pM G Pa κ X j).1 (pM G Pa κ X j).2 :=
  up_Uc h hc (pM_mem hj)

theorem up_pP {j : ℕ} (hj : j < Pa.m) : Up (Uc G Pa κ X Y) (pP G Pa κ Y j).1 (pP G Pa κ Y j).2 :=
  up_Uc h hc (pP_mem hj)

/-- The corners of the test and unused blocks. -/
theorem up_blk {j : ℕ} (hj1 : G.cuts.length ≤ j) (hj : j < Pa.m) :
    Up (Uc G Pa κ X Y) (zr G Pa (.blk j)).1 (zr G Pa (.blk j)).2 :=
  up_Uc h hc (blk_mem_of_le hj1 hj)

/-- **The rim**: the upper polyline is above `N + 5 N p` over `[0, 17 N / 12]`. -/
theorem up_rim5 (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 17 * Pa.N / 12)
    (hy : y ≤ Pa.N + 5 * Pa.N * Pa.p) : Up (Uc G Pa κ X Y) x y := by
  have hN := N_pos (Pa := Pa)
  have hw := w_gt h
  have hp := h.angP_pos
  have ha := a0_ge h
  have hb := b0_ge h
  have hNp : 0 ≤ (Pa.N : ℝ) * Pa.p := by positivity
  -- at `x = 0`, on the edge `V2 → post1`
  have h0 : Up (Uc G Pa κ X Y) 0 (Pa.N + 5 * Pa.N * Pa.p) := by
    obtain ⟨x2, s2, -⟩ := e_V2post1 h
    refine up_chord (up_V2 h hc) (up_post1 h hc) x2 (by simp only [zr_V2]; linarith)
      (by simp only [zr_post1]; norm_num) ?_
    rw [lin2_eq_sl, s2, ← a0_cast]
    simp only [zr_V2]
    have : (Pa.a₀ : ℝ) * (0 - (-(G.wF Pa : ℝ) + 17 * Pa.N / 12)) ≥
        104 * Pa.p / 100 * (67 * Pa.N / 12) := by
      apply mul_le_mul ha (by linarith) (by positivity) (by linarith)
    nlinarith
  -- at `x = 17 N / 12`, on the edge `RF → V3`
  have h1 : Up (Uc G Pa κ X Y) (17 * Pa.N / 12) (Pa.N + 5 * Pa.N * Pa.p) := by
    obtain ⟨x5, s5, -⟩ := e_RFV3 h
    refine up_chord (up_RF h hc) (up_V3 h hc) x5 (by simp only [zr_RF]; linarith)
      (by simp only [zr_V3]; linarith) ?_
    rw [lin2_eq_sl, s5, neg_div, ← b0_cast]
    simp only [zr_RF]
    have hcl := close_real h
    have : (Pa.b₀ : ℝ) * ((G.wF Pa : ℝ) - 17 * Pa.N / 12) ≥ 99 * Pa.p / 100 * (67 * Pa.N / 12) := by
      apply mul_le_mul hb (by linarith) (by positivity) (by linarith)
    nlinarith
  refine up_mono (up_chord (a := (0, Pa.N + 5 * Pa.N * Pa.p))
    (b := (17 * Pa.N / 12, Pa.N + 5 * Pa.N * Pa.p)) h0 h1 (by simp only; linarith) hx0 hx1
    (le_of_eq ?_)) hy
  unfold lin2; simp only; ring

/-- **The rim**: the upper polyline is above `N + N p` over `[0, 17 N / 12]`. -/
theorem up_rim (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 17 * Pa.N / 12)
    (hy : y ≤ Pa.N + Pa.N * Pa.p) : Up (Uc G Pa κ X Y) x y := by
  have hNp : 0 ≤ (Pa.N : ℝ) * Pa.p := by have := N_pos (Pa := Pa); have := h.angP_pos; positivity
  exact up_rim5 h hc x y hx0 hx1 (by linarith)

end Envelope

section Lower

variable (h : RoofPar G Pa)
include h

/-- **Above the lower polyline** at each of its points. -/
theorem dn_Lc {v : ℝ × ℝ} (hv : v ∈ Lc G Pa) : Dn (Lc G Pa) v.1 v.2 :=
  dn_mem (incr_Lc h) (cvx_Lc h) hv

/-- **Above the lower polyline** over `[-w, w]`, at the height of `V6` or more. -/
theorem dn_high (x y : ℝ) (hx0 : -(G.wF Pa : ℝ) ≤ x) (hx1 : x ≤ G.wF Pa)
    (hy : (Pa.N : ℝ) - 10 * G.wF Pa + 17 * Pa.N / 5 ≤ y) : Dn (Lc G Pa) x y := by
  have hN := N_pos (Pa := Pa)
  have hw := w_gt h
  have h6 := dn_Lc h (v := zr G Pa .V6) (by simp [Lc])
  have h4 := dn_Lc h (v := zr G Pa .V4) (by simp [Lc])
  simp only [zr_V6, zr_V4] at h6 h4
  have h4' := dn_mono h4 (y' := (Pa.N : ℝ) - 10 * G.wF Pa + 17 * Pa.N / 5) (by linarith)
  refine dn_mono (dn_chord (a := (-(G.wF Pa : ℝ), (Pa.N : ℝ) - 10 * G.wF Pa + 17 * Pa.N / 5))
    (b := ((G.wF Pa : ℝ), (Pa.N : ℝ) - 10 * G.wF Pa + 17 * Pa.N / 5)) h6 h4'
    (by simp only; linarith) hx0 hx1 (le_of_eq ?_)) hy
  unfold lin2; simp only; ring

/-- **Above the lower polyline** over `[-w + 17 N / 12, w]`, at the height of the base or more. -/
theorem dn_base (x y : ℝ) (hx0 : -(G.wF Pa : ℝ) + 17 * Pa.N / 12 ≤ x) (hx1 : x ≤ G.wF Pa)
    (hy : (Pa.N : ℝ) - 10 * G.wF Pa ≤ y) : Dn (Lc G Pa) x y := by
  have hA := A_lt_w h
  have h5 := dn_Lc h (v := zr G Pa .V5) (by simp [Lc])
  have h4 := dn_Lc h (v := zr G Pa .V4) (by simp [Lc])
  simp only [zr_V5, zr_V4] at h5 h4
  refine dn_mono (dn_chord (a := (-(G.wF Pa : ℝ) + 17 * Pa.N / 12, (Pa.N : ℝ) - 10 * G.wF Pa))
    (b := ((G.wF Pa : ℝ), (Pa.N : ℝ) - 10 * G.wF Pa)) h5 h4 (by simp only; linarith) hx0 hx1
    (le_of_eq ?_)) hy
  unfold lin2; simp only; ring

end Lower

/-! ## The ends -/

theorem Uc_head (κ : ℝ) (X Y : ℕ → ℝ) :
    (Uc G Pa κ X Y).head? = some (-(G.wF Pa : ℝ), (Pa.N : ℝ) - 17 * Pa.N / 5) := by
  simp [Uc]

theorem Uc_last (κ : ℝ) (X Y : ℕ → ℝ) :
    (Uc G Pa κ X Y).getLast? = some ((G.wF Pa : ℝ), (Pa.N : ℝ)) := by
  rw [Uc_eq]; simp

theorem Lc_head : (Lc G Pa).head? = some (-(G.wF Pa : ℝ), (Pa.N : ℝ) - 10 * G.wF Pa + 17 * Pa.N / 5) := by
  simp [Lc]

theorem Lc_last : (Lc G Pa).getLast? = some ((G.wF Pa : ℝ), (Pa.N : ℝ) - 10 * G.wF Pa) := by
  simp [Lc]

theorem V6_le_V1 (h : RoofPar G Pa) :
    (Pa.N : ℝ) - 10 * G.wF Pa + 17 * Pa.N / 5 ≤ (Pa.N : ℝ) - 17 * Pa.N / 5 := by
  have := w_gt h; have := N_pos (Pa := Pa); linarith

theorem V4_le_V3 (h : RoofPar G Pa) : (Pa.N : ℝ) - 10 * G.wF Pa ≤ Pa.N := by
  have := w_gt h; have := N_pos (Pa := Pa); linarith

/-- **The length identity**, with the ends written out. -/
theorem len_eq' {κ : ℝ} {X Y : ℕ → ℝ} (h : RoofPar G Pa) (hc : ClipOK G κ X Y) :
    plen (Uc G Pa κ X Y) + plen (Lc G Pa) +
        (((Pa.N : ℝ) - 17 * Pa.N / 5) - ((Pa.N : ℝ) - 10 * G.wF Pa + 17 * Pa.N / 5)) +
        ((Pa.N : ℝ) - ((Pa.N : ℝ) - 10 * G.wF Pa)) =
      (G.P0q Pa (G.wF Pa) (G.xb Pa) (G.hb Pa) (G.h₀ Pa + G.J Pa) : ℝ) +
        κ * ∑ j ∈ Finset.range G.cuts.length, Core.clip G.σ (X j) (Y j) := by
  have := len_eq h hc
  simp only [zr_V1, zr_V6, zr_V3, zr_V4] at this
  exact this

open ConnLean Schoenflies in
/-- **The perimeter bound**: a finite set with interior in its hull, over `[-w, w]`, below the
lines of `Uc` and above those of `Lc`, has a hull of perimeter at most
`P0q + κ ∑ clip σ (X j) (Y j)`. -/
theorem per_le {κ : ℝ} {X Y : ℕ → ℝ} (h : RoofPar G Pa) (hc : ClipOK G κ X Y) {F : Set P}
    (hF : F.Finite) (hn : (interior (convexHull ℝ F)).Nonempty)
    (hFx : ∀ x ∈ F, -(G.wF Pa : ℝ) ≤ x 0 ∧ x 0 ≤ G.wF Pa)
    (hFU : ∀ x ∈ F, Up (Uc G Pa κ X Y) (x 0) (x 1)) (hFL : ∀ x ∈ F, Dn (Lc G Pa) (x 0) (x 1)) :
    Cost.perimeter.measure (planeSet (convexHull ℝ F)) ≤
      ENNReal.ofReal ((G.P0q Pa (G.wF Pa) (G.xb Pa) (G.hb Pa) (G.h₀ Pa + G.J Pa) : ℝ) +
        κ * ∑ j ∈ Finset.range G.cuts.length, Core.clip G.σ (X j) (Y j)) := by
  rw [← len_eq' h hc]
  exact per_le_env hF hn (Uc_head κ X Y) (Uc_last κ X Y) Lc_head Lc_last (V6_le_V1 h)
    (V4_le_V3 h) hFx hFU hFL

end CLen

end

end Hull.Per
