import Cham.Place
import Cham.Conc

/-!
# The top chain at a solution

At a solution of the signal system the intended placement has, above height `H`, the chain of
the roof tips of the posts and of the outputs of the linear and balance blocks, and of the tips of
the `Q` pieces. Its points are the nominal ones moved by the exact path values; block by block the
trapezoid sum moves by `c(j) - c(j+1)`, where `c(j)` is the lift of a balance output, so the whole
chain has the nominal area `I0`.
-/

namespace Hull.Cham.Lay

open Sig

variable {S : Sys} {n : ℕ}

noncomputable section

/-! ## The blocks of the top pieces -/

theorem tri_fP {jt : ℕ} (hj : jt < nT S) :
    ∃ r t σ, (blocks S)[triBlock S jt]? = some (.fP r t σ) := by
  have hj' : jt / 4 < S.fs.length := by unfold nT at hj; omega
  rw [blocks_getElem?, if_neg (by unfold triBlock; omega)]
  have e1 : (triBlock S jt - S.lin.length) / 4 = jt / 4 := by unfold triBlock; omega
  have e2 : (triBlock S jt - S.lin.length) % 4 = if jt % 4 < 2 then 0 else 2 := by
    unfold triBlock; split_ifs <;> omega
  rw [e1, List.getElem?_eq_getElem hj', e2]
  split_ifs <;> exact ⟨_, _, _, rfl⟩

/-! ## The actual points -/

/-- The roof tip of column `s` at the intended placement, relative to height `H`. -/
def rpA (S : Sys) (n : ℕ) (τ : ℚ) (u : ℕ → ℝ) (s : ℕ) : ℝ × ℝ :=
  ((s : ℝ) + 1 / 2, (tipY S τ s : ℝ) + Vp S n τ u (H n - 1) s)

/-- The tip of the top piece `jt` at the intended placement, relative to height `H`. -/
def tpA (S : Sys) (n : ℕ) (τ : ℚ) (u : ℕ → ℝ) (jt : ℕ) : ℝ × ℝ :=
  (((tipT S τ jt).1 : ℝ) + (vL S n τ u jt - vR S n τ u jt) / (2 * gOf S jt),
    ((tipT S τ jt).2 : ℝ) + (vL S n τ u jt + vR S n τ u jt) / 2)

/-- The point of block `j` between its posts. -/
def blkA (S : Sys) (n : ℕ) (τ : ℚ) (u : ℕ → ℝ) (j : ℕ) : List (ℝ × ℝ) :=
  match (blocks S)[j]? with
  | some (.fP _ _ _) => [tpA S n τ u (j - S.lin.length + 1)]
  | some _ => [rpA S n τ u (12 * j + 6)]
  | none => []

/-- The chain from the post of block `j` over `m` blocks. -/
def chnA (S : Sys) (n : ℕ) (τ : ℚ) (u : ℕ → ℝ) : ℕ → ℕ → List (ℝ × ℝ)
  | 0, j => [rpA S n τ u (12 * j)]
  | m + 1, j => rpA S n τ u (12 * j) :: (blkA S n τ u j ++ chnA S n τ u m (j + 1))

/-- The lift of a balance output. -/
def cA (S : Sys) (τ : ℚ) (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  match (blocks S)[j]? with
  | some (.fB _ t σ) => 6 * vB τ u t σ
  | _ => 0

/-- Lift by `h`. -/
def shH (h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 + h)

/-- The chain lifted to height `H`. -/
def CA (S : Sys) (n : ℕ) (τ : ℚ) (u : ℕ → ℝ) : List (ℝ × ℝ) :=
  (chnA S n τ u (nB S) 0).map (shH (H n))

/-- The middle of the upper chain: from the top of the left wall to the top of the right wall. -/
def MA (S : Sys) (n : ℕ) (τ : ℚ) (u : ℕ → ℝ) : List (ℝ × ℝ) :=
  ((0 : ℝ), (H n : ℝ)) :: CA S n τ u ++ [((W S : ℝ), (H n : ℝ))]

/-- **The upper chain.** -/
def UA (S : Sys) (n : ℕ) (τ : ℚ) (u : ℕ → ℝ) : List (ℝ × ℝ) :=
  ((-7 : ℝ), (H n : ℝ) - 1) :: ((0 : ℝ), (H n : ℝ)) ::
    (CA S n τ u ++ [((W S : ℝ), (H n : ℝ)), ((W S : ℝ) + 7, (H n : ℝ) - 1)])

/-- **The lower chain**: the bottom of the base. -/
def LA (S : Sys) (n : ℕ) : List (ℝ × ℝ) :=
  [((-7 : ℝ), -(Tb S n : ℝ)), ((W S : ℝ) / 2, -(Tb S n : ℝ) - ((W S : ℝ) / 2 + 7) / 5),
    ((W S : ℝ) + 7, -(Tb S n : ℝ))]

/-- The region between the chains. -/
def KA (S : Sys) (n : ℕ) (τ : ℚ) (u : ℕ → ℝ) : Set P :=
  KS (UA S n τ u) (LA S n) (-7) ((W S : ℝ) + 7)

theorem KA_convex {τ : ℚ} {u : ℕ → ℝ} : Convex ℝ (KA S n τ u) := KS_convex _ _ _ _

/-- A convex set containing the translated vertices contains the translated piece. -/
theorem vl_shift_sub {V : VL} {t : P} {K : Set P} (hK : Convex ℝ K) (h : ∀ a ∈ V.L, qp a.1 + t ∈ K) :
    Shift V.set t ⊆ K := by
  intro x hx
  have hx' : x - t ∈ V.set := hx
  have := V.set_subset (hK.translate_preimage_left t) h hx'
  simpa only [Set.mem_preimage, sub_add_cancel] using this

/-- The vertices of a cell with a roof: the tip, or at most the top. -/
theorem vert_roof {g : CellG} (h : g.Good) {t : ℚ × ℚ} (hr : g.roof = some t)
    {a : (ℚ × ℚ) × ℕ} (ha : a ∈ g.verts) : a.1 = t ∨ a.1.2 ≤ g.yT := by
  obtain ⟨hne, hnw, -, -, -⟩ := h.roof t hr
  have hl := h.left
  have hrt := h.right
  simp only [CellG.l1, CellG.l0, CellG.r0, CellG.r1, hne, hnw, Option.map_none, Option.getD_none]
    at hl hrt
  unfold CellG.verts at ha
  rw [hr] at ha
  rcases hsw : g.sw with _ | c <;> rcases hse : g.se with _ | d <;>
    simp only [hsw, hse, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none,
      List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hl hrt ha
  · rcases ha with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact Or.inl rfl | exact Or.inr (by norm_num <;> linarith)
  · have := (h.se d hse).2
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact Or.inl rfl | exact Or.inr (by norm_num <;> linarith)
  · have := (h.sw c hsw).2
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact Or.inl rfl | exact Or.inr (by norm_num <;> linarith)
  · have := (h.sw c hsw).2
    have := (h.se d hse).2
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact Or.inl rfl | exact Or.inr (by norm_num <;> linarith)

/-- Three points with a zero cross product: the middle one is on the chord. -/
theorem on_chord {o p q : ℝ × ℝ} (h : crs o p q = 0) (hoq : o.1 < q.1) : p.2 = lin2 o q p.1 := by
  unfold crs at h
  unfold lin2
  have hne : q.1 - o.1 ≠ 0 := ne_of_gt (by linarith)
  have : (q.2 - o.2) / (q.1 - o.1) * (p.1 - o.1) = p.2 - o.2 := by
    rw [div_mul_eq_mul_div, div_eq_iff hne]; linear_combination -h
  linarith

theorem lin2_shH (h : ℝ) (a b : ℝ × ℝ) (x : ℝ) : lin2 (shH h a) (shH h b) x = lin2 a b x + h := by
  simp only [lin2, shH]; ring

theorem crs_shH (h : ℝ) (o p q : ℝ × ℝ) : crs (shH h o) (shH h p) (shH h q) = crs o p q := by
  simp only [crs, shH]; ring

theorem chnA_mem {τ : ℚ} {u : ℕ → ℝ} : ∀ m j0 j, j0 ≤ j → j ≤ j0 + m →
    rpA S n τ u (12 * j) ∈ chnA S n τ u m j0 ∧
      (j < j0 + m → ∀ b ∈ blkA S n τ u j, b ∈ chnA S n τ u m j0) := by
  intro m
  induction m with
  | zero =>
    intro j0 j h1 h2
    have e : j = j0 := by omega
    subst e
    exact ⟨by simp [chnA], fun h => absurd h (by omega)⟩
  | succ m ih =>
    intro j0 j h1 h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · refine ⟨by rw [chnA]; exact List.mem_cons_self .., fun _ b hb => ?_⟩
      rw [chnA]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hb)
    · obtain ⟨a1, a2⟩ := ih (j0 + 1) j (by omega) (by omega)
      refine ⟨?_, fun h b hb => ?_⟩
      · rw [chnA]; exact List.mem_cons_of_mem _ (List.mem_append_right _ a1)
      · rw [chnA]; exact List.mem_cons_of_mem _ (List.mem_append_right _ (a2 (by omega) b hb))

theorem UA_of_chn {τ : ℚ} {u : ℕ → ℝ} {q : ℝ × ℝ} (hq : q ∈ chnA S n τ u (nB S) 0) :
    shH (H n) q ∈ UA S n τ u := by
  unfold UA CA
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_append_left _ (List.mem_map.2 ⟨q, hq, rfl⟩)))

/-- The roof tips of the top row are points of the chain. -/
theorem rpA_mem {τ : ℚ} {u : ℕ → ℝ} {s : ℕ} (hsW : s < W S) (ht : top S s ≠ .plain) :
    rpA S n τ u s ∈ chnA S n τ u (nB S) 0 := by
  unfold top at ht
  by_cases h0 : s % 12 = 0
  · have e : s = 12 * (s / 12) := by omega
    rw [e]
    exact (chnA_mem (nB S) 0 (s / 12) (by omega) (by unfold W at hsW; omega)).1
  · rw [if_neg h0] at ht
    rcases hb : (blocks S)[s / 12]? with _ | blk
    · rw [hb] at ht; exact absurd rfl ht
    · have hj := blocks_lt hb
      have key : ∀ b ∈ blkA S n τ u (s / 12), b ∈ chnA S n τ u (nB S) 0 :=
        (chnA_mem (nB S) 0 (s / 12) (by omega) (by omega)).2 (by omega)
      cases blk with
      | lin l =>
        rw [hb] at ht; dsimp only at ht
        split_ifs at ht with h6
        · refine key _ ?_
          unfold blkA; rw [hb]; dsimp only
          rw [show 12 * (s / 12) + 6 = s by omega]; exact List.mem_singleton_self _
        · exact absurd rfl ht
      | fB r t σ =>
        rw [hb] at ht; dsimp only at ht
        split_ifs at ht with h6
        · refine key _ ?_
          unfold blkA; rw [hb]; dsimp only
          rw [show 12 * (s / 12) + 6 = s by omega]; exact List.mem_singleton_self _
        · exact absurd rfl ht
      | fP r t σ =>
        rw [hb] at ht; exact absurd rfl ht

variable {τ : ℚ} {u : ℕ → ℝ}

theorem chnA_head (m j : ℕ) : ∃ t, chnA S n τ u m j = rpA S n τ u (12 * j) :: t := by
  cases m <;> exact ⟨_, rfl⟩

theorem trap_chnA (m j : ℕ) (e : ℝ × ℝ) :
    trap (chnA S n τ u (m + 1) j ++ [e]) =
      trap (rpA S n τ u (12 * j) :: blkA S n τ u j ++ [rpA S n τ u (12 * (j + 1))]) +
        trap (chnA S n τ u m (j + 1) ++ [e]) := by
  obtain ⟨t, ht⟩ := chnA_head (S := S) (n := n) (τ := τ) (u := u) m (j + 1)
  rw [chnA, ht]
  exact trap_split' _ _ _ _ _

theorem cA_succ {j : ℕ} {b : Blk} (hb : (blocks S)[j]? = some b) (hnP : ∀ r t σ, b ≠ .fP r t σ) :
    cA S τ u (j + 1) = 0 := by
  unfold cA
  rcases h : (blocks S)[j + 1]? with _ | b'
  · rfl
  cases b' with
  | lin _ => rfl
  | fP _ _ _ => rfl
  | fB r t σ =>
    have := (blocks_fB_prev h).2
    rw [Nat.add_sub_cancel, hb] at this
    exact absurd (Option.some.inj this) (hnP r t σ)

/-! ## Exact values at a solution -/

section

variable (hW : WF S n) (hs : Sm S τ τ) (hu : ∀ p, |u p| ≤ 8 * (τ : ℝ) ^ 2)
  (hH : S.Holds ((τ : ℝ) ^ 2) u)

include hW hs hu hH in
theorem Vp_lin_eq {j : ℕ} {l : LinT} (hb : (blocks S)[j]? = some (.lin l)) :
    Vp S n τ u (H n - 1) (12 * j + 6) = 0 := by
  have h1 := Vp_lin_le hW hs hu hb (H n - 1)
  have h2 := Vp_nonneg (n := n) (τ := τ) (u := u) (fl_lin_out hW hb) (H n - 1)
  have h3 : l.val ((τ : ℝ) ^ 2) u ≤ 0 := hH.1 l (blocks_lin hb).2
  rw [max_eq_left h3] at h1
  linarith

include hW hs hu in
theorem Vp_fB_eq {j r t : ℕ} {σ : Bool} (hb : (blocks S)[j]? = some (.fB r t σ)) :
    Vp S n τ u (H n - 1) (12 * j + 6) = vB τ u t σ := by
  have h1 := Vp_B_le hW hs hu hb (H n - 1)
  have h2 := Vp_B (n := n) (τ := τ) (u := u) hW hb
  unfold vB at h1 ⊢
  linarith

include hW hs hu in
theorem tpA_Q {j r t : ℕ} {σ : Bool} (hb : (blocks S)[j]? = some (.fP r t σ)) :
    tpA S n τ u (j - S.lin.length + 1) =
      (((tipT S τ (j - S.lin.length + 1)).1 : ℝ) + kk * u t,
        ((tipT S τ (j - S.lin.length + 1)).2 : ℝ) + kk * u t * ((sgn σ : ℝ) * DD + sCo S j * τ)) := by
  obtain ⟨-, h8⟩ := triBlock_fP hb
  obtain ⟨a1, a2⟩ := Vp_Q_le hW hs hu hb (H n - 1)
  obtain ⟨b1, b2⟩ := Vp_Q (n := n) (τ := τ) (u := u) hW hb
  have e7 : Vp S n τ u (H n - 1) (12 * j + 7) = vQm S τ u j t σ := by unfold vQm at a1 ⊢; linarith
  have e8 : Vp S n τ u (H n - 1) (12 * j + 8) =
      vQm S τ u j t σ - 2 * gOf S (j - S.lin.length + 1) * kk * u t := by
    unfold vQm at a2 ⊢; linarith
  have hg : (gOf S (j - S.lin.length + 1) : ℝ) ≠ 0 := by
    have := gOf_pos (S := S) (j - S.lin.length + 1); positivity
  unfold tpA vL vR
  rw [h8, show 12 * j + 8 - 1 = 12 * j + 7 by omega, e7, e8]
  unfold vQm
  congr 1
  · field_simp; ring
  · ring

include hW hs hu in
theorem tpA_P {j r t : ℕ} {σ : Bool} (hb : (blocks S)[j]? = some (.fP r t σ)) :
    tpA S n τ u (j - S.lin.length) =
      (((tipT S τ (j - S.lin.length)).1 : ℝ) + kk * u r,
        ((tipT S τ (j - S.lin.length)).2 : ℝ) + kk * u r * (-(sgn σ : ℝ) * dd + sCo S j * τ)) := by
  obtain ⟨h4, -⟩ := triBlock_fP hb
  obtain ⟨a1, a2⟩ := Vp_P_le hW hs hu hb (H n - 1)
  obtain ⟨b1, b2⟩ := Vp_P (n := n) (τ := τ) (u := u) hW hb
  have e3 : Vp S n τ u (H n - 1) (12 * j + 3) = vPm S τ u j r σ := by unfold vPm at a1 ⊢; linarith
  have e4 : Vp S n τ u (H n - 1) (12 * j + 4) =
      vPm S τ u j r σ - 2 * gOf S (j - S.lin.length) * kk * u r := by
    unfold vPm at a2 ⊢; linarith
  have hg : (gOf S (j - S.lin.length) : ℝ) ≠ 0 := by
    have := gOf_pos (S := S) (j - S.lin.length); positivity
  unfold tpA vL vR
  rw [h4, show 12 * j + 4 - 1 = 12 * j + 3 by omega, e3, e4]
  unfold vPm
  congr 1
  · field_simp; ring
  · ring

include hW in
theorem rpA_post {j : ℕ} : rpA S n τ u (12 * j) = rp0 S τ (12 * j) := by
  unfold rpA rp0
  rw [Vp_post hW (by omega), add_zero]

include hW hs hu hH in
/-- **One block of the chain** moves the trapezoid sum by `c(j) - c(j+1)`. -/
theorem blockA {j : ℕ} (hj : j < nB S) :
    trap (rpA S n τ u (12 * j) :: blkA S n τ u j ++ [rpA S n τ u (12 * (j + 1))]) =
      trap (rp0 S τ (12 * j) :: blk0 S τ j ++ [rp0 S τ (12 * (j + 1))]) +
        cA S τ u j - cA S τ u (j + 1) := by
  rw [rpA_post hW, rpA_post hW]
  obtain ⟨b, hb⟩ := blocks_some hj
  cases b with
  | lin l =>
    have h1 : blkA S n τ u j = [rpA S n τ u (12 * j + 6)] := by unfold blkA; rw [hb]
    have h2 : blk0 S τ j = [rp0 S τ (12 * j + 6)] := by unfold blk0; rw [hb]
    have h3 : cA S τ u j = 0 := by unfold cA; rw [hb]
    have h4 := cA_succ (u := u) (τ := τ) hb (by intro r t σ; simp)
    have h5 : rpA S n τ u (12 * j + 6) = rp0 S τ (12 * j + 6) := by
      unfold rpA rp0; rw [Vp_lin_eq hW hs hu hH hb, add_zero]
    rw [h1, h2, h3, h4, h5]; ring
  | fB r t σ =>
    have h1 : blkA S n τ u j = [rpA S n τ u (12 * j + 6)] := by unfold blkA; rw [hb]
    have h2 : blk0 S τ j = [rp0 S τ (12 * j + 6)] := by unfold blk0; rw [hb]
    have h3 : cA S τ u j = 6 * vB τ u t σ := by unfold cA; rw [hb]
    have h4 := cA_succ (u := u) (τ := τ) hb (by intro r t σ; simp)
    rw [h1, h2, h3, h4]
    simp only [List.cons_append, List.nil_append, trap3]
    unfold rpA rp0
    rw [Vp_fB_eq hW hs hu hb]
    push_cast; ring
  | fP r t σ =>
    have h1 : blkA S n τ u j = [tpA S n τ u (j - S.lin.length + 1)] := by unfold blkA; rw [hb]
    have h2 : blk0 S τ j = [tp0 S τ (j - S.lin.length + 1)] := by unfold blk0; rw [hb]
    have h3 : cA S τ u j = 0 := by unfold cA; rw [hb]
    have h4 : cA S τ u (j + 1) = 6 * vB τ u t σ := by unfold cA; rw [blocks_fP_succ hb]
    rw [h1, h2, h3, h4, tpA_Q hW hs hu hb]
    simp only [List.cons_append, List.nil_append, trap3]
    unfold rp0 tp0 tipY vB sCo
    push_cast; ring

include hW hs hu hH in
/-- **The chain over the last `m` blocks.** -/
theorem chnA_trap : ∀ m j, j + m = nB S → ∀ e : ℝ × ℝ,
    trap (chnA S n τ u m j ++ [e]) = trap (chn0 S τ m j ++ [e]) + cA S τ u j := by
  intro m
  induction m with
  | zero =>
    intro j hj e
    simp only [add_zero] at hj
    subst hj
    have h0 : cA S τ u (nB S) = 0 := by unfold cA; rw [blocks_nB]
    rw [h0, add_zero]
    simp only [chnA, chn0]
    rw [rpA_post hW]
  | succ m ih =>
    intro j hj e
    rw [trap_chnA, trap_chn0, blockA hW hs hu hH (by omega), ih (j + 1) (by omega)]
    ring

include hW hs hu hH in
/-- **The chain at a solution has the nominal area.** -/
theorem chnA_I0 :
    trap ((0, 0) :: chnA S n τ u (nB S) 0 ++ [((W S : ℝ), 0)]) = I0 S τ := by
  have hc0 : cA S τ u 0 = 0 := by
    unfold cA
    rcases h : (blocks S)[0]? with _ | b
    · rfl
    cases b with
    | lin _ => rfl
    | fP _ _ _ => rfl
    | fB r t σ => exact absurd (blocks_fB_prev h).1 (by norm_num)
  have key := chnA_trap hW hs hu hH (nB S) 0 (by omega) ((W S : ℝ), 0)
  rw [hc0, add_zero] at key
  obtain ⟨t, ht⟩ := chnA_head (S := S) (n := n) (τ := τ) (u := u) (nB S) 0
  obtain ⟨t0, ht0⟩ := chn0_head (S := S) (τ := τ) (nB S) 0
  unfold I0
  rw [ht] at key ⊢
  rw [ht0] at key ⊢
  rw [Ineqs.trap_cons2, Ineqs.trap_cons2, key, rpA_post hW]

/-! ## The points of the chain are near the parabola -/

/-- The distance of the chain points from the parabola. -/
def E0 (τ : ℚ) : ℝ := ((Mf : ℝ) + 1) * (τ : ℝ) ^ 2

include hW hs hu in
theorem rpA_near (s : ℕ) :
    |(rpA S n τ u s).2 - (0 + (τ : ℝ) * (rpA S n τ u s).1 * ((W S : ℝ) - (rpA S n τ u s).1))| ≤
      E0 τ := by
  have h := Vp_abs hW hs hu (H n - 1) s
  have e : (rpA S n τ u s).2 - (0 + (τ : ℝ) * (rpA S n τ u s).1 * ((W S : ℝ) - (rpA S n τ u s).1)) =
      Vp S n τ u (H n - 1) s := by
    unfold rpA tipY; push_cast; ring
  rw [e]; exact h

include hW hs hu in
theorem tpA_near (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) {j r t : ℕ} {σ : Bool}
    (hb : (blocks S)[j]? = some (.fP r t σ)) :
    |(tpA S n τ u (j - S.lin.length + 1)).2 - (0 + (τ : ℝ) * (tpA S n τ u (j - S.lin.length + 1)).1 *
      ((W S : ℝ) - (tpA S n τ u (j - S.lin.length + 1)).1))| ≤ E0 τ ∧
    |(tpA S n τ u (j - S.lin.length + 1)).1 - (12 * j + 8)| ≤ 20 * (τ : ℝ) ^ 2 := by
  obtain ⟨h1, -, h3, -, -⟩ := blocks_fP hb
  obtain ⟨-, h8⟩ := triBlock_fP hb
  have hj := blocks_lt hb
  have hjW : 12 * j < W S := by unfold W; omega
  have t2 : triBlock S (j - S.lin.length + 1) = j := by unfold triBlock; omega
  rw [tpA_Q hW hs hu hb]
  dsimp only
  have hx0 : ((tipT S τ (j - S.lin.length + 1)).1 : ℝ) = 12 * j + 8 := by
    rw [tipT_fst, h8]; push_cast; ring
  have hy0 : ((tipT S τ (j - S.lin.length + 1)).2 : ℝ) =
      (τ : ℝ) * (12 * j + 8) * ((W S : ℝ) - (12 * j + 8)) := by
    unfold tipT; rw [if_neg (by omega), t2]; unfold fq post DD; push_cast; ring
  rw [hx0, hy0]
  obtain ⟨t0, t1⟩ := tau_small hs
  have hW1 : (1 : ℝ) ≤ W S := by exact_mod_cast (show 1 ≤ W S by unfold W; omega)
  have hx8 : (12 * j + 8 : ℝ) + 1 ≤ W S := by
    have : 12 * j + 9 ≤ W S := by unfold W; have := blocks_lt hb; omega
    exact_mod_cast this
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hdx : |(kk : ℝ) * u t| ≤ 20 * (τ : ℝ) ^ 2 := by
    rw [abs_mul, kk_val, abs_of_pos (by norm_num : (0 : ℝ) < 105 / 44)]
    have := hu t; nlinarith
  have hs1 : |(sgn σ : ℝ) * DD + sCo S j * τ| ≤ 8 := by
    have a := sCo_tau hs hjW
    have b : |(sgn σ : ℝ) * DD| = 15 / 2 := by rw [abs_mul, sgn_abs, DD_val]; norm_num
    have := abs_add_le ((sgn σ : ℝ) * DD) (sCo S j * τ)
    linarith
  have hdy := abs_mul_le_of hdx hs1
  have hτW : (τ : ℝ) * ((W S : ℝ) + 1) ≤ 1 := by
    have : (τ : ℝ) * W S ≤ τ * (W S) ^ 2 := by
      rw [sq, ← mul_assoc]; exact le_mul_of_one_le_right (by positivity) hW1
    nlinarith
  have hdx1 := abs_le.1 hdx
  have h20 : 20 * (τ : ℝ) ^ 2 ≤ 1 := by nlinarith
  have hm : |(τ : ℝ) * ((W S : ℝ) - 2 * (12 * j + 8) - kk * u t)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg t0]
    have : |(W S : ℝ) - 2 * (12 * j + 8) - kk * u t| ≤ W S + 1 := by
      rw [abs_le]; constructor <;> linarith
    calc (τ : ℝ) * |(W S : ℝ) - 2 * (12 * j + 8) - kk * u t| ≤ τ * (W S + 1) :=
          mul_le_mul_of_nonneg_left this t0
      _ ≤ 1 := hτW
  have hm2 := abs_mul_le_of hdx hm
  have e : (τ : ℝ) * (12 * j + 8) * ((W S : ℝ) - (12 * j + 8)) +
      kk * u t * ((sgn σ : ℝ) * DD + sCo S j * τ) -
      (0 + (τ : ℝ) * (12 * j + 8 + kk * u t) * ((W S : ℝ) - (12 * j + 8 + kk * u t))) =
      kk * u t * ((sgn σ : ℝ) * DD + sCo S j * τ) -
        kk * u t * ((τ : ℝ) * ((W S : ℝ) - 2 * (12 * j + 8) - kk * u t)) := by ring
  constructor
  · rw [e]
    have := abs_sub (kk * u t * ((sgn σ : ℝ) * DD + sCo S j * τ))
      (kk * u t * ((τ : ℝ) * ((W S : ℝ) - 2 * (12 * j + 8) - kk * u t)))
    unfold E0
    have hMf : (Mf : ℝ) = 100000 := by unfold Mf; norm_num
    rw [hMf]
    nlinarith
  · rw [show (12 * j + 8 : ℝ) + kk * u t - (12 * j + 8) = kk * u t by ring]; exact hdx

include hW hs hu in
theorem blk_pt (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) {j : ℕ} (hj : j < nB S) :
    ∃ b, blkA S n τ u j = [b] ∧ 12 * (j : ℝ) + 6 ≤ b.1 ∧ b.1 ≤ 12 * j + 9 ∧
      |b.2 - (0 + (τ : ℝ) * b.1 * ((W S : ℝ) - b.1))| ≤ E0 τ := by
  obtain ⟨blk, hb⟩ := blocks_some hj
  obtain ⟨t0, t1⟩ := tau_small hs
  cases blk with
  | fP r t σ =>
    refine ⟨tpA S n τ u (j - S.lin.length + 1), by unfold blkA; rw [hb], ?_⟩
    obtain ⟨h1, h2⟩ := tpA_near hW hs hu hh hb
    have := abs_le.1 h2
    have h20 : 20 * (τ : ℝ) ^ 2 ≤ 1 := by nlinarith
    exact ⟨by linarith, by linarith, h1⟩
  | lin l =>
    refine ⟨rpA S n τ u (12 * j + 6), by unfold blkA; rw [hb], ?_, ?_, rpA_near hW hs hu _⟩ <;>
      unfold rpA <;> push_cast <;> linarith
  | fB r t σ =>
    refine ⟨rpA S n τ u (12 * j + 6), by unfold blkA; rw [hb], ?_, ?_, rpA_near hW hs hu _⟩ <;>
      unfold rpA <;> push_cast <;> linarith

include hW hs hu in
/-- **The chain**: gaps, nearness to the parabola, and abscissae. -/
theorem chnA_props (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) : ∀ m j, j + m = nB S →
    Gap (chnA S n τ u m j) ∧ NearP τ (W S) 0 (E0 τ) (chnA S n τ u m j) ∧
      ∀ p ∈ chnA S n τ u m j, 12 * (j : ℝ) ≤ p.1 ∧ p.1 ≤ 12 * ((j + m : ℕ) : ℝ) + 1 := by
  intro m
  induction m with
  | zero =>
    intro j _
    refine ⟨List.isChain_singleton _, fun p hp => ?_, fun p hp => ?_⟩
    · simp only [chnA, List.mem_singleton] at hp; subst hp
      exact rpA_near hW hs hu _
    · simp only [chnA, List.mem_singleton] at hp; subst hp
      unfold rpA; push_cast; constructor <;> linarith
  | succ m ih =>
    intro j hj
    obtain ⟨b, hb, b1, b2, b3⟩ := blk_pt hW hs hu hh (j := j) (by omega)
    obtain ⟨g, nr, xr⟩ := ih (j + 1) (by omega)
    obtain ⟨t, ht⟩ := chnA_head (S := S) (n := n) (τ := τ) (u := u) m (j + 1)
    have e : chnA S n τ u (m + 1) j = rpA S n τ u (12 * j) :: b :: chnA S n τ u m (j + 1) := by
      rw [chnA, hb]; rfl
    rw [e]
    refine ⟨?_, ?_, ?_⟩
    · unfold Gap at g ⊢
      rw [ht] at g ⊢
      refine List.isChain_cons_cons.2 ⟨?_, List.isChain_cons_cons.2 ⟨?_, g⟩⟩
      · show (rpA S n τ u (12 * j)).1 + 1 / 2 ≤ b.1
        unfold rpA; push_cast; linarith
      · show b.1 + 1 / 2 ≤ (rpA S n τ u (12 * (j + 1))).1
        unfold rpA; push_cast; linarith
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact rpA_near hW hs hu _
      rcases List.mem_cons.1 hp with rfl | hp
      · exact b3
      · exact nr p hp
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · unfold rpA; push_cast; constructor <;> linarith
      rcases List.mem_cons.1 hp with rfl | hp
      · push_cast; constructor <;> linarith
      · obtain ⟨x1, x2⟩ := xr p hp
        push_cast at x1 x2 ⊢
        constructor <;> linarith

theorem chnA_last : ∀ m j, ∃ t, chnA S n τ u m j = t ++ [rpA S n τ u (12 * (j + m))] := by
  intro m
  induction m with
  | zero => intro j; exact ⟨[], by simp [chnA]⟩
  | succ m ih =>
    intro j
    obtain ⟨t, ht⟩ := ih (j + 1)
    refine ⟨rpA S n τ u (12 * j) :: (blkA S n τ u j ++ t), ?_⟩
    rw [chnA, ht, show j + 1 + m = j + (m + 1) by omega]
    simp

/-! ## The upper chain is concave -/

theorem MA_map : MA S n τ u =
    ((0, 0) :: chnA S n τ u (nB S) 0 ++ [((W S : ℝ), 0)]).map (shH (H n)) := by
  unfold MA CA; simp [shH]

theorem W_real : (W S : ℝ) = 12 * (nB S : ℝ) + 1 := by unfold W; push_cast; ring

theorem E0_small (hs : Sm S τ τ) : 8 * E0 τ ≤ τ ∧ 0 ≤ E0 τ ∧ E0 τ ≤ 1 / 10 ^ 18 := by
  obtain ⟨t0, t1⟩ := tau_small hs
  have hMf : (Mf : ℝ) = 100000 := by unfold Mf; norm_num
  unfold E0; rw [hMf]
  refine ⟨?_, by positivity, ?_⟩
  · have : (τ : ℝ) ^ 2 ≤ τ * (1 / 10 ^ 12) := by rw [sq]; exact mul_le_mul_of_nonneg_left t1 t0
    nlinarith
  · have : (τ : ℝ) ^ 2 ≤ (1 / 10 ^ 12) ^ 2 := by gcongr
    nlinarith

include hW hs hu in
theorem MA_gap (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) : Gap (MA S n τ u) := by
  obtain ⟨g, -, -⟩ := chnA_props hW hs hu hh (nB S) 0 (by omega)
  obtain ⟨t, ht⟩ := chnA_head (S := S) (n := n) (τ := τ) (u := u) (nB S) 0
  obtain ⟨t', ht'⟩ := chnA_last (S := S) (n := n) (τ := τ) (u := u) (nB S) 0
  rw [MA_map]
  unfold Gap at g ⊢
  rw [List.isChain_map]
  refine List.isChain_cons.2 ⟨?_, g.append (List.isChain_singleton _) ?_⟩
  · intro y hy
    rw [ht] at hy
    simp at hy
    subst hy
    unfold shH rpA; push_cast; linarith
  · intro x hx y hy
    rw [ht'] at hx
    simp only [List.getLast?_concat, Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
    subst hx; subst hy
    show (rpA S n τ u (12 * (0 + nB S))).1 + 1 / 2 ≤ (W S : ℝ)
    unfold rpA; rw [W_real]; push_cast; linarith

include hW hs hu in
theorem MA_near (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) :
    NearP τ (W S) (H n) (E0 τ) (MA S n τ u) := by
  obtain ⟨-, nr, -⟩ := chnA_props hW hs hu hh (nB S) 0 (by omega)
  have hE : 0 ≤ E0 τ := (E0_small hs).2.1
  rw [MA_map]
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  unfold shH
  dsimp only
  rw [show q.2 + (H n : ℝ) - ((H n : ℝ) + (τ : ℝ) * q.1 * ((W S : ℝ) - q.1)) =
    q.2 - (0 + (τ : ℝ) * q.1 * ((W S : ℝ) - q.1)) by ring]
  rcases List.mem_cons.1 hq with rfl | hq
  · rw [show ((0 : ℝ) - (0 + (τ : ℝ) * 0 * ((W S : ℝ) - 0))) = 0 by ring, abs_zero]; exact hE
  rcases List.mem_append.1 hq with hq | hq
  · exact nr q hq
  · rw [List.mem_singleton] at hq; subst hq
    rw [show ((0 : ℝ) - (0 + (τ : ℝ) * (W S : ℝ) * ((W S : ℝ) - (W S : ℝ)))) = 0 by ring, abs_zero]
    exact hE

include hW hs hu in
theorem MA_x (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) :
    ∀ p ∈ MA S n τ u, 0 ≤ p.1 ∧ p.1 ≤ W S := by
  obtain ⟨-, -, xr⟩ := chnA_props hW hs hu hh (nB S) 0 (by omega)
  have hW0 : (0 : ℝ) ≤ W S := Nat.cast_nonneg _
  rw [MA_map]
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  unfold shH; dsimp only
  rcases List.mem_cons.1 hq with rfl | hq
  · exact ⟨le_refl _, hW0⟩
  rcases List.mem_append.1 hq with hq | hq
  · obtain ⟨x1, x2⟩ := xr q hq
    rw [W_real]; push_cast at x1 x2; constructor <;> linarith
  · rw [List.mem_singleton] at hq; subst hq; exact ⟨hW0, le_refl _⟩

include hW hs hu in
theorem UA_incr (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) : Incr (UA S n τ u) := by
  have hg := MA_gap hW hs hu hh
  have e : UA S n τ u = ((-7 : ℝ), (H n : ℝ) - 1) :: (MA S n τ u ++ [((W S : ℝ) + 7, (H n : ℝ) - 1)]) := by
    unfold UA MA; simp
  rw [e]
  unfold Incr
  have hi : List.IsChain (fun p q : ℝ × ℝ => p.1 < q.1) (MA S n τ u) :=
    List.IsChain.imp (fun a b h => by linarith) hg
  refine List.isChain_cons.2 ⟨?_, hi.append (List.isChain_singleton _) ?_⟩
  · intro y hy
    unfold MA at hy
    simp at hy
    subst hy; show (-7 : ℝ) < 0; norm_num
  · intro x hx y hy
    have hl : (MA S n τ u).getLast? = some ((W S : ℝ), (H n : ℝ)) := by
      unfold MA; rw [List.getLast?_concat]
    rw [hl, Option.mem_def, Option.some.injEq] at hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hx; subst hy; show (W S : ℝ) < W S + 7; linarith

include hW hs hu in
/-- **The upper chain is concave.** -/
theorem UA_conc (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) : Conc (UA S n τ u) := by
  obtain ⟨hε, hE0, hE1⟩ := E0_small hs
  obtain ⟨t0, t1⟩ := tau_small hs
  have hg := MA_gap hW hs hu hh
  have hN := MA_near hW hs hu hh
  have hx := MA_x hW hs hu hh
  have hW1 : (1 : ℝ) ≤ W S := by exact_mod_cast (show 1 ≤ W S by unfold W; omega)
  have hτW : (τ : ℝ) * W S ≤ 1 / 100 := by
    have : (τ : ℝ) * W S ≤ τ * (W S) ^ 2 := by
      rw [sq, ← mul_assoc]; exact le_mul_of_one_le_right (by positivity) hW1
    linarith
  have hM := conc_near t0 hε (MA S n τ u) hg hN
  unfold UA
  refine conc_ends (lo := -((τ : ℝ) * W S + 4 * E0 τ)) (hi := (τ : ℝ) * W S + 4 * E0 τ) hM
    (fun s hs' => ?_) ?_ ?_ ?_
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hs'
    obtain ⟨m1, m2⟩ := segs_mem he
    have hgap := segs_rel hg he
    have hsl := abs_le.1 (sl_near hgap (hN _ m1) (hN _ m2))
    obtain ⟨a1, a2⟩ := hx _ m1
    obtain ⟨b1, b2⟩ := hx _ m2
    have c1 : 0 ≤ (τ : ℝ) * (e.1.1 + e.2.1) := mul_nonneg t0 (by linarith)
    have c2 : 0 ≤ (τ : ℝ) * (2 * W S - e.1.1 - e.2.1) := mul_nonneg t0 (by linarith)
    constructor <;> nlinarith
  · unfold sl; dsimp only
    rw [show ((H n : ℝ) - ((H n : ℝ) - 1)) / (0 - -7) = 1 / 7 by ring]
    linarith
  · unfold sl; dsimp only
    rw [show ((H n : ℝ) - 1 - (H n : ℝ)) / ((W S : ℝ) + 7 - (W S : ℝ)) = -1 / 7 by
      field_simp; ring]
    linarith
  · unfold sl; dsimp only
    rw [show ((H n : ℝ) - ((H n : ℝ) - 1)) / (0 - -7) = 1 / 7 by ring,
      show ((H n : ℝ) - 1 - (H n : ℝ)) / ((W S : ℝ) + 7 - (W S : ℝ)) = -1 / 7 by field_simp; ring]
    norm_num

/-! ## The area between the chains -/

theorem lastX_snoc (a : List (ℝ × ℝ)) (q : ℝ × ℝ) : lastX (a ++ [q]) = q.1 := by
  rw [lastX_split q [] a]; rfl

theorem LA_incr : Incr (LA S n) := by
  have hW0 : (0 : ℝ) ≤ W S := Nat.cast_nonneg _
  unfold Incr LA
  refine List.isChain_cons_cons.2 ⟨by dsimp only; linarith,
    List.isChain_cons_cons.2 ⟨by dsimp only; linarith, List.isChain_singleton _⟩⟩

theorem LA_lines : ∀ e ∈ segs (LA S n), ∀ x : ℝ,
    lin2 e.1 e.2 x = -(Tb S n : ℝ) - (x + 7) / 5 ∨
      lin2 e.1 e.2 x = -(Tb S n : ℝ) + (x - W S - 7) / 5 := by
  have hW0 : (0 : ℝ) ≤ W S := Nat.cast_nonneg _
  intro e he x
  simp only [LA, segs, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl
  · left
    unfold lin2; dsimp only
    have h1 : (W S : ℝ) / 2 - -7 ≠ 0 := ne_of_gt (by linarith)
    rw [show (-(Tb S n : ℝ) - ((W S : ℝ) / 2 + 7) / 5 - -(Tb S n : ℝ)) / ((W S : ℝ) / 2 - -7) = -1 / 5 by
      rw [div_eq_iff h1]; ring]
    ring
  · right
    unfold lin2; dsimp only
    have h1 : (W S : ℝ) + 7 - (W S : ℝ) / 2 ≠ 0 := ne_of_gt (by linarith)
    rw [show (-(Tb S n : ℝ) - (-(Tb S n : ℝ) - ((W S : ℝ) / 2 + 7) / 5)) / ((W S : ℝ) + 7 - (W S : ℝ) / 2) =
      1 / 5 by rw [div_eq_iff h1]; ring]
    ring

theorem lo_of {x y : ℝ} (h1 : -7 ≤ x) (h2 : x ≤ W S + 7) (hy : -(Tb S n : ℝ) ≤ y) :
    ∀ e ∈ segs (LA S n), lin2 e.1 e.2 x ≤ y := by
  intro e he
  rcases LA_lines e he x with h | h <;> rw [h] <;> linarith

include hW hs hu in
theorem UA_ge (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) :
    ∀ v ∈ UA S n τ u, (H n : ℝ) - 1 ≤ v.2 := by
  obtain ⟨-, nr, xr⟩ := chnA_props hW hs hu hh (nB S) 0 (by omega)
  obtain ⟨-, hE0, hE1⟩ := E0_small hs
  obtain ⟨t0, -⟩ := tau_small hs
  intro v hv
  simp only [UA, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hv
  rcases hv with rfl | rfl | hv | rfl | rfl
  · exact le_refl _
  · dsimp only; linarith
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hv
    have a := abs_le.1 (nr q hq)
    obtain ⟨x1, x2⟩ := xr q hq
    push_cast at x1 x2
    have : (0 : ℝ) ≤ (τ : ℝ) * q.1 * ((W S : ℝ) - q.1) := by
      rw [W_real]; apply mul_nonneg (mul_nonneg t0 (by linarith)); linarith
    unfold shH; dsimp only; linarith
  · dsimp only; linarith
  · exact le_refl _

theorem UA_last : lastX (UA S n τ u) = (W S : ℝ) + 7 := by
  unfold UA
  rw [show ((-7 : ℝ), (H n : ℝ) - 1) :: ((0 : ℝ), (H n : ℝ)) ::
      (CA S n τ u ++ [((W S : ℝ), (H n : ℝ)), ((W S : ℝ) + 7, (H n : ℝ) - 1)]) =
      (((-7 : ℝ), (H n : ℝ) - 1) :: ((0 : ℝ), (H n : ℝ)) :: (CA S n τ u ++ [((W S : ℝ), (H n : ℝ))])) ++
        [((W S : ℝ) + 7, (H n : ℝ) - 1)] by simp, lastX_snoc]

theorem LA_last : lastX (LA S n) = (W S : ℝ) + 7 := rfl

include hW hs hu hH in
/-- **The area between the chains** is the nominal outline plus `I0`. -/
theorem trap_UA :
    trap (UA S n τ u) - trap (LA S n) = outA (W S) (H n) (Tb S n) + I0 S τ := by
  have hM : trap (MA S n τ u) = I0 S τ + (H n : ℝ) * W S := by
    rw [MA_map, show shH (H n : ℝ) = fun r : ℝ × ℝ => (r.1, r.2 + (H n : ℝ)) from rfl,
      List.cons_append, trap_lift, ← List.cons_append, chnA_I0 hW hs hu hH, lastX_snoc]
    ring
  have hU : trap (UA S n τ u) = trap [((-7 : ℝ), (H n : ℝ) - 1), ((0 : ℝ), (H n : ℝ))] +
      trap (MA S n τ u) + trap [((W S : ℝ), (H n : ℝ)), ((W S : ℝ) + 7, (H n : ℝ) - 1)] := by
    unfold UA
    rw [trap, show ((0 : ℝ), (H n : ℝ)) :: (CA S n τ u ++
        [((W S : ℝ), (H n : ℝ)), ((W S : ℝ) + 7, (H n : ℝ) - 1)]) =
        (((0 : ℝ), (H n : ℝ)) :: CA S n τ u) ++
          ((W S : ℝ), (H n : ℝ)) :: [((W S : ℝ) + 7, (H n : ℝ) - 1)] from rfl,
      trap_split]
    unfold MA
    simp only [trap2]
    ring
  rw [hU, hM]
  unfold LA outA
  simp only [trap2, trap3]
  ring

include hW hs hu hH in
/-- **The area of the region** between the chains. -/
theorem vol_KA (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) :
    MeasureTheory.volume (KS (UA S n τ u) (LA S n) (-7) ((W S : ℝ) + 7)) ≤
      ENNReal.ofReal (outA (W S) (H n) (Tb S n) + I0 S τ) := by
  have hI := UA_incr hW hs hu hh
  have hge := UA_ge hW hs hu hh
  have hT : (0 : ℝ) ≤ Tb S n := by exact_mod_cast (Tb_pos (S := S) (n := n)).le
  have hH1 : (1 : ℝ) ≤ H n := by exact_mod_cast (show 1 ≤ H n by unfold H; omega)
  rw [← trap_UA hW hs hu hH]
  have e : lastX (UA S n τ u) = W S + 7 := UA_last
  unfold UA at e hI hge ⊢
  have key := volume_KS ((-7 : ℝ), (H n : ℝ) - 1) ((-7 : ℝ), -(Tb S n : ℝ))
    (((0 : ℝ), (H n : ℝ)) :: (CA S n τ u ++ [((W S : ℝ), (H n : ℝ)), ((W S : ℝ) + 7, (H n : ℝ) - 1)]))
    [((W S : ℝ) / 2, -(Tb S n : ℝ) - ((W S : ℝ) / 2 + 7) / 5), ((W S : ℝ) + 7, -(Tb S n : ℝ))]
    hI LA_incr (by simp) (by simp) rfl (by rw [e]; rfl) (fun x h1 h2 => by
      rw [e] at h2
      have a := pl_le_aff 0 (-(Tb S n : ℝ)) _ _ LA_incr (fun v hv => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl <;> dsimp only <;> linarith) x h1 h2
      have b := aff_le_pl 0 ((H n : ℝ) - 1) _ _ hI (fun v hv => by
        have := hge v hv; linarith) x h1 (by rw [e]; exact h2)
      linarith)
  rw [e] at key
  exact key

/-! ## Points of the region -/

include hW hs hu in
theorem up_UA (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) {v : ℝ × ℝ} (hv : v ∈ UA S n τ u) :
    Up (UA S n τ u) v.1 v.2 :=
  up_mem (UA_incr hW hs hu hh) (UA_conc hW hs hu hh) hv

include hW hs hu in
theorem UA_x (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) :
    ∀ v ∈ UA S n τ u, -7 ≤ v.1 ∧ v.1 ≤ W S + 7 := by
  have hx := MA_x hW hs hu hh
  have hW0 : (0 : ℝ) ≤ W S := Nat.cast_nonneg _
  intro v hv
  simp only [UA, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hv
  rcases hv with rfl | rfl | hv | rfl | rfl
  · dsimp only; constructor <;> linarith
  · dsimp only; constructor <;> linarith
  · have := hx v (by unfold MA; simp [hv]); constructor <;> linarith [this.1, this.2]
  · dsimp only; constructor <;> linarith
  · dsimp only; constructor <;> linarith

include hW hs hu in
theorem K_low' (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) {p : P} (h1 : -7 ≤ p 0)
    (h2 : p 0 ≤ W S + 7) (h3 : -(Tb S n : ℝ) - (p 0 + 7) / 5 ≤ p 1)
    (h4 : -(Tb S n : ℝ) + (p 0 - W S - 7) / 5 ≤ p 1) (h5 : p 1 ≤ (H n : ℝ) - 1) :
    p ∈ KA S n τ u := by
  have hW0 : (0 : ℝ) ≤ W S := Nat.cast_nonneg _
  simp only [KA, KS, Set.mem_setOf_eq]
  refine ⟨h1, h2, fun e he => ?_, ?_⟩
  · rcases LA_lines e he (p 0) with h | h <;> rw [h] <;> assumption
  · have hA := up_UA hW hs hu hh (v := ((-7 : ℝ), (H n : ℝ) - 1)) (by simp [UA])
    have hZ := up_UA hW hs hu hh (v := ((W S : ℝ) + 7, (H n : ℝ) - 1)) (by simp [UA])
    refine up_chord hA hZ (by dsimp only; linarith) h1 h2 ?_
    unfold lin2; dsimp only
    rw [sub_self, zero_div, zero_mul, add_zero]; exact h5

include hW hs hu in
theorem K_low (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) {p : P} (h1 : -7 ≤ p 0)
    (h2 : p 0 ≤ W S + 7) (h3 : -(Tb S n : ℝ) ≤ p 1) (h5 : p 1 ≤ (H n : ℝ) - 1) :
    p ∈ KA S n τ u :=
  K_low' hW hs hu hh h1 h2 (by linarith) (by linarith) h5

include hW hs hu in
theorem K_mid (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) {p : P} (h1 : 0 ≤ p 0)
    (h2 : p 0 ≤ W S) (h3 : -(Tb S n : ℝ) ≤ p 1) (h5 : p 1 ≤ (H n : ℝ)) : p ∈ KA S n τ u := by
  have hW1 : (1 : ℝ) ≤ W S := by exact_mod_cast (show 1 ≤ W S by unfold W; omega)
  simp only [KA, KS, Set.mem_setOf_eq]
  refine ⟨by linarith, by linarith, lo_of (by linarith) (by linarith) h3, ?_⟩
  have hA := up_UA hW hs hu hh (v := ((0 : ℝ), (H n : ℝ))) (by simp [UA])
  have hZ := up_UA hW hs hu hh (v := ((W S : ℝ), (H n : ℝ))) (by simp [UA])
  refine up_chord hA hZ (by dsimp only; linarith) h1 h2 ?_
  unfold lin2; dsimp only
  rw [sub_self, zero_div, zero_mul, add_zero]; exact h5

include hW hs hu in
theorem K_up (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) {v : ℝ × ℝ} (hv : v ∈ UA S n τ u) {p : P}
    (h0 : p 0 = v.1) (h1 : p 1 = v.2) : p ∈ KA S n τ u := by
  have hT : (0 : ℝ) ≤ Tb S n := by exact_mod_cast (Tb_pos (S := S) (n := n)).le
  have hH1 : (1 : ℝ) ≤ H n := by exact_mod_cast (show 1 ≤ H n by unfold H; omega)
  obtain ⟨x1, x2⟩ := UA_x hW hs hu hh v hv
  have y1 := UA_ge hW hs hu hh v hv
  simp only [KA, KS, Set.mem_setOf_eq]
  rw [h0, h1]
  exact ⟨x1, x2, lo_of x1 x2 (by linarith), up_UA hW hs hu hh hv⟩

include hW hs hu in
theorem K_chord (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) {a b : ℝ × ℝ} (ha : a ∈ UA S n τ u)
    (hb : b ∈ UA S n τ u) (hab : a.1 < b.1) {p : P} (h1 : a.1 ≤ p 0) (h2 : p 0 ≤ b.1)
    (hy : p 1 ≤ lin2 a b (p 0)) (hy0 : -(Tb S n : ℝ) ≤ p 1) : p ∈ KA S n τ u := by
  obtain ⟨a1, -⟩ := UA_x hW hs hu hh a ha
  obtain ⟨-, b2⟩ := UA_x hW hs hu hh b hb
  simp only [KA, KS, Set.mem_setOf_eq]
  exact ⟨by linarith, by linarith, lo_of (by linarith) (by linarith) hy0,
    up_chord (up_UA hW hs hu hh ha) (up_UA hW hs hu hh hb) hab h1 h2 hy⟩

/-! ## Every piece lies in the region -/

include hW hs hu in
theorem K_base (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) (hτ : 0 < τ) :
    Shift (outV hW hs hτ .base).set (tpl S n τ u .base) ⊆ KA S n τ u := by
  have hW0 : (0 : ℝ) ≤ W S := Nat.cast_nonneg _
  have hT : (0 : ℝ) ≤ Tb S n := by exact_mod_cast (Tb_pos (S := S) (n := n)).le
  have hH1 : (1 : ℝ) ≤ H n := by exact_mod_cast (show 1 ≤ H n by unfold H; omega)
  have hT' : (0 : ℚ) ≤ Tb S n := (Tb_pos (S := S) (n := n)).le
  have hHn : 1 ≤ H n := by unfold H; omega
  apply vl_shift_sub KA_convex
  intro a ha
  simp only [outV, Pc'.base, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    apply K_low' hW hs hu hh <;> simp [tpl, qp] <;> linarith

include hW hs hu in
theorem K_wl (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) (hτ : 0 < τ) :
    Shift (outV hW hs hτ .wl).set (tpl S n τ u .wl) ⊆ KA S n τ u := by
  have hW0 : (0 : ℝ) ≤ W S := Nat.cast_nonneg _
  have hT : (0 : ℝ) ≤ Tb S n := by exact_mod_cast (Tb_pos (S := S) (n := n)).le
  have hH1 : (1 : ℝ) ≤ H n := by exact_mod_cast (show 1 ≤ H n by unfold H; omega)
  have hT' : (0 : ℚ) ≤ Tb S n := (Tb_pos (S := S) (n := n)).le
  have hHn : 1 ≤ H n := by unfold H; omega
  apply vl_shift_sub KA_convex
  intro a ha
  simp only [outV, Pc'.wl, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · apply K_low hW hs hu hh <;> simp [tpl, qp] <;> linarith
  · apply K_low hW hs hu hh <;> simp [tpl, qp] <;> linarith
  · apply K_mid hW hs hu hh <;> simp [tpl, qp]
    linarith
  · apply K_low hW hs hu hh <;> simp [tpl, qp] <;> linarith

include hW hs hu in
theorem K_wr (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) (hτ : 0 < τ) :
    Shift (outV hW hs hτ .wr).set (tpl S n τ u .wr) ⊆ KA S n τ u := by
  have hW0 : (0 : ℝ) ≤ W S := Nat.cast_nonneg _
  have hT : (0 : ℝ) ≤ Tb S n := by exact_mod_cast (Tb_pos (S := S) (n := n)).le
  have hH1 : (1 : ℝ) ≤ H n := by exact_mod_cast (show 1 ≤ H n by unfold H; omega)
  have hT' : (0 : ℚ) ≤ Tb S n := (Tb_pos (S := S) (n := n)).le
  have hHn : 1 ≤ H n := by unfold H; omega
  apply vl_shift_sub KA_convex
  intro a ha
  simp only [outV, Pc'.wr, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · apply K_low hW hs hu hh <;> simp [tpl, qp] <;> linarith
  · apply K_low hW hs hu hh <;> simp [tpl, qp] <;> linarith
  · apply K_low hW hs hu hh <;> simp [tpl, qp] <;> linarith
  · apply K_mid hW hs hu hh <;> simp [tpl, qp]
    linarith

include hW hs hu in
theorem K_ancL (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) (hτ : 0 < τ) (i : Fin (tmpl S n).nA) :
    Shift (outV hW hs hτ (.ancL i)).set (tpl S n τ u (.ancL i)) ⊆ KA S n τ u := by
  intro p hp
  have hB := bx_ancL hW hs hτ hu i p hp
  simp only [InB, bx] at hB
  obtain ⟨b1, b2, b3, b4⟩ := hB
  obtain ⟨i0, i1⟩ := fi i
  have hHn : (H n : ℝ) = 3 * n + 4 := by unfold H; push_cast; ring
  have hW1 : (1 : ℝ) ≤ W S := by exact_mod_cast (show 1 ≤ W S by unfold W; omega)
  have hT : (0 : ℝ) ≤ Tb S n := by exact_mod_cast (Tb_pos (S := S) (n := n)).le
  apply K_low hW hs hu hh <;> linarith

include hW hs hu in
theorem K_ancR (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) (hτ : 0 < τ) (i : Fin (tmpl S n).nA) :
    Shift (outV hW hs hτ (.ancR i)).set (tpl S n τ u (.ancR i)) ⊆ KA S n τ u := by
  intro p hp
  have hB := bx_ancR hW hs hτ hu i p hp
  simp only [InB, bx] at hB
  obtain ⟨b1, b2, b3, b4⟩ := hB
  obtain ⟨i0, i1⟩ := fi i
  have hHn : (H n : ℝ) = 3 * n + 4 := by unfold H; push_cast; ring
  have hW1 : (1 : ℝ) ≤ W S := by exact_mod_cast (show 1 ≤ W S by unfold W; omega)
  have hT : (0 : ℝ) ≤ Tb S n := by exact_mod_cast (Tb_pos (S := S) (n := n)).le
  apply K_low hW hs hu hh <;> linarith

include hW hs hu in
theorem K_cell (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) (hτ : 0 < τ) (k : Cell (tmpl S n).D) :
    Shift (outV hW hs hτ (.cell k)).set (tpl S n τ u (.cell k)) ⊆ KA S n τ u := by
  apply vl_shift_sub KA_convex
  intro a ha
  have hkW : (k 0 : ℕ) < W S := cellW k
  have hkH : (k 1 : ℕ) < H n := cellH k
  have hg : (cg S n τ τ true (k 0) (k 1)).Good := cg_good hW hs hkW hkH (fun _ => hτ)
  have hmem : qp a.1 ∈ ((cg S n τ τ true (k 0) (k 1)).vl hg).set := VL.mem_set _ ha
  have ha' : a ∈ (cg S n τ τ true (k 0) (k 1)).verts := ha
  have p0 : (qp a.1 + tpl S n τ u (.cell k)) 0 = a.1.1 + xs n u (k 1) := by simp [tpl, qp]
  have p1 : (qp a.1 + tpl S n τ u (.cell k)) 1 = a.1.2 + Vp S n τ u (k 1) (k 0) := by
    simp [tpl, qp]
  have hB := bx_cell' hW hs hτ hu hh hkW hkH (p := qp a.1 + tpl S n τ u (.cell k))
    (by rw [p0, p1, add_sub_cancel_right, add_sub_cancel_right]; exact hmem)
  generalize qp a.1 + tpl S n τ u (.cell k) = p at p0 p1 hB ⊢
  simp only [InB, bxc] at hB
  obtain ⟨b1, b2, b3, b4⟩ := hB
  have hT : (0 : ℝ) ≤ Tb S n := by exact_mod_cast (Tb_pos (S := S) (n := n)).le
  have hx0 : 0 ≤ p 0 := by
    split_ifs at b1 with h
    · exact b1
    · have : (1 : ℝ) ≤ ((k 0 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
      linarith
  have hx1 : p 0 ≤ W S := by
    split_ifs at b2 with h
    · exact b2
    · have : ((k 0 : ℕ) : ℝ) + 2 ≤ W S := by exact_mod_cast (show (k 0 : ℕ) + 2 ≤ W S by omega)
      linarith
  have hy0 : -(Tb S n : ℝ) ≤ p 1 := by
    split_ifs at b3 with h
    · linarith
    · have : (1 : ℝ) ≤ ((k 1 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
      linarith
  by_cases h0 : (k 1 : ℕ) + 1 = H n
  · have eT : (cg S n τ τ true (k 0) (k 1)).yT = H n - τ := yT_hc (h := h0)
    obtain ⟨hε, hE0, -⟩ := E0_small hs
    obtain ⟨t0, -⟩ := tau_small hs
    have hV : |Vp S n τ u (k 1) (k 0)| ≤ E0 τ := Vp_abs hW hs hu _ _
    have hV' := (abs_le.1 hV).2
    have hyT : (a.1.2 : ℝ) ≤ (H n : ℝ) - τ → p 1 ≤ H n := fun h => by rw [p1]; linarith
    have hroof : (cg S n τ τ true (k 0) (k 1)).roof =
        if true = true ∧ (k 1 : ℕ) + 1 = H n ∧ top S (k 0) ≠ .plain then
          some (((k 0 : ℕ) : ℚ) + 1 / 2, (H n : ℚ) + tipY S τ (k 0)) else none := rfl
    by_cases hc : top S (k 0) ≠ .plain
    · rw [if_pos ⟨rfl, h0, hc⟩] at hroof
      rcases vert_roof hg hroof ha' with ht | ht
      · have hxs : xs n u (k 1) = 0 :=
          xs_un (by rw [show (k 1 : ℕ) = H n - 1 by omega]; exact Hm1_np)
        refine K_up hW hs hu hh (UA_of_chn (rpA_mem hkW hc)) ?_ ?_
        · rw [p0, ht, hxs]; simp [shH, rpA]
        · rw [p1, ht, show (k 1 : ℕ) = H n - 1 by omega]; simp [shH, rpA]; ring
      · refine K_mid hW hs hu hh hx0 hx1 hy0 (hyT ?_)
        have := (Rat.cast_le (K := ℝ)).2 ht
        rw [eT] at this; push_cast at this; exact this
    · rw [if_neg (fun h => hc h.2.2)] at hroof
      refine K_mid hW hs hu hh hx0 hx1 hy0 (hyT ?_)
      have := CellG'.top_none hg hmem hroof
      rw [eT] at this; push_cast at this; simpa using this
  · rw [if_neg h0] at b4
    refine K_mid hW hs hu hh hx0 hx1 hy0 ?_
    have : ((k 1 : ℕ) : ℝ) + 2 ≤ H n := by exact_mod_cast (show (k 1 : ℕ) + 2 ≤ H n by omega)
    linarith

include hW hs hu hH in
theorem K_top (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) (hτ : 0 < τ) (j : Fin (tmpl S n).nT) :
    Shift (outV hW hs hτ (.top j)).set (tpl S n τ u (.top j)) ⊆ KA S n τ u := by
  apply vl_shift_sub KA_convex
  intro a ha
  have hj : (j : ℕ) < nT S := j.2
  have hB := bx_top hW hs hτ hu hh j (qp a.1 + tpl S n τ u (.top j)) (by
    show qp a.1 + tpl S n τ u (.top j) - tpl S n τ u (.top j) ∈ (outV hW hs hτ (.top j)).set
    rw [add_sub_cancel_right]; exact VL.mem_set _ ha)
  have p0 : (qp a.1 + tpl S n τ u (.top j)) 0 =
      a.1.1 + (vL S n τ u j - vR S n τ u j) / (2 * gOf S j) := by simp [tpl, qp]
  have p1 : (qp a.1 + tpl S n τ u (.top j)) 1 = a.1.2 + (vL S n τ u j + vR S n τ u j) / 2 := by
    simp [tpl, qp]
  generalize qp a.1 + tpl S n τ u (.top j) = p at p0 p1 hB ⊢
  simp only [InB, bx] at hB
  obtain ⟨b1, b2, b3, b4⟩ := hB
  obtain ⟨f1, f2⟩ := fj j
  have hT : (0 : ℝ) ≤ Tb S n := by exact_mod_cast (Tb_pos (S := S) (n := n)).le
  have hH1 : (1 : ℝ) ≤ H n := by exact_mod_cast (show 1 ≤ H n by unfold H; omega)
  have hy0 : -(Tb S n : ℝ) ≤ p 1 := by linarith
  obtain ⟨hε, hE0, -⟩ := E0_small hs
  obtain ⟨t0, t1⟩ := tau_small hs
  have hvL : |vL S n τ u j| ≤ E0 τ := Vp_abs hW hs hu _ _
  have hvR : |vR S n τ u j| ≤ E0 τ := Vp_abs hW hs hu _ _
  have hvL' := abs_le.1 hvL
  have hvR' := abs_le.1 hvR
  have hy : (a.1.2 : ℝ) ≤ (H n : ℝ) - τ → p 1 ≤ H n := fun h => by rw [p1]; linarith
  simp only [outV, Pc'.top, Pc'.topList, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact K_mid hW hs hu hh (by linarith) (by linarith) hy0 (hy (by norm_num))
  · exact K_mid hW hs hu hh (by linarith) (by linarith) hy0 (hy (by norm_num; linarith))
  · exact K_mid hW hs hu hh (by linarith) (by linarith) hy0 (hy (by norm_num))
  · have q0 : p 0 = (shH (H n) (tpA S n τ u j)).1 := by rw [p0]; simp [shH, tpA]
    have q1 : p 1 = (shH (H n) (tpA S n τ u j)).2 := by rw [p1]; simp [shH, tpA]; ring
    obtain ⟨r, t, σ, hb⟩ := tri_fP hj
    generalize hJ : triBlock S j = J at hb
    obtain ⟨l1, hrt, l3, l4, -⟩ := blocks_fP hb
    obtain ⟨s4, s8⟩ := triBlock_fP hb
    have hJB := blocks_lt hb
    have hQm : tpA S n τ u (J - S.lin.length + 1) ∈ chnA S n τ u (nB S) 0 :=
      (chnA_mem (nB S) 0 J (by omega) (by omega)).2 (by omega) _
        (by unfold blkA; rw [hb]; exact List.mem_singleton_self _)
    unfold triBlock at hJ
    rcases Nat.even_or_odd' (j : ℕ) with ⟨m, hm | hm⟩
    · have e1 : (j : ℕ) = J - S.lin.length := by omega
      rw [e1] at q0 q1
      have hOm : rpA S n τ u (12 * J) ∈ chnA S n τ u (nB S) 0 :=
        (chnA_mem (nB S) 0 J (by omega) (by omega)).1
      have hF : F (u r) (u t) = 0 := hH.2 (r, t) hrt
      have hc : crs (rpA S n τ u (12 * J)) (tpA S n τ u (J - S.lin.length))
          (tpA S n τ u (J - S.lin.length + 1)) = 0 := by
        rw [tpA_P hW hs hu hb, tpA_Q hW hs hu hb, rpA_post hW, Ineqs.crs_nom hb, hF, mul_zero]
      have hkr : |(kk : ℝ) * u r| ≤ 20 * (τ : ℝ) ^ 2 := by
        rw [abs_mul, kk_val, abs_of_pos (by norm_num : (0 : ℝ) < 105 / 44)]
        have := hu r; nlinarith
      have hkt : |(kk : ℝ) * u t| ≤ 20 * (τ : ℝ) ^ 2 := by
        rw [abs_mul, kk_val, abs_of_pos (by norm_num : (0 : ℝ) < 105 / 44)]
        have := hu t; nlinarith
      have h20 : 20 * (τ : ℝ) ^ 2 ≤ 1 := by nlinarith
      have xO : (rpA S n τ u (12 * J)).1 = 12 * J + 1 / 2 := by simp [rpA]
      have xP : (tpA S n τ u (J - S.lin.length)).1 = 12 * J + 4 + kk * u r := by
        rw [tpA_P hW hs hu hb]; dsimp only; rw [tipT_fst, s4]; push_cast; ring
      have xQ : (tpA S n τ u (J - S.lin.length + 1)).1 = 12 * J + 8 + kk * u t := by
        rw [tpA_Q hW hs hu hb]; dsimp only; rw [tipT_fst, s8]; push_cast; ring
      have kr := abs_le.1 hkr
      have kt := abs_le.1 hkt
      have hoq : (shH (H n) (rpA S n τ u (12 * J))).1 <
          (shH (H n) (tpA S n τ u (J - S.lin.length + 1))).1 := by
        simp only [shH]; rw [xO, xQ]; linarith
      have hon := on_chord (by rw [crs_shH]; exact hc) hoq
      refine K_chord hW hs hu hh (UA_of_chn hOm) (UA_of_chn hQm) hoq ?_ ?_ ?_ hy0
      · rw [q0]; simp only [shH]; rw [xO, xP]; linarith
      · rw [q0]; simp only [shH]; rw [xP, xQ]; linarith
      · rw [q0, q1]; exact le_of_eq hon
    · have e1 : (j : ℕ) = J - S.lin.length + 1 := by omega
      rw [e1] at q0 q1
      exact K_up hW hs hu hh (UA_of_chn hQm) q0 q1

include hW hs hu hH in
theorem K_all (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) (hτ : 0 < τ) (k : Pc (tmpl S n)) :
    Shift (outV hW hs hτ k).set (tpl S n τ u k) ⊆ KA S n τ u := by
  cases k with
  | base => exact K_base hW hs hu hh hτ
  | wl => exact K_wl hW hs hu hh hτ
  | wr => exact K_wr hW hs hu hh hτ
  | cell k => exact K_cell hW hs hu hh hτ k
  | ancL i => exact K_ancL hW hs hu hh hτ i
  | ancR i => exact K_ancR hW hs hu hh hτ i
  | top j => exact K_top hW hs hu hH hh hτ j

include hW hs hu hH in
/-- **Completeness of the area reduction**: a small solution of the signal system gives a
placement of the output pieces, with pairwise disjoint interiors, whose convex hull has area at
most `outA + I0`. -/
theorem area_complete (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) (hτ : 0 < τ)
    (hpar : ∀ r s, 1 ≤ r → r < H n → 1 ≤ s → s < W S →
      16 * (τ : ℝ) ^ 2 ≤ (par S n (rkL S r s) : ℝ)) :
    ∃ t : Pc (tmpl S n) → P,
      (∀ k k', k ≠ k' → Disjoint (interior (Shift (outV hW hs hτ k).set (t k)))
        (interior (Shift (outV hW hs hτ k').set (t k')))) ∧
      MeasureTheory.volume (convexHull ℝ (⋃ k, Shift (outV hW hs hτ k).set (t k))) ≤
        ENNReal.ofReal (outA (W S) (H n) (Tb S n) + I0 S τ) := by
  refine ⟨tpl S n τ u, tpl_disj hW hs hτ hu hh hpar, ?_⟩
  have hsub : convexHull ℝ (⋃ k, Shift (outV hW hs hτ k).set (tpl S n τ u k)) ⊆ KA S n τ u :=
    convexHull_min (Set.iUnion_subset fun k => K_all hW hs hu hH hh hτ k) KA_convex
  exact (MeasureTheory.measure_mono hsub).trans (vol_KA hW hs hu hH hh)

end

end

end Hull.Cham.Lay
