import Cham.Poly
import EtrInv

/-!
# Signals: the arithmetic of `sec:small`

A *signal system* consists of linear tests `c₁ ε + c₂ ε² + ∑ aᵢ uᵢ ≤ 0` and tests
`F(r, t) = r + t + r t = 0`. An `ETR-INV` instance becomes such a system; a variable `x` becomes
signals `u = ε x`.

* Every constraint gets a block of `B = 15` signals. Its first slots carry the occurrences of its
  variables; two occurrences of the same variable are linked by equality tests, so no index has to
  be compressed (variable indices are binary in the input).
* `x y = 1` becomes `u u' = ε²`, written with `4 u u' = (u + u')² - (u - u')²`. The square of a
  signal `w` is `-t₃` for the chain `F(w, t₁) = F(-w, t₂) = F((t₁ + t₂)/2, t₃) = 0`: the relation
  `F(r, t) = 0` means `(1 + r)(1 + t) = 1`, so `t = J(r) = (1 + r)⁻¹ - 1`, and then
  `(J(w) + J(-w)) / 2 = w² / (1 - w²)` and `J(w² / (1 - w²)) = -w²`.

Soundness (`sound`) needs no bound on the signals; completeness (`complete`) gives `|u| ≤ 8 ε`.
The manuscript uses `2 u u' = (u + u')² - u² - u'²`; the identity here needs two squares instead
of three.
-/

namespace Hull.Cham.Sig

open Hull

/-- A linear test `c₁ ε + c₂ ε² + ∑ a u ≤ 0`, with terms `(index, coefficient)`. -/
structure LinT where
  c1 : ℚ
  c2 : ℚ
  terms : List (ℕ × ℚ)

/-- A system of linear tests and `F`-tests `(r, t)`. -/
structure Sys where
  lin : List LinT
  fs : List (ℕ × ℕ)

noncomputable section

def termsVal (u : ℕ → ℝ) (l : List (ℕ × ℚ)) : ℝ := (l.map fun p => (p.2 : ℝ) * u p.1).sum

def LinT.val (ε : ℝ) (u : ℕ → ℝ) (l : LinT) : ℝ :=
  (l.c1 : ℝ) * ε + (l.c2 : ℝ) * ε ^ 2 + termsVal u l.terms

def F (r t : ℝ) : ℝ := r + t + r * t

def Sys.Holds (S : Sys) (ε : ℝ) (u : ℕ → ℝ) : Prop :=
  (∀ l ∈ S.lin, l.val ε u ≤ 0) ∧ ∀ p ∈ S.fs, F (u p.1) (u p.2) = 0

end

/-! ## The system of an `ETR-INV` instance -/

/-- Signals per constraint. -/
def B : ℕ := 15

/-- The occupied slots of a constraint, with their variables. -/
def slots : InvConstraint → List (ℕ × ℕ)
  | .one i => [(0, i)]
  | .add i j k => [(0, i), (1, j), (2, k)]
  | .inv i j => [(0, i), (1, j)]

/-- Both signs of a linear equation. -/
def eqn (c1 c2 : ℚ) (t : List (ℕ × ℚ)) : List LinT :=
  [⟨c1, c2, t⟩, ⟨-c1, -c2, t.map fun p => (p.1, -p.2)⟩]

/-- Linear tests of the square chain of `w = u a + e u b` in the fresh signals `o, …, o + 5`. -/
def sqLin (a b : ℕ) (e : ℚ) (o : ℕ) : List LinT :=
  eqn 0 0 [(a, -1), (b, -e), (o, 1)] ++ eqn 0 0 [(a, 1), (b, e), (o + 2, 1)] ++
    eqn 0 0 [(o + 1, -1 / 2), (o + 3, -1 / 2), (o + 4, 1)]

/-- `F`-tests of the square chain. -/
def sqF (o : ℕ) : List (ℕ × ℕ) := [(o, o + 1), (o + 2, o + 3), (o + 4, o + 5)]

/-- Linear tests of a constraint in block `k`. -/
def localLin (k : ℕ) : InvConstraint → List LinT
  | .one _ => eqn (-1) 0 [(B * k, 1)]
  | .add _ _ _ => eqn 0 0 [(B * k, 1), (B * k + 1, 1), (B * k + 2, -1)]
  | .inv _ _ => sqLin (B * k) (B * k + 1) 1 (B * k + 3) ++
      sqLin (B * k) (B * k + 1) (-1) (B * k + 9) ++ eqn 0 (-4) [(B * k + 8, -1), (B * k + 14, 1)]

/-- `F`-tests of a constraint in block `k`. -/
def localF (k : ℕ) : InvConstraint → List (ℕ × ℕ)
  | .inv _ _ => sqF (B * k + 3) ++ sqF (B * k + 9)
  | _ => []

def linAt : ℕ → List InvConstraint → List LinT
  | _, [] => []
  | k, c :: cs => localLin k c ++ linAt (k + 1) cs

def fAt : ℕ → List InvConstraint → List (ℕ × ℕ)
  | _, [] => []
  | k, c :: cs => localF k c ++ fAt (k + 1) cs

/-- Occurrences: signal index and variable. -/
def occAt : ℕ → List InvConstraint → List (ℕ × ℕ)
  | _, [] => []
  | k, c :: cs => (slots c).map (fun p => (B * k + p.1, p.2)) ++ occAt (k + 1) cs

/-- `ε / 2 ≤ u ≤ 2 ε` at every occurrence. -/
def bounds (o : List (ℕ × ℕ)) : List LinT :=
  o.flatMap fun p => [⟨1 / 2, 0, [(p.1, -1)]⟩, ⟨-2, 0, [(p.1, 1)]⟩]

/-- Equal signals at occurrences of the same variable. -/
def links (o : List (ℕ × ℕ)) : List LinT :=
  o.flatMap fun p => o.flatMap fun q =>
    if p.1 < q.1 ∧ p.2 = q.2 then eqn 0 0 [(p.1, 1), (q.1, -1)] else []

/-- The signal system of an `ETR-INV` instance. -/
def sys (cs : List InvConstraint) : Sys :=
  ⟨linAt 0 cs ++ bounds (occAt 0 cs) ++ links (occAt 0 cs), fAt 0 cs⟩

/-! ## Bookkeeping -/

section Book

variable {ε : ℝ} {u : ℕ → ℝ}

theorem termsVal_nil : termsVal u [] = 0 := rfl

theorem termsVal_cons (p : ℕ × ℚ) (l : List (ℕ × ℚ)) :
    termsVal u (p :: l) = p.2 * u p.1 + termsVal u l := by
  simp [termsVal]

theorem termsVal_neg (l : List (ℕ × ℚ)) :
    termsVal u (l.map fun p => (p.1, -p.2)) = -termsVal u l := by
  induction l with
  | nil => simp [termsVal]
  | cons p l ih => simp only [List.map_cons, termsVal_cons, ih]; push_cast; ring

theorem eqn_holds {c1 c2 : ℚ} {t : List (ℕ × ℚ)} {L : List LinT} (hsub : ∀ l ∈ eqn c1 c2 t, l ∈ L)
    (h : ∀ l ∈ L, l.val ε u ≤ 0) : (c1 : ℝ) * ε + c2 * ε ^ 2 + termsVal u t = 0 := by
  have h1 := h ⟨c1, c2, t⟩ (hsub _ (by simp [eqn]))
  have h2 := h ⟨-c1, -c2, t.map fun p => (p.1, -p.2)⟩ (hsub _ (by simp [eqn]))
  simp only [LinT.val, termsVal_neg] at h1 h2
  push_cast at h2
  linarith

theorem eqn_of {c1 c2 : ℚ} {t : List (ℕ × ℚ)}
    (h : (c1 : ℝ) * ε + c2 * ε ^ 2 + termsVal u t = 0) : ∀ l ∈ eqn c1 c2 t, l.val ε u ≤ 0 := by
  intro l hl
  simp only [eqn, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> simp only [LinT.val, termsVal_neg] <;> push_cast <;> linarith

theorem mem_at {k0 : ℕ} {cs : List InvConstraint} {c : InvConstraint} (hc : c ∈ cs) :
    ∃ k, (∀ l ∈ localLin k c, l ∈ linAt k0 cs) ∧ (∀ f ∈ localF k c, f ∈ fAt k0 cs) ∧
      ∀ p ∈ slots c, (B * k + p.1, p.2) ∈ occAt k0 cs := by
  induction cs generalizing k0 with
  | nil => simp at hc
  | cons d cs ih =>
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨k0, fun l hl => List.mem_append_left _ hl, fun f hf => List.mem_append_left _ hf,
        fun p hp => List.mem_append_left _ (List.mem_map_of_mem hp)⟩
    · obtain ⟨k, h1, h2, h3⟩ := ih (k0 := k0 + 1) hc
      exact ⟨k, fun l hl => List.mem_append_right _ (h1 l hl),
        fun f hf => List.mem_append_right _ (h2 f hf), fun p hp => List.mem_append_right _ (h3 p hp)⟩

theorem of_mem_linAt {k0 : ℕ} {cs : List InvConstraint} {l : LinT} (hl : l ∈ linAt k0 cs) :
    ∃ k c, cs[k]? = some c ∧ l ∈ localLin (k0 + k) c := by
  induction cs generalizing k0 with
  | nil => simp [linAt] at hl
  | cons d cs ih =>
    rcases List.mem_append.1 hl with h | h
    · exact ⟨0, d, rfl, h⟩
    · obtain ⟨k, c, h1, h2⟩ := ih h
      exact ⟨k + 1, c, h1, by rwa [← add_assoc, add_right_comm]⟩

theorem of_mem_fAt {k0 : ℕ} {cs : List InvConstraint} {f : ℕ × ℕ} (hf : f ∈ fAt k0 cs) :
    ∃ k c, cs[k]? = some c ∧ f ∈ localF (k0 + k) c := by
  induction cs generalizing k0 with
  | nil => simp [fAt] at hf
  | cons d cs ih =>
    rcases List.mem_append.1 hf with h | h
    · exact ⟨0, d, rfl, h⟩
    · obtain ⟨k, c, h1, h2⟩ := ih h
      exact ⟨k + 1, c, h1, by rwa [← add_assoc, add_right_comm]⟩

theorem of_mem_occAt {k0 : ℕ} {cs : List InvConstraint} {p : ℕ × ℕ} (hp : p ∈ occAt k0 cs) :
    ∃ k c, cs[k]? = some c ∧ ∃ q ∈ slots c, p = (B * (k0 + k) + q.1, q.2) := by
  induction cs generalizing k0 with
  | nil => simp [occAt] at hp
  | cons d cs ih =>
    rcases List.mem_append.1 hp with h | h
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
      exact ⟨0, d, rfl, q, hq, rfl⟩
    · obtain ⟨k, c, h1, q, hq, rfl⟩ := ih h
      exact ⟨k + 1, c, h1, q, hq, by rw [← add_assoc, add_right_comm]⟩

end Book

/-! ## Squares through `F` -/

noncomputable section

/-- The value `t` with `F(r, t) = 0`. -/
def J (r : ℝ) : ℝ := (1 + r)⁻¹ - 1

/-- The intended signals of the square chain of `w`. -/
def sqVal (w : ℝ) : ℕ → ℝ
  | 0 => w
  | 1 => J w
  | 2 => -w
  | 3 => J (-w)
  | 4 => (J w + J (-w)) / 2
  | 5 => J ((J w + J (-w)) / 2)
  | _ => 0

end

theorem F_J {r : ℝ} (hr : 1 + r ≠ 0) : F r (J r) = 0 := by
  unfold F J
  have : (1 + r) * (1 + r)⁻¹ = 1 := mul_inv_cancel₀ hr
  linear_combination this

/-- **Soundness of the square chain.** No bound on `w` is needed. -/
theorem sq_sound {w r1 t1 r2 t2 r3 t3 : ℝ} (h1 : r1 = w) (h2 : r2 = -w) (h3 : r3 = (t1 + t2) / 2)
    (f1 : F r1 t1 = 0) (f2 : F r2 t2 = 0) (f3 : F r3 t3 = 0) : t3 = -w ^ 2 := by
  subst h1 h2 h3
  unfold F at f1 f2 f3
  linear_combination (-(1 + t3) * (1 - r1) / 2) * f1 + (-(1 + t3) * (1 + r1) / 2) * f2 +
    (1 - r1 ^ 2) * f3

theorem J_avg {w : ℝ} (h1 : 1 + w ≠ 0) (h2 : 1 - w ≠ 0) :
    (J w + J (-w)) / 2 = w ^ 2 / (1 - w ^ 2) := by
  have h2' : 1 + -w ≠ 0 := by rwa [← sub_eq_add_neg]
  have h3 : 1 - w ^ 2 ≠ 0 := by
    rw [show 1 - w ^ 2 = (1 + w) * (1 - w) by ring]; exact mul_ne_zero h1 h2
  unfold J
  field_simp
  ring

theorem J_sq {w : ℝ} (h : 1 - w ^ 2 ≠ 0) : J (w ^ 2 / (1 - w ^ 2)) = -w ^ 2 := by
  unfold J
  rw [show 1 + w ^ 2 / (1 - w ^ 2) = (1 - w ^ 2)⁻¹ by field_simp; ring, inv_inv]
  ring

theorem sq_complete {w : ℝ} (hw : |w| ≤ 1 / 4) :
    F (sqVal w 0) (sqVal w 1) = 0 ∧ F (sqVal w 2) (sqVal w 3) = 0 ∧
      F (sqVal w 4) (sqVal w 5) = 0 ∧ sqVal w 5 = -w ^ 2 ∧ ∀ d, |sqVal w d| ≤ 2 * |w| := by
  have hw' := abs_le.1 hw
  have h1 : 1 + w ≠ 0 := by intro h; linarith
  have h2 : 1 - w ≠ 0 := by intro h; linarith
  have h3 : 1 - w ^ 2 ≠ 0 := by nlinarith
  have hb : (J w + J (-w)) / 2 = w ^ 2 / (1 - w ^ 2) := J_avg h1 h2
  have hb0 : 0 ≤ w ^ 2 / (1 - w ^ 2) := div_nonneg (sq_nonneg _) (by nlinarith)
  have h5 : sqVal w 5 = -w ^ 2 := by simp only [sqVal]; rw [hb, J_sq h3]
  refine ⟨F_J (r := w) h1, F_J (r := -w) (by intro h; linarith), ?_, h5, fun d => ?_⟩
  · simp only [sqVal]; rw [hb]; exact F_J (by linarith)
  · have hJ : ∀ r : ℝ, |r| ≤ 1 / 4 → |J r| ≤ 2 * |r| := by
      intro r hr
      have hr' := abs_le.1 hr
      have hpos : 0 < 1 + r := by linarith
      have : J r = -r / (1 + r) := by unfold J; field_simp; ring
      rw [this, abs_div, abs_neg, abs_of_pos hpos, div_le_iff₀ hpos]
      nlinarith [abs_nonneg r]
    match d with
    | 0 => simp only [sqVal]; linarith [abs_nonneg w]
    | 1 => exact hJ w hw
    | 2 => simp only [sqVal, abs_neg]; linarith [abs_nonneg w]
    | 3 => simp only [sqVal]; have := hJ (-w) (by rwa [abs_neg]); rwa [abs_neg] at this
    | 4 =>
      simp only [sqVal]; rw [hb, abs_of_nonneg hb0, div_le_iff₀ (by nlinarith)]
      have : w ^ 2 = |w| ^ 2 := (sq_abs w).symm
      nlinarith [abs_nonneg w]
    | 5 =>
      rw [h5, abs_neg, abs_of_nonneg (sq_nonneg _)]
      have : w ^ 2 = |w| ^ 2 := (sq_abs w).symm
      nlinarith [abs_nonneg w]
    | d + 6 => simp only [sqVal, abs_zero]; positivity

/-! ## Soundness -/

theorem sqLin_sound {a b : ℕ} {e : ℚ} {o : ℕ} {ε : ℝ} {u : ℕ → ℝ} {L : List LinT}
    (hsub : ∀ l ∈ sqLin a b e o, l ∈ L) (hL : ∀ l ∈ L, l.val ε u ≤ 0)
    (hF : ∀ f ∈ sqF o, F (u f.1) (u f.2) = 0) : u (o + 5) = -(u a + e * u b) ^ 2 := by
  have e1 := eqn_holds (c1 := 0) (c2 := 0) (t := [(a, -1), (b, -e), (o, 1)])
    (fun l h => hsub l (by simp [sqLin, h])) hL
  have e2 := eqn_holds (c1 := 0) (c2 := 0) (t := [(a, 1), (b, e), (o + 2, 1)])
    (fun l h => hsub l (by simp [sqLin, h])) hL
  have e3 := eqn_holds (c1 := 0) (c2 := 0) (t := [(o + 1, -1 / 2), (o + 3, -1 / 2), (o + 4, 1)])
    (fun l h => hsub l (by simp [sqLin, h])) hL
  simp only [termsVal_cons, termsVal_nil] at e1 e2 e3
  push_cast at e1 e2 e3
  exact sq_sound (r1 := u o) (r2 := u (o + 2)) (r3 := u (o + 4)) (t1 := u (o + 1))
    (t2 := u (o + 3)) (by linarith) (by linarith) (by linarith) (hF (o, o + 1) (by simp [sqF]))
    (hF (o + 2, o + 3) (by simp [sqF])) (hF (o + 4, o + 5) (by simp [sqF]))

/-- **Soundness**: a solution of the signal system gives a solution of the instance. -/
theorem sound {cs : List InvConstraint} {ε : ℝ} (hε : 0 < ε) {u : ℕ → ℝ}
    (h : (sys cs).Holds ε u) : ∃ x : ℕ → ℝ, (∀ i, 1 / 2 ≤ x i ∧ x i ≤ 2) ∧ ∀ c ∈ cs, c.Holds x := by
  classical
  obtain ⟨hl, hf⟩ := h
  set o := occAt 0 cs with ho
  have hb : ∀ p ∈ o, ε / 2 ≤ u p.1 ∧ u p.1 ≤ 2 * ε := by
    intro p hp
    have h1 := hl ⟨1 / 2, 0, [(p.1, -1)]⟩ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨p, hp, by simp⟩)))
    have h2 := hl ⟨-2, 0, [(p.1, 1)]⟩ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨p, hp, by simp⟩)))
    simp only [LinT.val, termsVal_cons, termsVal_nil] at h1 h2
    push_cast at h1 h2
    constructor <;> linarith
  have hlk1 : ∀ p ∈ o, ∀ q ∈ o, p.1 < q.1 → p.2 = q.2 → u p.1 = u q.1 := by
    intro p hp q hq hpq e
    have := eqn_holds (L := (sys cs).lin) (c1 := 0) (c2 := 0) (t := [(p.1, 1), (q.1, -1)])
      (fun l hl' => List.mem_append_right _ (List.mem_flatMap.2 ⟨p, hp,
        List.mem_flatMap.2 ⟨q, hq, by rw [if_pos ⟨hpq, e⟩]; exact hl'⟩⟩)) hl
    simp only [termsVal_cons, termsVal_nil] at this
    push_cast at this
    linarith
  have hlk : ∀ p ∈ o, ∀ q ∈ o, p.2 = q.2 → u p.1 = u q.1 := by
    intro p hp q hq e
    rcases lt_trichotomy p.1 q.1 with h | h | h
    · exact hlk1 p hp q hq h e
    · rw [h]
    · exact (hlk1 q hq p hp h e.symm).symm
  let x : ℕ → ℝ := fun v => if h : ∃ p ∈ o, p.2 = v then u h.choose.1 / ε else 1
  have hx : ∀ p ∈ o, x p.2 = u p.1 / ε := by
    intro p hp
    have h' : ∃ q ∈ o, q.2 = p.2 := ⟨p, hp, rfl⟩
    simp only [x, dif_pos h']
    rw [hlk _ h'.choose_spec.1 _ hp h'.choose_spec.2]
  refine ⟨x, fun v => ?_, fun c hc => ?_⟩
  · by_cases h' : ∃ p ∈ o, p.2 = v
    · obtain ⟨p, hp, rfl⟩ := h'
      rw [hx p hp]
      obtain ⟨b1, b2⟩ := hb p hp
      constructor
      · rw [le_div_iff₀ hε]; linarith
      · rw [div_le_iff₀ hε]; linarith
    · simp only [x, dif_neg h']; norm_num
  · obtain ⟨k, h1, h2, h3⟩ := mem_at (k0 := 0) hc
    have hsub : ∀ l ∈ localLin k c, l ∈ (sys cs).lin :=
      fun l h' => List.mem_append_left _ (List.mem_append_left _ (h1 l h'))
    have hF : ∀ f ∈ localF k c, F (u f.1) (u f.2) = 0 := fun f h' => hf f (h2 f h')
    have hne := hε.ne'
    cases c with
    | one i =>
      have e := eqn_holds (fun l h' => hsub l h') hl
      have hi := hx _ (h3 (0, i) (by simp [slots]))
      simp only [termsVal_cons, termsVal_nil, add_zero] at e hi
      push_cast at e
      show x i = 1
      rw [hi, div_eq_one_iff_eq hne]; linarith
    | add i j m =>
      have e := eqn_holds (fun l h' => hsub l h') hl
      have hi := hx _ (h3 (0, i) (by simp [slots]))
      have hj := hx _ (h3 (1, j) (by simp [slots]))
      have hm := hx _ (h3 (2, m) (by simp [slots]))
      simp only [termsVal_cons, termsVal_nil, add_zero] at e hi hj hm
      push_cast at e
      show x i + x j = x m
      rw [hi, hj, hm, ← add_div, div_left_inj' hne]; linarith
    | inv i j =>
      have s1 := sqLin_sound (a := B * k) (b := B * k + 1) (e := 1) (o := B * k + 3)
        (fun l h' => hsub l (by simp [localLin, h'])) hl (fun f h' => hF f (by simp [localF, h']))
      have s2 := sqLin_sound (a := B * k) (b := B * k + 1) (e := -1) (o := B * k + 9)
        (fun l h' => hsub l (by simp [localLin, h'])) hl (fun f h' => hF f (by simp [localF, h']))
      have e := eqn_holds (c1 := 0) (c2 := -4) (t := [(B * k + 8, -1), (B * k + 14, 1)])
        (fun l h' => hsub l (by simp [localLin, h'])) hl
      have hi := hx _ (h3 (0, i) (by simp [slots]))
      have hj := hx _ (h3 (1, j) (by simp [slots]))
      simp only [termsVal_cons, termsVal_nil, add_zero] at e hi hj
      push_cast at e s1 s2
      rw [show B * k + 3 + 5 = B * k + 8 by ring] at s1
      rw [show B * k + 9 + 5 = B * k + 14 by ring] at s2
      show x i * x j = 1
      rw [hi, hj, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hne hne)]
      nlinarith

/-! ## Completeness -/

noncomputable section

/-- Intended signals of a constraint, by slot. -/
def locVal (ε : ℝ) (x : ℕ → ℝ) : InvConstraint → ℕ → ℝ
  | .one i, s => if s = 0 then ε * x i else 0
  | .add i j k, s => if s = 0 then ε * x i else if s = 1 then ε * x j else
      if s = 2 then ε * x k else 0
  | .inv i j, s => if s = 0 then ε * x i else if s = 1 then ε * x j else if s < 3 then 0 else
      if s < 9 then sqVal (ε * x i + ε * x j) (s - 3) else sqVal (ε * x i - ε * x j) (s - 9)

/-- Intended signals. -/
def sigVal (ε : ℝ) (x : ℕ → ℝ) (cs : List InvConstraint) (p : ℕ) : ℝ :=
  match cs[p / B]? with
  | none => 0
  | some c => locVal ε x c (p % B)

end

theorem sigVal_at {ε : ℝ} {x : ℕ → ℝ} {cs : List InvConstraint} {k : ℕ} {c : InvConstraint}
    (hk : cs[k]? = some c) {s : ℕ} (hs : s < B) : sigVal ε x cs (B * k + s) = locVal ε x c s := by
  have hB : 0 < B := by decide
  have h1 : (B * k + s) / B = k := by
    rw [Nat.mul_add_div hB, Nat.div_eq_of_lt hs, add_zero]
  have h2 : (B * k + s) % B = s := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  simp only [sigVal, h1, h2, hk]

theorem locVal_slot {ε : ℝ} {x : ℕ → ℝ} {c : InvConstraint} {q : ℕ × ℕ} (hq : q ∈ slots c) :
    locVal ε x c q.1 = ε * x q.2 := by
  cases c <;> simp only [slots, List.mem_cons, List.not_mem_nil,
    or_false] at hq <;> rcases hq with rfl | rfl | rfl <;> simp [locVal]

theorem slot_lt {c : InvConstraint} {q : ℕ × ℕ} (hq : q ∈ slots c) : q.1 < B := by
  cases c <;> simp only [slots, List.mem_cons, List.not_mem_nil,
    or_false] at hq <;> rcases hq with rfl | rfl | rfl <;> simp [B]

theorem sqLin_complete {a b : ℕ} {e : ℚ} {o : ℕ} {ε : ℝ} {u : ℕ → ℝ} {w : ℝ} (hw : |w| ≤ 1 / 4)
    (hab : u a + e * u b = w) (hv : ∀ d < 6, u (o + d) = sqVal w d) :
    (∀ l ∈ sqLin a b e o, l.val ε u ≤ 0) ∧ ∀ f ∈ sqF o, F (u f.1) (u f.2) = 0 := by
  obtain ⟨f1, f2, f3, -, -⟩ := sq_complete hw
  have v0 := hv 0 (by norm_num)
  have v1 := hv 1 (by norm_num)
  have v2 := hv 2 (by norm_num)
  have v3 := hv 3 (by norm_num)
  have v4 := hv 4 (by norm_num)
  have v5 := hv 5 (by norm_num)
  simp only [add_zero] at v0
  refine ⟨fun l hl => ?_, fun f hf => ?_⟩
  · simp only [sqLin, List.mem_append] at hl
    rcases hl with (hl | hl) | hl <;> refine eqn_of ?_ l hl <;>
      simp only [termsVal_cons, termsVal_nil] <;> push_cast
    · rw [v0]; simp only [sqVal]; linarith
    · rw [v2]; simp only [sqVal]; linarith
    · rw [v1, v3, v4]; simp only [sqVal]; ring
  · simp only [sqF, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · rw [v0, v1]; exact f1
    · rw [v2, v3]; exact f2
    · rw [v4, v5]; exact f3

/-- **Completeness**: a solution of the instance gives a solution of the signal system with small
signals. -/
theorem complete {cs : List InvConstraint} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 16) {x : ℕ → ℝ}
    (hx : ∀ i, 1 / 2 ≤ x i ∧ x i ≤ 2) (hc : ∀ c ∈ cs, c.Holds x) :
    (sys cs).Holds ε (sigVal ε x cs) ∧ ∀ p, |sigVal ε x cs p| ≤ 8 * ε := by
  set u := sigVal ε x cs with hu
  have hocc : ∀ p ∈ occAt 0 cs, u p.1 = ε * x p.2 := by
    intro p hp
    obtain ⟨k, c, hk, q, hq, rfl⟩ := of_mem_occAt hp
    rw [hu, zero_add, sigVal_at hk (slot_lt hq), locVal_slot hq]
  have hw : ∀ i j, |ε * x i + ε * x j| ≤ 1 / 4 ∧ |ε * x i - ε * x j| ≤ 1 / 4 ∧
      |ε * x i + ε * x j| ≤ 4 * ε ∧ |ε * x i - ε * x j| ≤ 4 * ε := by
    intro i j
    obtain ⟨a1, a2⟩ := hx i
    obtain ⟨b1, b2⟩ := hx j
    have : 0 ≤ ε * x i := by positivity
    have : 0 ≤ ε * x j := by positivity
    have : ε * x i ≤ 2 * ε := by nlinarith
    have : ε * x j ≤ 2 * ε := by nlinarith
    refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith
  have hsq1 : ∀ {k i j}, (∀ s < B, u (B * k + s) = locVal ε x (.inv i j) s) →
      ∀ d < 6, u (B * k + 3 + d) = sqVal (ε * x i + ε * x j) d := by
    intro k i j at' d hd
    rw [add_assoc, at' _ (by unfold B; omega)]
    simp only [locVal]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show 3 + d - 3 = d by omega]
  have hsq2 : ∀ {k i j}, (∀ s < B, u (B * k + s) = locVal ε x (.inv i j) s) →
      ∀ d < 6, u (B * k + 9 + d) = sqVal (ε * x i - ε * x j) d := by
    intro k i j at' d hd
    rw [add_assoc, at' _ (by unfold B; omega)]
    simp only [locVal]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      show 9 + d - 9 = d by omega]
  have hab : ∀ {k i j}, (∀ s < B, u (B * k + s) = locVal ε x (.inv i j) s) →
      u (B * k) = ε * x i ∧ u (B * k + 1) = ε * x j := by
    intro k i j at'
    have h0 := at' 0 (by decide)
    have h1 := at' 1 (by decide)
    simp only [add_zero, locVal] at h0 h1
    simp at h1
    exact ⟨h0, h1⟩
  refine ⟨⟨fun l hl => ?_, fun f hf => ?_⟩, fun p => ?_⟩
  · rcases List.mem_append.1 hl with hl | hl
    rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨k, c, hk, hl⟩ := of_mem_linAt hl
      rw [zero_add] at hl
      have hcH := hc c (List.mem_of_getElem? hk)
      have at' : ∀ s < B, u (B * k + s) = locVal ε x c s := fun s hs => sigVal_at hk hs
      cases c with
      | one i =>
        refine eqn_of ?_ l hl
        have := at' 0 (by decide)
        simp only [add_zero, locVal, if_true] at this
        simp only [termsVal_cons, termsVal_nil, this]
        change x i = 1 at hcH
        push_cast; rw [hcH]; ring
      | add i j m =>
        refine eqn_of ?_ l hl
        have h0 := at' 0 (by decide)
        have h1 := at' 1 (by decide)
        have h2 := at' 2 (by decide)
        simp only [add_zero, locVal] at h0 h1 h2
        simp at h1 h2
        simp only [termsVal_cons, termsVal_nil, h0, h1, h2]
        change x i + x j = x m at hcH
        push_cast
        linear_combination ε * hcH
      | inv i j =>
        obtain ⟨w1, w2, -, -⟩ := hw i j
        obtain ⟨h0, h1⟩ := hab at'
        simp only [localLin, List.mem_append] at hl
        rcases hl with (hl | hl) | hl
        · refine (sqLin_complete w1 ?_ (hsq1 at')).1 l hl
          rw [h0, h1]; push_cast; ring
        · refine (sqLin_complete w2 ?_ (hsq2 at')).1 l hl
          rw [h0, h1]; push_cast; ring
        · refine eqn_of ?_ l hl
          have h8 := hsq1 at' 5 (by norm_num)
          have h14 := hsq2 at' 5 (by norm_num)
          rw [(sq_complete w1).2.2.2.1] at h8
          rw [(sq_complete w2).2.2.2.1] at h14
          simp only [termsVal_cons, termsVal_nil]
          rw [show B * k + 8 = B * k + 3 + 5 by ring, show B * k + 14 = B * k + 9 + 5 by ring,
            h8, h14]
          change x i * x j = 1 at hcH
          push_cast
          linear_combination (4 * ε ^ 2) * hcH
    · obtain ⟨p, hp, hl⟩ := List.mem_flatMap.1 hl
      have := hocc p hp
      obtain ⟨a1, a2⟩ := hx p.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp only [LinT.val, termsVal_cons, termsVal_nil, this] <;>
        push_cast <;> nlinarith
    · obtain ⟨p, hp, hl⟩ := List.mem_flatMap.1 hl
      obtain ⟨q, hq, hl⟩ := List.mem_flatMap.1 hl
      split_ifs at hl with hpq
      · refine eqn_of ?_ l hl
        simp only [termsVal_cons, termsVal_nil, hocc p hp, hocc q hq, hpq.2]
        push_cast; ring
      · simp at hl
  · obtain ⟨k, c, hk, hf⟩ := of_mem_fAt hf
    rw [zero_add] at hf
    have at' : ∀ s < B, u (B * k + s) = locVal ε x c s := fun s hs => sigVal_at hk hs
    cases c with
    | one _ => simp [localF] at hf
    | add _ _ _ => simp [localF] at hf
    | inv i j =>
      obtain ⟨w1, w2, -, -⟩ := hw i j
      obtain ⟨h0, h1⟩ := hab at'
      simp only [localF, List.mem_append] at hf
      rcases hf with hf | hf
      · refine (sqLin_complete (ε := ε) (e := 1) (a := B * k) (b := B * k + 1) w1 ?_ (hsq1 at')).2 f hf
        rw [h0, h1]; push_cast; ring
      · refine (sqLin_complete (ε := ε) (e := -1) (a := B * k) (b := B * k + 1) w2 ?_ (hsq2 at')).2 f hf
        rw [h0, h1]; push_cast; ring
  · simp only [hu, sigVal]
    have h8 : ∀ i, |ε * x i| ≤ 8 * ε := fun i => by
      obtain ⟨a1, a2⟩ := hx i
      rw [abs_of_nonneg (by nlinarith)]; nlinarith
    split
    · simp only [abs_zero]; positivity
    · rename_i c _
      cases c with
      | one i =>
        simp only [locVal]
        split_ifs
        · exact h8 i
        · simp only [abs_zero]; positivity
      | add i j m =>
        simp only [locVal]
        split_ifs
        · exact h8 i
        · exact h8 j
        · exact h8 m
        · simp only [abs_zero]; positivity
      | inv i j =>
        obtain ⟨w1, w2, w3, w4⟩ := hw i j
        simp only [locVal]
        split_ifs
        · exact h8 i
        · exact h8 j
        · simp only [abs_zero]; positivity
        · exact ((sq_complete w1).2.2.2.2 _).trans (by linarith)
        · exact ((sq_complete w2).2.2.2.2 _).trans (by linarith)

end Hull.Cham.Sig
