import EtrInvTM

/-!
# Generic machines for the output of the area reduction

* `ratSumTM`: the sum of a list of rationals. The bit length of every partial sum is at most
  `2 Σ ratBitLen + 4`: the denominator divides the product of the denominators, and the numerator
  is at most `(Σ |num|) · Π den`.
-/

namespace Hull.Cham.TM

open ConnLean

/-! ## Bit lengths -/

theorem lt_bl (n : ℕ) : n < 2 ^ natBitLen n := Nat.lt_pow_succ_log_self (by norm_num) n

theorem one_le_bl (n : ℕ) : 1 ≤ natBitLen n := by unfold natBitLen; omega

theorem bl_le_of_lt {n k : ℕ} (h : n < 2 ^ k) (hk : 1 ≤ k) : natBitLen n ≤ k := by
  unfold natBitLen
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; omega
  · have := Nat.log_lt_of_lt_pow (b := 2) (by omega) h
    omega

theorem bl_mono {a b : ℕ} (h : a ≤ b) : natBitLen a ≤ natBitLen b := by
  unfold natBitLen; have := Nat.log_mono_right (b := 2) h; omega

theorem bl_add (a b : ℕ) : natBitLen (a + b) ≤ natBitLen a + natBitLen b := by
  have ha := lt_bl a
  have hb := lt_bl b
  have h1 := one_le_bl a
  have h2 := one_le_bl b
  apply bl_le_of_lt _ (by omega)
  have e1 : 2 ^ natBitLen a ≤ 2 ^ (natBitLen a + natBitLen b - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have e2 : 2 ^ natBitLen b ≤ 2 ^ (natBitLen a + natBitLen b - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have e3 : 2 ^ (natBitLen a + natBitLen b) = 2 * 2 ^ (natBitLen a + natBitLen b - 1) := by
    obtain ⟨m, hm⟩ : ∃ m, natBitLen a + natBitLen b = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
    rw [hm, Nat.add_sub_cancel, pow_succ]; ring
  omega

theorem bl_mul (a b : ℕ) : natBitLen (a * b) ≤ natBitLen a + natBitLen b := by
  have ha := lt_bl a
  have hb := lt_bl b
  have h1 := one_le_bl a
  apply bl_le_of_lt _ (by omega)
  rw [pow_add]
  exact Nat.mul_lt_mul'' ha hb

theorem bl_sum (l : List ℕ) : natBitLen l.sum ≤ (l.map natBitLen).sum + 1 := by
  induction l with
  | nil => simp [natBitLen]
  | cons a t ih =>
    simp only [List.sum_cons, List.map_cons]
    have := bl_add a t.sum
    omega

theorem bl_prod (l : List ℕ) : natBitLen l.prod ≤ (l.map natBitLen).sum + 1 := by
  induction l with
  | nil => simp [natBitLen]
  | cons a t ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    have := bl_mul a t.prod
    omega

theorem sum_map_le {α : Type} (l : List α) (f g h : α → ℕ) (hfg : ∀ x, f x + g x ≤ h x) :
    (l.map f).sum + (l.map g).sum ≤ (l.map h).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have := hfg a
    omega

/-! ## Sums of rationals -/

theorem den_sum_le (l : List ℚ) : l.sum.den ≤ (l.map Rat.den).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.map_cons, List.prod_cons]
    calc (a + t.sum).den ≤ a.den * t.sum.den :=
          Nat.le_of_dvd (Nat.mul_pos a.den_pos t.sum.den_pos) (Rat.add_den_dvd a t.sum)
      _ ≤ a.den * (t.map Rat.den).prod := Nat.mul_le_mul_left _ ih

theorem abs_le_num (q : ℚ) : |q| ≤ (q.num.natAbs : ℚ) := by
  rw [Nat.cast_natAbs, Int.cast_abs]
  have h := Rat.mul_den_eq_num q
  have hd : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  rw [← h, abs_mul]
  have : |(q.den : ℚ)| = q.den := abs_of_pos (by positivity)
  rw [this]
  nlinarith [abs_nonneg q]

theorem abs_sum_le (l : List ℚ) : |l.sum| ≤ (l.map fun q => (q.num.natAbs : ℚ)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (abs_add_le a t.sum).trans (add_le_add (abs_le_num a) ih)

theorem num_sum_le (l : List ℚ) :
    l.sum.num.natAbs ≤ (l.map fun q => q.num.natAbs).sum * (l.map Rat.den).prod := by
  set A : ℕ := (l.map fun q => q.num.natAbs).sum with hA
  set D : ℕ := (l.map Rat.den).prod with hD
  have h1 : (l.sum.num.natAbs : ℚ) = |l.sum| * l.sum.den := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul,
      abs_of_pos (show (0 : ℚ) < l.sum.den by exact_mod_cast l.sum.den_pos)]
  have hAc : (A : ℚ) = (l.map fun q => (q.num.natAbs : ℚ)).sum := by
    rw [hA, Nat.cast_list_sum, List.map_map]; rfl
  have h2 : |l.sum| ≤ (A : ℚ) := hAc ▸ abs_sum_le l
  have h3 : (l.sum.den : ℚ) ≤ (D : ℚ) := by exact_mod_cast den_sum_le l
  have h4 : (0 : ℚ) ≤ (A : ℚ) := Nat.cast_nonneg _
  have : (l.sum.num.natAbs : ℚ) ≤ (A : ℚ) * (D : ℚ) := by
    rw [h1]
    exact mul_le_mul h2 h3 (by positivity) h4
  exact_mod_cast this

theorem ratBitLen_sum (l : List ℚ) : ratBitLen l.sum ≤ 2 * (l.map ratBitLen).sum + 4 := by
  have hn := bl_mono (num_sum_le l)
  have hm := bl_mul ((l.map fun q => q.num.natAbs).sum) (l.map Rat.den).prod
  have hs := bl_sum (l.map fun q => q.num.natAbs)
  have hp := bl_prod (l.map Rat.den)
  have hd := bl_mono (den_sum_le l)
  have hsplit := sum_map_le l (fun q => natBitLen q.num.natAbs) (fun q => natBitLen q.den) ratBitLen
    (fun q => by unfold ratBitLen intBitLen; omega)
  simp only [List.map_map, Function.comp_def] at hs hp
  have e : ratBitLen l.sum = natBitLen l.sum.num.natAbs + 1 + natBitLen l.sum.den := rfl
  omega

theorem ratBitLen_le_enc (q : ℚ) : ratBitLen q ≤ (encRat q).length := by
  unfold ratBitLen intBitLen encRat encInt
  have h1 := natBitLen_le_encNat_length q.num.natAbs
  have h2 := natBitLen_le_encNat_length q.den
  simp only [List.length_append, List.length_cons]
  omega

theorem sum_ratBitLen_le_enc (l : List ℚ) : (l.map ratBitLen).sum ≤ (encList encRat l).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, encList, List.length_cons, List.length_append]
    have := ratBitLen_le_enc a
    omega

theorem foldl_add (s₀ : ℚ) (l : List ℚ) : l.foldl (fun s b => s + b) s₀ = s₀ + l.sum := by
  induction l generalizing s₀ with
  | nil => simp
  | cons a t ih => simp only [List.foldl_cons, List.sum_cons, ih]; ring

/-- **The sum of a list of rationals.** -/
lemma ratSumTM : PolyTM (encList encRat) encRat List.sum := by
  have hstep : PolyTM (encProd (encList encRat) (encProd encRat encRat)) encRat
      (fun p : List ℚ × ℚ × ℚ => p.2.1 + p.2.2) := PolyTM.comp PolyTM.snd PolyTM.ratAdd
  have hf := PolyTM.listFoldl splitEncRat hstep (Polynomial.C 4 * Polynomial.X + Polynomial.C 12)
    (fun a s₀ l k _ => by
      rw [foldl_add]
      have e : s₀ + (l.take k).sum = (s₀ :: l.take k).sum := by simp
      rw [e]
      have h1 := encRat_length_le (s₀ :: l.take k).sum
      have h2 := ratBitLen_sum (s₀ :: l.take k)
      have h3 := sum_ratBitLen_le_enc (s₀ :: l.take k)
      have h4 := encList_length_take_le encRat l k
      simp only [encList, List.length_cons, List.length_append] at h3
      rw [encProd_length, encProd_length]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have hin : PolyTM (encList encRat) (encProd (encList encRat) (encProd encRat (encList encRat)))
      (fun l => (l, 0, l)) :=
    PolyTM.pair (PolyTM.id _) (PolyTM.pair (PolyTM.const _ _ 0) (PolyTM.id _))
  exact PolyTM.of_eq (fun l => by simp [foldl_add]) (hin.comp hf)

/-- Read the output of a machine for `g ∘ f` as an output for `f`. -/
lemma PolyTM_of_out {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (h : ∀ b, eb b = ec (g b)) (hf : PolyTM ea ec (fun a => g (f a))) :
    PolyTM ea eb f := by
  obtain ⟨m⟩ := hf
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun a => by rw [h]; exact m.outputsFun a⟩⟩

/-! ## Combinators on an environment -/

section Helpers

variable {γ α β δ : Type} {eg : γ → List Bool} {ea : α → List Bool} {eb : β → List Bool}

/-- A machine on the first component. -/
lemma onFst {f : γ → α} (h : PolyTM eg ea f) : PolyTM (encProd eg eb) ea (fun p => f p.1) :=
  PolyTM.comp PolyTM.fst h

/-- A machine on the second component. -/
lemma onSnd {f : γ → α} (h : PolyTM eg ea f) : PolyTM (encProd eb eg) ea (fun p => f p.2) :=
  PolyTM.comp PolyTM.snd h

lemma fstT {f : γ → α × β} (h : PolyTM eg (encProd ea eb) f) : PolyTM eg ea (fun x => (f x).1) :=
  PolyTM.fst_of h

lemma sndT {f : γ → α × β} (h : PolyTM eg (encProd ea eb) f) : PolyTM eg eb (fun x => (f x).2) :=
  PolyTM.snd_of h

lemma pairT {f : γ → α} {g : γ → β} (hf : PolyTM eg ea f) (hg : PolyTM eg eb g) :
    PolyTM eg (encProd ea eb) (fun x => (f x, g x)) := PolyTM.pair hf hg

lemma consT {f : γ → α} {g : γ → List α} (hf : PolyTM eg ea f) (hg : PolyTM eg (encList ea) g) :
    PolyTM eg (encList ea) (fun x => f x :: g x) := PolyTM.comp₂ hf hg (PolyTM.listCons ea)

lemma appT {f g : γ → List α} (hf : PolyTM eg (encList ea) f)
    (hg : PolyTM eg (encList ea) g) : PolyTM eg (encList ea) (fun x => f x ++ g x) :=
  PolyTM.comp₂ hf hg (PolyTM.listAppend ea)

lemma cT (b : α) : PolyTM eg ea (fun _ => b) := PolyTM.const eg ea b

lemma addT {f g : γ → ℕ} (hf : PolyTM eg encNat f) (hg : PolyTM eg encNat g) :
    PolyTM eg encNat (fun x => f x + g x) := PolyTM.comp₂ hf hg PolyTM.natAdd

lemma mulT {f g : γ → ℕ} (hf : PolyTM eg encNat f) (hg : PolyTM eg encNat g) :
    PolyTM eg encNat (fun x => f x * g x) := PolyTM.comp₂ hf hg PolyTM.natMul

lemma subT {f g : γ → ℕ} (hf : PolyTM eg encNat f) (hg : PolyTM eg encNat g) :
    PolyTM eg encNat (fun x => f x - g x) := PolyTM.comp₂ hf hg PolyTM.natSub

lemma divT {f g : γ → ℕ} (hf : PolyTM eg encNat f) (hg : PolyTM eg encNat g) :
    PolyTM eg encNat (fun x => f x / g x) := PolyTM.comp₂ hf hg PolyTM.natDiv

lemma modT {f g : γ → ℕ} (hf : PolyTM eg encNat f) (hg : PolyTM eg encNat g) :
    PolyTM eg encNat (fun x => f x % g x) := PolyTM.comp₂ hf hg PolyTM.natMod

lemma lenT (hA : HasPolySplitter ea) {l : γ → List α} (hl : PolyTM eg (encList ea) l) :
    PolyTM eg encNat (fun x => (l x).length) := PolyTM.comp hl (PolyTM.listLen hA)

lemma getDT (hA : HasPolySplitter ea) (d : α) {l : γ → List α} {i : γ → ℕ}
    (hl : PolyTM eg (encList ea) l) (hi : PolyTM eg encNat i) :
    PolyTM eg ea (fun x => (l x).getD (i x) d) := PolyTM.comp₂ hl hi (PolyTM.listGetD hA d)

lemma mapT {ed : δ → List Bool} (hA : HasPolySplitter eb) {fa : γ → α}
    {fl : γ → List β} (f : α → β → δ) (hfa : PolyTM eg ea fa) (hfl : PolyTM eg (encList eb) fl)
    (hf : PolyTM (encProd ea eb) ed (fun p => f p.1 p.2)) :
    PolyTM eg (encList ed) (fun x => (fl x).map (f (fa x))) :=
  PolyTM.comp₂ hfa hfl (PolyTM.listMap hA hf)

lemma flatMapT {ed : δ → List Bool} (hA : HasPolySplitter eb) {fa : γ → α}
    {fl : γ → List β} (f : α → β → List δ) (hfa : PolyTM eg ea fa)
    (hfl : PolyTM eg (encList eb) fl) (hf : PolyTM (encProd ea eb) (encList ed) (fun p => f p.1 p.2)) :
    PolyTM eg (encList ed) (fun x => (fl x).flatMap (f (fa x))) :=
  PolyTM.comp₂ hfa hfl (PolyTM.listFlatMap hA hf)

lemma eqT {f : γ → ℕ} (hf : PolyTM eg encNat f) (c : ℕ) :
    PolyTM eg encBool (fun x => f x == c) := PolyTM.comp₂ hf (cT c) PolyTM.natBeq

lemma iteT {c : γ → Bool} {u w : γ → α} (hc : PolyTM eg encBool c) (hu : PolyTM eg ea u)
    (hw : PolyTM eg ea w) : PolyTM eg ea (fun x => if c x then u x else w x) := PolyTM.ite hc hu hw

/-- `if f x = c` as a combinator. -/
lemma iteEq {f : γ → ℕ} (hf : PolyTM eg encNat f) (c : ℕ) {u w : γ → α}
    (hu : PolyTM eg ea u) (hw : PolyTM eg ea w) :
    PolyTM eg ea (fun x => if f x = c then u x else w x) :=
  PolyTM.of_eq (fun x => by by_cases h : f x = c <;> simp [h]) (PolyTM.ite (eqT hf c) hu hw)

lemma bltT {f g : γ → ℕ} (hf : PolyTM eg encNat f) (hg : PolyTM eg encNat g) :
    PolyTM eg encBool (fun x => decide (f x < g x)) := PolyTM.comp₂ hf hg PolyTM.natBlt

lemma bleT {f g : γ → ℕ} (hf : PolyTM eg encNat f) (hg : PolyTM eg encNat g) :
    PolyTM eg encBool (fun x => decide (f x ≤ g x)) := PolyTM.comp₂ hf hg PolyTM.natBle

lemma beqT {f g : γ → ℕ} (hf : PolyTM eg encNat f) (hg : PolyTM eg encNat g) :
    PolyTM eg encBool (fun x => f x == g x) := PolyTM.comp₂ hf hg PolyTM.natBeq

lemma andT {f g : γ → Bool} (hf : PolyTM eg encBool f) (hg : PolyTM eg encBool g) :
    PolyTM eg encBool (fun x => f x && g x) := PolyTM.comp₂ hf hg PolyTM.band

lemma orT {f g : γ → Bool} (hf : PolyTM eg encBool f) (hg : PolyTM eg encBool g) :
    PolyTM eg encBool (fun x => f x || g x) := PolyTM.comp₂ hf hg PolyTM.bor

lemma notT {f : γ → Bool} (hf : PolyTM eg encBool f) :
    PolyTM eg encBool (fun x => !f x) := PolyTM.comp hf PolyTM.bnot

lemma raddT {f g : γ → ℚ} (hf : PolyTM eg encRat f) (hg : PolyTM eg encRat g) :
    PolyTM eg encRat (fun x => f x + g x) := PolyTM.comp₂ hf hg PolyTM.ratAdd

lemma rsubT {f g : γ → ℚ} (hf : PolyTM eg encRat f) (hg : PolyTM eg encRat g) :
    PolyTM eg encRat (fun x => f x - g x) := PolyTM.comp₂ hf hg PolyTM.ratSub

lemma rmulT {f g : γ → ℚ} (hf : PolyTM eg encRat f) (hg : PolyTM eg encRat g) :
    PolyTM eg encRat (fun x => f x * g x) := PolyTM.comp₂ hf hg PolyTM.ratMul

lemma rdivT {f g : γ → ℚ} (hf : PolyTM eg encRat f) (hg : PolyTM eg encRat g) :
    PolyTM eg encRat (fun x => f x / g x) := PolyTM.comp₂ hf hg PolyTM.ratDiv

lemma rnegT {f : γ → ℚ} (hf : PolyTM eg encRat f) : PolyTM eg encRat (fun x => -f x) :=
  PolyTM.comp hf PolyTM.ratNeg

lemma rltT {f g : γ → ℚ} (hf : PolyTM eg encRat f) (hg : PolyTM eg encRat g) :
    PolyTM eg encBool (fun x => decide (f x < g x)) :=
  PolyTM.of_eq (fun x => by
      by_cases h : f x < g x
      · simp [h, not_le.mpr h]
      · simp [h, not_lt.mp h]) (notT (PolyTM.comp₂ hg hf PolyTM.ratBle))

/-- A natural number as a rational. -/
lemma castT {f : γ → ℕ} (hf : PolyTM eg encNat f) : PolyTM eg encRat (fun x => (f x : ℚ)) :=
  PolyTM.of_eq (fun x => by simp) (PolyTM.comp (PolyTM.comp hf PolyTM.intOfNat) PolyTM.ratOfInt)

lemma rsumT {f : γ → List ℚ} (hf : PolyTM eg (encList encRat) f) :
    PolyTM eg encRat (fun x => (f x).sum) := PolyTM.comp hf ratSumTM

end Helpers

end Hull.Cham.TM
