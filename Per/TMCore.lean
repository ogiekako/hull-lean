import Cham.TMBase
import CoreLemmaA

/-!
# Polynomial-time Turing machine for `ALS → core`

For fixed natural constants `c0 c1 : ℕ`, this file builds a polynomial-time Turing machine
computing from an `ALS.Instance` `I` the pair `(q, Core.toCore I σs)` where
`q = c0 * alsSz I + c1` and `σs = List.replicate (I.2.2.1.length + 1) ((1 / 2 : ℚ) ^ q)`.

* `nfTM` compiles an arbitrary general core `Core.Gen` into its normal form `Core.nf` unconditionally:
  `depth T = natBitLen (mass T)` is polynomial in the encoding length of `T`, `digits N p` for
  `N < 2 ^ p` is a `flatMap` over `List.range p` using `Nat.testBit`, and `chain` is a `flatMap`
  over `List.zipIdx`.
* `genRepTM` computes `Core.FromALS.gen I (List.replicate (I.2.2.1.length + 1) ((1 / 2 : ℚ) ^ q))`:
  `alsSz I ≤ (ALS.code I).length` bounds `q`, `stages ((1 / 2 : ℚ) ^ q) = 3 * (q + 3)`, and the
  table of `(k, (3 / 4 : ℚ) ^ k)` for `k < 3 * (q + 3)` is precomputed by `PolyTM.listFoldl_on`.
-/

namespace Hull.Per.TM

open ConnLean Hull.Cham.TM Hull.Core

/-! ## Size measures and encodings -/

def formSz (f : ALS.Form) : ℕ :=
  (f.1.map fun t => ConnLean.natBitLen t.2.natAbs + 1).sum +
  (f.2.1.map fun t => ConnLean.natBitLen t.2.natAbs + 1).sum +
  ConnLean.natBitLen f.2.2.natAbs + 1

def alsSz (I : ALS.Instance) : ℕ :=
  (I.1.map formSz).sum + (I.2.1.map formSz).sum +
  (I.2.2.1.map fun m => formSz m.1 + formSz m.2 + 1).sum +
  ConnLean.natBitLen I.2.2.2.natAbs + 1

def encCoreVar : Core.Var → List Bool
  | .re k => false :: encNat k
  | .bit j => true :: encNat j

def encCoreTest : Core.Test → List Bool :=
  encProd (encList (encProd encCoreVar encInt)) encInt

def encCoreOut : Core.Out → List Bool :=
  encProd encNat (encProd encNat encRat)

def encCore : Core.Instance → List Bool :=
  encProd (encList encCoreTest) (encProd (encList encCoreOut) encRat)

lemma splitCoreVar : HasPolySplitter encCoreVar :=
  HasPolySplitter.of_map
    (fun v : Core.Var => match v with | .re k => (false, k) | .bit j => (true, j))
    (fun v => by cases v <;> rfl) (splitEncBool.append splitEncNat)

lemma splitCoreTest : HasPolySplitter encCoreTest := HasPolySplitter.prod splitEncInt

lemma splitCoreOut : HasPolySplitter encCoreOut :=
  HasPolySplitter.prod (HasPolySplitter.prod splitEncRat)

lemma splitCore : HasPolySplitter encCore :=
  HasPolySplitter.prod (HasPolySplitter.prod splitEncRat)

/-! ## Internal encodings and splitters -/

abbrev encLinTerm : Core.Var × ℚ → List Bool := encProd encCoreVar encRat
abbrev encLin : Core.Lin → List Bool := encProd (encList encLinTerm) encRat
abbrev encGen : Core.Gen → List Bool :=
  encProd (encList encLin) (encProd (encList encCoreOut) encRat)
abbrev encOptVar : Option Core.Var → List Bool := encOption encCoreVar
abbrev encAtom : Core.NF.Atom → List Bool := encProd encInt (encProd encOptVar encNat)

lemma splitLinTerm : HasPolySplitter encLinTerm := HasPolySplitter.prod splitEncRat
lemma splitLin : HasPolySplitter encLin := HasPolySplitter.prod splitEncRat
lemma splitOptVar : HasPolySplitter encOptVar := splitEncOption splitCoreVar
lemma splitAtom : HasPolySplitter encAtom := HasPolySplitter.prod (HasPolySplitter.prod splitEncNat)
lemma splitTestTerm : HasPolySplitter (encProd encCoreVar encInt) := HasPolySplitter.prod splitEncInt
lemma splitALSTerm : HasPolySplitter (encProd encNat encInt) := HasPolySplitter.prod splitEncInt
lemma splitALSForm : HasPolySplitter ALS.encForm :=
  HasPolySplitter.prod (HasPolySplitter.prod splitEncInt)
lemma splitALSFormPair : HasPolySplitter (encProd ALS.encForm ALS.encForm) :=
  HasPolySplitter.prod splitALSForm
lemma splitNatRat : HasPolySplitter (encProd encNat encRat) := HasPolySplitter.prod splitEncRat

/-! ## Elementary machines -/

lemma reTM : PolyTM encNat encCoreVar Core.Var.re :=
  PolyTM_of_out (g := encCoreVar) (fun _ => rfl)
    (PolyTM.cons_bits false
      (PolyTM.reindex (ea := encNat) (eb := _root_.id) (f := encNat) (fun _ => rfl)))

lemma bitTM : PolyTM encNat encCoreVar Core.Var.bit :=
  PolyTM_of_out (g := encCoreVar) (fun _ => rfl)
    (PolyTM.cons_bits true
      (PolyTM.reindex (ea := encNat) (eb := _root_.id) (f := encNat) (fun _ => rfl)))

lemma varIsBitTM : PolyTM encCoreVar encBool
    (fun v => match v with | .re _ => false | .bit _ => true) :=
  PolyTM.of_eq (fun v => by cases v <;> rfl)
    (PolyTM.headD_bits false
      (PolyTM.reindex (ea := encCoreVar) (eb := _root_.id) (f := encCoreVar) (fun _ => rfl)))

lemma varIdxTM : PolyTM encCoreVar encNat
    (fun v => match v with | .re k => k | .bit j => j) :=
  PolyTM_of_out (g := encNat) (fun _ => rfl)
    (PolyTM.of_eq (fun v => by cases v <;> rfl)
      (PolyTM.tail_bits
        (PolyTM.reindex (ea := encCoreVar) (eb := _root_.id) (f := encCoreVar) (fun _ => rfl))))

lemma ratNumTM : PolyTM encRat encInt Rat.num := by
  have h := splitEncInt.fst_concat (eb := encNat)
  obtain ⟨m⟩ := h
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun q => m.outputsFun (q.num, q.den)⟩⟩

lemma ratDenTM : PolyTM encRat encNat Rat.den := by
  have h := splitEncInt.snd_concat (eb := encNat)
  obtain ⟨m⟩ := h
  exact ⟨⟨m.toTM2ComputableAux, m.time, fun q => m.outputsFun (q.num, q.den)⟩⟩

lemma pairNatTM : PolyTM (encProd encNat encNat) encNat (fun p => Nat.pair p.1 p.2) := by
  let e := encProd encNat encNat
  have ha : PolyTM e encNat Prod.fst := PolyTM.fst
  have hb : PolyTM e encNat Prod.snd := PolyTM.snd
  refine PolyTM.of_eq (fun p => ?_)
    (iteT (bltT ha hb) (addT (mulT hb hb) ha) (addT (addT (mulT ha ha) ha) hb))
  by_cases h : p.1 < p.2 <;> simp [Nat.pair, h]

section Comb

variable {γ α β δ : Type} {eg : γ → List Bool} {ea : α → List Bool} {eb : β → List Bool}
  {ed : δ → List Bool}

lemma compT {f : γ → α} {g : α → β} (hf : PolyTM eg ea f) (hg : PolyTM ea eb g) :
    PolyTM eg eb (fun x => g (f x)) := PolyTM.comp hf hg

lemma map0T (hA : HasPolySplitter eb) {fl : γ → List β} (f : β → δ)
    (hfl : PolyTM eg (encList eb) fl) (hf : PolyTM eb ed f) :
    PolyTM eg (encList ed) (fun x => (fl x).map f) :=
  mapT (ea := encNat) hA (fun _ b => f b) (cT 0) hfl (compT PolyTM.snd hf)

lemma flatMap0T (hA : HasPolySplitter eb) {fl : γ → List β} (f : β → List δ)
    (hfl : PolyTM eg (encList eb) fl) (hf : PolyTM eb (encList ed) f) :
    PolyTM eg (encList ed) (fun x => (fl x).flatMap f) :=
  flatMapT (ea := encNat) hA (fun _ b => f b) (cT 0) hfl (compT PolyTM.snd hf)

lemma reT {f : γ → ℕ} (hf : PolyTM eg encNat f) : PolyTM eg encCoreVar (fun x => .re (f x)) :=
  compT hf reTM

lemma bitT {f : γ → ℕ} (hf : PolyTM eg encNat f) : PolyTM eg encCoreVar (fun x => .bit (f x)) :=
  compT hf bitTM

lemma intOfNatT {f : γ → ℕ} (hf : PolyTM eg encNat f) : PolyTM eg encInt (fun x => (f x : ℤ)) :=
  compT hf PolyTM.intOfNat

lemma intNatAbsT {f : γ → ℤ} (hf : PolyTM eg encInt f) : PolyTM eg encNat (fun x => (f x).natAbs) :=
  compT hf PolyTM.intNatAbs

lemma intNegT {f : γ → ℤ} (hf : PolyTM eg encInt f) : PolyTM eg encInt (fun x => -f x) :=
  compT hf PolyTM.intNeg

lemma intMulT {f g : γ → ℤ} (hf : PolyTM eg encInt f) (hg : PolyTM eg encInt g) :
    PolyTM eg encInt (fun x => f x * g x) := PolyTM.comp₂ hf hg PolyTM.intMul

lemma intBltT {f g : γ → ℤ} (hf : PolyTM eg encInt f) (hg : PolyTM eg encInt g) :
    PolyTM eg encBool (fun x => decide (f x < g x)) := PolyTM.comp₂ hf hg PolyTM.intBlt

lemma ratOfIntT {f : γ → ℤ} (hf : PolyTM eg encInt f) : PolyTM eg encRat (fun x => (f x : ℚ)) :=
  compT hf PolyTM.ratOfInt

lemma ratNumT {f : γ → ℚ} (hf : PolyTM eg encRat f) : PolyTM eg encInt (fun x => (f x).num) :=
  compT hf ratNumTM

lemma ratDenT {f : γ → ℚ} (hf : PolyTM eg encRat f) : PolyTM eg encNat (fun x => (f x).den) :=
  compT hf ratDenTM

lemma natBitLenT {f : γ → ℕ} (hf : PolyTM eg encNat f) :
    PolyTM eg encNat (fun x => natBitLen (f x)) := compT hf PolyTM.natBitLen

lemma pairNatT {f g : γ → ℕ} (hf : PolyTM eg encNat f) (hg : PolyTM eg encNat g) :
    PolyTM eg encNat (fun x => Nat.pair (f x) (g x)) := PolyTM.comp₂ hf hg pairNatTM

lemma someT {f : γ → α} (hf : PolyTM eg ea f) : PolyTM eg (encOption ea) (fun x => some (f x)) :=
  compT hf (PolyTM.some ea)

lemma fstCatT (hA : HasPolySplitter ea) {f : γ → α × β} (hf : PolyTM eg (encCat ea eb) f) :
    PolyTM eg ea (fun x => (f x).1) := compT hf (PolyTM.fst_cat hA)

lemma sndCatT (hA : HasPolySplitter ea) {f : γ → α × β} (hf : PolyTM eg (encCat ea eb) f) :
    PolyTM eg eb (fun x => (f x).2) := compT hf (PolyTM.snd_cat hA)

lemma zipIdxT (hA : HasPolySplitter ea) {f : γ → List α} (hf : PolyTM eg (encList ea) f) :
    PolyTM eg (encList (encCat ea encNat)) (fun x => (f x).zipIdx) :=
  compT hf (PolyTM.listZipIdx hA)

end Comb

/-! ## Sums, products, powers, and `(3 / 4)^k` table -/

theorem sum_natBitLen_le_enc (l : List ℕ) : (l.map natBitLen).sum ≤ (encList encNat l).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, encList, List.length_cons, List.length_append]
    have := natBitLen_le_encNat_length a
    omega

theorem foldl_nat_add (s₀ : ℕ) (l : List ℕ) : l.foldl (fun s b => s + b) s₀ = s₀ + l.sum := by
  induction l generalizing s₀ with
  | nil => simp
  | cons a t ih => simp only [List.foldl_cons, List.sum_cons, ih]; omega

theorem foldl_nat_mul (s₀ : ℕ) (l : List ℕ) : l.foldl (fun s b => s * b) s₀ = s₀ * l.prod := by
  induction l generalizing s₀ with
  | nil => simp
  | cons a t ih => simp only [List.foldl_cons, List.prod_cons, ih]; ring

lemma natSumTM : PolyTM (encList encNat) encNat List.sum := by
  have hstep : PolyTM (encProd (encList encNat) (encProd encNat encNat)) encNat
      (fun p : List ℕ × ℕ × ℕ => p.2.1 + p.2.2) := compT PolyTM.snd PolyTM.natAdd
  have hf := PolyTM.listFoldl splitEncNat hstep (Polynomial.C 2 * Polynomial.X + Polynomial.C 3)
    (fun _ s₀ l k _ => by
      rw [foldl_nat_add]
      have e : s₀ + (l.take k).sum = (s₀ :: l.take k).sum := by simp
      rw [e]
      have h1 := encNat_length_le (s₀ :: l.take k).sum
      have h2 := bl_sum (s₀ :: l.take k)
      have h3 := sum_natBitLen_le_enc (s₀ :: l.take k)
      have h4 := encList_length_take_le encNat l k
      simp only [encList, List.length_cons, List.length_append] at h3
      rw [encProd_length, encProd_length]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have hin : PolyTM (encList encNat) (encProd (encList encNat) (encProd encNat (encList encNat)))
      (fun l => (l, 0, l)) :=
    PolyTM.pair (PolyTM.id _) (PolyTM.pair (PolyTM.const _ _ 0) (PolyTM.id _))
  exact PolyTM.of_eq (fun l => by simp [foldl_nat_add]) (hin.comp hf)

lemma natProdTM : PolyTM (encList encNat) encNat List.prod := by
  have hstep : PolyTM (encProd (encList encNat) (encProd encNat encNat)) encNat
      (fun p : List ℕ × ℕ × ℕ => p.2.1 * p.2.2) := compT PolyTM.snd PolyTM.natMul
  have hf := PolyTM.listFoldl splitEncNat hstep (Polynomial.C 2 * Polynomial.X + Polynomial.C 3)
    (fun _ s₀ l k _ => by
      rw [foldl_nat_mul]
      have e : s₀ * (l.take k).prod = (s₀ :: l.take k).prod := by simp
      rw [e]
      have h1 := encNat_length_le (s₀ :: l.take k).prod
      have h2 := bl_prod (s₀ :: l.take k)
      have h3 := sum_natBitLen_le_enc (s₀ :: l.take k)
      have h4 := encList_length_take_le encNat l k
      simp only [encList, List.length_cons, List.length_append] at h3
      rw [encProd_length, encProd_length]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have hin : PolyTM (encList encNat) (encProd (encList encNat) (encProd encNat (encList encNat)))
      (fun l => (l, 1, l)) :=
    PolyTM.pair (PolyTM.id _) (PolyTM.pair (PolyTM.const _ _ 1) (PolyTM.id _))
  exact PolyTM.of_eq (fun l => by simp [foldl_nat_mul]) (hin.comp hf)

lemma nsumT {γ : Type} {eg : γ → List Bool} {f : γ → List ℕ} (hf : PolyTM eg (encList encNat) f) :
    PolyTM eg encNat (fun x => (f x).sum) := compT hf natSumTM

lemma nprodT {γ : Type} {eg : γ → List Bool} {f : γ → List ℕ} (hf : PolyTM eg (encList encNat) f) :
    PolyTM eg encNat (fun x => (f x).prod) := compT hf natProdTM

theorem foldl_pow_const (c s₀ : ℕ) (l : List ℕ) :
    l.foldl (fun s _ => c * s) s₀ = c ^ l.length * s₀ := by
  induction l generalizing s₀ with
  | nil => simp
  | cons a t ih => simp only [List.foldl_cons, List.length_cons, ih, pow_succ]; ring

theorem bl_pow (c k : ℕ) : natBitLen (c ^ k) ≤ k * natBitLen c + 1 := by
  induction k with
  | zero => simp [natBitLen]
  | succ k ih =>
    rw [pow_succ']
    have := bl_mul c (c ^ k)
    have : (k + 1) * natBitLen c = natBitLen c + k * natBitLen c := by ring
    omega

lemma powConstTM (c : ℕ) {γ : Type} {eg : γ → List Bool} {f : γ → ℕ}
    (hf : PolyTM eg encNat f) (P : Polynomial ℕ) (hP : ∀ x, f x ≤ P.eval (eg x).length) :
    PolyTM eg encNat (fun x => c ^ f x) := by
  have hr : PolyTM eg (encList encNat) (fun x => List.range (f x)) := PolyTM.listRange hf P hP
  have hstep : PolyTM (encProd encNat (encProd encNat encNat)) encNat
      (fun p : ℕ × ℕ × ℕ => c * p.2.1) :=
    mulT (cT c) (fstT PolyTM.snd)
  have hfold := PolyTM.listFoldl_on splitEncNat (cT (0 : ℕ)) (cT (1 : ℕ)) hr hstep
    (Polynomial.C (2 * natBitLen c) * P + Polynomial.C 3) (fun x k _ => by
      rw [foldl_pow_const, mul_one]
      have hlen : ((List.range (f x)).take k).length ≤ f x := by
        have := List.length_take_le' k (List.range (f x))
        simp only [List.length_range] at this
        omega
      have h1 := encNat_length_le (c ^ ((List.range (f x)).take k).length)
      have h2 := bl_pow c ((List.range (f x)).take k).length
      have h3 := hP x
      have h4 : ((List.range (f x)).take k).length * natBitLen c ≤ P.eval (eg x).length * natBitLen c :=
        Nat.mul_le_mul_right _ (le_trans hlen h3)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      have h5 : 2 * natBitLen c * P.eval (eg x).length = 2 * (P.eval (eg x).length * natBitLen c) := by
        ring
      omega)
  exact PolyTM.of_eq (fun x => by simp [foldl_pow_const]) hfold

/-- State of the loop computing `tqs K = (List.range K).map (fun k => (k, Core.tq k))`. -/
abbrev TqSt := ℕ × ℚ × List (ℕ × ℚ)
abbrev encTqSt : TqSt → List Bool := encProd encNat (encProd encRat (encList (encProd encNat encRat)))

def tqStep (s : TqSt) : TqSt := (s.1 + 1, (3 / 4 : ℚ) * s.2.1, (s.1, s.2.1) :: s.2.2)

theorem foldl_tqStep (k : ℕ) (acc : List (ℕ × ℚ)) (l : List ℕ) :
    l.foldl (fun s _ => tqStep s) (k, Core.tq k, acc) =
      (k + l.length, Core.tq (k + l.length),
        ((List.range l.length).map fun j => (k + j, Core.tq (k + j))).reverse ++ acc) := by
  induction l generalizing k acc with
  | nil => simp
  | cons _ t ih =>
    rw [List.foldl_cons, List.length_cons]
    have hs : tqStep (k, Core.tq k, acc) = (k + 1, Core.tq (k + 1), (k, Core.tq k) :: acc) := by
      simp [tqStep, Core.tq, pow_succ']
    rw [hs, ih]
    refine Prod.ext (by omega) (Prod.ext (by rw [show k + 1 + t.length = k + (t.length + 1) by omega]) ?_)
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons, List.append_assoc]
    simp only [Nat.add_zero, List.singleton_append, Function.comp_def]
    have e : ∀ x, k + 1 + x = k + (x + 1) := fun x => by omega
    simp only [e]

theorem rat_eq_mk_of_coprime (a b : ℕ) (hb : b ≠ 0) (hc : Nat.Coprime a b) :
    ((a : ℚ) / (b : ℚ)) = ⟨(a : ℤ), b, hb, by simpa using hc⟩ := by
  set r : ℚ := ⟨(a : ℤ), b, hb, by simpa using hc⟩
  have h1 : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
  simpa [r] using h1

theorem tq_num_den (k : ℕ) : (Core.tq k).num = (3 ^ k : ℕ) ∧ (Core.tq k).den = 4 ^ k := by
  have hc : Nat.Coprime (3 ^ k) (4 ^ k) := Nat.Coprime.pow k k (by decide)
  have hq : Core.tq k = ((3 ^ k : ℕ) : ℚ) / ((4 ^ k : ℕ) : ℚ) := by
    unfold Core.tq; rw [div_pow]; norm_cast
  rw [hq, rat_eq_mk_of_coprime (3 ^ k) (4 ^ k) (by positivity) hc]
  exact ⟨rfl, rfl⟩

theorem ratBitLen_tq (k : ℕ) : ratBitLen (Core.tq k) ≤ 5 * k + 3 := by
  obtain ⟨hn, hd⟩ := tq_num_den k
  have b1 := bl_pow 3 k
  have b2 := bl_pow 4 k
  have c3 : natBitLen 3 = 2 := by decide
  have c4 : natBitLen 4 = 3 := by decide
  rw [c3] at b1; rw [c4] at b2
  unfold ratBitLen intBitLen
  rw [hn, hd, Int.natAbs_natCast]
  omega

def tqs (K : ℕ) : List (ℕ × ℚ) := (List.range K).map fun k => (k, Core.tq k)

lemma tqsTM {γ : Type} {eg : γ → List Bool} {K : γ → ℕ}
    (hK : PolyTM eg encNat K) (P : Polynomial ℕ) (hP : ∀ x, K x ≤ P.eval (eg x).length) :
    PolyTM eg (encList (encProd encNat encRat)) (fun x => tqs (K x)) := by
  have hr : PolyTM eg (encList encNat) (fun x => List.range (K x)) := PolyTM.listRange hK P hP
  let eIn := encProd encNat (encProd encTqSt encNat)
  have hs : PolyTM eIn encTqSt (fun p : ℕ × TqSt × ℕ => p.2.1) := fstT PolyTM.snd
  have hk := fstT hs
  have ht := fstT (sndT hs)
  have hacc := sndT (sndT hs)
  have hstep : PolyTM eIn encTqSt (fun p : ℕ × TqSt × ℕ => tqStep p.2.1) :=
    PolyTM.of_eq (fun _ => rfl)
      (pairT (addT hk (cT 1)) (pairT (rmulT (cT (3 / 4 : ℚ)) ht) (consT (pairT hk ht) hacc)))
  let B : Polynomial ℕ := Polynomial.C 20 * P * P + Polynomial.C 45 * P + Polynomial.C 30
  have hfold := PolyTM.listFoldl_on splitEncNat (cT (0 : ℕ)) (cT ((0 : ℕ), (1 : ℚ), ([] : List (ℕ × ℚ))))
    hr hstep B (fun x k _ => by
      have h0 : (1 : ℚ) = Core.tq 0 := by simp [Core.tq]
      rw [h0, foldl_tqStep]
      set m := ((List.range (K x)).take k).length
      set N := P.eval (eg x).length with hN
      have hm : m ≤ N := by
        have h1 := List.length_take_le' k (List.range (K x))
        simp only [List.length_range] at h1
        have h2 := hP x
        omega
      simp only [Nat.zero_add, List.append_nil]
      have e1 : (encNat m).length ≤ 2 * N + 3 := le_trans (encNat_length_le_linear m) (by omega)
      have e2 : (encRat (Core.tq m)).length ≤ 10 * N + 10 := by
        have := encRat_length_le (Core.tq m)
        have := ratBitLen_tq m
        omega
      have e3 : (encList (encProd encNat encRat)
          (((List.range m).map fun j => (j, Core.tq j)).reverse)).length ≤
          1 + m * (14 * N + 18) := by
        rw [encList_length_reverse]
        have hb := encList_length_le_of_bound (encProd encNat encRat)
          ((List.range m).map fun j => (j, Core.tq j)) (14 * N + 17) (fun p hp => by
            simp only [List.mem_map, List.mem_range] at hp
            obtain ⟨j, hj, rfl⟩ := hp
            rw [encProd_length]
            dsimp only
            have := encNat_length_le_linear j
            have := encRat_length_le (Core.tq j)
            have := ratBitLen_tq j
            omega)
        simp only [List.length_map, List.length_range] at hb
        have heq : 14 * N + 17 + 1 = 14 * N + 18 := by omega
        rw [heq] at hb
        exact hb
      have hmul : m * (14 * N + 18) ≤ N * (14 * N + 18) := Nat.mul_le_mul_right _ hm
      simp only [encTqSt, encProd_length, B, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, ← hN]
      nlinarith)
  have hrev := compT (sndT (sndT hfold)) (PolyTM.listReverse splitNatRat)
  refine PolyTM.of_eq (fun x => ?_) hrev
  have h0 : (1 : ℚ) = Core.tq 0 := by simp [Core.tq]
  dsimp only
  rw [h0, foldl_tqStep]
  simp [tqs]

/-! ## Normal-form compiler `nfTM` -/

lemma imgTM : PolyTM encCoreVar encCoreVar NF.img :=
  PolyTM.of_eq (fun v => by cases v <;> rfl)
    (iteT varIsBitTM (bitT varIdxTM) (reT (mulT (cT 2) varIdxTM)))

lemma scodeTM : PolyTM encOptVar encNat NF.scode := by
  have h := PolyTM.optionElim (ea := encNat) (encA := encCoreVar) (eb := encNat)
    (fNone := fun _ => 0)
    (fSome := fun p : ℕ × Core.Var =>
      match p.2 with | .re k => 2 * k + 1 | .bit j => 2 * j + 2)
    (cT 0)
    (PolyTM.of_eq (fun p => by rcases p with ⟨_, k | j⟩ <;> rfl)
      (iteT (compT PolyTM.snd varIsBitTM)
        (addT (mulT (cT 2) (compT PolyTM.snd varIdxTM)) (cT 2))
        (addT (mulT (cT 2) (compT PolyTM.snd varIdxTM)) (cT 1))))
  refine PolyTM.of_eq (fun o => by rcases o with _ | (k | j) <;> rfl)
    (compT (pairT (cT (0 : ℕ)) (PolyTM.id encOptVar)) h)

lemma hIdxTM : PolyTM (encProd encOptVar encNat) encNat (fun p => NF.hIdx p.1 p.2) :=
  PolyTM.of_eq (fun _ => rfl)
    (addT (mulT (cT 2) (addT (mulT (cT 3)
      (pairNatT (compT PolyTM.fst scodeTM) PolyTM.snd)) (cT 1))) (cT 1))

lemma sIdxTM : PolyTM (encProd encNat encNat) encNat (fun p => NF.sIdx p.1 p.2) :=
  PolyTM.of_eq (fun _ => rfl)
    (addT (mulT (cT 2) (addT (mulT (cT 3) pairNatTM) (cT 2))) (cT 1))

lemma hvTM : PolyTM (encProd encOptVar encNat) encCoreVar (fun p => NF.hv p.1 p.2) := by
  let e := encProd encOptVar encNat
  have hs : PolyTM e encOptVar Prod.fst := PolyTM.fst
  have hj : PolyTM e encNat Prod.snd := PolyTM.snd
  have h0 : PolyTM encOptVar encCoreVar (fun s => s.elim NF.oneVar NF.img) := by
    have h := PolyTM.optionElim (ea := encNat) (encA := encCoreVar) (eb := encCoreVar)
      (fNone := fun _ => NF.oneVar) (fSome := fun p : ℕ × Core.Var => NF.img p.2)
      (cT NF.oneVar) (compT PolyTM.snd imgTM)
    exact PolyTM.of_eq (fun _ => rfl) (compT (pairT (cT (0 : ℕ)) (PolyTM.id encOptVar)) h)
  refine PolyTM.of_eq (fun p => ?_)
    (iteEq hj 0 (compT hs h0) (reT (PolyTM.comp₂ hs (subT hj (cT 1)) hIdxTM)))
  rcases p with ⟨s, _ | j⟩ <;> simp [NF.hv]

lemma denTM : PolyTM encLin encNat NF.den := by
  have hdens : PolyTM encLin (encList encNat) (fun T => (T.1.map Prod.snd).map Rat.den) :=
    PolyTM.of_eq (fun T => by simp [List.map_map, Function.comp_def])
      (map0T splitLinTerm (fun (t : Core.Var × ℚ) => t.2.den) PolyTM.fst (ratDenT PolyTM.snd))
  exact PolyTM.of_eq (fun T => by simp [NF.den]) (nprodT (consT (ratDenT PolyTM.snd) hdens))

lemma numerTM : PolyTM (encProd encNat encRat) encInt (fun p => NF.numer p.1 p.2) :=
  PolyTM.of_eq (fun _ => rfl)
    (intMulT (ratNumT PolyTM.snd) (intOfNatT (divT PolyTM.fst (ratDenT PolyTM.snd))))

lemma massTM : PolyTM encLin encNat NF.mass := by
  have hterms : PolyTM encLin (encList encNat)
      (fun T => T.1.map fun u => (NF.numer (NF.den T) u.2).natAbs) :=
    mapT splitLinTerm (fun L (u : Core.Var × ℚ) => (NF.numer L u.2).natAbs) denTM PolyTM.fst
      (intNatAbsT (PolyTM.comp₂ PolyTM.fst (sndT PolyTM.snd) numerTM))
  exact PolyTM.of_eq (fun _ => rfl)
    (addT (nsumT hterms) (intNatAbsT (PolyTM.comp₂ denTM PolyTM.snd numerTM)))

lemma depthTM : PolyTM encLin encNat NF.depth :=
  PolyTM.of_eq (fun _ => rfl) (natBitLenT massTM)

theorem digits_eq_flatMap (N p : ℕ) (hN : N < 2 ^ p) :
    NF.digits N p = (List.range p).flatMap (fun i => if N.testBit i then [p - i] else []) := by
  induction p generalizing N with
  | zero =>
    have h0 : N = 0 := by simpa using hN
    subst h0; simp [NF.digits]
  | succ p ih =>
    have hN2 : N / 2 < 2 ^ p := by
      rw [pow_succ'] at hN; omega
    rw [NF.digits, ih (N / 2) hN2, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    congr 1
    · rw [Nat.testBit_zero]
      by_cases h : N % 2 = 1 <;> simp [h]
    · apply List.flatMap_congr
      intro i _
      simp only [Nat.testBit_succ, Nat.succ_sub_succ_eq_sub]

lemma sgnTM : PolyTM encInt encInt NF.sgn :=
  PolyTM.of_eq (fun z => by by_cases h : z < 0 <;> simp [NF.sgn, h])
    (iteT (intBltT (PolyTM.id encInt) (cT (0 : ℤ))) (cT (-1 : ℤ)) (cT (1 : ℤ)))

/-- `termAtoms` computed using a precomputed `R = List.range p`. -/
def termAtomsOf (L p : ℕ) (R : List ℕ) (s : Option Core.Var) (c : ℚ) : List NF.Atom :=
  let N := NF.numer L c
  (R.flatMap fun i => if N.natAbs.testBit i then [p - i] else []).map fun j => (NF.sgn N, s, j)

theorem termAtomsOf_eq (L p : ℕ) (s : Option Core.Var) (c : ℚ)
    (hN : (NF.numer L c).natAbs < 2 ^ p) :
    termAtomsOf L p (List.range p) s c = NF.termAtoms L p s c := by
  simp only [termAtomsOf, NF.termAtoms, digits_eq_flatMap _ _ hN]

lemma termAtomsOfTM :
    PolyTM (encProd (encProd encNat (encProd encNat (encList encNat))) (encProd encOptVar encRat))
      (encList encAtom)
      (fun p => termAtomsOf p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  let eEnv := encProd encNat (encProd encNat (encList encNat))
  let e := encProd eEnv (encProd encOptVar encRat)
  have hL : PolyTM e encNat (fun p : (ℕ × ℕ × List ℕ) × (Option Core.Var × ℚ) => p.1.1) :=
    fstT PolyTM.fst
  have hp : PolyTM e encNat (fun p : (ℕ × ℕ × List ℕ) × (Option Core.Var × ℚ) => p.1.2.1) :=
    fstT (sndT PolyTM.fst)
  have hR : PolyTM e (encList encNat) (fun p : (ℕ × ℕ × List ℕ) × (Option Core.Var × ℚ) => p.1.2.2) :=
    sndT (sndT PolyTM.fst)
  have hs : PolyTM e encOptVar (fun p : (ℕ × ℕ × List ℕ) × (Option Core.Var × ℚ) => p.2.1) :=
    fstT PolyTM.snd
  have hc : PolyTM e encRat (fun p : (ℕ × ℕ × List ℕ) × (Option Core.Var × ℚ) => p.2.2) :=
    sndT PolyTM.snd
  have hN : PolyTM e encInt (fun p => NF.numer p.1.1 p.2.2) := PolyTM.comp₂ hL hc numerTM
  have hdig : PolyTM e (encList encNat)
      (fun p => p.1.2.2.flatMap fun i => if (NF.numer p.1.1 p.2.2).natAbs.testBit i then [p.1.2.1 - i] else []) :=
    flatMapT splitEncNat
      (fun (np : ℕ × ℕ) (i : ℕ) => if np.1.testBit i then [np.2 - i] else [])
      (pairT (intNatAbsT hN) hp) hR
      (iteT (PolyTM.comp₂ (fstT PolyTM.fst) PolyTM.snd PolyTM.natTestBit)
        (consT (subT (sndT PolyTM.fst) PolyTM.snd) (cT [])) (cT []))
  exact PolyTM.of_eq (fun _ => rfl)
    (mapT splitEncNat (fun (ss : ℤ × Option Core.Var) (j : ℕ) => (ss.1, ss.2, j))
      (pairT (compT hN sgnTM) hs) hdig
      (pairT (fstT PolyTM.fst) (pairT (sndT PolyTM.fst) PolyTM.snd)))

lemma eqTTM : PolyTM (encList (encProd encCoreVar encInt)) (encList encCoreTest) NF.eqT :=
  PolyTM.of_eq (fun _ => rfl)
    (consT (pairT (PolyTM.id _) (cT (0 : ℤ)))
      (consT (pairT
        (map0T splitTestTerm (fun (t : Core.Var × ℤ) => (t.1, -t.2)) (PolyTM.id _)
          (pairT PolyTM.fst (intNegT PolyTM.snd)))
        (cT (0 : ℤ))) (cT [])))

/-- `halving` computed using a precomputed `R = List.range p`. -/
def halvingOf (R : List ℕ) (s : Option Core.Var) : List Core.Test :=
  R.flatMap fun j => NF.eqT [(NF.hv s (j + 1), 4), (NF.hv s j, -2)]

lemma halvingOfTM :
    PolyTM (encProd (encList encNat) encOptVar) (encList encCoreTest)
      (fun p => halvingOf p.1 p.2) :=
  PolyTM.of_eq (fun _ => rfl)
    (flatMapT splitEncNat
      (fun (s : Option Core.Var) (j : ℕ) => NF.eqT [(NF.hv s (j + 1), 4), (NF.hv s j, -2)])
      PolyTM.snd PolyTM.fst
      (compT
        (consT (pairT (PolyTM.comp₂ PolyTM.fst (addT PolyTM.snd (cT 1)) hvTM) (cT (4 : ℤ)))
          (consT (pairT hvTM (cT (-2 : ℤ))) (cT [])))
        eqTTM))

theorem chain_eq (t : ℕ) (as : List NF.Atom) (k : ℕ) :
    NF.chain t k as =
      (as.zipIdx k).flatMap (fun p =>
        NF.eqT [(.re (NF.sIdx t (p.2 + 1)), 2), (.re (NF.sIdx t p.2), -2),
          (NF.hv p.1.2.1 p.1.2.2, -2 * p.1.1)]) ++
      [([(.re (NF.sIdx t (k + as.length)), 2)], 0)] := by
  induction as generalizing k with
  | nil => simp [NF.chain]
  | cons a as ih =>
    simp only [NF.chain, List.zipIdx_cons, List.flatMap_cons, List.length_cons, ih, List.append_assoc]
    have e : k + 1 + as.length = k + (as.length + 1) := by omega
    rw [e]

lemma chainTM : PolyTM (encProd encNat (encList encAtom)) (encList encCoreTest)
    (fun p => NF.chain p.1 0 p.2) := by
  let e := encProd encNat (encList encAtom)
  have ht : PolyTM e encNat Prod.fst := PolyTM.fst
  have has : PolyTM e (encList encAtom) Prod.snd := PolyTM.snd
  have hz := zipIdxT splitAtom has
  have splitAI : HasPolySplitter (encCat encAtom encNat) := splitAtom.append splitEncNat
  let eS := encProd encNat (encCat encAtom encNat)
  have htS : PolyTM eS encNat Prod.fst := PolyTM.fst
  have haS : PolyTM eS encAtom (fun p : ℕ × (NF.Atom × ℕ) => p.2.1) := fstCatT splitAtom PolyTM.snd
  have hkS : PolyTM eS encNat (fun p : ℕ × (NF.Atom × ℕ) => p.2.2) := sndCatT splitAtom PolyTM.snd
  have hstep : PolyTM eS (encList encCoreTest)
      (fun p : ℕ × (NF.Atom × ℕ) =>
        NF.eqT [(.re (NF.sIdx p.1 (p.2.2 + 1)), 2), (.re (NF.sIdx p.1 p.2.2), -2),
          (NF.hv p.2.1.2.1 p.2.1.2.2, -2 * p.2.1.1)]) :=
    compT
      (consT (pairT (reT (PolyTM.comp₂ htS (addT hkS (cT 1)) sIdxTM)) (cT (2 : ℤ)))
        (consT (pairT (reT (PolyTM.comp₂ htS hkS sIdxTM)) (cT (-2 : ℤ)))
          (consT (pairT (compT (sndT haS) hvTM) (intMulT (cT (-2 : ℤ)) (fstT haS))) (cT []))))
      eqTTM
  have htail : PolyTM e (encList encCoreTest)
      (fun p => [([(.re (NF.sIdx p.1 p.2.length), 2)], 0)]) :=
    consT (pairT (consT (pairT (reT (PolyTM.comp₂ ht (lenT splitAtom has) sIdxTM)) (cT (2 : ℤ)))
      (cT [])) (cT (0 : ℤ))) (cT [])
  refine PolyTM.of_eq (fun p => ?_)
    (appT (flatMapT splitAI
      (fun (t : ℕ) (q : NF.Atom × ℕ) =>
        NF.eqT [(.re (NF.sIdx t (q.2 + 1)), 2), (.re (NF.sIdx t q.2), -2),
          (NF.hv q.1.2.1 q.1.2.2, -2 * q.1.1)])
      ht hz hstep) htail)
  rw [chain_eq]; simp

theorem mass_ge_term (T : Core.Lin) {u : Core.Var × ℚ} (hu : u ∈ T.1) :
    (NF.numer (NF.den T) u.2).natAbs ≤ NF.mass T := by
  unfold NF.mass
  have h1 : (NF.numer (NF.den T) u.2).natAbs ≤
      (T.1.map fun v => (NF.numer (NF.den T) v.2).natAbs).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨u, hu, rfl⟩)
  omega

theorem atoms_eq_of (T : Core.Lin) :
    NF.atoms T =
      T.1.flatMap (fun u => termAtomsOf (NF.den T) (NF.depth T) (List.range (NF.depth T)) (some u.1) u.2) ++
      termAtomsOf (NF.den T) (NF.depth T) (List.range (NF.depth T)) none T.2 := by
  have hlt : NF.mass T < 2 ^ NF.depth T := Nat.lt_pow_succ_log_self (by norm_num) (NF.mass T)
  unfold NF.atoms
  congr 1
  · apply List.flatMap_congr
    intro u hu
    exact (termAtomsOf_eq _ _ _ _ (lt_of_le_of_lt (mass_ge_term T hu) hlt)).symm
  · have hle : (NF.numer (NF.den T) T.2).natAbs ≤ NF.mass T := by unfold NF.mass; omega
    exact (termAtomsOf_eq _ _ _ _ (lt_of_le_of_lt hle hlt)).symm

theorem halvingOf_eq (s : Option Core.Var) (p : ℕ) : halvingOf (List.range p) s = NF.halving s p :=
  rfl

lemma rangeDepthTM : PolyTM encLin (encList encNat) (fun T => List.range (NF.depth T)) := by
  obtain ⟨Q, hQ⟩ := PolyTM.output_poly massTM
  exact PolyTM.listRange depthTM Q (fun T => by
    have h1 : NF.depth T = natBitLen (NF.mass T) := rfl
    have h2 := natBitLen_le_encNat_length (NF.mass T)
    have h3 := hQ T
    omega)

lemma atomsTM : PolyTM encLin (encList encAtom) NF.atoms := by
  have hEnv : PolyTM encLin (encProd encNat (encProd encNat (encList encNat)))
      (fun T => (NF.den T, NF.depth T, List.range (NF.depth T))) :=
    pairT denTM (pairT depthTM rangeDepthTM)
  have hInner : PolyTM
      (encProd (encProd encNat (encProd encNat (encList encNat))) encLinTerm)
      (encList encAtom)
      (fun p => termAtomsOf p.1.1 p.1.2.1 p.1.2.2 (some p.2.1) p.2.2) :=
    PolyTM.of_eq (fun _ => rfl)
      (PolyTM.comp₂ PolyTM.fst (pairT (someT (fstT PolyTM.snd)) (sndT PolyTM.snd)) termAtomsOfTM)
  have h1 := flatMapT splitLinTerm
    (fun (env : ℕ × ℕ × List ℕ) (u : Core.Var × ℚ) =>
      termAtomsOf env.1 env.2.1 env.2.2 (some u.1) u.2)
    hEnv (PolyTM.fst (eb := encList encLinTerm) (ec := encRat)) hInner
  have h2 := PolyTM.comp₂ hEnv
    (pairT (cT (eg := encLin) (ea := encOptVar) (none : Option Core.Var))
      (PolyTM.snd (eb := encList encLinTerm) (ec := encRat)))
    termAtomsOfTM
  exact PolyTM.of_eq (fun T => (atoms_eq_of T).symm) (appT h1 h2)

lemma halvingTermsTM : PolyTM encLin (encList encCoreTest)
    (fun T => T.1.flatMap fun u => NF.halving (some u.1) (NF.depth T)) :=
  PolyTM.of_eq (fun T => by
      apply List.flatMap_congr; intro u _; exact halvingOf_eq (some u.1) (NF.depth T))
    (flatMapT splitLinTerm (fun (R : List ℕ) (u : Core.Var × ℚ) => halvingOf R (some u.1))
      rangeDepthTM PolyTM.fst
      (PolyTM.comp₂ PolyTM.fst (someT (fstT PolyTM.snd)) halvingOfTM))

lemma halvingNoneTM : PolyTM encLin (encList encCoreTest) (fun T => NF.halving none (NF.depth T)) :=
  PolyTM.of_eq (fun T => halvingOf_eq none (NF.depth T))
    (PolyTM.comp₂ rangeDepthTM (cT (none : Option Core.Var)) halvingOfTM)

lemma compileTM : PolyTM (encCat encLin encNat) (encList encCoreTest) (fun p => NF.compile p.2 p.1) := by
  have hT : PolyTM (encCat encLin encNat) encLin Prod.fst := PolyTM.fst_cat splitLin
  have ht : PolyTM (encCat encLin encNat) encNat Prod.snd := PolyTM.snd_cat splitLin
  have hpart1 : PolyTM (encCat encLin encNat) (encList encCoreTest)
      (fun p => NF.eqT [(.re (NF.sIdx p.2 0), 2)]) :=
    compT
      (consT (pairT (reT (PolyTM.comp₂ ht (cT 0) sIdxTM)) (cT (2 : ℤ))) (cT []))
      eqTTM
  have hpart2 := compT hT halvingTermsTM
  have hpart3 := compT hT halvingNoneTM
  have hpart4 := PolyTM.comp₂ ht (compT hT atomsTM) chainTM
  exact PolyTM.of_eq (fun p => by simp only [NF.compile])
    (appT (appT (appT hpart1 hpart2) hpart3) hpart4)

theorem flatMap_range_getD {α β : Type} (l : List α) (d : α) (f : ℕ → α → List β) :
    (List.range l.length).flatMap (fun t => f t (l.getD t d)) =
      l.zipIdx.flatMap (fun p => f p.2 p.1) := by
  have h : ∀ k, ((List.range l.length).map (· + k)).flatMap (fun t => f t (l.getD (t - k) d)) =
      (l.zipIdx k).flatMap (fun p => f p.2 p.1) := by
    induction l with
    | nil => intro k; simp
    | cons a l ih =>
      intro k
      simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.flatMap_cons,
        List.zipIdx_cons, Nat.zero_add, Nat.sub_self, List.getD_cons_zero]
      congr 1
      rw [List.map_map, ← ih (k + 1)]
      simp only [List.flatMap_map, Function.comp_def]
      apply List.flatMap_congr
      intro i _
      have e1 : i + 1 + k = i + (k + 1) := by omega
      have e2 : i + (k + 1) - k = (i + (k + 1) - (k + 1)) + 1 := by omega
      rw [e1, e2, List.getD_cons_succ]
  simpa using h 0

lemma outTestsTM : PolyTM encCoreOut (encList encCoreTest) NF.outTests :=
  PolyTM.of_eq (fun _ => rfl)
    (consT (pairT (consT (pairT (reT (mulT (cT 2) PolyTM.fst)) (cT (-2 : ℤ))) (cT [])) (cT (0 : ℤ)))
      (consT (pairT (consT (pairT (reT (mulT (cT 2) (fstT PolyTM.snd))) (cT (-2 : ℤ))) (cT []))
        (cT (0 : ℤ))) (cT [])))

lemma outImgTM : PolyTM encCoreOut encCoreOut NF.outImg :=
  PolyTM.of_eq (fun _ => rfl)
    (pairT (mulT (cT 2) PolyTM.fst) (pairT (mulT (cT 2) (fstT PolyTM.snd)) (sndT PolyTM.snd)))

lemma nfTM : PolyTM encGen encCore Core.nf := by
  have hTs : PolyTM encGen (encList encLin) Prod.fst := PolyTM.fst
  have hOs : PolyTM encGen (encList encCoreOut) (fun G => G.2.1) := fstT PolyTM.snd
  have hG0 : PolyTM encGen encRat (fun G => G.2.2) := sndT PolyTM.snd
  have hcomp : PolyTM encGen (encList encCoreTest)
      (fun G => (List.range G.1.length).flatMap (fun t => NF.compile t (G.1.getD t ([], 0)))) :=
    PolyTM.of_eq (fun G => (flatMap_range_getD G.1 ([], 0) NF.compile).symm)
      (flatMap0T (splitLin.append splitEncNat) (fun (p : Core.Lin × ℕ) => NF.compile p.2 p.1)
        (zipIdxT splitLin hTs) compileTM)
  have houtT : PolyTM encGen (encList encCoreTest) (fun G => G.2.1.flatMap NF.outTests) :=
    flatMap0T splitCoreOut NF.outTests hOs outTestsTM
  have houtI : PolyTM encGen (encList encCoreOut) (fun G => G.2.1.map NF.outImg) :=
    map0T splitCoreOut NF.outImg hOs outImgTM
  exact PolyTM.of_eq (fun _ => rfl)
    (pairT (appT (consT (cT NF.oneTest) hcomp) houtT) (pairT houtI hG0))

/-! ## `alsSz` bounds and machines -/

theorem sum_terms_le_encTerms (l : List (ℕ × ℤ)) :
    (l.map fun t => natBitLen t.2.natAbs + 1).sum ≤ (ALS.encTerms l).length := by
  unfold ALS.encTerms
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, encList, List.length_cons,
      List.length_append, encProd_length, encInt_length_eq]
    have := natBitLen_le_encNat_length a.2.natAbs
    omega

theorem formSz_le_encForm (f : ALS.Form) : formSz f ≤ (ALS.encForm f).length := by
  unfold formSz ALS.encForm
  rw [encProd_length, encProd_length, encInt_length_eq]
  have h1 := sum_terms_le_encTerms f.1
  have h2 := sum_terms_le_encTerms f.2.1
  have h3 := natBitLen_le_encNat_length f.2.2.natAbs
  omega

theorem sum_map_le_encList {α : Type} (e : α → List Bool) (f : α → ℕ)
    (hf : ∀ a, f a ≤ (e a).length) (l : List α) :
    (l.map f).sum ≤ (encList e l).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, encList, List.length_cons, List.length_append]
    have := hf a
    omega

theorem alsSz_le_code (I : ALS.Instance) : alsSz I ≤ (ALS.code I).length := by
  unfold alsSz ALS.code
  rw [encProd_length, encProd_length, encProd_length, encInt_length_eq]
  have h1 := sum_map_le_encList ALS.encForm formSz formSz_le_encForm I.1
  have h2 := sum_map_le_encList ALS.encForm formSz formSz_le_encForm I.2.1
  have h3 := sum_map_le_encList (encProd ALS.encForm ALS.encForm)
    (fun m => formSz m.1 + formSz m.2 + 1)
    (fun m => by
      rw [encProd_length]
      have := formSz_le_encForm m.1
      have := formSz_le_encForm m.2
      omega) I.2.2.1
  have h4 := natBitLen_le_encNat_length I.2.2.2.natAbs
  omega

lemma formSzTM : PolyTM ALS.encForm encNat formSz := by
  have h1 : PolyTM ALS.encForm encNat (fun f => (f.1.map fun t => natBitLen t.2.natAbs + 1).sum) :=
    nsumT (map0T splitALSTerm (fun (t : ℕ × ℤ) => natBitLen t.2.natAbs + 1)
      PolyTM.fst (addT (natBitLenT (intNatAbsT PolyTM.snd)) (cT 1)))
  have h2 : PolyTM ALS.encForm encNat (fun f => (f.2.1.map fun t => natBitLen t.2.natAbs + 1).sum) :=
    nsumT (map0T splitALSTerm (fun (t : ℕ × ℤ) => natBitLen t.2.natAbs + 1)
      (fstT PolyTM.snd) (addT (natBitLenT (intNatAbsT PolyTM.snd)) (cT 1)))
  have h3 : PolyTM ALS.encForm encNat (fun f => natBitLen f.2.2.natAbs + 1) :=
    addT (natBitLenT (intNatAbsT (sndT PolyTM.snd))) (cT 1)
  exact PolyTM.of_eq (fun f => by unfold formSz; omega) (addT (addT h1 h2) h3)

lemma alsSzTM : PolyTM ALS.code encNat alsSz := by
  have h1 : PolyTM ALS.code encNat (fun I => (I.1.map formSz).sum) :=
    nsumT (map0T splitALSForm formSz PolyTM.fst formSzTM)
  have h2 : PolyTM ALS.code encNat (fun I => (I.2.1.map formSz).sum) :=
    nsumT (map0T splitALSForm formSz (fstT PolyTM.snd) formSzTM)
  have h3 : PolyTM ALS.code encNat (fun I => (I.2.2.1.map fun m => formSz m.1 + formSz m.2 + 1).sum) :=
    nsumT (map0T splitALSFormPair (fun (m : ALS.Form × ALS.Form) => formSz m.1 + formSz m.2 + 1)
      (fstT (sndT PolyTM.snd))
      (addT (addT (compT PolyTM.fst formSzTM) (compT PolyTM.snd formSzTM)) (cT 1)))
  have h4 : PolyTM ALS.code encNat (fun I => natBitLen I.2.2.2.natAbs + 1) :=
    addT (natBitLenT (intNatAbsT (sndT (sndT PolyTM.snd)))) (cT 1)
  exact PolyTM.of_eq (fun I => by unfold alsSz; omega) (addT (addT (addT h1 h2) h3) h4)

/-! ## `FromALS.gen` machines -/

theorem den_half_pow (q : ℕ) : ((1 / 2 : ℚ) ^ q).den = 2 ^ q := by
  have h : (1 / 2 : ℚ) ^ q = ((1 : ℕ) : ℚ) / ((2 ^ q : ℕ) : ℚ) := by
    rw [div_pow, one_pow]; norm_cast
  rw [h, rat_eq_mk_of_coprime 1 (2 ^ q) (by positivity) (by simp)]

theorem stages_half_pow (q : ℕ) : Core.stages ((1 / 2 : ℚ) ^ q) = 3 * (q + 3) := by
  unfold Core.stages
  rw [den_half_pow, Nat.log_pow (by norm_num)]

lemma uIdxTM : PolyTM (encProd encNat (encProd encNat encNat)) encNat
    (fun p => FromALS.uIdx p.1 p.2.1 p.2.2) :=
  PolyTM.of_eq (fun _ => rfl)
    (addT (mulT (cT 2) (mulT (cT 4)
      (pairNatT PolyTM.fst (addT (mulT (cT 2) (fstT PolyTM.snd)) (sndT PolyTM.snd))))) (cT 1))

lemma xIdxTM : PolyTM encNat encNat FromALS.xIdx :=
  PolyTM.of_eq (fun _ => rfl)
    (addT (mulT (cT 2) (addT (mulT (cT 4) (PolyTM.id encNat)) (cT 1))) (cT 1))

lemma yIdxTM : PolyTM encNat encNat FromALS.yIdx :=
  PolyTM.of_eq (fun _ => rfl)
    (addT (mulT (cT 2) (addT (mulT (cT 4) (PolyTM.id encNat)) (cT 2))) (cT 1))

lemma cIdxTM : PolyTM (encProd encNat encNat) encNat (fun p => FromALS.cIdx p.1 p.2) :=
  PolyTM.of_eq (fun _ => rfl) (addT (mulT (cT 2) pairNatTM) (cT 1))

lemma rcTM : PolyTM encRat encRat Core.rc := by
  have ht2 := rmulT (PolyTM.id encRat) (PolyTM.id encRat)
  exact PolyTM.of_eq (fun t => by simp [Core.rc, sq]) (rdivT (rsubT (cT 1) ht2) (raddT (cT 1) ht2))

lemma rsTM : PolyTM encRat encRat Core.rs := by
  have ht2 := rmulT (PolyTM.id encRat) (PolyTM.id encRat)
  exact PolyTM.of_eq (fun t => by simp [Core.rs, sq])
    (rdivT (rmulT (cT 2) (PolyTM.id encRat)) (raddT (cT 1) ht2))

lemma ecTM : PolyTM encRat encRat Core.ec := by
  have hs2 := rmulT (PolyTM.id encRat) (PolyTM.id encRat)
  have h1m := rsubT (cT 1) hs2
  have h1p := raddT (cT 1) hs2
  exact PolyTM.of_eq (fun σ => by simp [Core.ec, sq])
    (rdivT (rsubT (rmulT h1m h1m) (rmulT (cT 4) hs2)) (rmulT h1p h1p))

lemma esTM : PolyTM encRat encRat Core.es := by
  have hs2 := rmulT (PolyTM.id encRat) (PolyTM.id encRat)
  have h1m := rsubT (cT 1) hs2
  have h1p := raddT (cT 1) hs2
  exact PolyTM.of_eq (fun σ => by simp [Core.es, sq])
    (rdivT (rnegT (rmulT (rmulT (cT 4) (PolyTM.id encRat)) h1m)) (rmulT h1p h1p))

lemma kapTM : PolyTM encRat encRat FromALS.kap := by
  have hs2 := rmulT (PolyTM.id encRat) (PolyTM.id encRat)
  exact PolyTM.of_eq (fun σ => by simp [FromALS.kap, sq])
    (rdivT (rmulT (cT 4) hs2) (raddT (cT 1) hs2))

/-- Natural-number version of `FromALS.norm1`. -/
def norm1Nat (f : ALS.Form) : ℕ :=
  (f.1.map fun t => t.2.natAbs).sum + (f.2.1.map fun t => t.2.natAbs).sum + f.2.2.natAbs

theorem norm1Nat_cast (f : ALS.Form) : (norm1Nat f : ℤ) = FromALS.norm1 f := by
  unfold norm1Nat FromALS.norm1
  have h1 : ∀ l : List (ℕ × ℤ), Nat.cast (l.map fun t => t.2.natAbs).sum = (l.map fun t => |t.2|).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih, Int.natCast_natAbs]
  rw [Nat.cast_add, Nat.cast_add, h1 f.1, h1 f.2.1, Int.natCast_natAbs]

lemma norm1NatTM : PolyTM ALS.encForm encNat norm1Nat :=
  PolyTM.of_eq (fun _ => rfl)
    (addT
      (addT
        (nsumT (map0T splitALSTerm (fun (t : ℕ × ℤ) => t.2.natAbs) PolyTM.fst
          (intNatAbsT PolyTM.snd)))
        (nsumT (map0T splitALSTerm (fun (t : ℕ × ℤ) => t.2.natAbs) (fstT PolyTM.snd)
          (intNatAbsT PolyTM.snd))))
      (intNatAbsT (sndT PolyTM.snd)))

lemma scaleTM : PolyTM ALS.code encRat FromALS.scale := by
  have hmaps : PolyTM ALS.code encNat
      (fun I => (I.2.2.1.map fun m => norm1Nat m.1 + norm1Nat m.2).sum) :=
    nsumT (map0T splitALSFormPair (fun (m : ALS.Form × ALS.Form) => norm1Nat m.1 + norm1Nat m.2)
      (fstT (sndT PolyTM.snd))
      (addT (compT PolyTM.fst norm1NatTM) (compT PolyTM.snd norm1NatTM)))
  have hnat : PolyTM ALS.code encNat
      (fun I => 1 + I.2.2.2.natAbs + (I.2.2.1.map fun m => norm1Nat m.1 + norm1Nat m.2).sum) :=
    addT (addT (cT 1) (intNatAbsT (sndT (sndT PolyTM.snd)))) hmaps
  refine PolyTM.of_eq (fun I => ?_) (castT hnat)
  unfold FromALS.scale
  have hsum : Nat.cast (I.2.2.1.map fun m => norm1Nat m.1 + norm1Nat m.2).sum =
      (I.2.2.1.map fun m => FromALS.norm1 m.1 + FromALS.norm1 m.2).sum := by
    induction I.2.2.1 with
    | nil => simp
    | cons m ms ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih, norm1Nat_cast]
  have hz : ((1 + I.2.2.2.natAbs + (I.2.2.1.map fun m => norm1Nat m.1 + norm1Nat m.2).sum : ℕ) : ℤ) =
      1 + |I.2.2.2| + (I.2.2.1.map fun m => FromALS.norm1 m.1 + FromALS.norm1 m.2).sum := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Int.natCast_natAbs, hsum]
  rw [← hz]; norm_cast

lemma formTM : PolyTM (encProd encRat ALS.encForm) encLin (fun p => FromALS.form p.1 p.2) := by
  let e := encProd encRat ALS.encForm
  have hq : PolyTM e encRat Prod.fst := PolyTM.fst
  have hf : PolyTM e ALS.encForm Prod.snd := PolyTM.snd
  have hre : PolyTM e (encList encLinTerm)
      (fun p => p.2.1.map fun t => (Core.Var.re (2 * t.1), p.1 * t.2)) :=
    mapT splitALSTerm (fun (q : ℚ) (t : ℕ × ℤ) => (Core.Var.re (2 * t.1), q * t.2)) hq (fstT hf)
      (pairT (reT (mulT (cT 2) (fstT PolyTM.snd)))
        (rmulT PolyTM.fst (ratOfIntT (sndT PolyTM.snd))))
  have hbit : PolyTM e (encList encLinTerm)
      (fun p => p.2.2.1.map fun t => (Core.Var.bit (2 * t.1), p.1 * t.2)) :=
    mapT splitALSTerm (fun (q : ℚ) (t : ℕ × ℤ) => (Core.Var.bit (2 * t.1), q * t.2)) hq
      (fstT (sndT hf))
      (pairT (bitT (mulT (cT 2) (fstT PolyTM.snd)))
        (rmulT PolyTM.fst (ratOfIntT (sndT PolyTM.snd))))
  exact PolyTM.of_eq (fun _ => rfl)
    (pairT (appT hre hbit) (rmulT hq (ratOfIntT (sndT (sndT hf)))))

lemma linAddTM : PolyTM (encProd encLin encLin) encLin (fun p => Lin.add p.1 p.2) :=
  PolyTM.of_eq (fun _ => rfl)
    (pairT (appT (fstT PolyTM.fst) (fstT PolyTM.snd)) (raddT (sndT PolyTM.fst) (sndT PolyTM.snd)))

lemma linSmulTM : PolyTM (encProd encRat encLin) encLin (fun p => Lin.smul p.1 p.2) :=
  PolyTM.of_eq (fun _ => rfl)
    (pairT
      (mapT splitLinTerm (fun (q : ℚ) (t : Core.Var × ℚ) => (t.1, q * t.2)) PolyTM.fst
        (fstT PolyTM.snd) (pairT (fstT PolyTM.snd) (rmulT PolyTM.fst (sndT PolyTM.snd))))
      (rmulT PolyTM.fst (sndT PolyTM.snd)))

lemma linEqsTM : PolyTM encLin (encList encLin) Lin.eqs := by
  have hneg := PolyTM.comp₂ (cT (eg := encLin) (ea := encRat) (-1 : ℚ)) (PolyTM.id encLin) linSmulTM
  exact PolyTM.of_eq (fun _ => rfl) (consT (PolyTM.id encLin) (consT hneg (cT [])))

/-- `FromALS.stageTests` parameterized by `(i, (k, tq k))`. -/
def stageTestsOf (i k : ℕ) (t : ℚ) : List Core.Lin :=
  let C := rc t
  let S := rs t
  let a := Core.Var.re (FromALS.uIdx i k 0)
  let b := Core.Var.re (FromALS.uIdx i k 1)
  let a' := Core.Var.re (FromALS.uIdx i (k + 1) 0)
  let b' := Core.Var.re (FromALS.uIdx i (k + 1) 1)
  let c := Core.Var.bit (FromALS.cIdx i k)
  [([(a', 1), (a, -C), (b, S), (c, 3)], -3), ([(a', -1), (a, C), (b, -S), (c, 3)], -3),
    ([(b', 1), (a, -S), (b, -C), (c, 3)], -3), ([(b', -1), (a, S), (b, C), (c, 3)], -3),
    ([(a', 1), (a, -C), (b, -S), (c, -3)], 0), ([(a', -1), (a, C), (b, S), (c, -3)], 0),
    ([(b', 1), (a, S), (b, -C), (c, -3)], 0), ([(b', -1), (a, -S), (b, C), (c, -3)], 0)]

lemma mkLin4T {γ : Type} {eg : γ → List Bool}
    {v1 v2 v3 v4 : γ → Core.Var} {c1 c2 c3 c4 c0 : γ → ℚ}
    (hv1 : PolyTM eg encCoreVar v1) (hv2 : PolyTM eg encCoreVar v2)
    (hv3 : PolyTM eg encCoreVar v3) (hv4 : PolyTM eg encCoreVar v4)
    (hc1 : PolyTM eg encRat c1) (hc2 : PolyTM eg encRat c2)
    (hc3 : PolyTM eg encRat c3) (hc4 : PolyTM eg encRat c4) (hc0 : PolyTM eg encRat c0) :
    PolyTM eg encLin (fun x => ([(v1 x, c1 x), (v2 x, c2 x), (v3 x, c3 x), (v4 x, c4 x)], c0 x)) :=
  pairT (consT (pairT hv1 hc1) (consT (pairT hv2 hc2) (consT (pairT hv3 hc3)
    (consT (pairT hv4 hc4) (cT []))))) hc0

lemma stageTestsOfTM :
    PolyTM (encProd encNat (encProd encNat encRat)) (encList encLin)
      (fun p => stageTestsOf p.1 p.2.1 p.2.2) := by
  let e := encProd encNat (encProd encNat encRat)
  have hi : PolyTM e encNat Prod.fst := PolyTM.fst
  have hk : PolyTM e encNat (fun p : ℕ × ℕ × ℚ => p.2.1) := fstT PolyTM.snd
  have ht : PolyTM e encRat (fun p : ℕ × ℕ × ℚ => p.2.2) := sndT PolyTM.snd
  have hC := compT ht rcTM
  have hS := compT ht rsTM
  have hnC := rnegT hC
  have hnS := rnegT hS
  have ha := reT (compT (pairT hi (pairT hk (cT 0))) uIdxTM)
  have hb := reT (compT (pairT hi (pairT hk (cT 1))) uIdxTM)
  have ha' := reT (compT (pairT hi (pairT (addT hk (cT 1)) (cT 0))) uIdxTM)
  have hb' := reT (compT (pairT hi (pairT (addT hk (cT 1)) (cT 1))) uIdxTM)
  have hc := bitT (PolyTM.comp₂ hi hk cIdxTM)
  exact PolyTM.of_eq (fun _ => rfl)
    (consT (mkLin4T ha' ha hb hc (cT 1) hnC hS (cT 3) (cT (-3)))
      (consT (mkLin4T ha' ha hb hc (cT (-1)) hC hnS (cT 3) (cT (-3)))
        (consT (mkLin4T hb' ha hb hc (cT 1) hnS hnC (cT 3) (cT (-3)))
          (consT (mkLin4T hb' ha hb hc (cT (-1)) hS hC (cT 3) (cT (-3)))
            (consT (mkLin4T ha' ha hb hc (cT 1) hnC hnS (cT (-3)) (cT 0))
              (consT (mkLin4T ha' ha hb hc (cT (-1)) hC hS (cT (-3)) (cT 0))
                (consT (mkLin4T hb' ha hb hc (cT 1) hS hnC (cT (-3)) (cT 0))
                  (consT (mkLin4T hb' ha hb hc (cT (-1)) hnS hC (cT (-3)) (cT 0)) (cT [])))))))))

/-- Environment for `mapTestsOf`: `(Λ, μ, σ, K, tqs K)`. -/
abbrev MapEnv := ℚ × ℚ × ℚ × ℕ × List (ℕ × ℚ)
abbrev encMapEnv : MapEnv → List Bool :=
  encProd encRat (encProd encRat (encProd encRat (encProd encNat (encList (encProd encNat encRat)))))

def mapTestsOf (env : MapEnv) (m : ALS.Form × ALS.Form) (i : ℕ) : List Core.Lin :=
  let Λ := env.1
  let μ := env.2.1
  let σ := env.2.2.1
  let K := env.2.2.2.1
  let ts := env.2.2.2.2
  Lin.eqs (Lin.add ([(Core.Var.re (FromALS.uIdx i 0 0), 1)], 0) (FromALS.form (-1 / Λ) m.1)) ++
    Lin.eqs (Lin.add ([(Core.Var.re (FromALS.uIdx i 0 1), 1)], 0) (FromALS.form (-1 / Λ) m.2)) ++
    ts.flatMap (fun p => stageTestsOf i p.1 p.2) ++
    Lin.eqs ([(Core.Var.re (FromALS.uIdx i K 0), μ * rc σ),
      (Core.Var.re (FromALS.uIdx i K 1), μ * rs σ),
      (Core.Var.re (FromALS.xIdx i), -1), (Core.Var.re (FromALS.yIdx i), -ec σ)], 0) ++
    Lin.eqs ([(Core.Var.re (FromALS.uIdx i K 0), -(μ * rs σ)),
      (Core.Var.re (FromALS.uIdx i K 1), μ * rc σ), (Core.Var.re (FromALS.yIdx i), -es σ)], 0) ++
    [([(Core.Var.re (FromALS.xIdx i), -1)], 0), ([(Core.Var.re (FromALS.yIdx i), -1)], 0)]

theorem mapTestsOf_eq (Λ μ σ : ℚ) (m : ALS.Form × ALS.Form) (i : ℕ) :
    mapTestsOf (Λ, μ, σ, stages σ, tqs (stages σ)) m i = FromALS.mapTests Λ μ i m σ := by
  dsimp only [mapTestsOf, FromALS.mapTests, tqs]
  rw [List.flatMap_map]
  rfl

lemma mapTestsOfTM :
    PolyTM (encProd encMapEnv (encCat (encProd ALS.encForm ALS.encForm) encNat)) (encList encLin)
      (fun p => mapTestsOf p.1 p.2.1 p.2.2) := by
  let e := encProd encMapEnv (encCat (encProd ALS.encForm ALS.encForm) encNat)
  have hEnv : PolyTM e encMapEnv Prod.fst := PolyTM.fst
  have hP2 : PolyTM e (encCat (encProd ALS.encForm ALS.encForm) encNat) Prod.snd := PolyTM.snd
  have hΛ := fstT hEnv
  have hμ := fstT (sndT hEnv)
  have hσ := fstT (sndT (sndT hEnv))
  have hK := fstT (sndT (sndT (sndT hEnv)))
  have hts := sndT (sndT (sndT (sndT hEnv)))
  have hm := fstCatT splitALSFormPair hP2
  have hi := sndCatT splitALSFormPair hP2
  have hinvΛ := rdivT (cT (-1 : ℚ)) hΛ
  have hu00 := reT (compT (pairT hi (pairT (cT 0) (cT 0))) uIdxTM)
  have hu01 := reT (compT (pairT hi (pairT (cT 0) (cT 1))) uIdxTM)
  have huK0 := reT (compT (pairT hi (pairT hK (cT 0))) uIdxTM)
  have huK1 := reT (compT (pairT hi (pairT hK (cT 1))) uIdxTM)
  have hxi := reT (compT hi xIdxTM)
  have hyi := reT (compT hi yIdxTM)
  have hp1 := compT
    (PolyTM.comp₂ (pairT (consT (pairT hu00 (cT 1)) (cT [])) (cT 0))
      (PolyTM.comp₂ hinvΛ (fstT hm) formTM) linAddTM) linEqsTM
  have hp2 := compT
    (PolyTM.comp₂ (pairT (consT (pairT hu01 (cT 1)) (cT [])) (cT 0))
      (PolyTM.comp₂ hinvΛ (sndT hm) formTM) linAddTM) linEqsTM
  have hp3 := flatMapT splitNatRat (fun i (q : ℕ × ℚ) => stageTestsOf i q.1 q.2) hi hts stageTestsOfTM
  have hμc := rmulT hμ (compT hσ rcTM)
  have hμs := rmulT hμ (compT hσ rsTM)
  have hp4 := compT
    (pairT
      (consT (pairT huK0 hμc)
        (consT (pairT huK1 hμs)
          (consT (pairT hxi (cT (-1)))
            (consT (pairT hyi (rnegT (compT hσ ecTM))) (cT [])))))
      (cT 0)) linEqsTM
  have hp5 := compT
    (pairT
      (consT (pairT huK0 (rnegT hμs))
        (consT (pairT huK1 hμc)
          (consT (pairT hyi (rnegT (compT hσ esTM))) (cT []))))
      (cT 0)) linEqsTM
  have hp6 : PolyTM e (encList encLin)
      (fun p => [([(Core.Var.re (FromALS.xIdx p.2.2), -1)], 0),
                 ([(Core.Var.re (FromALS.yIdx p.2.2), -1)], 0)]) :=
    consT (pairT (consT (pairT hxi (cT (-1))) (cT [])) (cT 0))
      (consT (pairT (consT (pairT hyi (cT (-1))) (cT [])) (cT 0)) (cT []))
  exact PolyTM.of_eq (fun _ => rfl)
    (appT (appT (appT (appT (appT hp1 hp2) hp3) hp4) hp5) hp6)

theorem mapList_len_le_code (I : ALS.Instance) : I.2.2.1.length ≤ (ALS.code I).length := by
  unfold ALS.code
  rw [encProd_length, encProd_length, encProd_length]
  have := encList_length_ge (encProd ALS.encForm ALS.encForm) I.2.2.1
  omega

theorem gen_replicate_eq (I : ALS.Instance) (q : ℕ) :
    let σ := (1 / 2 : ℚ) ^ q
    let σs := List.replicate (I.2.2.1.length + 1) σ
    let Λ := FromALS.scale I
    let κ := FromALS.kap σ
    let μ := κ / (4 * I.2.2.1.length + 4)
    let K := 3 * (q + 3)
    FromALS.gen I σs =
      ((I.1.flatMap fun f => Lin.eqs (FromALS.form 1 f)) ++ I.2.1.map (FromALS.form 1) ++
          I.2.2.1.zipIdx.flatMap (fun p => mapTestsOf (Λ, μ, σ, K, tqs K) p.1 p.2) ++
          FromALS.balance I.2.2.1.length κ μ,
        (FromALS.wIdx, FromALS.wIdx, σ) ::
          (List.range I.2.2.1.length).map (fun i => (FromALS.xIdx i, FromALS.yIdx i, σ)),
        μ * I.2.2.2 / Λ - 2 * I.2.2.1.length * μ) := by
  intro σ σs Λ κ μ K
  have hsig0 : FromALS.sig0 σs = σ := by
    simp [σs, FromALS.sig0, List.replicate_succ]
  have hmu : FromALS.mu I σs = μ := by
    simp [FromALS.mu, hsig0, μ, κ]
  have hsigAt : ∀ i < I.2.2.1.length, FromALS.sigAt σs i = σ := by
    intro i hi
    simp only [σs, FromALS.sigAt, List.replicate_succ, List.tail_cons]
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  have hK : stages σ = K := stages_half_pow q
  unfold FromALS.gen
  rw [hsig0, hmu]
  apply Prod.ext
  · dsimp only
    congr 2
    have hmap : (List.range I.2.2.1.length).flatMap
        (fun i => FromALS.mapTests Λ μ i (FromALS.mapAt I i) (FromALS.sigAt σs i)) =
        (List.range I.2.2.1.length).flatMap
          (fun i => FromALS.mapTests Λ μ i (I.2.2.1.getD i (([], [], 0), ([], [], 0))) σ) := by
      apply List.flatMap_congr
      intro i hi
      rw [hsigAt i (List.mem_range.1 hi)]; rfl
    have hzip := flatMap_range_getD I.2.2.1 (([], [], 0), ([], [], 0))
      (fun i m => FromALS.mapTests Λ μ i m σ)
    rw [hmap, hzip]
    apply List.flatMap_congr
    intro p _
    rw [← hK, mapTestsOf_eq]
  · apply Prod.ext
    · dsimp only
      congr 1
      apply List.map_congr_left
      intro i hi
      rw [hsigAt i (List.mem_range.1 hi)]
    · rfl

lemma genRepTM (c0 c1 : ℕ) :
    PolyTM ALS.code encGen
      (fun I =>
        let q := c0 * alsSz I + c1
        FromALS.gen I (List.replicate (I.2.2.1.length + 1) ((1 / 2 : ℚ) ^ q))) := by
  have hq : PolyTM ALS.code encNat (fun I => c0 * alsSz I + c1) :=
    addT (mulT (cT c0) alsSzTM) (cT c1)
  have hqB : ∀ I : ALS.Instance,
      c0 * alsSz I + c1 ≤ (Polynomial.C c0 * Polynomial.X + Polynomial.C c1).eval (ALS.code I).length := by
    intro I
    have := alsSz_le_code I
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left c0 this) c1
  have hpow2 : PolyTM ALS.code encNat (fun I => 2 ^ (c0 * alsSz I + c1)) :=
    powConstTM 2 hq (Polynomial.C c0 * Polynomial.X + Polynomial.C c1) hqB
  have hσ : PolyTM ALS.code encRat (fun I => (1 / 2 : ℚ) ^ (c0 * alsSz I + c1)) :=
    PolyTM.of_eq (fun I => by simp [one_div, inv_pow]) (rdivT (cT 1) (castT hpow2))
  have hK : PolyTM ALS.code encNat (fun I => 3 * ((c0 * alsSz I + c1) + 3)) :=
    mulT (cT 3) (addT hq (cT 3))
  have hKB : ∀ I : ALS.Instance,
      3 * ((c0 * alsSz I + c1) + 3) ≤
        (Polynomial.C (3 * c0) * Polynomial.X + Polynomial.C (3 * c1 + 9)).eval (ALS.code I).length := by
    intro I
    have := hqB I
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at this ⊢
    have hmul : (3 * c0) * (ALS.code I).length = 3 * (c0 * (ALS.code I).length) := by ring
    omega
  have hts : PolyTM ALS.code (encList (encProd encNat encRat))
      (fun I => tqs (3 * ((c0 * alsSz I + c1) + 3))) :=
    tqsTM hK _ hKB
  have hΛ : PolyTM ALS.code encRat FromALS.scale := scaleTM
  have hmaps : PolyTM ALS.code (encList (encProd ALS.encForm ALS.encForm)) (fun I => I.2.2.1) :=
    fstT (sndT PolyTM.snd)
  have hh : PolyTM ALS.code encNat (fun I => I.2.2.1.length) := lenT splitALSFormPair hmaps
  have hrh : PolyTM ALS.code (encList encNat) (fun I => List.range I.2.2.1.length) :=
    PolyTM.listRange hh Polynomial.X (fun I => by simpa using mapList_len_le_code I)
  have hκ : PolyTM ALS.code encRat (fun I => FromALS.kap ((1 / 2 : ℚ) ^ (c0 * alsSz I + c1))) :=
    compT hσ kapTM
  have hμ : PolyTM ALS.code encRat
      (fun I => FromALS.kap ((1 / 2 : ℚ) ^ (c0 * alsSz I + c1)) / (4 * I.2.2.1.length + 4)) :=
    rdivT hκ (raddT (rmulT (cT 4) (castT hh)) (cT 4))
  have hf1' := PolyTM.comp₂ (cT (eg := ALS.encForm) (ea := encRat) (1 : ℚ)) (PolyTM.id ALS.encForm) formTM
  have hf1 : PolyTM ALS.encForm encLin (FromALS.form 1) := PolyTM.of_eq (fun _ => rfl) hf1'
  have ht1 : PolyTM ALS.code (encList encLin)
      (fun I => I.1.flatMap fun f => Lin.eqs (FromALS.form 1 f)) :=
    flatMap0T splitALSForm (fun f => Lin.eqs (FromALS.form 1 f)) PolyTM.fst (compT hf1 linEqsTM)
  have ht2 : PolyTM ALS.code (encList encLin) (fun I => I.2.1.map (FromALS.form 1)) :=
    map0T splitALSForm (FromALS.form 1) (fstT PolyTM.snd) hf1
  have hEnv := pairT hΛ (pairT hμ (pairT hσ (pairT hK hts)))
  have ht3 : PolyTM ALS.code (encList encLin)
      (fun I =>
        let q := c0 * alsSz I + c1
        let σ := (1 / 2 : ℚ) ^ q
        let Λ := FromALS.scale I
        let κ := FromALS.kap σ
        let μ := κ / (4 * I.2.2.1.length + 4)
        let K := 3 * (q + 3)
        I.2.2.1.zipIdx.flatMap (fun p => mapTestsOf (Λ, μ, σ, K, tqs K) p.1 p.2)) :=
    flatMapT (splitALSFormPair.append splitEncNat)
      (fun (env : MapEnv) (p : (ALS.Form × ALS.Form) × ℕ) => mapTestsOf env p.1 p.2)
      hEnv (zipIdxT splitALSFormPair hmaps) mapTestsOfTM
  have hxy : PolyTM ALS.code (encList encLinTerm) (fun I => FromALS.xyTerms I.2.2.1.length) :=
    PolyTM.of_eq (fun _ => rfl)
      (flatMap0T splitEncNat
        (fun (i : ℕ) => [(Core.Var.re (FromALS.xIdx i), (1 : ℚ)), (Core.Var.re (FromALS.yIdx i), 1)])
        hrh
        (consT (pairT (reT xIdxTM) (cT 1)) (consT (pairT (reT yIdxTM) (cT 1)) (cT []))))
  have ht4 : PolyTM ALS.code (encList encLin)
      (fun I =>
        let σ := (1 / 2 : ℚ) ^ (c0 * alsSz I + c1)
        let κ := FromALS.kap σ
        let μ := κ / (4 * I.2.2.1.length + 4)
        FromALS.balance I.2.2.1.length κ μ) :=
    PolyTM.of_eq (fun _ => rfl)
      (appT
        (compT
          (pairT (consT (pairT (cT (Core.Var.re FromALS.wIdx)) hκ) hxy)
            (rnegT (rmulT (rmulT (cT 2) (castT hh)) hμ)))
          linEqsTM)
        (cT [([(Core.Var.re FromALS.wIdx, -1)], 0)]))
  have houts : PolyTM ALS.code (encList encCoreOut)
      (fun I =>
        let σ := (1 / 2 : ℚ) ^ (c0 * alsSz I + c1)
        (FromALS.wIdx, FromALS.wIdx, σ) ::
          (List.range I.2.2.1.length).map (fun i => (FromALS.xIdx i, FromALS.yIdx i, σ))) :=
    consT (pairT (cT FromALS.wIdx) (pairT (cT FromALS.wIdx) hσ))
      (mapT splitEncNat (fun (σ : ℚ) (i : ℕ) => (FromALS.xIdx i, FromALS.yIdx i, σ)) hσ hrh
        (pairT (compT PolyTM.snd xIdxTM) (pairT (compT PolyTM.snd yIdxTM) PolyTM.fst)))
  have hthr : PolyTM ALS.code encRat
      (fun I =>
        let σ := (1 / 2 : ℚ) ^ (c0 * alsSz I + c1)
        let Λ := FromALS.scale I
        let κ := FromALS.kap σ
        let μ := κ / (4 * I.2.2.1.length + 4)
        μ * I.2.2.2 / Λ - 2 * I.2.2.1.length * μ) :=
    rsubT (rdivT (rmulT hμ (ratOfIntT (sndT (sndT PolyTM.snd)))) hΛ)
      (rmulT (rmulT (cT 2) (castT hh)) hμ)
  exact PolyTM.of_eq (fun I => (gen_replicate_eq I (c0 * alsSz I + c1)).symm)
    (pairT (appT (appT (appT ht1 ht2) ht3) ht4) (pairT houts hthr))

/-! ## Main theorem -/

theorem toCore_tm (c0 c1 : ℕ) :
    PolyTM ALS.code (encProd encNat encCore)
      (fun I =>
        let q := c0 * alsSz I + c1
        (q, Core.toCore I (List.replicate (I.2.2.1.length + 1) ((1 / 2 : ℚ) ^ q)))) :=
  PolyTM.of_eq (fun _ => rfl)
    (pairT (addT (mulT (cT c0) alsSzTM) (cT c1)) (compT (genRepTM c0 c1) nfTM))

end Hull.Per.TM
