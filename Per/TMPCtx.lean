import Per.TMPCtxDef

/-!
# Polynomial-time Turing machine for `pctxOf`

This file proves `Hull.Per.TM.pctxOf_tm`, showing that the perimeter reduction context
`pctxOf (CoreSize.coreOf I) (CoreSize.qOf I)` is computable in polynomial time from `ALS.code I`.

The construction proceeds in five layers:
1. Generic combinators for integers, rationals, list filtering/slicing, `List.dedup` (via a
   reverse `foldl`), and `sortNR` (insertion-style `foldl` matching `List.mergeSort` on nodup
   signal lists).
2. `Core.Expand` machines on `encCore` (`termVars`, `bitList`, `sigVars`, `nT`, `nO`, `nB`, `nS`,
   `wt`, `sz`, `kOf`, and `fixedRawSort` matching `(fixedRows C).map Sys.rowRaw` under `Core.WF`).
3. `Sys` test and cut tables (`halvAll`, `ordRaw`, `tests`, `cuts`) directly into `GTestP`/`GCutP`.
4. Integer-pair recurrence for `cutT ((1/2)^q) j` (`u_{j+1} = Q u_j + v_j`, `v_{j+1} = Q v_j - u_j`
   with `Q = 2^q`), whose coordinates stay within `(Q + 1)^j ≤ 2^((q + 1) j)`.
5. Closed-form `xq`/`xC`, `ratSumTM`-based `tInL` and `gCL`, and the roof scalars `gPost`, `J`,
   `wF`, `h0`, `xb`, `hb`, assembled on `ALS.code`.
-/

namespace Hull.Per.TM

open ConnLean Hull.Cham.TM Hull.Core Hull.Core.Expand Hull.Per Hull.Per.Param

/-! ## Section 1: Additional encodings, combinators, `dedupNat`, and `sortNR` -/

abbrev encRaw : Sys.Raw → List Bool := encProd (encList (encProd encNat encRat)) encRat

lemma splitRaw : HasPolySplitter encRaw := HasPolySplitter.prod splitEncRat

section ExtraComb

variable {γ α β : Type} {eg : γ → List Bool} {ea : α → List Bool} {eb : β → List Bool}

lemma intAddT {f g : γ → ℤ} (hf : PolyTM eg encInt f) (hg : PolyTM eg encInt g) :
    PolyTM eg encInt (fun x => f x + g x) := PolyTM.comp₂ hf hg PolyTM.intAdd

lemma intSubT {f g : γ → ℤ} (hf : PolyTM eg encInt f) (hg : PolyTM eg encInt g) :
    PolyTM eg encInt (fun x => f x - g x) := PolyTM.comp₂ hf hg PolyTM.intSub

lemma ratBeqT {f g : γ → ℚ} (hf : PolyTM eg encRat f) (hg : PolyTM eg encRat g) :
    PolyTM eg encBool (fun x => f x == g x) := PolyTM.comp₂ hf hg PolyTM.ratBeq

lemma beqBoolT {f g : γ → Bool} (hf : PolyTM eg encBool f) (hg : PolyTM eg encBool g) :
    PolyTM eg encBool (fun x => f x == g x) := PolyTM.comp₂ hf hg PolyTM.beqBool

lemma isEmptyT {l : γ → List α} (hl : PolyTM eg (encList ea) l) :
    PolyTM eg encBool (fun x => (l x).isEmpty) :=
  compT hl (PolyTM.listIsEmpty ea)

lemma headDT (hA : HasPolySplitter ea) (d : α) {l : γ → List α} (hl : PolyTM eg (encList ea) l) :
    PolyTM eg ea (fun x => (l x).headD d) :=
  compT hl (PolyTM.listHeadD hA d)

lemma takeT (hA : HasPolySplitter ea) {l : γ → List α} {n : γ → ℕ}
    (hl : PolyTM eg (encList ea) l) (hn : PolyTM eg encNat n) :
    PolyTM eg (encList ea) (fun x => (l x).take (n x)) :=
  PolyTM.comp₂ hl hn (PolyTM.listTake hA)

lemma dropT (hA : HasPolySplitter ea) {l : γ → List α} {n : γ → ℕ}
    (hl : PolyTM eg (encList ea) l) (hn : PolyTM eg encNat n) :
    PolyTM eg (encList ea) (fun x => (l x).drop (n x)) :=
  PolyTM.comp₂ hl hn (PolyTM.listDrop hA)

lemma filterT (hA : HasPolySplitter eb) {fa : γ → α} {fl : γ → List β}
    (pred : α → β → Bool) (hfa : PolyTM eg ea fa) (hfl : PolyTM eg (encList eb) fl)
    (hp : PolyTM (encProd ea eb) encBool (fun p => pred p.1 p.2)) :
    PolyTM eg (encList eb) (fun x => (fl x).filter (pred (fa x))) :=
  PolyTM.comp₂ hfa hfl (PolyTM.listFilter hA hp)

lemma halfPowTM {f : γ → ℕ} (hf : PolyTM eg encNat f)
    (P : Polynomial ℕ) (hP : ∀ x, f x ≤ P.eval (eg x).length) :
    PolyTM eg encRat (fun x => (1 / 2 : ℚ) ^ f x) :=
  PolyTM.of_eq (fun x => by simp [one_div, inv_pow])
    (rdivT (cT 1) (castT (powConstTM 2 hf P hP)))

lemma iteRatEqT {f g : γ → ℚ} (hf : PolyTM eg encRat f) (hg : PolyTM eg encRat g)
    {u w : γ → α} (hu : PolyTM eg ea u) (hw : PolyTM eg ea w) :
    PolyTM eg ea (fun x => if f x = g x then u x else w x) :=
  PolyTM.of_eq (fun x => by by_cases h : f x = g x <;> simp [h]) (iteT (ratBeqT hf hg) hu hw)

lemma iteLtT {f g : γ → ℕ} (hf : PolyTM eg encNat f) (hg : PolyTM eg encNat g)
    {u w : γ → α} (hu : PolyTM eg ea u) (hw : PolyTM eg ea w) :
    PolyTM eg ea (fun x => if f x < g x then u x else w x) :=
  PolyTM.of_eq (fun x => by by_cases h : f x < g x <;> simp [h]) (iteT (bltT hf hg) hu hw)

lemma iteLeT {f g : γ → ℕ} (hf : PolyTM eg encNat f) (hg : PolyTM eg encNat g)
    {u w : γ → α} (hu : PolyTM eg ea u) (hw : PolyTM eg ea w) :
    PolyTM eg ea (fun x => if f x ≤ g x then u x else w x) :=
  PolyTM.of_eq (fun x => by by_cases h : f x ≤ g x <;> simp [h]) (iteT (bleT hf hg) hu hw)

end ExtraComb

lemma varBeqTM : PolyTM (encProd encCoreVar encCoreVar) encBool (fun p => p.1 == p.2) := by
  let e := encProd encCoreVar encCoreVar
  have h1 : PolyTM e encCoreVar Prod.fst := PolyTM.fst
  have h2 : PolyTM e encCoreVar Prod.snd := PolyTM.snd
  refine PolyTM.of_eq (fun p => ?_)
    (andT (beqBoolT (compT h1 varIsBitTM) (compT h2 varIsBitTM))
      (beqT (compT h1 varIdxTM) (compT h2 varIdxTM)))
  rcases p with ⟨a | a, b | b⟩ <;> simp

/-! ### `List.dedup` on `List ℕ` -/

def dedupStep (acc : List ℕ) (x : ℕ) : List ℕ :=
  if (acc.filter fun y => y == x).isEmpty then x :: acc else acc

private theorem isEmpty_filter_beq_iff (acc : List ℕ) (x : ℕ) :
    (acc.filter fun y => y == x).isEmpty = true ↔ x ∉ acc := by
  rw [List.isEmpty_iff, List.filter_eq_nil_iff]
  constructor
  · intro h hx
    exact h x hx (by simp)
  · intro h y hy heq
    have : y = x := by simpa using heq
    exact h (this ▸ hy)

private theorem dedupStep_eq (acc : List ℕ) (x : ℕ) :
    dedupStep acc x = if x ∈ acc then acc else x :: acc := by
  unfold dedupStep
  by_cases hx : x ∈ acc
  · have hne : (acc.filter fun y => y == x).isEmpty = false := by
      cases h : (acc.filter fun y => y == x).isEmpty with
      | true => exact False.elim ((isEmpty_filter_beq_iff acc x).1 h hx)
      | false => rfl
    simp [hx, hne]
  · have he : (acc.filter fun y => y == x).isEmpty = true :=
      (isEmpty_filter_beq_iff acc x).2 hx
    simp [hx, he]

theorem reverse_foldl_dedupStep (l : List ℕ) :
    l.reverse.foldl dedupStep [] = l.dedup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.reverse_cons, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, dedupStep_eq]
    by_cases ha : a ∈ t
    · have ha' : a ∈ t.dedup := List.mem_dedup.2 ha
      simp [ha', List.dedup_cons_of_mem' ha']
    · have ha' : a ∉ t.dedup := fun h => ha (List.mem_dedup.1 h)
      simp [ha', List.dedup_cons_of_notMem ha]

private theorem encList_dedupStep_le (acc : List ℕ) (x : ℕ) :
    (encList encNat (dedupStep acc x)).length ≤ 1 + (encNat x).length + (encList encNat acc).length := by
  unfold dedupStep
  split_ifs
  · simp only [encList, List.length_cons, List.length_append]; omega
  · omega

private theorem encList_foldl_dedupStep_le (xs acc : List ℕ) :
    (encList encNat (xs.foldl dedupStep acc)).length ≤
      (encList encNat acc).length + (encList encNat xs).length := by
  induction xs generalizing acc with
  | nil => simp [encList]
  | cons b t ih =>
    simp only [List.foldl_cons]
    have h1 := ih (dedupStep acc b)
    have h2 := encList_dedupStep_le acc b
    simp only [encList, List.length_cons, List.length_append]
    omega

lemma dedupNatTM : PolyTM (encList encNat) (encList encNat) List.dedup := by
  let eS := encProd encNat (encProd (encList encNat) encNat)
  have hacc : PolyTM eS (encList encNat) (fun p : ℕ × List ℕ × ℕ => p.2.1) := fstT PolyTM.snd
  have hx : PolyTM eS encNat (fun p : ℕ × List ℕ × ℕ => p.2.2) := sndT PolyTM.snd
  have hfilt : PolyTM eS (encList encNat) (fun p => p.2.1.filter fun y => y == p.2.2) :=
    filterT splitEncNat (fun (x y : ℕ) => y == x) hx hacc (beqT PolyTM.snd PolyTM.fst)
  have hstep : PolyTM eS (encList encNat) (fun p => dedupStep p.2.1 p.2.2) :=
    PolyTM.of_eq (fun _ => rfl) (iteT (isEmptyT hfilt) (consT hx hacc) hacc)
  have hfold := PolyTM.listFoldl splitEncNat hstep (Polynomial.C 2 * Polynomial.X)
    (fun _ s₀ l k _ => by
      have h1 := encList_foldl_dedupStep_le (l.take k) s₀
      have h2 := encList_length_take_le encNat l k
      change (encList encNat ((l.take k).foldl dedupStep s₀)).length ≤ _
      rw [encProd_length, encProd_length]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have hin : PolyTM (encList encNat) (encProd encNat (encProd (encList encNat) (encList encNat)))
      (fun l => (0, [], l.reverse)) :=
    pairT (cT 0) (pairT (cT []) (PolyTM.listReverse splitEncNat))
  exact PolyTM.of_eq (fun l => by simpa using reverse_foldl_dedupStep l) (compT hin hfold)

/-! ### `sortNR` matching `List.mergeSort` on nodup signal lists -/

def insNR (acc : List (ℕ × ℚ)) (x : ℕ × ℚ) : List (ℕ × ℚ) :=
  acc.filter (fun y => decide (y.1 < x.1)) ++ [x] ++ acc.filter (fun y => decide (x.1 ≤ y.1))

def sortNR (l : List (ℕ × ℚ)) : List (ℕ × ℚ) := l.foldl insNR []

private theorem perm_filter_split {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p ++ l.filter (fun x => !p x)).Perm l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    cases hp : p a
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      exact (List.perm_middle.trans (ih.cons a))
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      exact ih.cons a

private theorem insNR_perm (acc : List (ℕ × ℚ)) (x : ℕ × ℚ) : (insNR acc x).Perm (x :: acc) := by
  unfold insNR
  have hpred : (fun y : ℕ × ℚ => decide (x.1 ≤ y.1)) = (fun y : ℕ × ℚ => !decide (y.1 < x.1)) := by
    funext y
    by_cases h : y.1 < x.1
    · simp [h, show ¬ x.1 ≤ y.1 by omega]
    · simp [h, show x.1 ≤ y.1 by omega]
  rw [hpred, List.append_assoc, List.singleton_append]
  exact List.perm_middle.trans ((perm_filter_split acc (fun y => decide (y.1 < x.1))).cons x)

private theorem foldl_insNR_perm (xs acc : List (ℕ × ℚ)) :
    (xs.foldl insNR acc).Perm (xs ++ acc) := by
  induction xs generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.cons_append]
    exact (ih (insNR acc a)).trans
      (((List.Perm.append_left t (insNR_perm acc a)).trans List.perm_middle))

theorem sortNR_perm (l : List (ℕ × ℚ)) : (sortNR l).Perm l := by
  simpa [sortNR] using foldl_insNR_perm l []

private theorem insNR_sorted {acc : List (ℕ × ℚ)}
    (h : acc.Pairwise (fun a b => a.1 ≤ b.1)) (x : ℕ × ℚ) :
    (insNR acc x).Pairwise (fun a b => a.1 ≤ b.1) := by
  unfold insNR
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨⟨h.filter _, List.pairwise_singleton _ _, ?_⟩, h.filter _, ?_⟩
  · intro a ha b hb
    simp only [List.mem_filter, decide_eq_true_eq] at ha
    simp only [List.mem_singleton] at hb
    subst hb; omega
  · intro a ha b hb
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, List.mem_singleton] at ha hb
    rcases ha with ⟨_, ha⟩ | rfl <;> omega

private theorem foldl_insNR_sorted (xs : List (ℕ × ℚ)) {acc : List (ℕ × ℚ)}
    (h : acc.Pairwise (fun a b => a.1 ≤ b.1)) :
    (xs.foldl insNR acc).Pairwise (fun a b => a.1 ≤ b.1) := by
  induction xs generalizing acc with
  | nil => exact h
  | cons a t ih => exact ih (insNR_sorted h a)

theorem sortNR_sorted (l : List (ℕ × ℚ)) : (sortNR l).Pairwise (fun a b => a.1 ≤ b.1) :=
  foldl_insNR_sorted l List.Pairwise.nil

private theorem eq_of_perm_pairwise_lt {l₁ l₂ : List (ℕ × ℚ)}
    (hp : l₁.Perm l₂) (h₁ : l₁.Pairwise (fun a b => a.1 < b.1))
    (h₂ : l₂.Pairwise (fun a b => a.1 < b.1)) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hp.nil_eq
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exact False.elim (by simpa using hp.length_eq)
    | cons b t₂ =>
      rw [List.pairwise_cons] at h₁ h₂
      have ha : a ∈ b :: t₂ := hp.subset (by simp)
      have hb : b ∈ a :: t₁ := hp.symm.subset (by simp)
      simp only [List.mem_cons] at ha hb
      have hab : a = b := by
        rcases ha with rfl | ha
        · rfl
        · rcases hb with rfl | hb
          · rfl
          · have := h₁.1 b hb; have := h₂.1 a ha; omega
      subst hab
      exact congrArg (a :: ·) (ih ((List.perm_cons a).1 hp) h₁.2 h₂.2)

theorem sortNR_eq_mergeSort {l : List (ℕ × ℚ)} (hnd : (l.map Prod.fst).Nodup) :
    sortNR l = l.mergeSort (fun x y => decide (x.1 ≤ y.1)) := by
  have hp1 : (sortNR l).Perm l := sortNR_perm l
  have hp2 : (l.mergeSort (fun x y => decide (x.1 ≤ y.1))).Perm l :=
    List.mergeSort_perm l (fun x y => decide (x.1 ≤ y.1))
  have hs1 : (sortNR l).Pairwise (fun a b => a.1 ≤ b.1) := sortNR_sorted l
  have hs2 : (l.mergeSort (fun x y => decide (x.1 ≤ y.1))).Pairwise (fun a b => a.1 ≤ b.1) := by
    have h := List.pairwise_mergeSort (le := fun x y : ℕ × ℚ => decide (x.1 ≤ y.1))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) l
    exact h.imp fun hxy => by simpa using hxy
  have hnd1 : ((sortNR l).map Prod.fst).Nodup := (hp1.map Prod.fst).nodup_iff.2 hnd
  have hnd2 : ((l.mergeSort (fun x y => decide (x.1 ≤ y.1))).map Prod.fst).Nodup :=
    (hp2.map Prod.fst).nodup_iff.2 hnd
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hnd1 hnd2
  have hlt1 : (sortNR l).Pairwise (fun a b => a.1 < b.1) :=
    (hs1.and hnd1).imp fun ⟨hle, hne⟩ => by omega
  have hlt2 : (l.mergeSort (fun x y => decide (x.1 ≤ y.1))).Pairwise (fun a b => a.1 < b.1) :=
    (hs2.and hnd2).imp fun ⟨hle, hne⟩ => by omega
  exact eq_of_perm_pairwise_lt (hp1.trans hp2.symm) hlt1 hlt2

private theorem encList_length_perm {α : Type} (e : α → List Bool) {l₁ l₂ : List α}
    (h : l₁.Perm l₂) : (encList e l₁).length = (encList e l₂).length := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [encList, List.length_cons, List.length_append, ih]
  | swap a b l => simp only [encList, List.length_cons, List.length_append]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem encList_append_le {α : Type} (e : α → List Bool) (l₁ l₂ : List α) :
    (encList e (l₁ ++ l₂)).length ≤ (encList e l₁).length + (encList e l₂).length := by
  induction l₁ with
  | nil => simp [encList]
  | cons a t ih => simp only [List.cons_append, encList, List.length_cons, List.length_append]; omega

private theorem encList_foldl_insNR_le (xs acc : List (ℕ × ℚ)) :
    (encList (encProd encNat encRat) (xs.foldl insNR acc)).length ≤
      (encList (encProd encNat encRat) acc).length + (encList (encProd encNat encRat) xs).length := by
  have hp := foldl_insNR_perm xs acc
  rw [encList_length_perm _ hp]
  have := encList_append_le (encProd encNat encRat) xs acc
  omega

lemma sortNRTM :
    PolyTM (encList (encProd encNat encRat)) (encList (encProd encNat encRat)) sortNR := by
  let eS := encProd encNat (encProd (encList (encProd encNat encRat)) (encProd encNat encRat))
  have hacc : PolyTM eS (encList (encProd encNat encRat))
      (fun p : ℕ × List (ℕ × ℚ) × (ℕ × ℚ) => p.2.1) := fstT PolyTM.snd
  have hx : PolyTM eS (encProd encNat encRat)
      (fun p : ℕ × List (ℕ × ℚ) × (ℕ × ℚ) => p.2.2) := sndT PolyTM.snd
  have hlt := filterT splitNatRat (fun (x y : ℕ × ℚ) => decide (y.1 < x.1)) hx hacc
    (bltT (fstT PolyTM.snd) (fstT PolyTM.fst))
  have hge := filterT splitNatRat (fun (x y : ℕ × ℚ) => decide (x.1 ≤ y.1)) hx hacc
    (bleT (fstT PolyTM.fst) (fstT PolyTM.snd))
  have hstep : PolyTM eS (encList (encProd encNat encRat)) (fun p => insNR p.2.1 p.2.2) :=
    PolyTM.of_eq (fun _ => rfl) (appT (appT hlt (consT hx (cT []))) hge)
  have hfold := PolyTM.listFoldl splitNatRat hstep (Polynomial.C 2 * Polynomial.X)
    (fun _ s₀ l k _ => by
      have h1 := encList_foldl_insNR_le (l.take k) s₀
      have h2 := encList_length_take_le (encProd encNat encRat) l k
      change (encList (encProd encNat encRat) ((l.take k).foldl insNR s₀)).length ≤ _
      rw [encProd_length, encProd_length]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have hin : PolyTM (encList (encProd encNat encRat))
      (encProd encNat (encProd (encList (encProd encNat encRat)) (encList (encProd encNat encRat))))
      (fun l => (0, [], l)) :=
    pairT (cT 0) (pairT (cT []) (PolyTM.id _))
  have hcomp := compT hin hfold
  exact PolyTM.of_eq (fun _ => rfl) hcomp

/-! ## Section 2: `Core.Expand` machines on `encCore` -/

theorem tests_len_le_encCore (C : Core.Instance) : C.1.length ≤ (encCore C).length := by
  have h := list_len_le_encList (e := encCoreTest) C.1
  simp only [encCore, encProd_length] at h ⊢; omega

theorem nO_le_encCore (C : Core.Instance) : nO C ≤ (encCore C).length := by
  have h := list_len_le_encList (e := encCoreOut) C.2.1
  simp only [encCore, encProd_length, nO] at h ⊢; omega

theorem nT_le_encCore (C : Core.Instance) : nT C ≤ (encCore C).length := by
  have h1 : ∀ (Ts : List Core.Test),
      (Ts.map fun T => T.1.length).sum ≤ (encList encCoreTest Ts).length := by
    intro Ts
    induction Ts with
    | nil => simp
    | cons T Ts ih =>
      simp only [List.map_cons, List.sum_cons, encList, List.length_cons, List.length_append]
      have hhd : T.1.length ≤ (encCoreTest T).length := by
        simp only [encCoreTest, encProd_length]
        have := list_len_le_encList (e := encProd encCoreVar encInt) T.1
        omega
      omega
  rw [nT_eq]
  have h2 := h1 C.1
  simp only [encCore, encProd_length]; omega

theorem nB_le_encCore (C : Core.Instance) : nB C ≤ (encCore C).length :=
  (nB_le (C := C)).trans (nT_le_encCore C)

theorem nS_le_encCore (C : Core.Instance) : nS C ≤ 4 * (encCore C).length := by
  rw [nS_eq]
  have := nT_le_encCore C
  have := nO_le_encCore C
  have := nB_le_encCore C
  omega

lemma termVarsTM : PolyTM encCore (encList encCoreVar) termVars :=
  PolyTM.of_eq (fun _ => rfl)
    (flatMap0T splitCoreTest (fun T : Core.Test => T.1.map Prod.fst) PolyTM.fst
      (map0T splitTestTerm Prod.fst PolyTM.fst PolyTM.fst))

lemma outVarsTM : PolyTM encCore (encList encCoreVar) outVars :=
  PolyTM.of_eq (fun _ => rfl)
    (flatMap0T splitCoreOut (fun o : Core.Out => [Core.Var.re o.1, Core.Var.re o.2.1])
      (fstT PolyTM.snd)
      (consT (reT PolyTM.fst) (consT (reT (fstT PolyTM.snd)) (cT []))))

private theorem filterMap_bitOf_eq (l : List Core.Var) :
    l.filterMap bitOf = l.flatMap fun v => match v with | .re _ => [] | .bit j => [j] := by
  induction l with
  | nil => rfl
  | cons v t ih =>
    simp only [List.filterMap_cons, List.flatMap_cons, ih]
    cases v <;> rfl

lemma bitListTM : PolyTM encCore (encList encNat) bitList := by
  have hfm : PolyTM encCore (encList encNat) (fun C => (termVars C).filterMap bitOf) :=
    PolyTM.of_eq (fun C => (filterMap_bitOf_eq (termVars C)).symm)
      (flatMap0T splitCoreVar (fun v : Core.Var => match v with | .re _ => [] | .bit j => [j])
        termVarsTM
        (PolyTM.of_eq (fun v => by cases v <;> rfl)
          (iteT varIsBitTM (consT varIdxTM (cT [])) (cT []))))
  have hd := compT hfm dedupNatTM
  exact PolyTM.of_eq (fun _ => rfl) hd

lemma sigVarsTM : PolyTM encCore (encList encCoreVar) sigVars :=
  PolyTM.of_eq (fun _ => rfl)
    (appT termVarsTM (appT outVarsTM (map0T splitEncNat Core.Var.bit bitListTM bitTM)))

lemma nTTM : PolyTM encCore encNat nT := lenT splitCoreVar termVarsTM
lemma nOTM : PolyTM encCore encNat nO := lenT splitCoreOut (fstT PolyTM.snd)
lemma nBTM : PolyTM encCore encNat nB := lenT splitEncNat bitListTM
lemma nSTM : PolyTM encCore encNat nS := lenT splitCoreVar sigVarsTM
lemma bBaseTM : PolyTM encCore encNat bBase := addT nTTM (mulT (cT 2) nOTM)

lemma testWtTM : PolyTM encCoreTest encNat testWt :=
  PolyTM.of_eq (fun _ => rfl)
    (addT (nsumT (map0T splitTestTerm (fun w : Core.Var × ℤ => w.2.natAbs) PolyTM.fst
      (intNatAbsT PolyTM.snd))) (intNatAbsT PolyTM.snd))

lemma wtTM : PolyTM encCore encNat Expand.wt :=
  PolyTM.of_eq (fun _ => rfl) (nsumT (map0T splitCoreTest testWt PolyTM.fst testWtTM))

lemma szTM : PolyTM encCore encNat sz :=
  PolyTM.of_eq (fun _ => rfl)
    (addT (addT (addT (addT (lenT splitCoreTest PolyTM.fst) nTTM) nOTM) wtTM) (cT 1))

lemma kOfTM : PolyTM encCore encNat kOf := by
  have hs3 : PolyTM encCore encNat (fun C => (sz C) ^ 3) :=
    PolyTM.of_eq (fun C => by ring) (mulT (mulT szTM szTM) szTM)
  exact PolyTM.of_eq (fun C => by unfold kOf; ring) (addT (mulT (cT 20000) hs3) (cT 2000))

/-! ### `fixedRawSort` computing `(fixedRows C).map Sys.rowRaw` -/

def fixedRawSort (C : Core.Instance) : List Sys.Raw :=
  (fixedRows C).map fun r => (sortNR r.coef, r.cst)

theorem fixedRawSort_eq {C : Core.Instance} (hC : Core.WF C) :
    fixedRawSort C = (fixedRows C).map Sys.rowRaw := by
  unfold fixedRawSort
  apply List.map_congr_left
  intro r hr
  have hnd : (r.coef.map Prod.fst).Nodup := by
    have h1 := (rows_terms hC (fun _ => false) (Sys.fixedRows_sub C hr)).2
    have h2 : r.coef.map Prod.fst = r.sigs := by simp [Row.coef, Row.sigs, Function.comp_def]
    rw [h2]; exact h1
  unfold Sys.rowRaw
  rw [sortNR_eq_mergeSort hnd]

private theorem copyTerms_eq_zipIdx_aux (ws : List (Core.Var × ℤ)) (o k : ℕ) :
    copyTerms ws (o + k) = (ws.zipIdx k).map fun p => (o + p.2, p.1.2) := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    simp only [copyTerms, List.zipIdx_cons, List.map_cons, Nat.add_assoc]
    congr 1
    simpa [Nat.add_assoc] using ih (k + 1)

private theorem copyTerms_eq_zipIdx (ws : List (Core.Var × ℤ)) (o : ℕ) :
    copyTerms ws o = ws.zipIdx.map fun p => (o + p.2, p.1.2) := by
  simpa using copyTerms_eq_zipIdx_aux ws o 0

def useRawAt (Ts : List Core.Test) (t : ℕ) : Sys.Raw :=
  let T := Ts.getD t ([], 0)
  let o := ((Ts.take t).map fun U => U.1.length).sum
  (sortNR (T.1.zipIdx.map fun p => (o + p.2, (p.1.2 : ℚ) / 2)), (T.2 : ℚ) / 2)

private theorem useRaw_eq (C : Core.Instance) :
    (List.range C.1.length).map (useRawAt C.1) =
      (useRows C).map (fun r => (sortNR r.coef, r.cst)) := by
  apply List.ext_getElem?
  intro t
  rw [List.getElem?_map, List.getElem?_map, useRows_get]
  by_cases ht : t < C.1.length
  · rw [List.getElem?_range ht, List.getElem?_eq_getElem ht]
    simp only [Option.map_some, Option.some.injEq, useRawAt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem ht, Option.getD_some, Row.coef, Row.cst, Role.den, Nat.cast_ofNat]
    congr 1
    rw [copyTerms_eq_zipIdx, List.map_map]
    rfl
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    simp

lemma useRawTM : PolyTM encCore (encList encRaw)
    (fun C => (useRows C).map (fun r => (sortNR r.coef, r.cst))) := by
  have hTs : PolyTM encCore (encList encCoreTest) Prod.fst := PolyTM.fst
  have hR : PolyTM encCore (encList encNat) (fun C => List.range C.1.length) :=
    PolyTM.listRange (lenT splitCoreTest hTs) Polynomial.X (fun C => by simpa using tests_len_le_encCore C)
  let eStep := encProd (encList encCoreTest) encNat
  have hTsS : PolyTM eStep (encList encCoreTest) Prod.fst := PolyTM.fst
  have htS : PolyTM eStep encNat Prod.snd := PolyTM.snd
  have hT : PolyTM eStep encCoreTest (fun p => p.1.getD p.2 ([], 0)) :=
    getDT splitCoreTest ([], 0) hTsS htS
  have ho : PolyTM eStep encNat (fun p => ((p.1.take p.2).map fun U => U.1.length).sum) :=
    nsumT (map0T splitCoreTest (fun U : Core.Test => U.1.length)
      (takeT splitCoreTest hTsS htS) (lenT splitTestTerm PolyTM.fst))
  have splitTI : HasPolySplitter (encCat (encProd encCoreVar encInt) encNat) :=
    splitTestTerm.append splitEncNat
  have hcoef : PolyTM eStep (encList (encProd encNat encRat))
      (fun p => (p.1.getD p.2 ([], 0)).1.zipIdx.map fun q =>
        (((p.1.take p.2).map fun U => U.1.length).sum + q.2, (q.1.2 : ℚ) / 2)) :=
    mapT splitTI (fun (o : ℕ) (q : (Core.Var × ℤ) × ℕ) => (o + q.2, (q.1.2 : ℚ) / 2))
      ho (zipIdxT splitTestTerm (fstT hT))
      (pairT (addT PolyTM.fst (sndCatT splitTestTerm PolyTM.snd))
        (rdivT (ratOfIntT (sndT (fstCatT splitTestTerm PolyTM.snd))) (cT 2)))
  have hfn : PolyTM eStep encRaw (fun p => useRawAt p.1 p.2) :=
    PolyTM.of_eq (fun _ => rfl)
      (pairT (compT hcoef sortNRTM) (rdivT (ratOfIntT (sndT hT)) (cT 2)))
  exact PolyTM.of_eq (fun C => useRaw_eq C) (mapT splitEncNat useRawAt hTs hR hfn)

private theorem drop_range_eq_range' (n k : ℕ) :
    (List.range n).drop k = List.range' k (n - k) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_drop]
  by_cases h : k + i < n
  · rw [List.getElem?_range h, List.getElem?_range' (by omega)]; simp
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

private theorem find?_eq_head?_filter {α : Type} (l : List α) (p : α → Bool) :
    l.find? p = (l.filter p).head? := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.find?_cons, List.filter_cons]
    cases p a
    · exact ih
    · rfl

def chainRawAt (sv : List Core.Var) (rS : List ℕ) (a : ℕ) : List Sys.Raw :=
  let va := sv.getD a (.re 0)
  let cand := (rS.drop (a + 1)).filter fun b => sv.getD b (.re 0) == va
  if cand.isEmpty then []
  else
    let b := cand.headD 0
    [(sortNR [(b, 1), (a, -1)], 0), (sortNR [(a, 1), (b, -1)], 0)]

private theorem chainRawAt_eq (C : Core.Instance) (a : ℕ) :
    chainRawAt (sigVars C) (List.range (nS C)) a =
      (chainPair C a).map (fun r => (sortNR r.coef, r.cst)) := by
  dsimp only [chainRawAt, chainPair, next]
  have hdrop : (List.range (nS C)).drop (a + 1) = List.range' (a + 1) (nS C - (a + 1)) :=
    drop_range_eq_range' (nS C) (a + 1)
  have hpred : (fun b => (sigVars C).getD b (.re 0) == (sigVars C).getD a (.re 0)) =
      (fun b => decide (sig C b = sig C a)) := by
    funext b
    change (sig C b == sig C a) = decide (sig C b = sig C a)
    by_cases h : sig C b = sig C a
    · rw [h, beq_self_eq_true, decide_eq_true rfl]
    · rw [beq_false_of_ne h, decide_eq_false h]
  rw [hdrop, hpred, find?_eq_head?_filter]
  cases h : ((List.range' (a + 1) (nS C - (a + 1))).filter fun b => decide (sig C b = sig C a)) with
  | nil => simp
  | cons b t =>
    simp [Row.coef, Row.cst, Role.den]

lemma chainRawTM : PolyTM encCore (encList encRaw)
    (fun C => (chainRows C).map (fun r => (sortNR r.coef, r.cst))) := by
  have hrS : PolyTM encCore (encList encNat) (fun C => List.range (nS C)) :=
    PolyTM.listRange nSTM (Polynomial.C 4 * Polynomial.X) (fun C => by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      exact nS_le_encCore C)
  let eEnv := encProd (encList encCoreVar) (encList encNat)
  let eS := encProd eEnv encNat
  have hsv : PolyTM eS (encList encCoreVar) (fun p : (List Core.Var × List ℕ) × ℕ => p.1.1) :=
    fstT PolyTM.fst
  have hr : PolyTM eS (encList encNat) (fun p : (List Core.Var × List ℕ) × ℕ => p.1.2) :=
    sndT PolyTM.fst
  have ha : PolyTM eS encNat Prod.snd := PolyTM.snd
  have hva : PolyTM eS encCoreVar (fun p => p.1.1.getD p.2 (.re 0)) :=
    getDT splitCoreVar (.re 0) hsv ha
  have hcand : PolyTM eS (encList encNat)
      (fun p => (p.1.2.drop (p.2 + 1)).filter fun b => p.1.1.getD b (.re 0) == p.1.1.getD p.2 (.re 0)) :=
    filterT splitEncNat
      (fun (env : List Core.Var × Core.Var) (b : ℕ) => env.1.getD b (.re 0) == env.2)
      (pairT hsv hva) (dropT splitEncNat hr (addT ha (cT 1)))
      (PolyTM.comp₂ (getDT splitCoreVar (.re 0) (fstT PolyTM.fst) PolyTM.snd)
        (sndT PolyTM.fst) varBeqTM)
  have hb : PolyTM eS encNat (fun p =>
      ((p.1.2.drop (p.2 + 1)).filter fun b => p.1.1.getD b (.re 0) == p.1.1.getD p.2 (.re 0)).headD 0) :=
    headDT splitEncNat 0 hcand
  have hpair : PolyTM eS (encList encRaw) (fun p =>
      let b := ((p.1.2.drop (p.2 + 1)).filter fun b => p.1.1.getD b (.re 0) == p.1.1.getD p.2 (.re 0)).headD 0
      [(sortNR [(b, 1), (p.2, -1)], 0), (sortNR [(p.2, 1), (b, -1)], 0)]) :=
    consT
      (pairT (compT (consT (pairT hb (cT 1)) (consT (pairT ha (cT (-1))) (cT []))) sortNRTM) (cT 0))
      (consT
        (pairT (compT (consT (pairT ha (cT 1)) (consT (pairT hb (cT (-1))) (cT []))) sortNRTM) (cT 0))
        (cT []))
  have hfn : PolyTM eS (encList encRaw) (fun p => chainRawAt p.1.1 p.1.2 p.2) :=
    PolyTM.of_eq (fun _ => rfl) (iteT (isEmptyT hcand) (cT []) hpair)
  refine PolyTM.of_eq (fun C => ?_)
    (flatMapT splitEncNat (fun (env : List Core.Var × List ℕ) (a : ℕ) => chainRawAt env.1 env.2 a)
      (pairT sigVarsTM hrS) hrS hfn)
  dsimp only
  rw [chainRows, List.map_flatMap]
  apply List.flatMap_congr
  intro a _
  exact chainRawAt_eq C a

lemma boxRawTM : PolyTM encCore (encList encRaw)
    (fun C => (boxRows C).map (fun r => (sortNR r.coef, r.cst))) := by
  have hrS : PolyTM encCore (encList encNat) (fun C => List.range (nS C)) :=
    PolyTM.listRange nSTM (Polynomial.C 4 * Polynomial.X) (fun C => by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      exact nS_le_encCore C)
  have hstep : PolyTM encNat (encList encRaw)
      (fun a => [([(a, 1)], -1), ([(a, -1)], -1)]) :=
    consT (pairT (consT (pairT (PolyTM.id encNat) (cT 1)) (cT [])) (cT (-1)))
      (consT (pairT (consT (pairT (PolyTM.id encNat) (cT (-1))) (cT [])) (cT (-1))) (cT []))
  refine PolyTM.of_eq (fun C => ?_) (flatMap0T splitEncNat _ hrS hstep)
  rw [boxRows, List.map_flatMap]
  apply List.flatMap_congr
  intro a _
  simp [boxPair, Row.coef, Row.cst, Role.den, sortNR, insNR]

lemma fixedRawSortTM : PolyTM encCore (encList encRaw) fixedRawSort :=
  PolyTM.of_eq (fun C => by simp [fixedRawSort, fixedRows])
    (appT (appT useRawTM chainRawTM) boxRawTM)

/-! ## Section 3: `Sys` tests and cuts directly into `GTestP`/`GCutP` -/

def hbOf (nS k p : ℕ) : ℕ := nS + (2 * k + 1) * p
def hXOf (nT nS k p i : ℕ) : ℕ := if i = 0 then nT + 2 * p else hbOf nS k p + (i - 1)
def zSOf (nS k p : ℕ) : ℕ := hbOf nS k p + k
def hYOf (nT nS k p i : ℕ) : ℕ := if i = 0 then nT + 2 * p + 1 else hbOf nS k p + k + i

def halvAllOf (nT nS k : ℕ) (rO rK : List ℕ) : List Sys.Raw :=
  rO.flatMap fun p => rK.flatMap fun i =>
    Sys.halvRaw (hXOf nT nS k p i) (hXOf nT nS k p (i + 1)) ++
    Sys.halvRaw (hYOf nT nS k p i) (hYOf nT nS k p (i + 1))

theorem halvAllOf_eq (C : Core.Instance) (k : ℕ) :
    halvAllOf (nT C) (nS C) k (List.range (nO C)) (List.range k) = Sys.halvAll C k := rfl

lemma halvAllOfTM :
    PolyTM (encProd (encProd encNat (encProd encNat encNat)) (encProd (encList encNat) (encList encNat)))
      (encList encRaw)
      (fun p => halvAllOf p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  let e3 := encProd encNat (encProd encNat encNat)
  let e := encProd e3 (encProd (encList encNat) (encList encNat))
  let eO := encProd (encProd e3 (encList encNat)) encNat
  let eI := encProd (encProd e3 encNat) encNat
  have h3I : PolyTM eI e3 (fun q : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => q.1.1) := fstT PolyTM.fst
  have hnTI := fstT h3I
  have hnSI := fstT (sndT h3I)
  have hkI := sndT (sndT h3I)
  have hpI : PolyTM eI encNat (fun q : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => q.1.2) := sndT PolyTM.fst
  have hiI : PolyTM eI encNat Prod.snd := PolyTM.snd
  have hhb := addT hnSI (mulT (addT (mulT (cT 2) hkI) (cT 1)) hpI)
  have hx0 := addT hnTI (mulT (cT 2) hpI)
  have hy0 := addT hx0 (cT 1)
  have hXi := iteEq hiI 0 hx0 (addT hhb (subT hiI (cT 1)))
  have hXi1 := addT hhb hiI
  have hYi := iteEq hiI 0 hy0 (addT (addT hhb hkI) hiI)
  have hYi1 := addT (addT hhb hkI) (addT hiI (cT 1))
  have mkHalv : ∀ (s s' : ((ℕ × ℕ × ℕ) × ℕ) × ℕ → ℕ),
      PolyTM eI encNat s → PolyTM eI encNat s' →
      PolyTM eI (encList encRaw) (fun q => Sys.halvRaw (s q) (s' q)) := fun s s' hs hs' =>
    consT (pairT (consT (pairT hs (cT (-1))) (consT (pairT hs' (cT 2)) (cT []))) (cT 0))
      (consT (pairT (consT (pairT hs (cT 1)) (consT (pairT hs' (cT (-2))) (cT []))) (cT 0)) (cT []))
  have hInner : PolyTM eI (encList encRaw)
      (fun q => Sys.halvRaw (hXOf q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
          (hXOf q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 (q.2 + 1)) ++
        Sys.halvRaw (hYOf q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
          (hYOf q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 (q.2 + 1))) :=
    PolyTM.of_eq (fun q => by simp [hXOf, hYOf, hbOf])
      (appT (mkHalv _ _ hXi hXi1) (mkHalv _ _ hYi hYi1))
  have hOuter : PolyTM eO (encList encRaw)
      (fun q : ((ℕ × ℕ × ℕ) × List ℕ) × ℕ =>
        q.1.2.flatMap fun i =>
          Sys.halvRaw (hXOf q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2 i)
            (hXOf q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2 (i + 1)) ++
          Sys.halvRaw (hYOf q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2 i)
            (hYOf q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2 (i + 1))) :=
    flatMapT splitEncNat
      (fun (env : (ℕ × ℕ × ℕ) × ℕ) (i : ℕ) =>
        Sys.halvRaw (hXOf env.1.1 env.1.2.1 env.1.2.2 env.2 i)
          (hXOf env.1.1 env.1.2.1 env.1.2.2 env.2 (i + 1)) ++
        Sys.halvRaw (hYOf env.1.1 env.1.2.1 env.1.2.2 env.2 i)
          (hYOf env.1.1 env.1.2.1 env.1.2.2 env.2 (i + 1)))
      (pairT (fstT PolyTM.fst) PolyTM.snd) (sndT PolyTM.fst) hInner
  exact PolyTM.of_eq (fun _ => rfl)
    (flatMapT splitEncNat
      (fun (env : (ℕ × ℕ × ℕ) × List ℕ) (p : ℕ) =>
        env.2.flatMap fun i =>
          Sys.halvRaw (hXOf env.1.1 env.1.2.1 env.1.2.2 p i)
            (hXOf env.1.1 env.1.2.1 env.1.2.2 p (i + 1)) ++
          Sys.halvRaw (hYOf env.1.1 env.1.2.1 env.1.2.2 p i)
            (hYOf env.1.1 env.1.2.1 env.1.2.2 p (i + 1)))
      (pairT PolyTM.fst (sndT PolyTM.snd)) (fstT PolyTM.snd) hOuter)

def ordBaseOf (c : ℚ) : ℚ :=
  let κ := GSys.kap c
  if κ = 1 / 4 then 4 else if κ = 1 / 2 then 8 else if κ = 1 then 16 else 32

private theorem ordBaseOf_eq (c : ℚ) :
    ordBaseOf c = 4 * 2 ^ ((Sys.ecode (GSys.kap c) : Fin 4) : ℕ) := by
  dsimp only [ordBaseOf, Sys.ecode]
  by_cases h1 : GSys.kap c = 1 / 4
  · rw [if_pos h1, if_pos h1]; norm_num
  · by_cases h2 : GSys.kap c = 1 / 2
    · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]; norm_num
    · by_cases h3 : GSys.kap c = 1
      · rw [if_neg h1, if_neg h2, if_pos h3, if_neg h1, if_neg h2, if_pos h3]; norm_num
      · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h1, if_neg h2, if_neg h3]; norm_num

def ordTestP (n i : ℕ) (R : Sys.Raw) : GTestP :=
  let fac : ℚ := 1 + ((i + 1 : ℕ) : ℚ) / (2 * ((n : ℚ) + 1))
  (R.1.map fun t => (t.1, t.2, ordBaseOf t.2 * fac), R.2, 16 * fac)

theorem ordTestP_eq (n i : ℕ) (R : Sys.Raw) :
    ordTestP n i R = gtestP n (Sys.ordTest n i R) := by
  unfold ordTestP gtestP Sys.ordTest Sys.γo
  simp only [List.map_map, Function.comp_def, TCode.val, ordBaseOf_eq]

private theorem mapIdx_eq_zipIdx_map_aux {α β : Type} (l : List α) (f : ℕ → α → β) (k : ℕ) :
    l.mapIdx (fun i a => f (k + i) a) = (l.zipIdx k).map (fun p => f p.2 p.1) := by
  induction l generalizing k with
  | nil => rfl
  | cons a t ih =>
    simp only [List.mapIdx_cons, List.zipIdx_cons, List.map_cons, Nat.add_zero]
    congr 1
    simpa [Nat.add_assoc, Nat.add_comm 1] using ih (k + 1)

theorem mapIdx_eq_zipIdx_map {α β : Type} (l : List α) (f : ℕ → α → β) :
    l.mapIdx f = l.zipIdx.map (fun p => f p.2 p.1) := by
  simpa using mapIdx_eq_zipIdx_map_aux l f 0

lemma ordBaseOfTM : PolyTM encRat encRat ordBaseOf := by
  have hκ : PolyTM encRat encRat GSys.kap :=
    PolyTM.of_eq (fun c => by by_cases h : c < 0 <;> simp [GSys.kap, h])
      (iteT (rltT (PolyTM.id encRat) (cT 0))
        (rnegT (PolyTM.id encRat)) (rdivT (PolyTM.id encRat) (cT 2)))
  exact PolyTM.of_eq (fun _ => rfl)
    (iteRatEqT hκ (cT (1 / 4 : ℚ)) (cT 4)
      (iteRatEqT hκ (cT (1 / 2 : ℚ)) (cT 8)
        (iteRatEqT hκ (cT 1) (cT 16) (cT 32))))

lemma ordTestPTM : PolyTM (encProd encNat (encCat encRaw encNat)) encGTestP
    (fun p => ordTestP p.1 p.2.2 p.2.1) := by
  let e := encProd encNat (encCat encRaw encNat)
  have hn : PolyTM e encNat Prod.fst := PolyTM.fst
  have hR : PolyTM e encRaw (fun p : ℕ × (Sys.Raw × ℕ) => p.2.1) := fstCatT splitRaw PolyTM.snd
  have hi : PolyTM e encNat (fun p : ℕ × (Sys.Raw × ℕ) => p.2.2) := sndCatT splitRaw PolyTM.snd
  have hfac : PolyTM e encRat (fun p => 1 + ((p.2.2 + 1 : ℕ) : ℚ) / (2 * ((p.1 : ℚ) + 1))) :=
    raddT (cT 1) (rdivT (castT (addT hi (cT 1))) (rmulT (cT 2) (raddT (castT hn) (cT 1))))
  have hterms : PolyTM e (encList encGTermP)
      (fun p => p.2.1.1.map fun t =>
        (t.1, t.2, ordBaseOf t.2 * (1 + ((p.2.2 + 1 : ℕ) : ℚ) / (2 * ((p.1 : ℚ) + 1))))) :=
    mapT splitNatRat (fun (fac : ℚ) (t : ℕ × ℚ) => (t.1, t.2, ordBaseOf t.2 * fac))
      hfac (fstT hR)
      (pairT (fstT PolyTM.snd)
        (pairT (sndT PolyTM.snd) (rmulT (compT (sndT PolyTM.snd) ordBaseOfTM) PolyTM.fst)))
  exact PolyTM.of_eq (fun _ => rfl) (pairT hterms (pairT (sndT hR) (rmulT (cT 16) hfac)))

def bitTestP (bB b e : ℕ) : GTestP :=
  if e = 0 then ([(bB + b, -1, 16)], 0, 16) else ([(bB + b, 1, 8)], -1, 16)

theorem bitTestP_eq (C : Core.Instance) (n b e : ℕ) :
    bitTestP (bBase C) b e = gtestP n (Sys.bitT C b e) := by
  unfold bitTestP gtestP Sys.bitT
  split_ifs <;> simp [TCode.val] <;> norm_num

lemma bitTestPTM : PolyTM (encProd encNat encNat) encGTestP
    (fun p => bitTestP p.1 (p.2 / 2) (p.2 % 2)) := by
  let e := encProd encNat encNat
  have hbB : PolyTM e encNat Prod.fst := PolyTM.fst
  have hb : PolyTM e encNat (fun p : ℕ × ℕ => p.2 / 2) := divT PolyTM.snd (cT 2)
  have he : PolyTM e encNat (fun p : ℕ × ℕ => p.2 % 2) := modT PolyTM.snd (cT 2)
  have hs := addT hbB hb
  exact PolyTM.of_eq (fun _ => rfl)
    (iteEq he 0
      (pairT (consT (pairT hs (pairT (cT (-1)) (cT 16))) (cT [])) (pairT (cT 0) (cT 16)))
      (pairT (consT (pairT hs (pairT (cT 1) (cT 8))) (cT [])) (pairT (cT (-1)) (cT 16))))

def joinTestP (nT nS k n p e : ℕ) : GTestP :=
  let u := hXOf nT nS k p k
  let z := zSOf nS k p
  let v := hYOf nT nS k p k
  let cu := ccu n p
  let cv := ccv n p
  if e = 0 then
    ([(u, cu, 512 * cu), (z, 1, 512), (v, -cv, 1024 * cv)], 0, 1024)
  else
    ([(u, -cu, 1024 * cu), (z, -1, 1024), (v, cv, 512 * cv)], 0, 1024)

theorem joinTestP_eq (C : Core.Instance) (k n p e : ℕ) :
    joinTestP (nT C) (nS C) k n p e = gtestP n (Sys.joinT C k n p e) := by
  unfold joinTestP gtestP Sys.joinT
  split_ifs <;>
    simp only [List.map_cons, List.map_nil, Prod.mk.injEq, List.cons.injEq, and_true, true_and,
      TCode.val, ccu, ccv, hXOf, zSOf, hYOf, hbOf, Sys.hX, Sys.zS, Sys.hY, Sys.hb, xSig, ySig,
      Fin.val_zero, Fin.val_one] <;>
    push_cast <;> refine ⟨?_, ?_, ?_⟩ <;> ring

lemma joinTestPTM : PolyTM (encProd (encProd (encProd encNat encNat) (encProd encNat encNat)) encNat)
    encGTestP (fun q => joinTestP q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 (q.2 / 2) (q.2 % 2)) := by
  let e := encProd (encProd (encProd encNat encNat) (encProd encNat encNat)) encNat
  have h1 : PolyTM e (encProd (encProd encNat encNat) (encProd encNat encNat)) Prod.fst := PolyTM.fst
  have hi : PolyTM e encNat Prod.snd := PolyTM.snd
  have hnT := fstT (fstT h1)
  have hnS := sndT (fstT h1)
  have hk := fstT (sndT h1)
  have hn := sndT (sndT h1)
  have hp := divT hi (cT 2)
  have he := modT hi (cT 2)
  have hhb := addT hnS (mulT (addT (mulT (cT 2) hk) (cT 1)) hp)
  have hu := iteEq hk 0 (addT hnT (mulT (cT 2) hp)) (addT hhb (subT hk (cT 1)))
  have hz := addT hhb hk
  have hv := iteEq hk 0 (addT (addT hnT (mulT (cT 2) hp)) (cT 1)) (addT (addT hhb hk) hk)
  have hd : PolyTM e encRat (fun q => dlt q.1.2.2) :=
    PolyTM.of_eq (fun _ => rfl) (rdivT (cT 1) (rmulT (cT 100) (raddT (castT hn) (cT 1))))
  have hcu : PolyTM e encRat (fun q => ccu q.1.2.2 (q.2 / 2)) :=
    PolyTM.of_eq (fun q => by simp [ccu])
      (raddT (cT (3 / 4 : ℚ)) (rmulT (rmulT (cT 2) (castT hp)) hd))
  have hcv : PolyTM e encRat (fun q => ccv q.1.2.2 (q.2 / 2)) :=
    PolyTM.of_eq (fun q => by simp [ccv])
      (raddT (cT (3 / 4 : ℚ)) (rmulT (raddT (rmulT (cT 2) (castT hp)) (cT 1)) hd))
  have h0 : PolyTM e encGTestP (fun q =>
      ([(hXOf q.1.1.1 q.1.1.2 q.1.2.1 (q.2 / 2) q.1.2.1, ccu q.1.2.2 (q.2 / 2), 512 * ccu q.1.2.2 (q.2 / 2)),
        (zSOf q.1.1.2 q.1.2.1 (q.2 / 2), 1, 512),
        (hYOf q.1.1.1 q.1.1.2 q.1.2.1 (q.2 / 2) q.1.2.1, -ccv q.1.2.2 (q.2 / 2), 1024 * ccv q.1.2.2 (q.2 / 2))],
       (0 : ℚ), (1024 : ℚ))) :=
    PolyTM.of_eq (fun _ => rfl)
      (pairT
        (consT (pairT hu (pairT hcu (rmulT (cT (512 : ℚ)) hcu)))
          (consT (pairT hz (pairT (cT (1 : ℚ)) (cT (512 : ℚ))))
            (consT (pairT hv (pairT (rnegT hcv) (rmulT (cT (1024 : ℚ)) hcv))) (cT []))))
        (pairT (cT (0 : ℚ)) (cT (1024 : ℚ))))
  have h1 : PolyTM e encGTestP (fun q =>
      ([(hXOf q.1.1.1 q.1.1.2 q.1.2.1 (q.2 / 2) q.1.2.1, -ccu q.1.2.2 (q.2 / 2), 1024 * ccu q.1.2.2 (q.2 / 2)),
        (zSOf q.1.1.2 q.1.2.1 (q.2 / 2), -1, 1024),
        (hYOf q.1.1.1 q.1.1.2 q.1.2.1 (q.2 / 2) q.1.2.1, ccv q.1.2.2 (q.2 / 2), 512 * ccv q.1.2.2 (q.2 / 2))],
       (0 : ℚ), (1024 : ℚ))) :=
    PolyTM.of_eq (fun _ => rfl)
      (pairT
        (consT (pairT hu (pairT (rnegT hcu) (rmulT (cT (1024 : ℚ)) hcu)))
          (consT (pairT hz (pairT (cT (-1 : ℚ)) (cT (1024 : ℚ))))
            (consT (pairT hv (pairT hcv (rmulT (cT (512 : ℚ)) hcv))) (cT []))))
        (pairT (cT (0 : ℚ)) (cT (1024 : ℚ))))
  exact PolyTM.of_eq (fun _ => rfl) (iteEq he 0 h0 h1)

def cutOf (nT nS k p : ℕ) : GCutP := (hXOf nT nS k p k, zSOf nS k p, hYOf nT nS k p k)

lemma cutOfTM : PolyTM (encProd (encProd encNat (encProd encNat encNat)) encNat) encGCutP
    (fun q => cutOf q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  let e := encProd (encProd encNat (encProd encNat encNat)) encNat
  have hnT := fstT (PolyTM.fst (eb := encProd encNat (encProd encNat encNat)) (ec := encNat))
  have hnS := fstT (sndT (PolyTM.fst (eb := encProd encNat (encProd encNat encNat)) (ec := encNat)))
  have hk := sndT (sndT (PolyTM.fst (eb := encProd encNat (encProd encNat encNat)) (ec := encNat)))
  have hp : PolyTM e encNat Prod.snd := PolyTM.snd
  have hhb := addT hnS (mulT (addT (mulT (cT 2) hk) (cT 1)) hp)
  have hu := iteEq hk 0 (addT hnT (mulT (cT 2) hp)) (addT hhb (subT hk (cT 1)))
  have hz := addT hhb hk
  have hv := iteEq hk 0 (addT (addT hnT (mulT (cT 2) hp)) (cT 1)) (addT (addT hhb hk) hk)
  exact PolyTM.of_eq (fun _ => rfl) (pairT hu (pairT hz hv))

/-! ## Section 4: Integer-pair recurrence for `cutT ((1/2)^q) j` -/

def cutStep (Q : ℤ) (uv : ℤ × ℤ) : ℤ × ℤ := (Q * uv.1 + uv.2, Q * uv.2 - uv.1)

def cutUV (Q : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | j + 1 => cutStep Q (cutUV Q j)

theorem cutUV_abs_le (Q : ℤ) (j : ℕ) :
    (cutUV Q j).1.natAbs + (cutUV Q j).2.natAbs ≤ (Q.natAbs + 1) ^ j := by
  induction j with
  | zero => simp [cutUV]
  | succ j ih =>
    simp only [cutUV, cutStep, pow_succ]
    have h1 : (Q * (cutUV Q j).1 + (cutUV Q j).2).natAbs ≤
        Q.natAbs * (cutUV Q j).1.natAbs + (cutUV Q j).2.natAbs := by
      have := Int.natAbs_add_le (Q * (cutUV Q j).1) (cutUV Q j).2
      rwa [Int.natAbs_mul] at this
    have h2 : (Q * (cutUV Q j).2 - (cutUV Q j).1).natAbs ≤
        Q.natAbs * (cutUV Q j).2.natAbs + (cutUV Q j).1.natAbs := by
      have := Int.natAbs_sub_le (Q * (cutUV Q j).2) (cutUV Q j).1
      rwa [Int.natAbs_mul] at this
    have h3 : (Q.natAbs + 1) * ((cutUV Q j).1.natAbs + (cutUV Q j).2.natAbs) ≤
        (Q.natAbs + 1) * (Q.natAbs + 1) ^ j := Nat.mul_le_mul_left _ ih
    linarith

theorem cutUV_eq_cutT {q : ℕ} (hq : 1 ≤ q) :
    ∀ j : ℕ, (j : ℚ) * (1 / 2 : ℚ) ^ q ≤ 1 / 4 →
      0 < (cutUV ((2 ^ q : ℕ) : ℤ) j).1 ∧
      cutT ((1 / 2 : ℚ) ^ q) j =
        ((cutUV ((2 ^ q : ℕ) : ℤ) j).2 : ℚ) / ((cutUV ((2 ^ q : ℕ) : ℤ) j).1 : ℚ)
  | 0, _ => by simp [cutUV, cutT]
  | j + 1, hj => by
    have hσ0 : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ q := by positivity
    have hj' : (j : ℚ) * (1 / 2 : ℚ) ^ q ≤ 1 / 4 := by
      have : (j : ℚ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.le_succ j
      nlinarith
    obtain ⟨hu_pos, hcut⟩ := cutUV_eq_cutT hq j hj'
    set Q : ℤ := ((2 ^ q : ℕ) : ℤ)
    set u : ℤ := (cutUV Q j).1
    set v : ℤ := (cutUV Q j).2
    have hQ2 : (2 : ℤ) ≤ Q := by
      have : 2 ≤ 2 ^ q := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
      change (2 : ℤ) ≤ ((2 ^ q : ℕ) : ℤ)
      exact_mod_cast this
    have hQ_pos : (0 : ℚ) < (Q : ℚ) := by exact_mod_cast (show (0 : ℤ) < Q by omega)
    have hu_pos_q : (0 : ℚ) < (u : ℚ) := by exact_mod_cast hu_pos
    have hbounds := cutT_bounds hσ0 (c := j) (by linarith)
    have hv_ge : -(u : ℚ) ≤ (v : ℚ) := by
      have h1 : -(1 / 2 : ℚ) ≤ (v : ℚ) / (u : ℚ) := by linarith [hbounds.1]
      have h2 := (le_div_iff₀ hu_pos_q).1 h1
      linarith
    have hu'_pos_q : (0 : ℚ) < (Q : ℚ) * (u : ℚ) + (v : ℚ) := by
      have hQ2_q : (2 : ℚ) ≤ (Q : ℚ) := by exact_mod_cast hQ2
      nlinarith
    have hu'_pos : 0 < Q * u + v := by exact_mod_cast hu'_pos_q
    refine ⟨hu'_pos, ?_⟩
    have hinv : (1 / 2 : ℚ) ^ q = 1 / (Q : ℚ) := by
      simp [Q, one_div, inv_pow]
    simp only [cutT, cutUV, cutStep, Int.cast_add, Int.cast_sub, Int.cast_mul]
    rw [hcut, hinv]
    have hne1 : (u : ℚ) ≠ 0 := hu_pos_q.ne'
    have hne2 : (Q : ℚ) ≠ 0 := hQ_pos.ne'
    have hne3 : (Q : ℚ) * (u : ℚ) + (v : ℚ) ≠ 0 := hu'_pos_q.ne'
    field_simp
    ring

/-- State for building `[cutUV Q 0, ..., cutUV Q n]` in one pass. -/
abbrev CutSt := (ℤ × ℤ) × List (ℤ × ℤ)
abbrev encCutSt : CutSt → List Bool :=
  encProd (encProd encInt encInt) (encList (encProd encInt encInt))

lemma splitIntPair : HasPolySplitter (encProd encInt encInt) := HasPolySplitter.prod splitEncInt

private theorem foldl_cutSt (Q : ℤ) (j : ℕ) (acc : List (ℤ × ℤ)) (l : List ℕ) :
    l.foldl (fun (st : CutSt) _ => let uv := cutStep Q st.1; (uv, uv :: st.2))
      (cutUV Q j, acc) =
      (cutUV Q (j + l.length),
        ((List.range l.length).map fun i => cutUV Q (j + i + 1)).reverse ++ acc) := by
  induction l generalizing j acc with
  | nil => simp
  | cons _ t ih =>
    rw [List.foldl_cons, List.length_cons]
    have hs : cutStep Q (cutUV Q j) = cutUV Q (j + 1) := rfl
    rw [hs, ih (j + 1) (cutUV Q (j + 1) :: acc)]
    refine Prod.ext (by rw [show j + 1 + t.length = j + (t.length + 1) by omega]) ?_
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons, List.append_assoc]
    simp only [Nat.add_zero, List.singleton_append, Function.comp_def]
    have e : ∀ x, j + 1 + x + 1 = j + (x + 1) + 1 := fun x => by omega
    simp only [e]

private theorem encIntPair_cutUV_le (q j : ℕ) :
    (encProd encInt encInt (cutUV ((2 ^ q : ℕ) : ℤ) j)).length ≤ 6 * (q + 1) * j + 19 := by
  set Q : ℤ := ((2 ^ q : ℕ) : ℤ)
  have hQabs : Q.natAbs + 1 ≤ 2 ^ (q + 1) := by
    have h1 : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by norm_num)
    have h2 : Q.natAbs = 2 ^ q := by simp [Q]
    rw [h2, pow_succ]
    omega
  have hsum : (cutUV Q j).1.natAbs + (cutUV Q j).2.natAbs ≤ 2 ^ ((q + 1) * j) := by
    calc (cutUV Q j).1.natAbs + (cutUV Q j).2.natAbs
        ≤ (Q.natAbs + 1) ^ j := cutUV_abs_le Q j
      _ ≤ (2 ^ (q + 1)) ^ j := Nat.pow_le_pow_left hQabs j
      _ = 2 ^ ((q + 1) * j) := by rw [← pow_mul]
  have hpowpos : 1 ≤ 2 ^ ((q + 1) * j) := Nat.one_le_pow _ 2 (by norm_num)
  have hlt1 : (cutUV Q j).1.natAbs < 2 ^ ((q + 1) * j + 1) := by
    rw [pow_succ]; omega
  have hlt2 : (cutUV Q j).2.natAbs < 2 ^ ((q + 1) * j + 1) := by
    rw [pow_succ]; omega
  have hb1 : natBitLen (cutUV Q j).1.natAbs ≤ (q + 1) * j + 1 := bl_le_of_lt hlt1 (by omega)
  have hb2 : natBitLen (cutUV Q j).2.natAbs ≤ (q + 1) * j + 1 := bl_le_of_lt hlt2 (by omega)
  have he1 := encInt_length_le (cutUV Q j).1
  have he2 := encInt_length_le (cutUV Q j).2
  unfold intBitLen at he1 he2
  rw [encProd_length]
  nlinarith

lemma cutTableTM {γ : Type} {eg : γ → List Bool} {fq fn : γ → ℕ}
    (hfq : PolyTM eg encNat fq) (hfn : PolyTM eg encNat fn)
    (Pq Pn : Polynomial ℕ)
    (hPq : ∀ x, fq x ≤ Pq.eval (eg x).length)
    (hPn : ∀ x, fn x ≤ Pn.eval (eg x).length) :
    PolyTM eg (encList encRat)
      (fun x => (List.range (fn x + 1)).map fun j =>
        ((cutUV ((2 ^ fq x : ℕ) : ℤ) j).2 : ℚ) / ((cutUV ((2 ^ fq x : ℕ) : ℤ) j).1 : ℚ)) := by
  have hQ : PolyTM eg encInt (fun x => ((2 ^ fq x : ℕ) : ℤ)) :=
    intOfNatT (powConstTM 2 hfq Pq hPq)
  have hR : PolyTM eg (encList encNat) (fun x => List.range (fn x)) :=
    PolyTM.listRange hfn Pn hPn
  let eIn := encProd encInt (encProd encCutSt encNat)
  have hQI : PolyTM eIn encInt Prod.fst := PolyTM.fst
  have hst : PolyTM eIn encCutSt (fun p : ℤ × CutSt × ℕ => p.2.1) := fstT PolyTM.snd
  have hu := fstT (fstT hst)
  have hv := sndT (fstT hst)
  have hacc := sndT hst
  have huv' := pairT (intAddT (intMulT hQI hu) hv) (intSubT (intMulT hQI hv) hu)
  have hstep : PolyTM eIn encCutSt
      (fun p : ℤ × CutSt × ℕ => let uv := cutStep p.1 p.2.1.1; (uv, uv :: p.2.1.2)) :=
    PolyTM.of_eq (fun _ => rfl) (pairT huv' (consT huv' hacc))
  let B : Polynomial ℕ :=
    Polynomial.C 6 * (Pq + Polynomial.C 1) * Pn * Pn +
    Polynomial.C 20 * (Pq + Polynomial.C 1) * Pn +
    Polynomial.C 25 * Pn + Polynomial.C 70
  have hfold := PolyTM.listFoldl_on splitEncNat hQ
    (cT (((1 : ℤ), (0 : ℤ)), [((1 : ℤ), (0 : ℤ))])) hR hstep B (fun x k _ => by
      have h0 : ((1 : ℤ), (0 : ℤ)) = cutUV ((2 ^ fq x : ℕ) : ℤ) 0 := rfl
      rw [h0, foldl_cutSt]
      set m := ((List.range (fn x)).take k).length
      set Nq := Pq.eval (eg x).length with hNq
      set Nn := Pn.eval (eg x).length with hNn
      have hm : m ≤ Nn := by
        have h1 := List.length_take_le' k (List.range (fn x))
        simp only [List.length_range] at h1
        have h2 := hPn x
        omega
      have hqle : fq x ≤ Nq := hPq x
      simp only [Nat.zero_add]
      have e1 : (encProd encInt encInt (cutUV ((2 ^ fq x : ℕ) : ℤ) m)).length ≤
          6 * (Nq + 1) * Nn + 19 := by
        have h1 := encIntPair_cutUV_le (fq x) m
        have h2 : (fq x + 1) * m ≤ (Nq + 1) * Nn := Nat.mul_le_mul (by omega) hm
        nlinarith
      have hlist_eq :
          (((List.range m).map fun i => cutUV ((2 ^ fq x : ℕ) : ℤ) (i + 1)).reverse ++
            [cutUV ((2 ^ fq x : ℕ) : ℤ) 0]) =
          ((List.range (m + 1)).map fun j => cutUV ((2 ^ fq x : ℕ) : ℤ) j).reverse := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons]
        rfl
      rw [hlist_eq]
      have e2 : (encList (encProd encInt encInt)
          (((List.range (m + 1)).map fun j => cutUV ((2 ^ fq x : ℕ) : ℤ) j).reverse)).length ≤
          1 + (m + 1) * (6 * (Nq + 1) * Nn + 20) := by
        rw [encList_length_reverse]
        have hb := encList_length_le_of_bound (encProd encInt encInt)
          ((List.range (m + 1)).map fun j => cutUV ((2 ^ fq x : ℕ) : ℤ) j)
          (6 * (Nq + 1) * Nn + 19) (fun p hp => by
            simp only [List.mem_map, List.mem_range] at hp
            obtain ⟨j, hj, rfl⟩ := hp
            have h1 := encIntPair_cutUV_le (fq x) j
            have h2 : (fq x + 1) * j ≤ (Nq + 1) * Nn := Nat.mul_le_mul (by omega) (by omega)
            nlinarith)
        simp only [List.length_map, List.length_range] at hb
        exact hb
      have hmul : (m + 1) * (6 * (Nq + 1) * Nn + 20) ≤ (Nn + 1) * (6 * (Nq + 1) * Nn + 20) :=
        Nat.mul_le_mul_right _ (by omega)
      simp only [encCutSt, B, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, ← hNq, ← hNn]
      rw [encProd_length]
      nlinarith)
  have hrev := compT (sndT hfold) (PolyTM.listReverse splitIntPair)
  have hrat := map0T splitIntPair (fun uv : ℤ × ℤ => (uv.2 : ℚ) / (uv.1 : ℚ)) hrev
    (rdivT (ratOfIntT PolyTM.snd) (ratOfIntT PolyTM.fst))
  refine PolyTM.of_eq (fun x => ?_) hrat
  have h0 : ((1 : ℤ), (0 : ℤ)) = cutUV ((2 ^ fq x : ℕ) : ℤ) 0 := rfl
  dsimp only
  rw [h0, foldl_cutSt]
  have hlist_eq :
      (((List.range (List.range (fn x)).length).map fun i =>
          cutUV ((2 ^ fq x : ℕ) : ℤ) (0 + i + 1)).reverse ++
        [cutUV ((2 ^ fq x : ℕ) : ℤ) 0]) =
      ((List.range (fn x + 1)).map fun j => cutUV ((2 ^ fq x : ℕ) : ℤ) j).reverse := by
    rw [List.length_range, List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons]
    simp [Function.comp_def]
  rw [hlist_eq, List.reverse_reverse, List.map_map]
  rfl

/-! ## Section 5: `slope`, `xq`/`xC`, `tInL`, `gCL`, and roof scalars -/

lemma slopeTM : PolyTM encRat encRat slope := by
  have ht := PolyTM.id encRat
  have ht2 := rmulT ht ht
  have ht4 := rmulT ht2 ht2
  exact PolyTM.of_eq (fun t => by dsimp only [_root_.id]; rw [slope_eq]; ring)
    (rdivT (rmulT (rmulT (cT 4) ht) (rsubT (cT 1) ht2))
      (raddT (rsubT (cT 1) (rmulT (cT 6) ht2)) ht4))

def xqClosedTop (N : ℕ) (η ρl : ℚ) (s : ℕ) : ℚ :=
  (s : ℚ) + (s : ℚ) * ((s : ℚ) - (N : ℚ)) * η - ((N - 1 : ℕ) : ℚ) * ρl

private theorem sum_w_closed (P : LPar) (s : ℕ) :
    ∑ j ∈ Finset.range s, P.w j = (s : ℚ) + (s : ℚ) * ((s : ℚ) - (P.N : ℚ)) * P.η := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih]
    unfold LPar.w
    push_cast
    ring

theorem xq_eq_closed (P : LPar) {s : ℕ} (hs0 : 0 < s) (hsN : s < P.N) :
    P.xq (P.N - 1) s = xqClosedTop P.N P.η P.ρl s := by
  unfold LPar.xq xqClosedTop
  rw [if_neg (by omega), if_neg (by omega), sum_w_closed, min_self, Finset.sum_const,
    Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]

def xCOf (nO N : ℕ) (η ρl : ℚ) (j : ℕ) : ℚ :=
  if j < nO then xqClosedTop N η ρl (12 * j + 7) else 12 * (j : ℚ) + 13 / 2

theorem xCOf_eq (G : GSys) (P : LPar) (hm : G.cuts.length ≤ P.m) (j : ℕ) :
    xCOf G.cuts.length P.N P.η P.ρl j = G.xC P j := by
  unfold xCOf GSys.xC
  split_ifs with h
  · have hsN : 12 * j + 7 < P.N := by unfold LPar.N; omega
    exact (xq_eq_closed P (by omega) hsN).symm
  · rfl

lemma xCOfTM :
    PolyTM (encProd (encProd (encProd encNat encNat) (encProd encRat encRat)) encNat) encRat
      (fun q => xCOf q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2) := by
  let e := encProd (encProd (encProd encNat encNat) (encProd encRat encRat)) encNat
  have hnO := fstT (fstT (PolyTM.fst (eb := encProd (encProd encNat encNat) (encProd encRat encRat)) (ec := encNat)))
  have hN := sndT (fstT (PolyTM.fst (eb := encProd (encProd encNat encNat) (encProd encRat encRat)) (ec := encNat)))
  have hη := fstT (sndT (PolyTM.fst (eb := encProd (encProd encNat encNat) (encProd encRat encRat)) (ec := encNat)))
  have hρ := sndT (sndT (PolyTM.fst (eb := encProd (encProd encNat encNat) (encProd encRat encRat)) (ec := encNat)))
  have hj : PolyTM e encNat Prod.snd := PolyTM.snd
  have hs := castT (addT (mulT (cT 12) hj) (cT 7))
  have hlt_branch :=
    rsubT (raddT hs (rmulT (rmulT hs (rsubT hs (castT hN))) hη))
      (rmulT (castT (subT hN (cT 1))) hρ)
  have hge_branch := raddT (rmulT (cT 12) (castT hj)) (cT (13 / 2 : ℚ))
  exact PolyTM.of_eq (fun _ => rfl) (iteLtT hj hnO hlt_branch hge_branch)

private theorem tIn_add_eq (G : GSys) (D : ℚ) (d : ℕ) :
    G.tIn D (G.cuts.length + d) =
      cutT G.σ G.cuts.length -
        ((List.range d).map fun i => D / (4 * G.γB (G.cuts.length + i))).sum := by
  induction d with
  | zero => simpa using G.tIn_of_le D le_rfl
  | succ d ih =>
    rw [show G.cuts.length + (d + 1) = (G.cuts.length + d) + 1 by omega,
      G.tIn_succ_of_le D (by omega), ih, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
    ring

private theorem γB_add_eq (G : GSys) (i : ℕ) :
    G.γB (G.cuts.length + i) = ((G.tests.map (gtestP G.n)).map fun T => T.2.2).getD i 1 := by
  unfold GSys.γB
  rw [if_neg (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_map]
  cases h : G.tests[i]? with
  | none => rfl
  | some T => rfl

private theorem gC_eq_sum (G : GSys) (P : LPar) (j : ℕ) :
    G.gC P j =
      ((List.range (j + 1)).map fun i =>
        slope (G.tIn P.D i) * (G.xC P i - if i = 0 then 1 / 2 else G.xC P (i - 1))).sum := by
  induction j with
  | zero => simp [GSys.gC]
  | succ j ih =>
    rw [GSys.gC, ih]
    conv_rhs =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    simp

/-! ## Section 6: Polynomial bounds on `ALS.code` and main theorem `pctxOf_tm` -/

private theorem nO_mul_sigma_le_quarter (I : ALS.Instance) :
    (nO (CoreSize.coreOf I) : ℚ) * (1 / 2 : ℚ) ^ CoreSize.qOf I ≤ 1 / 4 := by
  set C := CoreSize.coreOf I
  set q := CoreSize.qOf I
  have hge := (CoreSize.qOf_ge I).2
  set M := 12 * mOf C (kOf C) + 6
  set B := Nat.log 2 M + 1
  have hB : 33 * B + 340 ≤ q := hge
  have hM : M < 2 ^ B := Nat.lt_pow_succ_log_self (by norm_num) M
  have hnO : nO C < M := by unfold M mOf; omega
  have h4nO : 4 * nO C ≤ 2 ^ q := by
    calc 4 * nO C ≤ 4 * 2 ^ B := by omega
      _ = 2 ^ (B + 2) := by rw [pow_add]; ring
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4nO_q : (4 : ℚ) * (nO C : ℚ) ≤ (2 : ℚ) ^ q := by exact_mod_cast h4nO
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ q := by positivity
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ h2pos]
  linarith

private noncomputable def PqPoly : Polynomial ℕ := Polynomial.X + Polynomial.C 15000

private lemma qOf_le_Pq (I : ALS.Instance) :
    CoreSize.qOf I ≤ PqPoly.eval (ALS.code I).length := by
  have h1 := alsSz_le_code I
  have h2 : CoreSize.qOf I = alsSz I + 15000 := by
    simp [CoreSize.qOf, CoreSize.qC0, CoreSize.qC1]; rfl
  simp only [PqPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

private lemma qCore_tm :
    PolyTM ALS.code (encProd encNat encCore) (fun I => (CoreSize.qOf I, CoreSize.coreOf I)) :=
  PolyTM.of_eq (fun _ => rfl) (toCore_tm CoreSize.qC0 CoreSize.qC1)

private lemma qOf_tm : PolyTM ALS.code encNat CoreSize.qOf := fstT qCore_tm

private lemma coreOf_tm : PolyTM ALS.code encCore CoreSize.coreOf := sndT qCore_tm

private noncomputable def PszOf (Qc : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 15 * Qc + Polynomial.C 5
private noncomputable def PkOf (Qc : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 22000 * PszOf Qc * PszOf Qc * PszOf Qc
private noncomputable def PmOf (Qc : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 11 * PkOf Qc * PszOf Qc
private noncomputable def PBOf (Qc : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 4 * PszOf Qc + Polynomial.C 22

private lemma sz_le_Psz {Qc : Polynomial ℕ}
    (hQc : ∀ I, (encCore (CoreSize.coreOf I)).length ≤ Qc.eval (ALS.code I).length)
    (I : ALS.Instance) : sz (CoreSize.coreOf I) ≤ (PszOf Qc).eval (ALS.code I).length := by
  have h1 := sz_le_of_WF (CoreSize.coreOf_WF I)
  have h2 := tests_len_le_encCore (CoreSize.coreOf I)
  have h3 := nT_le_encCore (CoreSize.coreOf I)
  have h4 := nO_le_encCore (CoreSize.coreOf I)
  have h5 := hQc I
  simp only [PszOf, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  omega

private lemma kOf_le_Pk {Qc : Polynomial ℕ}
    (hQc : ∀ I, (encCore (CoreSize.coreOf I)).length ≤ Qc.eval (ALS.code I).length)
    (I : ALS.Instance) : kOf (CoreSize.coreOf I) ≤ (PkOf Qc).eval (ALS.code I).length := by
  set s := sz (CoreSize.coreOf I)
  have hs1 : 1 ≤ s := sz_pos _
  have hs3 : 1 ≤ s ^ 3 := Nat.one_le_pow 3 s hs1
  have hle : s ≤ (PszOf Qc).eval (ALS.code I).length := sz_le_Psz hQc I
  have hk1 : kOf (CoreSize.coreOf I) ≤ 22000 * s ^ 3 := by unfold kOf; nlinarith
  have hk2 : s ^ 3 ≤ ((PszOf Qc).eval (ALS.code I).length) ^ 3 := Nat.pow_le_pow_left hle 3
  simp only [PkOf, Polynomial.eval_mul, Polynomial.eval_C]
  have e : (PszOf Qc).eval (ALS.code I).length ^ 3 =
      (PszOf Qc).eval (ALS.code I).length * (PszOf Qc).eval (ALS.code I).length *
        (PszOf Qc).eval (ALS.code I).length := by ring
  nlinarith

private lemma mOf_le_Pm {Qc : Polynomial ℕ}
    (hQc : ∀ I, (encCore (CoreSize.coreOf I)).length ≤ Qc.eval (ALS.code I).length)
    (I : ALS.Instance) :
    mOf (CoreSize.coreOf I) (kOf (CoreSize.coreOf I)) ≤ (PmOf Qc).eval (ALS.code I).length := by
  have h1 := mOf_le_sz (CoreSize.coreOf I) (k := kOf (CoreSize.coreOf I))
    (by have := kOf_ge (CoreSize.coreOf I); omega)
  have h2 := kOf_le_Pk hQc I
  have h3 := sz_le_Psz hQc I
  have h4 : kOf (CoreSize.coreOf I) * sz (CoreSize.coreOf I) ≤
      (PkOf Qc).eval (ALS.code I).length * (PszOf Qc).eval (ALS.code I).length :=
    Nat.mul_le_mul h2 h3
  simp only [PmOf, Polynomial.eval_mul, Polynomial.eval_C]
  nlinarith

private lemma BOf_le_PB {Qc : Polynomial ℕ}
    (hQc : ∀ I, (encCore (CoreSize.coreOf I)).length ≤ Qc.eval (ALS.code I).length)
    (I : ALS.Instance) :
    BOf (12 * mOf (CoreSize.coreOf I) (kOf (CoreSize.coreOf I)) + 6) ≤
      (PBOf Qc).eval (ALS.code I).length := by
  have h1 := BOf_le_sz (CoreSize.coreOf I)
  have h2 := sz_le_Psz hQc I
  simp only [PBOf, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  omega

private lemma ordRaw_tm {Qc : Polynomial ℕ}
    (hQc : ∀ I, (encCore (CoreSize.coreOf I)).length ≤ Qc.eval (ALS.code I).length) :
    PolyTM ALS.code (encList encRaw)
      (fun I => Sys.ordRaw (CoreSize.coreOf I) (kOf (CoreSize.coreOf I))) := by
  have hnT := compT coreOf_tm nTTM
  have hnO := compT coreOf_tm nOTM
  have hnS := compT coreOf_tm nSTM
  have hk := compT coreOf_tm kOfTM
  have hrO : PolyTM ALS.code (encList encNat) (fun I => List.range (nO (CoreSize.coreOf I))) :=
    PolyTM.listRange hnO Qc (fun I => (nO_le_encCore _).trans (hQc I))
  have hrK : PolyTM ALS.code (encList encNat) (fun I => List.range (kOf (CoreSize.coreOf I))) :=
    PolyTM.listRange hk (PkOf Qc) (kOf_le_Pk hQc)
  have hfix : PolyTM ALS.code (encList encRaw) (fun I => (fixedRows (CoreSize.coreOf I)).map Sys.rowRaw) :=
    PolyTM.of_eq (fun I => fixedRawSort_eq (CoreSize.coreOf_WF I)) (compT coreOf_tm fixedRawSortTM)
  have hhalv : PolyTM ALS.code (encList encRaw) (fun I => Sys.halvAll (CoreSize.coreOf I) (kOf (CoreSize.coreOf I))) := by
    refine PolyTM.of_eq (fun I => ?_)
      (compT (pairT (pairT hnT (pairT hnS hk)) (pairT hrO hrK)) halvAllOfTM)
    dsimp only
    exact halvAllOf_eq (CoreSize.coreOf I) (kOf (CoreSize.coreOf I))
  exact PolyTM.of_eq (fun _ => rfl) (appT hfix hhalv)

private lemma tests_tm {Qc : Polynomial ℕ}
    (hQc : ∀ I, (encCore (CoreSize.coreOf I)).length ≤ Qc.eval (ALS.code I).length) :
    PolyTM ALS.code (encList encGTestP)
      (fun I => (Sys.tests (CoreSize.coreOf I) (kOf (CoreSize.coreOf I))).map
        (gtestP (Sys.nC (CoreSize.coreOf I) (kOf (CoreSize.coreOf I))))) := by
  have hnT := compT coreOf_tm nTTM
  have hnO := compT coreOf_tm nOTM
  have hnB := compT coreOf_tm nBTM
  have hnS := compT coreOf_tm nSTM
  have hbBase := compT coreOf_tm bBaseTM
  have hk := compT coreOf_tm kOfTM
  have hordRaw := ordRaw_tm hQc
  have hnOrd : PolyTM ALS.code encNat (fun I => Sys.nOrd (CoreSize.coreOf I) (kOf (CoreSize.coreOf I))) :=
    PolyTM.of_eq (fun _ => rfl) (lenT splitRaw hordRaw)
  have hnC : PolyTM ALS.code encNat (fun I => Sys.nC (CoreSize.coreOf I) (kOf (CoreSize.coreOf I))) :=
    PolyTM.of_eq (fun _ => rfl) (addT hnOrd hnO)
  have hr2B : PolyTM ALS.code (encList encNat) (fun I => List.range (2 * nB (CoreSize.coreOf I))) :=
    PolyTM.listRange (mulT (cT 2) hnB) (Polynomial.C 2 * Qc) (fun I => by
      have := (nB_le_encCore (CoreSize.coreOf I)).trans (hQc I)
      simp only [Polynomial.eval_mul, Polynomial.eval_C]; omega)
  have hr2O : PolyTM ALS.code (encList encNat) (fun I => List.range (2 * nO (CoreSize.coreOf I))) :=
    PolyTM.listRange (mulT (cT 2) hnO) (Polynomial.C 2 * Qc) (fun I => by
      have := (nO_le_encCore (CoreSize.coreOf I)).trans (hQc I)
      simp only [Polynomial.eval_mul, Polynomial.eval_C]; omega)
  have hbitTests : PolyTM ALS.code (encList encGTestP)
      (fun I => ((List.range (2 * nB (CoreSize.coreOf I))).map fun i =>
        Sys.bitT (CoreSize.coreOf I) (i / 2) (i % 2)).map
          (gtestP (Sys.nC (CoreSize.coreOf I) (kOf (CoreSize.coreOf I))))) := by
    refine PolyTM.of_eq (fun I => ?_)
      (mapT splitEncNat (fun bB i => bitTestP bB (i / 2) (i % 2)) hbBase hr2B bitTestPTM)
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    exact bitTestP_eq _ _ _ _
  have hordTests : PolyTM ALS.code (encList encGTestP)
      (fun I => ((Sys.ordRaw (CoreSize.coreOf I) (kOf (CoreSize.coreOf I))).mapIdx fun i R =>
        Sys.ordTest (Sys.nC (CoreSize.coreOf I) (kOf (CoreSize.coreOf I))) i R).map
          (gtestP (Sys.nC (CoreSize.coreOf I) (kOf (CoreSize.coreOf I))))) := by
    refine PolyTM.of_eq (fun I => ?_)
      (mapT (splitRaw.append splitEncNat) (fun n (p : Sys.Raw × ℕ) => ordTestP n p.2 p.1)
        hnC (zipIdxT splitRaw hordRaw) ordTestPTM)
    rw [mapIdx_eq_zipIdx_map, List.map_map]
    apply List.map_congr_left
    intro p _
    exact ordTestP_eq _ _ _
  have hjoinTests : PolyTM ALS.code (encList encGTestP)
      (fun I => ((List.range (2 * nO (CoreSize.coreOf I))).map fun i =>
        Sys.joinT (CoreSize.coreOf I) (kOf (CoreSize.coreOf I))
          (Sys.nC (CoreSize.coreOf I) (kOf (CoreSize.coreOf I))) (i / 2) (i % 2)).map
          (gtestP (Sys.nC (CoreSize.coreOf I) (kOf (CoreSize.coreOf I))))) := by
    refine PolyTM.of_eq (fun I => ?_)
      (mapT splitEncNat
        (fun (env : (ℕ × ℕ) × (ℕ × ℕ)) (i : ℕ) =>
          joinTestP env.1.1 env.1.2 env.2.1 env.2.2 (i / 2) (i % 2))
        (pairT (pairT hnT hnS) (pairT hk hnC)) hr2O joinTestPTM)
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    exact joinTestP_eq _ _ _ _ _
  exact PolyTM.of_eq (fun I => by simp [Sys.tests]) (appT (appT hbitTests hordTests) hjoinTests)

private lemma cuts_tm {Qc : Polynomial ℕ}
    (hQc : ∀ I, (encCore (CoreSize.coreOf I)).length ≤ Qc.eval (ALS.code I).length) :
    PolyTM ALS.code (encList encGCutP)
      (fun I => (Sys.cuts (CoreSize.coreOf I) (kOf (CoreSize.coreOf I))).map gcutP) := by
  have hnT := compT coreOf_tm nTTM
  have hnO := compT coreOf_tm nOTM
  have hnS := compT coreOf_tm nSTM
  have hk := compT coreOf_tm kOfTM
  have hrO : PolyTM ALS.code (encList encNat) (fun I => List.range (nO (CoreSize.coreOf I))) :=
    PolyTM.listRange hnO Qc (fun I => (nO_le_encCore _).trans (hQc I))
  refine PolyTM.of_eq (fun I => ?_)
    (mapT splitEncNat (fun (env : ℕ × ℕ × ℕ) (p : ℕ) => cutOf env.1 env.2.1 env.2.2 p)
      (pairT hnT (pairT hnS hk)) hrO cutOfTM)
  simp only [Sys.cuts, List.map_map, Function.comp_def, gcutP, cutOf, hXOf, zSOf, hYOf, hbOf,
    Sys.hX, Sys.zS, Sys.hY, Sys.hb, xSig, ySig]

private lemma mOf_tm {Qc : Polynomial ℕ}
    (hQc : ∀ I, (encCore (CoreSize.coreOf I)).length ≤ Qc.eval (ALS.code I).length) :
    PolyTM ALS.code encNat (fun I => mOf (CoreSize.coreOf I) (kOf (CoreSize.coreOf I))) := by
  have hnO := compT coreOf_tm nOTM
  have hnS := compT coreOf_tm nSTM
  have hk := compT coreOf_tm kOfTM
  have hnSig : PolyTM ALS.code encNat (fun I => Sys.nSig (CoreSize.coreOf I) (kOf (CoreSize.coreOf I))) :=
    PolyTM.of_eq (fun _ => rfl) (addT hnS (mulT (addT (mulT (cT 2) hk) (cT 1)) hnO))
  exact PolyTM.of_eq (fun I => by simp [mOf])
    (addT (addT (addT hnO (lenT splitGTestP (tests_tm hQc))) hnSig) (cT 1))

private lemma bHalf_tm {Qc : Polynomial ℕ}
    (hQc : ∀ I, (encCore (CoreSize.coreOf I)).length ≤ Qc.eval (ALS.code I).length)
    (a b : ℕ) :
    PolyTM ALS.code encRat
      (fun I => (1 / 2 : ℚ) ^ (a * BOf (12 * mOf (CoreSize.coreOf I) (kOf (CoreSize.coreOf I)) + 6) + b)) := by
  have hN : PolyTM ALS.code encNat
      (fun I => 12 * mOf (CoreSize.coreOf I) (kOf (CoreSize.coreOf I)) + 6) :=
    addT (mulT (cT 12) (mOf_tm hQc)) (cT 6)
  have hB : PolyTM ALS.code encNat
      (fun I => BOf (12 * mOf (CoreSize.coreOf I) (kOf (CoreSize.coreOf I)) + 6)) :=
    PolyTM.of_eq (fun _ => rfl) (natBitLenT hN)
  exact halfPowTM (addT (mulT (cT a) hB) (cT b)) (Polynomial.C a * PBOf Qc + Polynomial.C b) (fun I => by
    have := BOf_le_PB hQc I
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left a this) b)

private lemma rawR1_tm {Qc : Polynomial ℕ}
    (hQc : ∀ I, (encCore (CoreSize.coreOf I)).length ≤ Qc.eval (ALS.code I).length) :
    PolyTM ALS.code encRawR1
      (fun I => (pctxOf (CoreSize.coreOf I) (CoreSize.qOf I)).toRaw.2.1) := by
  have hσ := halfPowTM qOf_tm PqPoly qOf_le_Pq
  have hαη : PolyTM ALS.code encRat
      (fun I => αηOf (BOf (12 * mOf (CoreSize.coreOf I) (kOf (CoreSize.coreOf I)) + 6))) :=
    PolyTM.of_eq (fun _ => rfl) (bHalf_tm hQc 2 30)
  have hη := bHalf_tm hQc 5 25
  have hρl := bHalf_tm hQc 4 25
  have hδa : PolyTM ALS.code encRat
      (fun I => (lparOf (mOf (CoreSize.coreOf I) (kOf (CoreSize.coreOf I)))).δa) :=
    PolyTM.of_eq (fun I => by simp only [lparOf, one_mul]) (bHalf_tm hQc 1 20)
  have hp := bHalf_tm hQc 31 300
  have hD := bHalf_tm hQc 32 330
  have hε := bHalf_tm hQc 62 620
  have hpl := bHalf_tm hQc 4 15
  refine PolyTM.of_eq (fun I => ?_)
    (pairT hσ (pairT hαη (pairT hη (pairT hρl (pairT hδa (pairT hp (pairT hD (pairT hε hpl))))))))
  simp only [pctxOf, PCtx.toRaw, lparOf, αηOf]

private lemma cutTbl_tm {Qc : Polynomial ℕ}
    (hQc : ∀ I, (encCore (CoreSize.coreOf I)).length ≤ Qc.eval (ALS.code I).length) :
    PolyTM ALS.code (encList encRat)
      (fun I => (List.range (nO (CoreSize.coreOf I) + 1)).map
        (cutT ((1 / 2 : ℚ) ^ CoreSize.qOf I))) := by
  have hnO := compT coreOf_tm nOTM
  refine PolyTM.of_eq (fun I => ?_)
    (cutTableTM qOf_tm hnO PqPoly Qc qOf_le_Pq (fun I => (nO_le_encCore _).trans (hQc I)))
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  have hq1 : 1 ≤ CoreSize.qOf I := by have := (CoreSize.qOf_ge I).1; omega
  have hjle : (j : ℚ) * (1 / 2 : ℚ) ^ CoreSize.qOf I ≤ 1 / 4 := by
    have h1 : (j : ℚ) ≤ nO (CoreSize.coreOf I) := by exact_mod_cast (show j ≤ nO _ by omega)
    have h2 := nO_mul_sigma_le_quarter I
    have h3 : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ CoreSize.qOf I := by positivity
    nlinarith
  exact (cutUV_eq_cutT hq1 j hjle).2.symm

private def stepOf (dg : ℚ × List ℚ) (i : ℕ) : ℚ := dg.1 / (4 * dg.2.getD i 1)

private def tInLStep (env : ℕ × List ℚ × List ℚ) (j : ℕ) : ℚ :=
  if j ≤ env.1 then env.2.1.getD j 0
  else env.2.1.getD env.1 0 - (env.2.2.take (j - env.1)).sum

private lemma tInL_eq_aux (C : Core.Instance) (q : ℕ) :
    let k := kOf C
    let m := mOf C k
    let σ : ℚ := (1 / 2 : ℚ) ^ q
    let Pa := lparOf m
    let cutTbl := (List.range (nO C + 1)).map (cutT σ)
    let gammas := ((Sys.tests C k).map (gtestP (Sys.nC C k))).map fun T => T.2.2
    let steps := (List.range (m - nO C)).map (stepOf (Pa.D, gammas))
    (List.range (m + 1)).map (tInLStep (nO C, cutTbl, steps)) = (pctxOf C q).tInL := by
  dsimp only [pctxOf]
  set k := kOf C
  set m := mOf C k
  set Pa := lparOf m
  set G := Sys.sys C k ((1 / 2 : ℚ) ^ q) (αηOf (BOf (12 * m + 6)))
  have hclen : G.cuts.length = nO C := Sys.length_cuts C k
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  dsimp only [tInLStep]
  by_cases hle : j ≤ nO C
  · rw [if_pos hle, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (Nat.lt_succ_of_le hle), Option.map_some, Option.getD_some]
    exact (G.tIn_of_le Pa.D (by omega)).symm
  · rw [if_neg hle, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (Nat.lt_succ_self (nO C)), Option.map_some, Option.getD_some]
    have hd : j = G.cuts.length + (j - nO C) := by omega
    have htake : ((List.range (m - nO C)).map (stepOf (Pa.D,
          ((G.tests.map (gtestP G.n)).map fun T => T.2.2)))).take (j - nO C) =
        (List.range (j - nO C)).map fun i => Pa.D / (4 * G.γB (G.cuts.length + i)) := by
      rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
      apply List.map_congr_left
      intro i _
      dsimp only [stepOf]
      rw [γB_add_eq]
    change cutT G.σ (nO C) - (((List.range (m - nO C)).map (stepOf (Pa.D,
          ((G.tests.map (gtestP G.n)).map fun T => T.2.2)))).take (j - nO C)).sum =
      G.tIn Pa.D j
    rw [htake]
    conv_rhs => rw [hd, tIn_add_eq]
    rw [hclen]

private lemma tInL_tm {Qc : Polynomial ℕ}
    (hQc : ∀ I, (encCore (CoreSize.coreOf I)).length ≤ Qc.eval (ALS.code I).length) :
    PolyTM ALS.code (encList encRat)
      (fun I => (pctxOf (CoreSize.coreOf I) (CoreSize.qOf I)).tInL) := by
  have hnO := compT coreOf_tm nOTM
  have hm := mOf_tm hQc
  have hD : PolyTM ALS.code encRat
      (fun I => (lparOf (mOf (CoreSize.coreOf I) (kOf (CoreSize.coreOf I)))).D) :=
    PolyTM.of_eq (fun I => by simp only [lparOf]) (bHalf_tm hQc 32 330)
  have htests := tests_tm hQc
  have hcutTbl := cutTbl_tm hQc
  have hgammas : PolyTM ALS.code (encList encRat)
      (fun I => ((Sys.tests (CoreSize.coreOf I) (kOf (CoreSize.coreOf I))).map
        (gtestP (Sys.nC (CoreSize.coreOf I) (kOf (CoreSize.coreOf I))))).map fun T => T.2.2) :=
    map0T splitGTestP (fun T : GTestP => T.2.2) htests (sndT PolyTM.snd)
  have hrmSub : PolyTM ALS.code (encList encNat)
      (fun I => List.range (mOf (CoreSize.coreOf I) (kOf (CoreSize.coreOf I)) - nO (CoreSize.coreOf I))) :=
    PolyTM.listRange (subT hm hnO) (PmOf Qc) (fun I => le_trans (Nat.sub_le _ _) (mOf_le_Pm hQc I))
  have hstepFn : PolyTM (encProd (encProd encRat (encList encRat)) encNat) encRat
      (fun p => stepOf p.1 p.2) :=
    PolyTM.of_eq (fun _ => rfl)
      (rdivT (fstT PolyTM.fst) (rmulT (cT 4) (getDT splitEncRat 1 (sndT PolyTM.fst) PolyTM.snd)))
  have hsteps := mapT splitEncNat stepOf (pairT hD hgammas) hrmSub hstepFn
  have hrm1 : PolyTM ALS.code (encList encNat)
      (fun I => List.range (mOf (CoreSize.coreOf I) (kOf (CoreSize.coreOf I)) + 1)) :=
    PolyTM.listRange (addT hm (cT 1)) (PmOf Qc + Polynomial.C 1) (fun I => by
      have := mOf_le_Pm hQc I; simp only [Polynomial.eval_add, Polynomial.eval_C]; omega)
  let eTEnv := encProd encNat (encProd (encList encRat) (encList encRat))
  let eTS := encProd eTEnv encNat
  have hnOS : PolyTM eTS encNat (fun p : (ℕ × List ℚ × List ℚ) × ℕ => p.1.1) := fstT PolyTM.fst
  have hctS : PolyTM eTS (encList encRat) (fun p : (ℕ × List ℚ × List ℚ) × ℕ => p.1.2.1) :=
    fstT (sndT PolyTM.fst)
  have hstS : PolyTM eTS (encList encRat) (fun p : (ℕ × List ℚ × List ℚ) × ℕ => p.1.2.2) :=
    sndT (sndT PolyTM.fst)
  have hjS : PolyTM eTS encNat Prod.snd := PolyTM.snd
  have hfn : PolyTM eTS encRat (fun p => tInLStep p.1 p.2) :=
    PolyTM.of_eq (fun _ => rfl)
      (iteLeT hjS hnOS
        (getDT splitEncRat 0 hctS hjS)
        (rsubT (getDT splitEncRat 0 hctS hnOS)
          (rsumT (takeT splitEncRat hstS (subT hjS hnOS)))))
  exact PolyTM.of_eq (fun I => tInL_eq_aux (CoreSize.coreOf I) (CoreSize.qOf I))
    (mapT splitEncNat tInLStep (pairT hnO (pairT hcutTbl hsteps)) hrm1 hfn)

private lemma gCL_tm {Qc : Polynomial ℕ}
    (hQc : ∀ I, (encCore (CoreSize.coreOf I)).length ≤ Qc.eval (ALS.code I).length) :
    PolyTM ALS.code (encList encRat)
      (fun I => (pctxOf (CoreSize.coreOf I) (CoreSize.qOf I)).gCL) := by
  have hnO := compT coreOf_tm nOTM
  have hm := mOf_tm hQc
  have hN : PolyTM ALS.code encNat
      (fun I => 12 * mOf (CoreSize.coreOf I) (kOf (CoreSize.coreOf I)) + 6) :=
    addT (mulT (cT 12) hm) (cT 6)
  have hη := bHalf_tm hQc 5 25
  have hρl := bHalf_tm hQc 4 25
  have htInL := tInL_tm hQc
  have hrm : PolyTM ALS.code (encList encNat)
      (fun I => List.range (mOf (CoreSize.coreOf I) (kOf (CoreSize.coreOf I)))) :=
    PolyTM.listRange hm (PmOf Qc) (mOf_le_Pm hQc)
  have hxEnv := pairT (pairT hnO hN) (pairT hη hρl)
  have hgSteps : PolyTM ALS.code (encList encRat)
      (fun I =>
        let C := CoreSize.coreOf I
        let k := kOf C
        let m := mOf C k
        let Pa := lparOf m
        let G := Sys.sys C k ((1 / 2 : ℚ) ^ CoreSize.qOf I) (αηOf (BOf (12 * m + 6)))
        (List.range m).map fun i =>
          slope (G.tIn Pa.D i) * (G.xC Pa i - if i = 0 then 1 / 2 else G.xC Pa (i - 1))) := by
    let eX := encProd (encProd encNat encNat) (encProd encRat encRat)
    let eGS := encProd (encProd (encList encRat) eX) encNat
    have htL : PolyTM eGS (encList encRat) (fun p : (List ℚ × ((ℕ × ℕ) × (ℚ × ℚ))) × ℕ => p.1.1) :=
      fstT PolyTM.fst
    have hxE : PolyTM eGS eX (fun p : (List ℚ × ((ℕ × ℕ) × (ℚ × ℚ))) × ℕ => p.1.2) :=
      sndT PolyTM.fst
    have hiS : PolyTM eGS encNat Prod.snd := PolyTM.snd
    have hsl := compT (getDT splitEncRat 0 htL hiS) slopeTM
    have hxi := PolyTM.comp₂ hxE hiS xCOfTM
    have hxprev := iteEq hiS 0 (cT (1 / 2 : ℚ)) (PolyTM.comp₂ hxE (subT hiS (cT 1)) xCOfTM)
    have hfn : PolyTM eGS encRat (fun p =>
        slope (p.1.1.getD p.2 0) *
          (xCOf p.1.2.1.1 p.1.2.1.2 p.1.2.2.1 p.1.2.2.2 p.2 -
            if p.2 = 0 then 1 / 2
            else xCOf p.1.2.1.1 p.1.2.1.2 p.1.2.2.1 p.1.2.2.2 (p.2 - 1))) :=
      rmulT hsl (rsubT hxi hxprev)
    refine PolyTM.of_eq (fun I => ?_)
      (mapT splitEncNat
        (fun (env : List ℚ × ((ℕ × ℕ) × (ℚ × ℚ))) (i : ℕ) =>
          slope (env.1.getD i 0) *
            (xCOf env.2.1.1 env.2.1.2 env.2.2.1 env.2.2.2 i -
              if i = 0 then 1 / 2
              else xCOf env.2.1.1 env.2.1.2 env.2.2.1 env.2.2.2 (i - 1)))
        (pairT htInL hxEnv) hrm hfn)
    dsimp only [pctxOf]
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    set C := CoreSize.coreOf I
    set k := kOf C
    set m := mOf C k
    set Pa := lparOf m
    set G := Sys.sys C k ((1 / 2 : ℚ) ^ CoreSize.qOf I) (αηOf (BOf (12 * m + 6)))
    have hmle : G.cuts.length ≤ Pa.m := by
      show (Sys.cuts C k).length ≤ mOf C k; rw [Sys.length_cuts]; unfold mOf; omega
    have hti : ((List.range (m + 1)).map (G.tIn Pa.D)).getD i 0 = G.tIn Pa.D i := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega),
        Option.map_some, Option.getD_some]
    have hN_eq : 12 * m + 6 = Pa.N := rfl
    have hη_eq : (1 / 2 : ℚ) ^ (5 * BOf (12 * m + 6) + 25) = Pa.η := rfl
    have hρ_eq : (1 / 2 : ℚ) ^ (4 * BOf (12 * m + 6) + 25) = Pa.ρl := rfl
    have hclen : nO C = G.cuts.length := (Sys.length_cuts C k).symm
    rw [hti, hη_eq, hρ_eq, hN_eq, hclen, xCOf_eq G Pa hmle i]
    split_ifs with h0
    · rfl
    · rw [xCOf_eq G Pa hmle (i - 1)]
  refine PolyTM.of_eq (fun I => ?_)
    (mapT splitEncNat (fun (gs : List ℚ) (j : ℕ) => (gs.take (j + 1)).sum)
      hgSteps hrm
      (rsumT (takeT splitEncRat PolyTM.fst (addT PolyTM.snd (cT 1)))))
  dsimp only [pctxOf]
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega), gC_eq_sum]

private lemma gPost_eq_aux (C : Core.Instance) (q : ℕ) :
    let k := kOf C
    let m := mOf C k
    let N := 12 * m + 6
    let Pa := lparOf m
    let G := Sys.sys C k ((1 / 2 : ℚ) ^ q) (αηOf (BOf N))
    (pctxOf C q).gCL.getD (m - 1) 0 +
      slope ((pctxOf C q).tInL.getD m 0) *
        ((N : ℚ) - 1 / 2 -
          xCOf (nO C) N ((1 / 2 : ℚ) ^ (5 * BOf N + 25)) ((1 / 2 : ℚ) ^ (4 * BOf N + 25)) (m - 1)) =
    G.gPost Pa := by
  dsimp only [pctxOf]
  set k := kOf C
  set m := mOf C k
  set Pa := lparOf m
  set G := Sys.sys C k ((1 / 2 : ℚ) ^ q) (αηOf (BOf (12 * m + 6)))
  have hmpos : 1 ≤ m := mOf_pos C k
  have hmle : G.cuts.length ≤ Pa.m := by
    show (Sys.cuts C k).length ≤ mOf C k; rw [Sys.length_cuts]; unfold mOf; omega
  have hg1 : ((List.range m).map (G.gC Pa)).getD (m - 1) 0 = G.gC Pa (m - 1) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega),
      Option.map_some, Option.getD_some]
  have ht1 : ((List.range (m + 1)).map (G.tIn Pa.D)).getD m 0 = G.tIn Pa.D m := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Nat.lt_succ_self m),
      Option.map_some, Option.getD_some]
  have hN_eq : 12 * m + 6 = Pa.N := rfl
  have hη_eq : (1 / 2 : ℚ) ^ (5 * BOf (12 * m + 6) + 25) = Pa.η := rfl
  have hρ_eq : (1 / 2 : ℚ) ^ (4 * BOf (12 * m + 6) + 25) = Pa.ρl := rfl
  have hclen : nO C = G.cuts.length := (Sys.length_cuts C k).symm
  rw [hg1, ht1, hη_eq, hρ_eq, hN_eq, hclen, xCOf_eq G Pa hmle (m - 1)]
  rfl

private lemma rawR2_tm {Qc : Polynomial ℕ}
    (hQc : ∀ I, (encCore (CoreSize.coreOf I)).length ≤ Qc.eval (ALS.code I).length) :
    PolyTM ALS.code encRawR2
      (fun I => (pctxOf (CoreSize.coreOf I) (CoreSize.qOf I)).toRaw.2.2.1) := by
  have hnO := compT coreOf_tm nOTM
  have hk := compT coreOf_tm kOfTM
  have hG0 : PolyTM ALS.code encRat (fun I => (CoreSize.coreOf I).2.2) := sndT (sndT coreOf_tm)
  have hkPowInv := halfPowTM hk (PkOf Qc) (kOf_le_Pk hQc)
  have hm := mOf_tm hQc
  have hN : PolyTM ALS.code encNat
      (fun I => 12 * mOf (CoreSize.coreOf I) (kOf (CoreSize.coreOf I)) + 6) :=
    addT (mulT (cT 12) hm) (cT 6)
  have hη := bHalf_tm hQc 5 25
  have hρl := bHalf_tm hQc 4 25
  have hp := bHalf_tm hQc 31 300
  have htInL := tInL_tm hQc
  have hgCL := gCL_tm hQc
  have hxEnv := pairT (pairT hnO hN) (pairT hη hρl)
  have hgPost : PolyTM ALS.code encRat
      (fun I =>
        let C := CoreSize.coreOf I
        let k := kOf C
        let m := mOf C k
        let Pa := lparOf m
        let G := Sys.sys C k ((1 / 2 : ℚ) ^ CoreSize.qOf I) (αηOf (BOf (12 * m + 6)))
        G.gPost Pa) := by
    have hm1 := subT hm (cT 1)
    have hterm1 := getDT splitEncRat 0 hgCL hm1
    have hterm2 := rmulT (compT (getDT splitEncRat 0 htInL hm) slopeTM)
      (rsubT (rsubT (castT hN) (cT (1 / 2 : ℚ))) (PolyTM.comp₂ hxEnv hm1 xCOfTM))
    refine PolyTM.of_eq (fun I => ?_) (raddT hterm1 hterm2)
    exact gPost_eq_aux (CoreSize.coreOf I) (CoreSize.qOf I)
  have hJ : PolyTM ALS.code encRat
      (fun I =>
        let C := CoreSize.coreOf I
        let k := kOf C
        let m := mOf C k
        let Pa := lparOf m
        let G := Sys.sys C k ((1 / 2 : ℚ) ^ CoreSize.qOf I) (αηOf (BOf (12 * m + 6)))
        G.J Pa) :=
    PolyTM.of_eq (fun _ => rfl)
      (raddT hgPost (rmulT (compT (rnegT (rdivT hp (cT 8))) slopeTM) (cT (1 / 2 : ℚ))))
  have hA : PolyTM ALS.code encRat
      (fun I => (lparOf (mOf (CoreSize.coreOf I) (kOf (CoreSize.coreOf I)))).A) :=
    PolyTM.of_eq (fun _ => rfl) (rdivT (rmulT (cT 17) (castT hN)) (cT 12))
  have ha0 : PolyTM ALS.code encRat
      (fun I => (lparOf (mOf (CoreSize.coreOf I) (kOf (CoreSize.coreOf I)))).a₀) := by
    have h := compT (rdivT (rmulT (cT 21) hp) (cT 80)) slopeTM
    exact PolyTM.of_eq (fun _ => rfl) h
  have hb0 : PolyTM ALS.code encRat
      (fun I => (lparOf (mOf (CoreSize.coreOf I) (kOf (CoreSize.coreOf I)))).b₀) := by
    have h := compT (rdivT hp (cT 4)) slopeTM
    exact PolyTM.of_eq (fun _ => rfl) h
  have hwF : PolyTM ALS.code encRat
      (fun I =>
        let C := CoreSize.coreOf I
        let k := kOf C
        let m := mOf C k
        let Pa := lparOf m
        let G := Sys.sys C k ((1 / 2 : ℚ) ^ CoreSize.qOf I) (αηOf (BOf (12 * m + 6)))
        G.wF Pa) :=
    PolyTM.of_eq (fun _ => rfl)
      (rdivT (rsubT (rsubT (rmulT ha0 (rsubT hA (cT (1 / 2 : ℚ)))) hJ) (rmulT hb0 (castT hN)))
        (rsubT ha0 hb0))
  have hh0 : PolyTM ALS.code encRat
      (fun I =>
        let C := CoreSize.coreOf I
        let k := kOf C
        let m := mOf C k
        let Pa := lparOf m
        let G := Sys.sys C k ((1 / 2 : ℚ) ^ CoreSize.qOf I) (αηOf (BOf (12 * m + 6)))
        G.h₀ Pa) :=
    PolyTM.of_eq (fun _ => rfl) (rmulT ha0 (raddT (rsubT hwF hA) (cT (1 / 2 : ℚ))))
  have hxb : PolyTM ALS.code encRat
      (fun I =>
        let C := CoreSize.coreOf I
        let k := kOf C
        let m := mOf C k
        let Pa := lparOf m
        let G := Sys.sys C k ((1 / 2 : ℚ) ^ CoreSize.qOf I) (αηOf (BOf (12 * m + 6)))
        G.xb Pa) :=
    PolyTM.of_eq (fun _ => rfl)
      (rdivT (rsubT (rmulT ha0 hA) (rmulT (rsubT ha0 hb0) hwF)) (raddT ha0 hb0))
  have hhb : PolyTM ALS.code encRat
      (fun I =>
        let C := CoreSize.coreOf I
        let k := kOf C
        let m := mOf C k
        let Pa := lparOf m
        let G := Sys.sys C k ((1 / 2 : ℚ) ^ CoreSize.qOf I) (αηOf (BOf (12 * m + 6)))
        G.hb Pa) :=
    PolyTM.of_eq (fun _ => rfl) (rmulT ha0 (rsubT (raddT hxb hwF) hA))
  refine PolyTM.of_eq (fun I => ?_)
    (pairT hG0 (pairT hkPowInv (pairT hgPost (pairT hJ (pairT hwF (pairT hh0 (pairT hxb hhb)))))))
  simp only [pctxOf, PCtx.toRaw]

theorem pctxOf_tm :
    PolyTM ALS.code encPCtx (fun I => pctxOf (CoreSize.coreOf I) (CoreSize.qOf I)) := by
  obtain ⟨Qc, hQc⟩ := PolyTM.output_poly coreOf_tm
  have hnO := compT coreOf_tm nOTM
  have hnB := compT coreOf_tm nBTM
  have hnS := compT coreOf_tm nSTM
  have hk := compT coreOf_tm kOfTM
  have hnSig : PolyTM ALS.code encNat (fun I => Sys.nSig (CoreSize.coreOf I) (kOf (CoreSize.coreOf I))) :=
    PolyTM.of_eq (fun _ => rfl) (addT hnS (mulT (addT (mulT (cT 2) hk) (cT 1)) hnO))
  have hnOrd : PolyTM ALS.code encNat (fun I => Sys.nOrd (CoreSize.coreOf I) (kOf (CoreSize.coreOf I))) :=
    PolyTM.of_eq (fun _ => rfl) (lenT splitRaw (ordRaw_tm hQc))
  have hnC : PolyTM ALS.code encNat (fun I => Sys.nC (CoreSize.coreOf I) (kOf (CoreSize.coreOf I))) :=
    PolyTM.of_eq (fun _ => rfl) (addT hnOrd hnO)
  have hRawN : PolyTM ALS.code encRawN
      (fun I => (pctxOf (CoreSize.coreOf I) (CoreSize.qOf I)).toRaw.1) :=
    PolyTM.of_eq (fun I => by simp only [pctxOf, PCtx.toRaw]) (pairT hnB (pairT hnSig hnC))
  have hRawL : PolyTM ALS.code encRawL
      (fun I => (pctxOf (CoreSize.coreOf I) (CoreSize.qOf I)).toRaw.2.2.2) :=
    PolyTM.of_eq (fun I => by simp only [pctxOf, PCtx.toRaw, Sys.sys])
      (pairT (tests_tm hQc) (pairT (cuts_tm hQc) (pairT (tInL_tm hQc) (gCL_tm hQc))))
  have hRaw : PolyTM ALS.code encRawPCtx
      (fun I => (pctxOf (CoreSize.coreOf I) (CoreSize.qOf I)).toRaw) :=
    PolyTM.of_eq (fun _ => rfl) (pairT hRawN (pairT (rawR1_tm hQc) (pairT (rawR2_tm hQc) hRawL)))
  exact PolyTM.of_eq (fun I => PCtx.ofRaw_toRaw _) (ofRawT hRaw)

end Hull.Per.TM
