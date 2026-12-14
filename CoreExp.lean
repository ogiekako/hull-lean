import Core

/-!
# The copy expansion `Σ'` of a core instance: data and counting

The geometric construction needs every signal to occur in a bounded number of rows
(`PERIM-C.md` §1.2). The *copy expansion* `Σ'` of a core instance `C` gives every occurrence of a
variable its own signal and ties the copies of one variable together by chains of equalities.
Everything here is computable data; the real-valued semantics is only used in `Row.eval`.

## Signals

Signals are natural numbers `a < nS C`, laid out in three consecutive blocks.

* `a < nT C`: one copy per term. The terms of the tests are numbered in order, test by test and
  term by term; the copy of term `l` of test `t` is `tSig C t l = off C t + l`.
* `nT C ≤ a < bBase C = nT C + 2 * nO C`: for output number `p`, the copy `xSig C p = nT C + 2p`
  of its `X` variable and the copy `ySig C p = nT C + 2p + 1` of its `Y` variable.
* `bBase C ≤ a < nS C`: for the `i`-th entry of `bitList C` (the bits occurring in some test,
  without repetitions), the root copy `bBase C + i`; `bSig C j` is the root copy of bit `j`.

The variable of a signal is `sig C a` (the list of all of them is `sigVars C`). The copies of a
variable `v` are the signals `a` with `sig C a = v`, in increasing order (`copies C v`); the copy
after `a` is `next C a`, and `rank C a` is the index of `a` among the copies of its variable
(starting from `0`).

## Rows

A row (`Row`) carries integer data `c`, `const` and a role; it reads

  `∑ (c / den) · u a + const / den ≤ 0`,

with the denominator `den = 2` for use rows (the core tests are stored in half units) and `1` for
all other rows (`Row.eval`; the rational coefficients are `Row.coef`, `Row.cst`). The roles:

* `use t`: core test number `t`, with every term replaced by its own copy (also bit terms);
* `chain i up`: for consecutive copies `x^(i)`, `x^(i+1)` of one variable (`i = rank` of the lower
  one), the row `x^(i+1) - x^(i) ≤ 0` (`up = true`) or `x^(i) - x^(i+1) ≤ 0` (`up = false`);
* `box pos`: `a - 1 ≤ 0` (`pos = true`) or `-a - 1 ≤ 0` (`pos = false`), for every signal;
* `bit j pos`: on the root `b` of bit `j` and for a bit assignment `B`, the row `B j - b ≤ 0`
  (`pos = true`) or `b - B j ≤ 0` (`pos = false`).

`rows C B` lists the rows (use, chain, box, then the bit rows of `B`), and `Sol C B u` says that
`u` satisfies all of them.

## Main statements

* `occ_rows_le`: every signal occurs in at most `1 + 4 + 2 + 2 = 9` rows (split by role in
  `occ_useRows_le`, `occ_chainRows_le`, `occ_boxRows_le`, `occ_bitRows_le`);
* `sigs_lt`: all signals of all rows are `< nS C`;
* `rows_terms`: for a core in normal form, every row has at most four terms, on distinct signals;
* `next_eq_some`, `rank_next`, `copies_rank`: the chain links consecutive copies, `rank` is the
  position in `copies`, and the ranks of the two copies of a chain differ by one; so the two chain
  roles at one signal have different parities (`chain_role`);
* `useRows_get`, `sig_tSig`: use row `t` is core test `t` with term `l` replaced by its copy
  `tSig C t l`, and that copy carries the variable of the term.
-/

namespace Hull.Core.Expand

open Hull.Core

/-! ## Rows -/

/-- Where a row of the expanded system comes from. -/
inductive Role
  /-- The use row of core test number `t`. -/
  | use (t : ℕ)
  /-- A chain row between the copies of ranks `i` and `i + 1` of a variable; `up = true` is the
  row `x^(i+1) - x^(i) ≤ 0`, `up = false` the row `x^(i) - x^(i+1) ≤ 0`. -/
  | chain (i : ℕ) (up : Bool)
  /-- A box row: `a - 1 ≤ 0` if `pos`, `-a - 1 ≤ 0` otherwise. -/
  | box (pos : Bool)
  /-- A bit row on the root `b` of bit `j`: `B j - b ≤ 0` if `pos`, `b - B j ≤ 0` otherwise. -/
  | bit (j : ℕ) (pos : Bool)
  deriving DecidableEq

/-- The denominator of a row: the core tests are stored in half units. -/
def Role.den : Role → ℕ
  | .use _ => 2
  | _ => 1

/-- A row `∑ (c / den) · u a + const / den ≤ 0` of the expanded system: the terms `(a, c)`, the
constant and the role (which fixes `den`). -/
structure Row where
  /-- Where the row comes from. -/
  role : Role
  /-- The terms `(signal, coefficient)`, coefficients in units of `1 / den`. -/
  terms : List (ℕ × ℤ)
  /-- The constant, in units of `1 / den`. -/
  const : ℤ

namespace Row

/-- The signals of a row. -/
def sigs (r : Row) : List ℕ := r.terms.map Prod.fst

/-- The rational coefficients of a row. -/
def coef (r : Row) : List (ℕ × ℚ) := r.terms.map fun t => (t.1, (t.2 : ℚ) / r.role.den)

/-- The rational constant of a row. -/
def cst (r : Row) : ℚ := (r.const : ℚ) / r.role.den

/-- The integer left-hand side `∑ c · u a + const` (the row times `den`). -/
noncomputable def lhs (r : Row) (u : ℕ → ℝ) : ℝ :=
  (r.terms.map fun t => (t.2 : ℝ) * u t.1).sum + r.const

/-- The value of a row at `u`, in its rational scaling; the row holds if it is `≤ 0`. -/
noncomputable def eval (r : Row) (u : ℕ → ℝ) : ℝ := r.lhs u / r.role.den

end Row

/-! ## Signals -/

/-- The bit of a variable, if it is one. -/
def bitOf : Var → Option ℕ
  | .re _ => none
  | .bit j => some j

/-- The variables of all terms, test by test and term by term. -/
def termVars (C : Instance) : List Var := C.1.flatMap fun T => T.1.map Prod.fst

/-- The variables `X`, `Y` of all outputs. -/
def outVars (C : Instance) : List Var := C.2.1.flatMap fun o => [Var.re o.1, Var.re o.2.1]

/-- The bits occurring in some test, in order of first occurrence. -/
def bitList (C : Instance) : List ℕ := ((termVars C).filterMap bitOf).dedup

/-- The variable of every signal. -/
def sigVars (C : Instance) : List Var := termVars C ++ (outVars C ++ (bitList C).map Var.bit)

/-- The number of terms. -/
def nT (C : Instance) : ℕ := (termVars C).length

/-- The number of outputs. -/
def nO (C : Instance) : ℕ := C.2.1.length

/-- The number of bits occurring in a test. -/
def nB (C : Instance) : ℕ := (bitList C).length

/-- The number of signals. -/
def nS (C : Instance) : ℕ := (sigVars C).length

/-- The variable of signal `a` (`re 0` out of range). -/
def sig (C : Instance) (a : ℕ) : Var := (sigVars C).getD a (.re 0)

/-- The first term copy of test `t`. -/
def off (C : Instance) (t : ℕ) : ℕ := ((C.1.take t).map fun T => T.1.length).sum

/-- The copy of term `l` of test `t`. -/
def tSig (C : Instance) (t l : ℕ) : ℕ := off C t + l

/-- The copy of the `X` variable of output `p`. -/
def xSig (C : Instance) (p : ℕ) : ℕ := nT C + 2 * p

/-- The copy of the `Y` variable of output `p`. -/
def ySig (C : Instance) (p : ℕ) : ℕ := nT C + 2 * p + 1

/-- The first root copy of a bit. -/
def bBase (C : Instance) : ℕ := nT C + 2 * nO C

/-- The bit with root `bBase C + i`. -/
def bitAt (C : Instance) (i : ℕ) : ℕ := (bitList C).getD i 0

/-- The root copy of bit `j` (read by the bit rows). -/
def bSig (C : Instance) (j : ℕ) : ℕ := bBase C + (bitList C).idxOf j

/-- The copies of a variable, in increasing order. -/
def copies (C : Instance) (v : Var) : List ℕ := (List.range (nS C)).filter fun a => sig C a = v

/-- The index of `a` among the copies of its variable (the number of earlier copies). -/
def rank (C : Instance) (a : ℕ) : ℕ := (List.range a).countP fun b => sig C b = sig C a

/-- The next copy of the variable of `a`. -/
def next (C : Instance) (a : ℕ) : Option ℕ :=
  (List.range' (a + 1) (nS C - (a + 1))).find? fun b => sig C b = sig C a

/-! ## The rows of `Σ'` -/

/-- The terms of a test, every term replaced by its copy (the copies start at `o`). -/
def copyTerms : List (Var × ℤ) → ℕ → List (ℕ × ℤ)
  | [], _ => []
  | w :: ws, o => (o, w.2) :: copyTerms ws (o + 1)

/-- The use rows of the tests `Ts`, numbered from `t`, whose copies start at `o`. -/
def useAux : List Test → ℕ → ℕ → List Row
  | [], _, _ => []
  | T :: Ts, t, o => ⟨.use t, copyTerms T.1 o, T.2⟩ :: useAux Ts (t + 1) (o + T.1.length)

/-- The use rows. -/
def useRows (C : Instance) : List Row := useAux C.1 0 0

/-- The two chain rows between `a` and its next copy (none for the last copy). -/
def chainPair (C : Instance) (a : ℕ) : List Row :=
  match next C a with
  | some b => [⟨.chain (rank C a) true, [(b, 1), (a, -1)], 0⟩,
      ⟨.chain (rank C a) false, [(a, 1), (b, -1)], 0⟩]
  | none => []

/-- The chain rows. -/
def chainRows (C : Instance) : List Row := (List.range (nS C)).flatMap (chainPair C)

/-- The two box rows of signal `a`. -/
def boxPair (a : ℕ) : List Row := [⟨.box true, [(a, 1)], -1⟩, ⟨.box false, [(a, -1)], -1⟩]

/-- The box rows. -/
def boxRows (C : Instance) : List Row := (List.range (nS C)).flatMap boxPair

/-- A bit as an integer. -/
def bitVal (b : Bool) : ℤ := if b then 1 else 0

/-- The two bit rows of bit `j` with value `b` on its root `s`. -/
def bitPair (s j : ℕ) (b : Bool) : List Row :=
  [⟨.bit j true, [(s, -1)], bitVal b⟩, ⟨.bit j false, [(s, 1)], -bitVal b⟩]

/-- The bit rows for the bit assignment `B`. -/
def bitRows (C : Instance) (B : ℕ → Bool) : List Row :=
  (List.range (nB C)).flatMap fun i => bitPair (bBase C + i) (bitAt C i) (B (bitAt C i))

/-- The rows that do not depend on the bits. -/
def fixedRows (C : Instance) : List Row := useRows C ++ chainRows C ++ boxRows C

/-- All rows of `Σ'` for the bit assignment `B`. -/
def rows (C : Instance) (B : ℕ → Bool) : List Row := fixedRows C ++ bitRows C B

/-- `u` solves `Σ'` with the bits `B`. -/
def Sol (C : Instance) (B : ℕ → Bool) (u : ℕ → ℝ) : Prop := ∀ r ∈ rows C B, r.eval u ≤ 0

/-- The number of rows of `L` in which signal `a` occurs. -/
def occ (L : List Row) (a : ℕ) : ℕ := L.countP fun r => a ∈ r.sigs

/-! ## Basic facts on the signals -/

variable {C : Instance}

theorem outFlat_length (O : List Out) :
    (O.flatMap fun o => [Var.re o.1, Var.re o.2.1]).length = 2 * O.length := by
  induction O with
  | nil => rfl
  | cons o O ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]
    ring

theorem nS_eq (C : Instance) : nS C = nT C + 2 * nO C + nB C := by
  simp only [nS, sigVars, List.length_append, List.length_map, outVars, outFlat_length, nT, nO,
    nB]
  ring

theorem bBase_add_lt {i : ℕ} (h : i < nB C) : bBase C + i < nS C := by
  rw [nS_eq, bBase]; omega

theorem nT_le : nT C ≤ nS C := by rw [nS_eq]; omega

theorem sig_of_get {a : ℕ} {v : Var} (h : (sigVars C)[a]? = some v) : sig C a = v := by
  simp [sig, List.getD_eq_getElem?_getD, h]

theorem sig_term {a : ℕ} (h : a < nT C) : (sigVars C)[a]? = (termVars C)[a]? := by
  rw [sigVars, List.getElem?_append_left h]

theorem outFlat_get (O : List Out) (p : ℕ) (hp : p < O.length) :
    (O.flatMap fun o => [Var.re o.1, Var.re o.2.1])[2 * p]? = some (.re O[p].1) ∧
      (O.flatMap fun o => [Var.re o.1, Var.re o.2.1])[2 * p + 1]? = some (.re O[p].2.1) := by
  induction O generalizing p with
  | nil => simp at hp
  | cons o O ih =>
    cases p with
    | zero => simp
    | succ q =>
      have h := ih q (by simpa using hp)
      simp only [List.flatMap_cons, List.cons_append, List.nil_append,
        show 2 * (q + 1) = 2 * q + 1 + 1 by ring, List.getElem?_cons_succ,
        List.getElem_cons_succ]
      exact h

theorem sig_xSig {p : ℕ} (hp : p < nO C) : sig C (xSig C p) = .re (C.2.1[p]'hp).1 := by
  apply sig_of_get
  have h1 : (termVars C).length ≤ xSig C p := by unfold xSig nT; omega
  have h2 : xSig C p - (termVars C).length < (outVars C).length := by
    rw [outVars, outFlat_length]; unfold xSig nT; unfold nO at hp; omega
  rw [sigVars, List.getElem?_append_right h1, List.getElem?_append_left h2,
    show xSig C p - (termVars C).length = 2 * p by unfold xSig nT; omega]
  exact (outFlat_get C.2.1 p hp).1

theorem sig_ySig {p : ℕ} (hp : p < nO C) : sig C (ySig C p) = .re (C.2.1[p]'hp).2.1 := by
  apply sig_of_get
  have h1 : (termVars C).length ≤ ySig C p := by unfold ySig nT; omega
  have h2 : ySig C p - (termVars C).length < (outVars C).length := by
    rw [outVars, outFlat_length]; unfold ySig nT; unfold nO at hp; omega
  rw [sigVars, List.getElem?_append_right h1, List.getElem?_append_left h2,
    show ySig C p - (termVars C).length = 2 * p + 1 by unfold ySig nT; omega]
  exact (outFlat_get C.2.1 p hp).2

theorem sig_bit {i : ℕ} (hi : i < nB C) : sig C (bBase C + i) = .bit (bitAt C i) := by
  apply sig_of_get
  have h1 : (termVars C).length ≤ bBase C + i := by unfold bBase nT; omega
  have h2 : (outVars C).length ≤ bBase C + i - (termVars C).length := by
    rw [outVars, outFlat_length]; unfold bBase nT nO; omega
  rw [sigVars, List.getElem?_append_right h1, List.getElem?_append_right h2,
    show bBase C + i - (termVars C).length - (outVars C).length = i by
      rw [outVars, outFlat_length]; unfold bBase nT nO; omega,
    List.getElem?_map, bitAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

theorem idxOf_lt {j : ℕ} (hj : j ∈ bitList C) : (bitList C).idxOf j < nB C :=
  List.idxOf_lt_length_iff.mpr hj

theorem bitAt_idxOf {j : ℕ} (hj : j ∈ bitList C) : bitAt C ((bitList C).idxOf j) = j := by
  rw [bitAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (idxOf_lt hj),
    List.getElem_idxOf]
  rfl

theorem bSig_lt {j : ℕ} (hj : j ∈ bitList C) : bSig C j < nS C := bBase_add_lt (idxOf_lt hj)

theorem sig_bSig {j : ℕ} (hj : j ∈ bitList C) : sig C (bSig C j) = .bit j := by
  rw [bSig, sig_bit (idxOf_lt hj), bitAt_idxOf hj]

/-- A bit carried by a signal occurs in a test. -/
theorem bit_mem {a j : ℕ} (ha : a < nS C) (h : sig C a = .bit j) : j ∈ bitList C := by
  have hv : Var.bit j ∈ sigVars C := by
    rw [← h, sig, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]
    exact List.getElem_mem ha
  simp only [sigVars, List.mem_append, List.mem_map, outVars, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, and_false, exists_false,
    false_or, Var.bit.injEq, exists_eq_right] at hv
  rcases hv with hv | hv
  · exact List.mem_dedup.mpr (List.mem_filterMap.mpr ⟨_, hv, rfl⟩)
  · exact hv

theorem mem_copies {v : Var} {a : ℕ} : a ∈ copies C v ↔ a < nS C ∧ sig C a = v := by
  simp [copies]

/-! ## The chain -/

theorem next_eq_some {a b : ℕ} :
    next C a = some b ↔
      a < b ∧ b < nS C ∧ sig C b = sig C a ∧ ∀ c, a < c → c < b → sig C c ≠ sig C a := by
  unfold next
  rw [List.find?_range'_eq_some]
  simp only [decide_eq_true_eq, List.mem_range'_1, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
    exact ⟨by omega, by omega, h1, fun c hc hcb => h4 c (by omega) hcb⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h3, ⟨by omega, by omega⟩, fun c hc hcb => h4 c (by omega) hcb⟩

/-- A later copy `b` of the variable of `a` gives a next copy `c ≤ b`. -/
theorem next_exists {a b : ℕ} (hab : a < b) (hb : b < nS C) (h : sig C b = sig C a) :
    ∃ c, next C a = some c ∧ c ≤ b := by
  cases hn : next C a with
  | none =>
    unfold next at hn
    rw [List.find?_range'_eq_none] at hn
    have := hn b (by omega) (by omega)
    simp [h] at this
  | some c =>
    refine ⟨c, rfl, ?_⟩
    obtain ⟨-, -, -, hc⟩ := next_eq_some.mp hn
    by_contra hcb
    exact hc b hab (by omega) h

theorem next_inj {a a' c : ℕ} (h : next C a = some c) (h' : next C a' = some c) : a = a' := by
  obtain ⟨h1, -, h3, h4⟩ := next_eq_some.mp h
  obtain ⟨h1', -, h3', h4'⟩ := next_eq_some.mp h'
  rcases lt_trichotomy a a' with hl | hl | hl
  · exact absurd (h3'.symm.trans h3) (h4 a' hl h1')
  · exact hl
  · exact absurd (h3.symm.trans h3') (h4' a hl h1)

theorem rank_le_next {a b : ℕ} (h : next C a = some b) (d : ℕ) (hd : a + 1 + d ≤ b) :
    (List.range (a + 1 + d)).countP (fun x => sig C x = sig C a) = rank C a + 1 := by
  obtain ⟨-, -, -, h4⟩ := next_eq_some.mp h
  induction d with
  | zero => simp [List.range_succ, List.countP_append, rank]
  | succ d ih =>
    rw [show a + 1 + (d + 1) = a + 1 + d + 1 by ring, List.range_succ, List.countP_append,
      ih (by omega)]
    simp [h4 (a + 1 + d) (by omega) (by omega)]

/-- Consecutive copies have consecutive ranks. -/
theorem rank_next {a b : ℕ} (h : next C a = some b) : rank C b = rank C a + 1 := by
  obtain ⟨h1, -, h3, -⟩ := next_eq_some.mp h
  have e := rank_le_next h (b - a - 1) (by omega)
  rw [show a + 1 + (b - a - 1) = b by omega] at e
  rw [rank, h3]
  exact e

theorem chainPair_some {a b : ℕ} (h : next C a = some b) :
    chainPair C a = [⟨.chain (rank C a) true, [(b, 1), (a, -1)], 0⟩,
      ⟨.chain (rank C a) false, [(a, 1), (b, -1)], 0⟩] := by
  simp [chainPair, h]

theorem chainPair_none {a : ℕ} (h : next C a = none) : chainPair C a = [] := by
  simp [chainPair, h]

/-! ## Counting occurrences -/

theorem sum_ite_le {l : List ℕ} (hl : l.Nodup) (p : ℕ → Prop) [DecidablePred p] (k : ℕ)
    (hp : ∀ x ∈ l, ∀ y ∈ l, p x → p y → x = y) :
    (l.map fun x => if p x then k else 0).sum ≤ k := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons]
    by_cases hx : p x
    · have z : (l.map fun x => if p x then k else 0).sum = 0 := by
        refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨y, hyl, rfl⟩ := List.mem_map.mp hy
        have : ¬ p y := fun hy' => hl.1 (by
          rw [hp x (by simp) y (by simp [hyl]) hx hy']
          exact hyl)
        simp [this]
      rw [z]
      simp [hx]
    · rw [if_neg hx, zero_add]
      exact ih hl.2 fun x hx y hy => hp x (by simp [hx]) y (by simp [hy])

theorem sum_le_of_ite {l : List ℕ} (hl : l.Nodup) (g : ℕ → ℕ) (p : ℕ → Prop) [DecidablePred p]
    (k : ℕ) (hg : ∀ x ∈ l, g x ≤ if p x then k else 0)
    (hp : ∀ x ∈ l, ∀ y ∈ l, p x → p y → x = y) : (l.map g).sum ≤ k :=
  (List.sum_le_sum hg).trans (sum_ite_le hl p k hp)

theorem occ_append (L L' : List Row) (a : ℕ) : occ (L ++ L') a = occ L a + occ L' a :=
  List.countP_append

theorem occ_flatMap (l : List ℕ) (f : ℕ → List Row) (a : ℕ) :
    occ (l.flatMap f) a = (l.map fun x => occ (f x) a).sum :=
  List.countP_flatMap

theorem copyTerms_fst (ws : List (Var × ℤ)) (o : ℕ) :
    (copyTerms ws o).map Prod.fst = List.range' o ws.length := by
  induction ws generalizing o with
  | nil => rfl
  | cons w ws ih => simp [copyTerms, ih, List.range'_succ]

theorem copyTerms_length (ws : List (Var × ℤ)) (o : ℕ) : (copyTerms ws o).length = ws.length := by
  simpa using congrArg List.length (copyTerms_fst ws o)

theorem copyTerms_snd (ws : List (Var × ℤ)) (o : ℕ) :
    (copyTerms ws o).map Prod.snd = ws.map Prod.snd := by
  induction ws generalizing o with
  | nil => rfl
  | cons w ws ih => simp [copyTerms, ih]

theorem mem_sigs_useAux {Ts : List Test} {t o a : ℕ} {r : Row} (hr : r ∈ useAux Ts t o)
    (ha : a ∈ r.sigs) : o ≤ a ∧ a < o + (Ts.flatMap fun T => T.1.map Prod.fst).length := by
  induction Ts generalizing t o with
  | nil => simp [useAux] at hr
  | cons T Ts ih =>
    simp only [useAux, List.mem_cons] at hr
    simp only [List.flatMap_cons, List.length_append, List.length_map]
    rcases hr with rfl | hr
    · simp only [Row.sigs, copyTerms_fst, List.mem_range'_1] at ha
      omega
    · have := ih hr
      omega

theorem occ_two_le (r₁ r₂ : Row) (c : ℕ) : occ [r₁, r₂] c ≤ 2 :=
  List.countP_le_length.trans (by simp)

theorem occ_two_zero {r₁ r₂ : Row} {c : ℕ} (h₁ : c ∉ r₁.sigs) (h₂ : c ∉ r₂.sigs) :
    occ [r₁, r₂] c = 0 := by
  simp [occ, h₁, h₂]

theorem occ_useAux (Ts : List Test) (t o a : ℕ) : occ (useAux Ts t o) a ≤ 1 := by
  induction Ts generalizing t o with
  | nil => simp [useAux, occ]
  | cons T Ts ih =>
    have ih' := ih (t + 1) (o + T.1.length)
    rw [useAux, occ, List.countP_cons]
    unfold occ at ih'
    by_cases ha : a ∈ (copyTerms T.1 o).map Prod.fst
    · have z : (useAux Ts (t + 1) (o + T.1.length)).countP (fun r => a ∈ r.sigs) = 0 := by
        refine List.countP_eq_zero.mpr fun r hr hra => ?_
        have := (mem_sigs_useAux hr (by simpa using hra)).1
        rw [copyTerms_fst, List.mem_range'_1] at ha
        omega
      have e : decide (a ∈ Row.sigs ⟨.use t, copyTerms T.1 o, T.2⟩) = true := decide_eq_true ha
      rw [e, z]
      simp
    · have e : decide (a ∈ Row.sigs ⟨.use t, copyTerms T.1 o, T.2⟩) = false := decide_eq_false ha
      rw [e]
      simpa using ih'

/-- Every signal occurs in at most one use row. -/
theorem occ_useRows_le (C : Instance) (a : ℕ) : occ (useRows C) a ≤ 1 := occ_useAux _ _ _ _

theorem occ_chainPair (a c : ℕ) :
    occ (chainPair C a) c ≤ (if a = c then 2 else 0) + (if next C a = some c then 2 else 0) := by
  cases h : next C a with
  | none => simp [chainPair_none h, occ]
  | some b =>
    rw [chainPair_some h]
    by_cases hac : a = c
    · rw [if_pos hac]
      exact (occ_two_le _ _ c).trans (Nat.le_add_right _ _)
    · by_cases hbc : b = c
      · rw [if_pos (congrArg some hbc)]
        exact (occ_two_le _ _ c).trans (Nat.le_add_left _ _)
      · rw [occ_two_zero] <;> simp [Row.sigs, Ne.symm hac, Ne.symm hbc]

/-- Every signal occurs in at most four chain rows. -/
theorem occ_chainRows_le (C : Instance) (c : ℕ) : occ (chainRows C) c ≤ 4 := by
  rw [chainRows, occ_flatMap]
  refine (List.sum_le_sum fun a _ => occ_chainPair a c).trans ?_
  rw [List.sum_map_add]
  have h1 := sum_ite_le (l := List.range (nS C)) List.nodup_range (fun a => a = c) 2
    (fun _ _ _ _ hx hy => hx.trans hy.symm)
  have h2 := sum_ite_le (l := List.range (nS C)) List.nodup_range (fun a => next C a = some c) 2
    (fun _ _ _ _ hx hy => next_inj hx hy)
  omega

/-- Every signal occurs in at most two box rows. -/
theorem occ_boxRows_le (C : Instance) (c : ℕ) : occ (boxRows C) c ≤ 2 := by
  rw [boxRows, occ_flatMap]
  refine sum_le_of_ite List.nodup_range _ (fun a => a = c) 2 (fun a _ => ?_)
    (fun _ _ _ _ hx hy => hx.trans hy.symm)
  by_cases h : a = c
  · rw [if_pos h]; exact occ_two_le _ _ c
  · rw [boxPair, occ_two_zero] <;> simp [Row.sigs, Ne.symm h]

/-- Every signal occurs in at most two bit rows. -/
theorem occ_bitRows_le (C : Instance) (B : ℕ → Bool) (c : ℕ) : occ (bitRows C B) c ≤ 2 := by
  rw [bitRows, occ_flatMap]
  refine sum_le_of_ite List.nodup_range _ (fun i => bBase C + i = c) 2 (fun i _ => ?_)
    (fun _ _ _ _ hx hy => by omega)
  by_cases h : bBase C + i = c
  · rw [if_pos h]; exact occ_two_le _ _ c
  · rw [bitPair, occ_two_zero] <;> simp [Row.sigs, Ne.symm h]

/-- **Bounded occurrence.** Every signal occurs in at most `1 + 4 + 2 + 2` rows of `Σ'`. -/
theorem occ_rows_le (C : Instance) (B : ℕ → Bool) (a : ℕ) : occ (rows C B) a ≤ 9 := by
  have := occ_useRows_le C a
  have := occ_chainRows_le C a
  have := occ_boxRows_le C a
  have := occ_bitRows_le C B a
  simp only [rows, fixedRows, occ_append]
  omega

/-! ## Shape of the rows -/

theorem useRows_sigs_lt {r : Row} (hr : r ∈ useRows C) {a : ℕ} (ha : a ∈ r.sigs) : a < nT C := by
  have := (mem_sigs_useAux hr ha).2
  rw [nT, termVars]
  omega

/-- All signals of all rows are signals of `Σ'`. -/
theorem sigs_lt {B : ℕ → Bool} {r : Row} (hr : r ∈ rows C B) {a : ℕ} (ha : a ∈ r.sigs) :
    a < nS C := by
  simp only [rows, fixedRows, List.mem_append, chainRows, boxRows, bitRows,
    List.mem_flatMap, List.mem_range] at hr
  rcases hr with ((hr | ⟨x, hx, hr⟩) | ⟨x, hx, hr⟩) | ⟨i, hi, hr⟩
  · exact (useRows_sigs_lt hr ha).trans_le nT_le
  · cases h : next C x with
    | none => simp [chainPair_none h] at hr
    | some b =>
      have hb := (next_eq_some.mp h).2.1
      rw [chainPair_some h] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp only [Row.sigs, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at ha <;> omega
  · simp only [boxPair, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp only [Row.sigs, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at ha <;> omega
  · have := bBase_add_lt (C := C) hi
    simp only [bitPair, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp only [Row.sigs, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at ha <;> omega

theorem mem_useAux {Ts : List Test} {t o : ℕ} {r : Row} (hr : r ∈ useAux Ts t o) :
    ∃ T ∈ Ts, ∃ o', r.terms = copyTerms T.1 o' ∧ r.const = T.2 := by
  induction Ts generalizing t o with
  | nil => simp [useAux] at hr
  | cons T Ts ih =>
    simp only [useAux, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact ⟨T, by simp, o, rfl, rfl⟩
    · obtain ⟨T', hT', o', h⟩ := ih hr
      exact ⟨T', by simp [hT'], o', h⟩

/-- For a core in normal form, every row has at most four terms, on distinct signals. -/
theorem rows_terms (hC : WF C) (B : ℕ → Bool) {r : Row} (hr : r ∈ rows C B) :
    r.terms.length ≤ 4 ∧ r.sigs.Nodup := by
  simp only [rows, fixedRows, List.mem_append, chainRows, boxRows, bitRows,
    List.mem_flatMap, List.mem_range] at hr
  rcases hr with ((hr | ⟨x, -, hr⟩) | ⟨x, -, hr⟩) | ⟨i, -, hr⟩
  · obtain ⟨T, hT, o, h, -⟩ := mem_useAux hr
    rw [Row.sigs, h, copyTerms_length, copyTerms_fst]
    exact ⟨(hC.1 T hT).1, List.nodup_range'⟩
  · cases h : next C x with
    | none => simp [chainPair_none h] at hr
    | some b =>
      have hb := (next_eq_some.mp h).1
      rw [chainPair_some h] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp [Row.sigs] <;> omega
  · simp only [boxPair, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [Row.sigs]
  · simp only [bitPair, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [Row.sigs]

/-! ## Indexing: term copies, use rows, ranks -/

theorem useAux_get (Ts : List Test) (t o k : ℕ) :
    (useAux Ts t o)[k]? = Ts[k]?.map fun T =>
      ⟨.use (t + k), copyTerms T.1 (o + ((Ts.take k).map fun T => T.1.length).sum), T.2⟩ := by
  induction Ts generalizing t o k with
  | nil => rfl
  | cons T Ts ih =>
    cases k with
    | zero => simp [useAux]
    | succ k =>
      rw [useAux, List.getElem?_cons_succ, ih, List.getElem?_cons_succ]
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc,
        Nat.add_comm 1 k]

/-- Use row number `t` is core test number `t`, its term `l` replaced by the copy
`tSig C t l = off C t + l`. -/
theorem useRows_get (t : ℕ) :
    (useRows C)[t]? = C.1[t]?.map fun T => ⟨.use t, copyTerms T.1 (off C t), T.2⟩ := by
  rw [useRows, useAux_get]
  simp [off]

theorem copyTerms_get (ws : List (Var × ℤ)) (o l : ℕ) :
    (copyTerms ws o)[l]? = ws[l]?.map fun w => (o + l, w.2) := by
  induction ws generalizing o l with
  | nil => rfl
  | cons w ws ih =>
    cases l with
    | zero => simp [copyTerms]
    | succ l =>
      rw [copyTerms, List.getElem?_cons_succ, ih, List.getElem?_cons_succ]
      simp only [Nat.add_assoc, Nat.add_comm 1 l]

theorem flatMap_get (Ts : List Test) (t l : ℕ) (ht : t < Ts.length)
    (hl : l < (Ts[t]'ht).1.length) :
    (Ts.flatMap fun T => T.1.map Prod.fst)[((Ts.take t).map fun T => T.1.length).sum + l]? =
      some ((Ts[t]'ht).1[l]'hl).1 := by
  induction Ts generalizing t with
  | nil => simp at ht
  | cons T Ts ih =>
    cases t with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add, List.flatMap_cons]
      rw [List.getElem?_append_left (by simpa using hl), List.getElem?_map,
        List.getElem?_eq_getElem (by simpa using hl)]
      rfl
    | succ t =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons]
      rw [Nat.add_assoc, List.getElem?_append_right (by simp), List.length_map,
        Nat.add_sub_cancel_left]
      exact ih t (by simpa using ht) hl

theorem getElem?_append_of_some {l l' : List Var} {i : ℕ} {v : Var} (h : l[i]? = some v) :
    (l ++ l')[i]? = some v := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]

/-- The copy of term `l` of test `t` carries the variable of that term. -/
theorem sig_tSig {t l : ℕ} (ht : t < C.1.length) (hl : l < (C.1[t]'ht).1.length) :
    sig C (tSig C t l) = ((C.1[t]'ht).1[l]'hl).1 :=
  sig_of_get (getElem?_append_of_some (flatMap_get C.1 t l ht hl))

theorem tSig_lt {t l : ℕ} (ht : t < C.1.length) (hl : l < (C.1[t]'ht).1.length) :
    tSig C t l < nS C := by
  have h := (List.getElem?_eq_some_iff.mp (flatMap_get C.1 t l ht hl)).1
  have := nT_le (C := C)
  rw [nT, termVars] at this
  exact (show tSig C t l < _ from h).trans_le this

/-- `rank C a` is the position of `a` in the list of the copies of its variable. -/
theorem copies_rank {a : ℕ} (ha : a < nS C) : (copies C (sig C a))[rank C a]? = some a := by
  obtain ⟨k, hk⟩ : ∃ k, nS C = a + (k + 1) := ⟨nS C - a - 1, by omega⟩
  have hr : rank C a = ((List.range a).filter fun b => sig C b = sig C a).length :=
    List.countP_eq_length_filter
  rw [copies, hk, List.range_add, List.range_succ_eq_map, List.map_cons, List.filter_append,
    List.filter_cons_of_pos (by simp), List.getElem?_append_right hr.ge, ← hr, Nat.sub_self]
  simp

/-- The chain rows at a signal `c` have the ranks `rank C c` (as the lower copy) or
`rank C c - 1` (as the upper copy); in particular the two chain pairs at `c` have different
parities. -/
theorem chain_role {r : Row} (hr : r ∈ chainRows C) {c : ℕ} (hc : c ∈ r.sigs) :
    ∃ i up, r.role = .chain i up ∧ (i = rank C c ∨ i + 1 = rank C c) := by
  simp only [chainRows, List.mem_flatMap] at hr
  obtain ⟨a, -, hr⟩ := hr
  cases h : next C a with
  | none => simp [chainPair_none h] at hr
  | some b =>
    rw [chainPair_some h] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;>
    · simp only [Row.sigs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      refine ⟨rank C a, _, rfl, ?_⟩
      rcases hc with rfl | rfl
      · first
        | exact Or.inr (rank_next h).symm
        | exact Or.inl rfl
      · first
        | exact Or.inl rfl
        | exact Or.inr (rank_next h).symm

end Hull.Core.Expand
