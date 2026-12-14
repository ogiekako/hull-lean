import Cham.Vertex
import Cham.Geom

/-!
# The locking conditions as clauses of atoms

For template pieces `K i` given by integer half-planes `n ⬝ x ≤ c`, the conditions of the locking
lemma on the translations `t` and a tolerance `q` are written as clauses of atoms in `(q, t)`:
box bounds, a large translation, pairwise separation of the pieces moved inward by `q` (two
eliminated variables), and midpoints of pairs of pieces in some piece moved outward by `q`
(four eliminated variables, one clause for each choice of a violated half-plane per piece).
-/

namespace Hull.Cham

open Set

noncomputable section

namespace Atom

variable {d : ℕ}

/-- Elimination of the last `k` variables. -/
def elimN : (k : ℕ) → List (Atom (d + k)) → List (Atom d)
  | 0, L => L
  | k + 1, L => elimN k (elim L)

theorem elimN_iff : ∀ (k : ℕ) (L : List (Atom (d + k))) (y : Fin d → ℝ),
    (∃ w : Fin k → ℝ, ∀ l ∈ L, l.Holds (Fin.append y w)) ↔ ∀ l ∈ elimN k L, l.Holds y
  | 0, L, y => by
    have e : ∀ w : Fin 0 → ℝ, Fin.append y w = y := fun w => funext fun i => Fin.append_left y w i
    simp only [elimN, e]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Fin.elim0, h⟩⟩
  | k + 1, L, y => by
    rw [elimN, ← elimN_iff k (elim L) y]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨Fin.init w, (elim_iff L _).1 ⟨w (Fin.last k), fun l hl => ?_⟩⟩
      rw [← Fin.append_snoc, Fin.snoc_init_self]
      exact hw l hl
    · rintro ⟨w, hw⟩
      obtain ⟨x, hx⟩ := (elim_iff L _).2 hw
      exact ⟨Fin.snoc w x, fun l hl => by rw [Fin.append_snoc]; exact hx l hl⟩

/-- The coefficient bound after `k` eliminations. -/
def iterBound (k M : ℕ) : ℕ := Nat.iterate (fun M => 2 * M ^ 2) k M

theorem elimN_bound : ∀ (k : ℕ) {M : ℕ} {L : List (Atom (d + k))}, Bound M L →
    Bound (iterBound k M) (elimN k L)
  | 0, _, _, h => h
  | k + 1, _, L, h => by
    exact elimN_bound k (elim_bound h)

theorem bound_mono {M M' : ℕ} (hM : M ≤ M') {L : List (Atom d)} (h : Bound M L) :
    Bound M' L := fun l hl i => (h l hl i).trans (by exact_mod_cast hM)

theorem bound_neg {M : ℕ} {L : List (Atom d)} (h : Bound M L) : Bound M (L.map neg) := by
  intro l hl i
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  simpa [neg] using h l' hl' i

end Atom

theorem iterBound_mono (k : ℕ) {M M' : ℕ} (h : M ≤ M') :
    Atom.iterBound k M ≤ Atom.iterBound k M' := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [Atom.iterBound, Function.iterate_succ_apply'] at ih ⊢
    gcongr

theorem le_iterBound (k M : ℕ) : M ≤ Atom.iterBound k M := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [Atom.iterBound, Function.iterate_succ_apply'] at ih ⊢
    nlinarith

theorem iterBound_le_succ (k M : ℕ) : Atom.iterBound k M ≤ Atom.iterBound (k + 1) M := by
  simp only [Atom.iterBound, Function.iterate_succ_apply']
  have := Nat.le_self_pow (n := 2) (by norm_num) (Atom.iterBound k M)
  simp only [Atom.iterBound] at this
  nlinarith

/-! ## Variables -/

/-- Integer half-planes `n ⬝ x ≤ c`. -/
abbrev HRep := List ((Fin 2 → ℤ) × ℤ)

def dotZ (n : Fin 2 → ℤ) (x : P) : ℝ := (n 0 : ℝ) * x 0 + (n 1 : ℝ) * x 1

def l1 (n : Fin 2 → ℤ) : ℤ := |n 0| + |n 1|

theorem dotZ_sub (n : Fin 2 → ℤ) (x y : P) : dotZ n (x - y) = dotZ n x - dotZ n y := by
  simp [dotZ]; ring

theorem dotZ_add (n : Fin 2 → ℤ) (x y : P) : dotZ n (x + y) = dotZ n x + dotZ n y := by
  simp [dotZ]; ring

theorem dotZ_smul (n : Fin 2 → ℤ) (a : ℝ) (x : P) : dotZ n (a • x) = a * dotZ n x := by
  simp [dotZ]; ring

theorem abs_dotZ_le (n : Fin 2 → ℤ) (x : P) : |dotZ n x| ≤ (l1 n : ℝ) * ‖x‖ := by
  have h0 : |x 0| ≤ ‖x‖ := by simpa using norm_le_pi_norm x 0
  have h1 : |x 1| ≤ ‖x‖ := by simpa using norm_le_pi_norm x 1
  calc |dotZ n x| ≤ |(n 0 : ℝ)| * |x 0| + |(n 1 : ℝ)| * |x 1| := by
        unfold dotZ; rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ |(n 0 : ℝ)| * ‖x‖ + |(n 1 : ℝ)| * ‖x‖ := by gcongr
    _ = (l1 n : ℝ) * ‖x‖ := by simp [l1]; ring

/-- `none` is the tolerance `q`; `some (i, c)` is coordinate `c` of the translation of `i`. -/
abbrev Var (N : ℕ) := Option (Fin N × Fin 2)

def dim (N : ℕ) : ℕ := 2 * N + 1

variable {N : ℕ}

theorem card_var : Fintype.card (Var N) = dim N := by
  simp [dim, Fintype.card_option, Fintype.card_prod]; ring

noncomputable def ev : Var N ≃ Fin (dim N) := Fintype.equivFinOfCardEq card_var

def qOf (y : Fin (dim N) → ℝ) : ℝ := y (ev none)

def tOf (y : Fin (dim N) → ℝ) (i : Fin N) : P := fun c => y (ev (some (i, c)))

/-- The form `a * q`. -/
def qf (a : ℤ) : Var N → ℤ := fun v => v.elim a fun _ => 0

/-- The form `n ⬝ t i`. -/
def tf (i : Fin N) (n : Fin 2 → ℤ) : Var N → ℤ := fun v => v.elim 0 fun ic => if ic.1 = i then n ic.2 else 0

/-- The value of a form. -/
def fval (f : Var N → ℤ) (y : Fin (dim N) → ℝ) : ℝ := ∑ v, (f v : ℝ) * y (ev v)

theorem fval_add (f g : Var N → ℤ) (y : Fin (dim N) → ℝ) :
    fval (f + g) y = fval f y + fval g y := by
  simp [fval, add_mul, Finset.sum_add_distrib]

theorem fval_sub (f g : Var N → ℤ) (y : Fin (dim N) → ℝ) :
    fval (f - g) y = fval f y - fval g y := by
  simp [fval, sub_mul, Finset.sum_sub_distrib]

theorem fval_smul (a : ℤ) (f : Var N → ℤ) (y : Fin (dim N) → ℝ) :
    fval (a • f) y = a * fval f y := by
  simp only [fval, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Finset.mul_sum, mul_assoc]

theorem fval_qf (a : ℤ) (y : Fin (dim N) → ℝ) : fval (qf a) y = a * qOf y := by
  simp [fval, qf, Fintype.sum_option, qOf]

theorem fval_tf (i : Fin N) (n : Fin 2 → ℤ) (y : Fin (dim N) → ℝ) :
    fval (tf i n) y = dotZ n (tOf y i) := by
  simp only [fval, tf, Fintype.sum_option, Option.elim, Int.cast_zero, zero_mul, zero_add,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [Finset.sum_add_distrib]
  simp [ite_mul, dotZ, tOf]

/-- A base atom. -/
noncomputable def bAtom (f : Var N → ℤ) (c : ℤ) (s : Bool) : Atom (dim N) :=
  ⟨fun j => f (ev.symm j), c, s⟩

theorem val_bAtom (f : Var N → ℤ) (c : ℤ) (s : Bool) (y : Fin (dim N) → ℝ) :
    (bAtom f c s).val y = fval f y + c := by
  simp only [Atom.val, bAtom, fval]
  congr 1
  rw [← Equiv.sum_comp ev]
  simp

/-- An atom with `k` extra variables. -/
noncomputable def mkAtom {k : ℕ} (f : Var N → ℤ) (g : Fin k → ℤ) (c : ℤ) (s : Bool) :
    Atom (dim N + k) :=
  ⟨Fin.append (bAtom f c s).a g, c, s⟩

theorem val_mkAtom {k : ℕ} (f : Var N → ℤ) (g : Fin k → ℤ) (c : ℤ) (s : Bool)
    (y : Fin (dim N) → ℝ) (w : Fin k → ℝ) :
    (mkAtom f g c s).val (Fin.append y w) = fval f y + ∑ m, (g m : ℝ) * w m + c := by
  have := val_bAtom f c s y
  have hc : (bAtom f c s).c = c := rfl
  simp only [Atom.val, mkAtom, Fin.sum_univ_add, Fin.append_left, Fin.append_right, hc] at this ⊢
  linarith

theorem holds_iff (l : Atom d) (y : Fin d → ℝ) :
    l.Holds y ↔ (if l.strict then l.val y < 0 else l.val y ≤ 0) := Iff.rfl

/-! ## The conditions -/

/-- `x` lies in the translate by `t` with every half-plane moved inward by `q ‖n‖₁`, strictly. -/
def Inner (L : HRep) (t : P) (q : ℝ) (x : P) : Prop :=
  ∀ p ∈ L, dotZ p.1 (x - t) < p.2 - q * l1 p.1

/-- `x` lies in the translate by `t` with every half-plane moved outward by `q ‖n‖₁`. -/
def Outer (L : HRep) (t : P) (q : ℝ) (x : P) : Prop :=
  ∀ p ∈ L, dotZ p.1 (x - t) ≤ p.2 + q * l1 p.1

/-- The conditions of the locking lemma: box bounds, the first piece fixed, a translation of
size at least `1 / E`, separation of the pieces moved inward by `q`, and midpoints of pairs of
pieces in some piece moved outward by `q`. -/
def Good (K : Fin N → HRep) (i₀ : Fin N) (R E : ℕ) (y : Fin (dim N) → ℝ) : Prop :=
  (0 ≤ qOf y ∧ qOf y ≤ 1) ∧ (∀ i c, |tOf y i c| ≤ R) ∧ (∀ c, tOf y i₀ c = 0) ∧
  (∃ i c, 1 ≤ (E : ℝ) * |tOf y i c|) ∧
  (∀ i j, i ≠ j → ∀ x, ¬(Inner (K i) (tOf y i) (qOf y) x ∧ Inner (K j) (tOf y j) (qOf y) x)) ∧
  (∀ i j, ∀ a b : P, Outer (K i) 0 0 a → Outer (K j) 0 0 b →
    ∃ k, Outer (K k) (tOf y k) (qOf y) ((1 / 2 : ℝ) • (a + tOf y i + b + tOf y j)))

theorem dotZ_single (c : Fin 2) (a : ℤ) (x : P) : dotZ (Pi.single c a) x = a * x c := by
  fin_cases c <;> simp [dotZ]

theorem sum_two (n : Fin 2 → ℤ) (x : P) : ∑ m, (n m : ℝ) * x m = dotZ n x := by
  simp [Fin.sum_univ_two, dotZ]

/-! ## Atoms -/

def innerAtoms (L : HRep) (i : Fin N) : List (Atom (dim N + 2)) :=
  L.map fun p => mkAtom (qf (l1 p.1) - tf i p.1) p.1 (-p.2) true

theorem inner_iff_atoms (L : HRep) (i : Fin N) (y : Fin (dim N) → ℝ) (x : P) :
    Inner L (tOf y i) (qOf y) x ↔ ∀ l ∈ innerAtoms L i, l.Holds (Fin.append y x) := by
  simp only [Inner, innerAtoms, List.forall_mem_map]
  refine forall₂_congr fun p _ => ?_
  rw [holds_iff, val_mkAtom, sum_two, fval_sub, fval_qf, fval_tf, dotZ_sub]
  simp only [mkAtom, if_true, Int.cast_neg]
  constructor <;> intro h <;> linarith

def sepClause (K : Fin N → HRep) (i j : Fin N) : List (Atom (dim N)) :=
  (Atom.elimN 2 (innerAtoms (K i) i ++ innerAtoms (K j) j)).map Atom.neg

theorem sepClause_iff (K : Fin N → HRep) (i j : Fin N) (y : Fin (dim N) → ℝ) :
    (∃ l ∈ sepClause K i j, l.Holds y) ↔
      ∀ x, ¬(Inner (K i) (tOf y i) (qOf y) x ∧ Inner (K j) (tOf y j) (qOf y) x) := by
  constructor
  · rintro ⟨l, hl, hh⟩ x ⟨h1, h2⟩
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    rw [Atom.holds_neg] at hh
    apply hh
    refine (Atom.elimN_iff 2 _ y).1 ⟨x, fun l hl => ?_⟩ l' hl'
    rcases List.mem_append.1 hl with h | h
    · exact (inner_iff_atoms _ _ y x).1 h1 l h
    · exact (inner_iff_atoms _ _ y x).1 h2 l h
  · intro h
    by_contra hno
    have hall : ∀ l ∈ Atom.elimN 2 (innerAtoms (K i) i ++ innerAtoms (K j) j), l.Holds y :=
      fun l hl => by
        by_contra hn
        exact hno ⟨Atom.neg l, List.mem_map.2 ⟨l, hl, rfl⟩, (Atom.holds_neg l y).2 hn⟩
    obtain ⟨x, hx⟩ := (Atom.elimN_iff 2 _ y).2 hall
    exact h x ⟨(inner_iff_atoms _ _ y x).2 fun l hl => hx l (List.mem_append_left _ hl),
      (inner_iff_atoms _ _ y x).2 fun l hl => hx l (List.mem_append_right _ hl)⟩

def aOf (w : Fin 4 → ℝ) : P := ![w 0, w 1]
def bOf (w : Fin 4 → ℝ) : P := ![w 2, w 3]
def wOf (a b : P) : Fin 4 → ℝ := ![a 0, a 1, b 0, b 1]

theorem aOf_wOf (a b : P) : aOf (wOf a b) = a := by
  ext c; fin_cases c <;> rfl

theorem bOf_wOf (a b : P) : bOf (wOf a b) = b := by
  ext c; fin_cases c <;> rfl

theorem fval_zero (y : Fin (dim N) → ℝ) : fval (0 : Var N → ℤ) y = 0 := by simp [fval]

def memA (L : HRep) : List (Atom (dim N + 4)) :=
  L.map fun p => mkAtom 0 ![p.1 0, p.1 1, 0, 0] (-p.2) false

def memB (L : HRep) : List (Atom (dim N + 4)) :=
  L.map fun p => mkAtom 0 ![0, 0, p.1 0, p.1 1] (-p.2) false

theorem memA_iff (L : HRep) (y : Fin (dim N) → ℝ) (w : Fin 4 → ℝ) :
    (∀ l ∈ memA (N := N) L, l.Holds (Fin.append y w)) ↔ Outer L 0 0 (aOf w) := by
  simp only [Outer, memA, List.forall_mem_map]
  refine forall₂_congr fun p _ => ?_
  rw [holds_iff, val_mkAtom, fval_zero]
  simp only [mkAtom, Bool.false_eq_true, if_false, Fin.sum_univ_four, sub_zero, zero_mul,
    add_zero, zero_add, Int.cast_neg]
  simp [dotZ, aOf]

theorem memB_iff (L : HRep) (y : Fin (dim N) → ℝ) (w : Fin 4 → ℝ) :
    (∀ l ∈ memB (N := N) L, l.Holds (Fin.append y w)) ↔ Outer L 0 0 (bOf w) := by
  simp only [Outer, memB, List.forall_mem_map]
  refine forall₂_congr fun p _ => ?_
  rw [holds_iff, val_mkAtom, fval_zero]
  simp only [mkAtom, Bool.false_eq_true, if_false, Fin.sum_univ_four, sub_zero, zero_mul,
    add_zero, zero_add, Int.cast_neg]
  simp [dotZ, bOf]

/-- The midpoint of `a + t i` and `b + t j`. -/
def mid (y : Fin (dim N) → ℝ) (i j : Fin N) (a b : P) : P := (1 / 2 : ℝ) • (a + tOf y i + b + tOf y j)

def violAtom (i j k : Fin N) (p : (Fin 2 → ℤ) × ℤ) : Atom (dim N + 4) :=
  mkAtom (qf (2 * l1 p.1) - tf i p.1 - tf j p.1 + (2 : ℤ) • tf k p.1)
    ![-p.1 0, -p.1 1, -p.1 0, -p.1 1] (2 * p.2) true

theorem viol_iff (i j k : Fin N) (p : (Fin 2 → ℤ) × ℤ) (y : Fin (dim N) → ℝ) (w : Fin 4 → ℝ) :
    (violAtom i j k p).Holds (Fin.append y w) ↔
      (p.2 : ℝ) + qOf y * l1 p.1 < dotZ p.1 (mid y i j (aOf w) (bOf w) - tOf y k) := by
  rw [holds_iff, violAtom, val_mkAtom]
  simp only [mkAtom, if_true, fval_add, fval_sub, fval_smul, fval_qf, fval_tf,
    Fin.sum_univ_four, mid, dotZ_sub, dotZ_smul, dotZ_add]
  simp [dotZ, aOf, bOf]
  constructor <;> intro h <;> linarith

/-- A choice of one half-plane of each piece. -/
abbrev Choice (K : Fin N → HRep) := (k : Fin N) → Fin (K k).length

def midAtoms (K : Fin N → HRep) (i j : Fin N) (χ : Choice K) : List (Atom (dim N + 4)) :=
  memA (K i) ++ memB (K j) ++ (List.finRange N).map fun k => violAtom i j k ((K k).get (χ k))

def midClause (K : Fin N → HRep) (i j : Fin N) (χ : Choice K) : List (Atom (dim N)) :=
  (Atom.elimN 4 (midAtoms K i j χ)).map Atom.neg

theorem midClause_iff (K : Fin N → HRep) (i j : Fin N) (y : Fin (dim N) → ℝ) :
    (∀ χ : Choice K, ∃ l ∈ midClause K i j χ, l.Holds y) ↔
      ∀ a b : P, Outer (K i) 0 0 a → Outer (K j) 0 0 b →
        ∃ k, Outer (K k) (tOf y k) (qOf y) (mid y i j a b) := by
  have hatoms : ∀ χ w, (∀ l ∈ midAtoms K i j χ, l.Holds (Fin.append y w)) ↔
      Outer (K i) 0 0 (aOf w) ∧ Outer (K j) 0 0 (bOf w) ∧ ∀ k,
        ((K k).get (χ k)).2 + qOf y * l1 ((K k).get (χ k)).1 <
          dotZ ((K k).get (χ k)).1 (mid y i j (aOf w) (bOf w) - tOf y k) := by
    intro χ w
    simp only [midAtoms, List.forall_mem_append, memA_iff, memB_iff, List.forall_mem_map,
      List.mem_finRange, true_implies, viol_iff, and_assoc]
  constructor
  · intro hχ a b ha hb
    by_contra hno
    push Not at hno
    have hc : ∀ k, ∃ n : Fin (K k).length, ((K k).get n).2 + qOf y * l1 ((K k).get n).1 <
        dotZ ((K k).get n).1 (mid y i j a b - tOf y k) := by
      intro k
      obtain ⟨p, hp, hlt⟩ : ∃ p ∈ K k, (p.2 : ℝ) + qOf y * l1 p.1 <
          dotZ p.1 (mid y i j a b - tOf y k) := by
        have := hno k
        simp only [Outer, not_forall, not_le, exists_prop] at this
        exact this
      obtain ⟨n, rfl⟩ := List.mem_iff_get.1 hp
      exact ⟨n, hlt⟩
    choose χ hχ' using hc
    obtain ⟨l, hl, hh⟩ := hχ χ
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    rw [Atom.holds_neg] at hh
    apply hh
    refine (Atom.elimN_iff 4 _ y).1 ⟨wOf a b, ?_⟩ l' hl'
    rw [hatoms, aOf_wOf, bOf_wOf]
    exact ⟨ha, hb, hχ'⟩
  · intro h χ
    by_contra hno
    have hall : ∀ l ∈ Atom.elimN 4 (midAtoms K i j χ), l.Holds y := fun l hl => by
      by_contra hn
      exact hno ⟨Atom.neg l, List.mem_map.2 ⟨l, hl, rfl⟩, (Atom.holds_neg l y).2 hn⟩
    obtain ⟨w, hw⟩ := (Atom.elimN_iff 4 _ y).2 hall
    obtain ⟨ha, hb, hv⟩ := (hatoms χ w).1 hw
    obtain ⟨k, hk⟩ := h _ _ ha hb
    have := hk _ (List.get_mem (K k) (χ k))
    linarith [hv k]

/-! ## All clauses -/

def allIC (N : ℕ) : List (Fin N × Fin 2) := (Finset.univ : Finset (Fin N × Fin 2)).toList

def allPairs (N : ℕ) : List (Fin N × Fin N) := (Finset.univ : Finset (Fin N × Fin N)).toList

def unitClauses (i₀ : Fin N) (R : ℕ) : List (List (Atom (dim N))) :=
  [[bAtom (qf 1) (-1) false], [bAtom (qf (-1)) 0 false]] ++
    (allIC N).flatMap (fun ic => [[bAtom (tf ic.1 (Pi.single ic.2 1)) (-R) false],
      [bAtom (tf ic.1 (Pi.single ic.2 (-1))) (-R) false]]) ++
    (List.finRange 2).flatMap (fun c => [[bAtom (tf i₀ (Pi.single c 1)) 0 false],
      [bAtom (tf i₀ (Pi.single c (-1))) 0 false]])

def etaClause (E : ℕ) : List (Atom (dim N)) :=
  (allIC N).flatMap fun ic => [bAtom (tf ic.1 (Pi.single ic.2 (-(E : ℤ)))) 1 false,
    bAtom (tf ic.1 (Pi.single ic.2 (E : ℤ))) 1 false]

/-- The clauses of the locking conditions. -/
def clauses (K : Fin N → HRep) (i₀ : Fin N) (R E : ℕ) : List (List (Atom (dim N))) :=
  unitClauses i₀ R ++ [etaClause E] ++
    ((allPairs N).filter (fun p => p.1 ≠ p.2)).map (fun p => sepClause K p.1 p.2) ++
    (allPairs N).flatMap (fun p => (Finset.univ : Finset (Choice K)).toList.map
      (midClause K p.1 p.2))

theorem holds_bAtom (f : Var N → ℤ) (c : ℤ) (y : Fin (dim N) → ℝ) :
    (bAtom f c false).Holds y ↔ fval f y + c ≤ 0 := by
  rw [holds_iff, val_bAtom]; simp [bAtom]

theorem sat_append (A B : List (List (Atom d))) (y : Fin d → ℝ) :
    Sat (A ++ B) y ↔ Sat A y ∧ Sat B y := List.forall_mem_append

theorem sat_pair (l₁ l₂ : Atom d) (y : Fin d → ℝ) :
    Sat [[l₁], [l₂]] y ↔ l₁.Holds y ∧ l₂.Holds y := by
  simp [Sat]

theorem sat_flatMap {α : Type} (L : List α) (f : α → List (List (Atom d))) (y : Fin d → ℝ) :
    Sat (L.flatMap f) y ↔ ∀ a ∈ L, Sat (f a) y := List.forall_mem_flatMap

theorem sat_map {α : Type} (L : List α) (f : α → List (Atom d)) (y : Fin d → ℝ) :
    Sat (L.map f) y ↔ ∀ a ∈ L, ∃ l ∈ f a, l.Holds y := List.forall_mem_map

theorem fval_unit (i : Fin N) (c : Fin 2) (a : ℤ) (y : Fin (dim N) → ℝ) :
    fval (tf i (Pi.single c a)) y = a * tOf y i c := by
  rw [fval_tf, dotZ_single]

theorem sat_unit (i₀ : Fin N) (R : ℕ) (y : Fin (dim N) → ℝ) :
    Sat (unitClauses i₀ R) y ↔
      (0 ≤ qOf y ∧ qOf y ≤ 1) ∧ (∀ i c, |tOf y i c| ≤ R) ∧ (∀ c, tOf y i₀ c = 0) := by
  simp only [unitClauses, sat_append, sat_pair, sat_flatMap, holds_bAtom, fval_qf, fval_unit,
    allIC, Finset.mem_toList, Finset.mem_univ, List.mem_finRange, true_implies, Prod.forall]
  push_cast
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, hb⟩, hf⟩
    refine ⟨⟨by linarith, by linarith⟩, fun i c => abs_le.2 ⟨by linarith [(hb i c).2],
      by linarith [(hb i c).1]⟩, fun c => by linarith [(hf c).1, (hf c).2]⟩
  · rintro ⟨⟨h1, h2⟩, hb, hf⟩
    refine ⟨⟨⟨by linarith, by linarith⟩, fun i c => ⟨by linarith [(abs_le.1 (hb i c)).2],
      by linarith [(abs_le.1 (hb i c)).1]⟩⟩, fun c => ⟨by rw [hf c]; norm_num,
      by rw [hf c]; norm_num⟩⟩

theorem eta_iff (E : ℕ) (y : Fin (dim N) → ℝ) :
    (∃ l ∈ etaClause (N := N) E, l.Holds y) ↔ ∃ i c, 1 ≤ (E : ℝ) * |tOf y i c| := by
  simp only [etaClause, List.mem_flatMap, allIC, Finset.mem_toList, Finset.mem_univ, true_and,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨l, ⟨⟨i, c⟩, rfl | rfl⟩, hl⟩
    · rw [holds_bAtom, fval_unit] at hl
      refine ⟨i, c, ?_⟩
      push_cast at hl
      have := mul_le_mul_of_nonneg_left (le_abs_self (tOf y i c)) (Nat.cast_nonneg (α := ℝ) E)
      linarith
    · rw [holds_bAtom, fval_unit] at hl
      refine ⟨i, c, ?_⟩
      push_cast at hl
      have := mul_le_mul_of_nonneg_left (neg_le_abs (tOf y i c)) (Nat.cast_nonneg (α := ℝ) E)
      linarith
  · rintro ⟨i, c, h⟩
    rcases le_or_gt 0 (tOf y i c) with ht | ht
    · rw [abs_of_nonneg ht] at h
      refine ⟨_, ⟨(i, c), Or.inl rfl⟩, ?_⟩
      rw [holds_bAtom, fval_unit]; push_cast; linarith
    · rw [abs_of_neg ht] at h
      refine ⟨_, ⟨(i, c), Or.inr rfl⟩, ?_⟩
      rw [holds_bAtom, fval_unit]; push_cast; linarith

theorem sat_sep (K : Fin N → HRep) (y : Fin (dim N) → ℝ) :
    Sat (((allPairs N).filter (fun p => p.1 ≠ p.2)).map (fun p => sepClause K p.1 p.2)) y ↔
      ∀ i j, i ≠ j → ∀ x, ¬(Inner (K i) (tOf y i) (qOf y) x ∧ Inner (K j) (tOf y j) (qOf y) x) := by
  rw [sat_map]
  simp only [List.mem_filter, allPairs, Finset.mem_toList, Finset.mem_univ, true_and,
    decide_eq_true_eq, Prod.forall, sepClause_iff]

theorem sat_mid (K : Fin N → HRep) (y : Fin (dim N) → ℝ) :
    Sat ((allPairs N).flatMap (fun p => (Finset.univ : Finset (Choice K)).toList.map
      (midClause K p.1 p.2))) y ↔
      ∀ i j, ∀ a b : P, Outer (K i) 0 0 a → Outer (K j) 0 0 b →
        ∃ k, Outer (K k) (tOf y k) (qOf y) (mid y i j a b) := by
  rw [sat_flatMap]
  simp only [sat_map, allPairs, Finset.mem_toList, Finset.mem_univ, true_implies, Prod.forall,
    midClause_iff]

theorem good_iff_sat (K : Fin N → HRep) (i₀ : Fin N) (R E : ℕ) (y : Fin (dim N) → ℝ) :
    Sat (clauses K i₀ R E) y ↔ Good K i₀ R E y := by
  have he : Sat [etaClause (N := N) E] y ↔ ∃ l ∈ etaClause (N := N) E, l.Holds y := by
    simp [Sat]
  rw [clauses, sat_append, sat_append, sat_append, sat_unit, he, eta_iff, sat_sep, sat_mid]
  simp only [Good, mid, and_assoc]

/-- The set of good parameters is closed. -/
theorem isClosed_good (K : Fin N → HRep) (i₀ : Fin N) (R E : ℕ) :
    IsClosed {y | Good K i₀ R E y} := by
  have hq : Continuous (qOf (N := N)) := continuous_apply _
  have ht : ∀ i c, Continuous fun y : Fin (dim N) → ℝ => tOf y i c := fun i c => continuous_apply _
  have htv : ∀ i, Continuous fun y : Fin (dim N) → ℝ => tOf y i :=
    fun i => continuous_pi fun c => ht i c
  have hdot : ∀ n : Fin 2 → ℤ, Continuous (dotZ n) := fun n => by unfold dotZ; fun_prop
  simp only [Good, setOf_and]
  refine IsClosed.inter (IsClosed.inter (isClosed_le continuous_const hq)
    (isClosed_le hq continuous_const)) (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ ?_))))
  · simp only [setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun c =>
      isClosed_le ((ht i c).abs) continuous_const
  · simp only [setOf_forall]
    exact isClosed_iInter fun c => isClosed_eq (ht i₀ c) continuous_const
  · simp only [setOf_exists]
    exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun c =>
      isClosed_le continuous_const (continuous_const.mul (ht i c).abs)
  · simp only [setOf_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_iInter fun x => ?_
    have hopen : ∀ k, IsOpen {y : Fin (dim N) → ℝ | Inner (K k) (tOf y k) (qOf y) x} := by
      intro k
      simp only [Inner, setOf_forall]
      exact (List.finite_toSet (K k)).isOpen_biInter fun p _ => isOpen_lt
        ((hdot p.1).comp (continuous_const.sub (htv k))) (continuous_const.sub (hq.mul
          continuous_const))
    have e : {y : Fin (dim N) → ℝ | ¬(Inner (K i) (tOf y i) (qOf y) x ∧
        Inner (K j) (tOf y j) (qOf y) x)} =
        ({y | Inner (K i) (tOf y i) (qOf y) x} ∩ {y | Inner (K j) (tOf y j) (qOf y) x})ᶜ := by
      ext y; simp
    rw [e]
    exact ((hopen i).inter (hopen j)).isClosed_compl
  · simp only [setOf_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun a =>
      isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    simp only [setOf_exists]
    refine isClosed_iUnion_of_finite fun k => ?_
    simp only [Outer, setOf_forall]
    refine isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_le ?_ ?_
    · unfold dotZ tOf; fun_prop
    · exact continuous_const.add (hq.mul continuous_const)

/-! ## Coefficient bounds -/

/-- The coefficient bound of all clauses. -/
def Mt (E M0 : ℕ) : ℕ := max E (Atom.iterBound 4 (4 * M0))

theorem bound_bAtom {f : Var N → ℤ} {M : ℕ} (hf : ∀ v, |f v| ≤ M) (c : ℤ) (s : Bool) (j) :
    |(bAtom f c s).a j| ≤ M := hf _

theorem bound_mkAtom {k : ℕ} {f : Var N → ℤ} {g : Fin k → ℤ} {M : ℕ} (hf : ∀ v, |f v| ≤ M)
    (hg : ∀ m, |g m| ≤ M) (c : ℤ) (s : Bool) (j) : |(mkAtom f g c s).a j| ≤ M := by
  refine Fin.addCases (fun j => ?_) (fun m => ?_) j
  · simp only [mkAtom, Fin.append_left]; exact hf _
  · simp only [mkAtom, Fin.append_right]; exact hg _

/-- Normal vectors bounded by `M0`. -/
def NBound (K : Fin N → HRep) (M0 : ℕ) : Prop := ∀ i, ∀ p ∈ K i, ∀ c, |p.1 c| ≤ M0

theorem l1_le {n : Fin 2 → ℤ} {M0 : ℕ} (h : ∀ c, |n c| ≤ M0) : l1 n ≤ 2 * M0 := by
  have := h 0; have := h 1; unfold l1; omega

theorem form_unit (i : Fin N) (c : Fin 2) (a : ℤ) (ha : |a| ≤ 1) (v : Var N) :
    |tf i (Pi.single c a) v| ≤ 1 := by
  rcases v with _ | ⟨m, c'⟩
  · simp [tf]
  · simp only [tf, Option.elim]
    split_ifs
    · rcases eq_or_ne c' c with rfl | hc
      · simpa using ha
      · simp [hc]
    · simp

theorem form_eta (i : Fin N) (c : Fin 2) (a : ℤ) (v : Var N) :
    |tf i (Pi.single c a) v| ≤ |a| := by
  rcases v with _ | ⟨m, c'⟩
  · simp [tf]
  · simp only [tf, Option.elim]
    split_ifs
    · rcases eq_or_ne c' c with rfl | hc
      · simp
      · simp [hc]
    · simp

theorem form_inner {n : Fin 2 → ℤ} {M0 : ℕ} (h : ∀ c, |n c| ≤ M0) (i : Fin N) (v : Var N) :
    |((qf (l1 n) - tf i n : Var N → ℤ)) v| ≤ (2 * M0 : ℕ) := by
  have hl := l1_le h
  have hl0 : 0 ≤ l1 n := by unfold l1; positivity
  rcases v with _ | ⟨m, c⟩
  · simp only [Pi.sub_apply, qf, tf, Option.elim, sub_zero]
    rw [abs_of_nonneg hl0]; push_cast; exact hl
  · simp only [Pi.sub_apply, qf, tf, Option.elim, zero_sub, abs_neg]
    split_ifs
    · have := h c; push_cast; omega
    · simp

theorem form_viol {n : Fin 2 → ℤ} {M0 : ℕ} (h : ∀ c, |n c| ≤ M0) (i j k : Fin N) (v : Var N) :
    |((qf (2 * l1 n) - tf i n - tf j n + (2 : ℤ) • tf k n : Var N → ℤ)) v| ≤ (4 * M0 : ℕ) := by
  have hl := l1_le h
  have hl0 : 0 ≤ l1 n := by unfold l1; positivity
  rcases v with _ | ⟨m, c⟩
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, qf, tf, Option.elim, sub_zero,
      smul_zero, add_zero]
    rw [abs_of_nonneg (by omega)]; push_cast; omega
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, qf, tf, Option.elim, smul_eq_mul]
    have := abs_le.1 (h c)
    push_cast
    rw [abs_le]
    split_ifs <;> constructor <;> omega

theorem coef_le (E M0 : ℕ) : 4 * M0 ≤ Mt E M0 :=
  (le_iterBound 4 _).trans (le_max_right _ _)

theorem bound_two (E M0 : ℕ) : Atom.iterBound 2 (2 * M0) ≤ Mt E M0 := by
  refine le_trans ?_ (le_max_right _ _)
  calc Atom.iterBound 2 (2 * M0) ≤ Atom.iterBound 2 (4 * M0) := iterBound_mono 2 (by omega)
    _ ≤ Atom.iterBound 3 (4 * M0) := iterBound_le_succ 2 _
    _ ≤ Atom.iterBound 4 (4 * M0) := iterBound_le_succ 3 _

theorem clauses_bound (K : Fin N → HRep) (i₀ : Fin N) (R E M0 : ℕ) (hK : NBound K M0)
    (h1 : 1 ≤ M0) : ∀ cl ∈ clauses K i₀ R E, Atom.Bound (Mt E M0) cl := by
  have hc := coef_le E M0
  have hunit : ∀ (f : Var N → ℤ) (c : ℤ), (∀ v, |f v| ≤ 1) → ∀ j,
      |(bAtom f c false).a j| ≤ (Mt E M0 : ℕ) := fun f c hf j =>
    (bound_bAtom hf c false j).trans (by push_cast; omega)
  intro cl hcl
  simp only [clauses, unitClauses, List.mem_append, List.mem_cons, List.mem_flatMap,
    List.mem_map, List.not_mem_nil, or_false, List.mem_filter, allIC, allPairs,
    Finset.mem_toList, Finset.mem_univ, true_and] at hcl
  rcases hcl with (((((rfl | rfl) | ⟨ic, rfl | rfl⟩) | ⟨c, -, rfl | rfl⟩) | rfl) | ⟨pr, -, rfl⟩) |
    ⟨pr, χ, rfl⟩
  · simp only [Atom.Bound, List.mem_singleton, forall_eq]
    exact hunit _ _ fun v => by rcases v with _ | _ <;> simp [qf]
  · simp only [Atom.Bound, List.mem_singleton, forall_eq]
    exact hunit _ _ fun v => by rcases v with _ | _ <;> simp [qf]
  · simp only [Atom.Bound, List.mem_singleton, forall_eq]
    exact hunit _ _ (form_unit _ _ _ (by simp))
  · simp only [Atom.Bound, List.mem_singleton, forall_eq]
    exact hunit _ _ (form_unit _ _ _ (by simp))
  · simp only [Atom.Bound, List.mem_singleton, forall_eq]
    exact hunit _ _ (form_unit _ _ _ (by simp))
  · simp only [Atom.Bound, List.mem_singleton, forall_eq]
    exact hunit _ _ (form_unit _ _ _ (by simp))
  · intro l hl j
    simp only [etaClause, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, allIC,
      Finset.mem_toList, Finset.mem_univ, true_and] at hl
    obtain ⟨ic, rfl | rfl⟩ := hl
    · refine (bound_bAtom (M := E) (fun v => (form_eta _ _ _ v).trans (by simp)) _ _ j).trans ?_
      exact_mod_cast le_max_left _ _
    · refine (bound_bAtom (M := E) (fun v => (form_eta _ _ _ v).trans (by simp)) _ _ j).trans ?_
      exact_mod_cast le_max_left _ _
  · refine Atom.bound_mono (bound_two E M0) (Atom.bound_neg (Atom.elimN_bound 2 ?_))
    intro l hl j
    simp only [innerAtoms, List.mem_append, List.mem_map] at hl
    rcases hl with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact bound_mkAtom (form_inner (hK _ p hp) _) (fun m => by have := hK _ p hp m; push_cast; omega) _ _ j
    · exact bound_mkAtom (form_inner (hK _ p hp) _) (fun m => by have := hK _ p hp m; push_cast; omega) _ _ j
  · refine Atom.bound_mono (le_max_right _ _) (Atom.bound_neg (Atom.elimN_bound 4 ?_))
    intro l hl j
    simp only [midAtoms, memA, memB, List.mem_append, List.mem_map, List.mem_finRange,
      true_and] at hl
    have hz : ∀ (n : Fin 2 → ℤ), (∀ c, |n c| ≤ M0) → ∀ v : Var N, |(0 : Var N → ℤ) v| ≤ (4 * M0 : ℕ) :=
      fun _ _ v => by simp
    rcases hl with (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨k, rfl⟩
    · refine bound_mkAtom (hz _ (hK _ p hp)) (fun m => ?_) _ _ j
      have h0 := hK _ p hp 0; have h1 := hK _ p hp 1
      fin_cases m <;> simp <;> omega
    · refine bound_mkAtom (hz _ (hK _ p hp)) (fun m => ?_) _ _ j
      have h0 := hK _ p hp 0; have h1 := hK _ p hp 1
      fin_cases m <;> simp <;> omega
    · have hp := hK k _ (List.get_mem (K k) (χ k))
      generalize (K k).get (χ k) = p at hp ⊢
      refine bound_mkAtom (form_viol hp _ _ _) (fun m => ?_) _ _ j
      have := hp 0; have := hp 1
      fin_cases m <;> simp <;> omega

/-! ## The lower bound on the tolerance -/

/-- The template pieces in place `t`. -/
def Placed (K : Fin N → HRep) (t : Fin N → P) : Set P := ⋃ k, {x | Outer (K k) (t k) 0 x}

/-- **Uniqueness of the tiling**: translations with disjoint interiors and convex union fix
every piece once one piece is fixed. -/
def Unique (K : Fin N → HRep) (i₀ : Fin N) : Prop :=
  ∀ t : Fin N → P, (∀ i j, i ≠ j → ∀ x, ¬(Inner (K i) (t i) 0 x ∧ Inner (K j) (t j) 0 x)) →
    Convex ℝ (Placed K t) → t i₀ = 0 → ∀ k, t k = 0

theorem isClosed_outer (L : HRep) (t : P) (q : ℝ) : IsClosed {x | Outer L t q x} := by
  simp only [Outer, setOf_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_le (by unfold dotZ; fun_prop) continuous_const

theorem tOf_mk (y : Fin (dim N) → ℝ) : (fun i => tOf y i) = fun i c => y (ev (some (i, c))) := rfl

theorem good_pos (K : Fin N → HRep) (i₀ : Fin N) (R E : ℕ) (hU : Unique K i₀) :
    ∀ y, Good K i₀ R E y → 0 < qOf y := by
  rintro y ⟨⟨hq0, -⟩, -, hfix, ⟨i, c, hE⟩, hsep, hmid⟩
  by_contra hq
  have hq' : qOf y = 0 := le_antisymm (not_lt.1 hq) hq0
  rw [hq'] at hsep hmid
  have hconv : Convex ℝ (Placed K fun i => tOf y i) := by
    refine convex_of_midpoint (isClosed_iUnion_of_finite fun k => isClosed_outer _ _ _) ?_
    intro a ha b hb
    simp only [Placed, mem_iUnion, mem_setOf_eq] at ha hb ⊢
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    have hi' : Outer (K i) 0 0 (a - tOf y i) := fun p hp => by simpa using hi p hp
    have hj' : Outer (K j) 0 0 (b - tOf y j) := fun p hp => by simpa using hj p hp
    obtain ⟨k, hk⟩ := hmid i j _ _ hi' hj'
    refine ⟨k, ?_⟩
    convert hk using 2
    abel
  have := hU (fun i => tOf y i) hsep hconv (funext hfix) i
  have h0 : tOf y i c = 0 := by simpa using congrFun this c
  rw [h0, abs_zero, mul_zero] at hE
  norm_num at hE

/-- The tolerance of any good parameter is at least `q₀`. -/
def q₀ (N E M0 : ℕ) : ℝ := 1 / (((dim N).factorial : ℝ) * (Mt E M0 : ℝ) ^ dim N)

theorem good_q_bound (K : Fin N → HRep) (i₀ : Fin N) (R E M0 : ℕ) (hK : NBound K M0)
    (h1 : 1 ≤ M0) (hU : Unique K i₀) : ∀ y, Good K i₀ R E y → q₀ N E M0 ≤ qOf y := by
  intro y hy
  have hsat := (good_iff_sat K i₀ R E y).2 hy
  refine cnf_bound (clauses K i₀ R E) (Mt E M0) (clauses_bound K i₀ R E M0 hK h1) ?_
    (max R 1) ?_ (ev none) ?_ y hsat
  · have : {y | Sat (clauses K i₀ R E) y} = {y | Good K i₀ R E y} := by
      ext y; exact good_iff_sat K i₀ R E y
    rw [this]; exact isClosed_good K i₀ R E
  · intro y hy j
    rw [good_iff_sat] at hy
    obtain ⟨⟨hq0, hq1⟩, hb, -⟩ := hy
    obtain ⟨v, rfl⟩ := ev.surjective j
    rcases v with _ | ⟨i, c⟩
    · have : |qOf y| ≤ 1 := abs_le.2 ⟨by linarith, hq1⟩
      exact this.trans (by exact_mod_cast le_max_right _ _)
    · exact (hb i c).trans (by exact_mod_cast le_max_left _ _)
  · intro y hy
    exact good_pos K i₀ R E hU y ((good_iff_sat K i₀ R E y).1 hy)

end

end Hull.Cham
