import CoreGen

/-!
# The normal-form compiler (step A4 of Lemma A)

`nf` compiles a general core (rational tests, `CoreGen.lean`) into a core in normal form
(`Core.WF`) with the same answer, provided the outputs are nonnegative on the solutions of the tests
and the data are already in range (angles in `(0, 1/10]`, `|G₀| ≤ 2`).

The variable `k` of the general core becomes the variable `2k` of the core; fresh variables have odd
indices. A test `∑ c w + c₀ ≤ 0` is multiplied by the common denominator `L` of its coefficients and
divided by a power `2^p` larger than the sum `m` of the absolute values of the resulting integers.
Every coefficient `N / 2^p` is written in binary, so the test becomes `∑ ± w / 2^j ≤ 0`, a sum of
*atoms*, of total weight `m / 2^p < 1`. The values `w / 2^j` are computed by halving chains
`2 H(w, j+1) = H(w, j)` (the constant is the source `one`, a fresh variable forced to `1`), and the
atoms are added up by a chain of partial sums `S(k+1) = S(k) ± H`, starting at `S(0) = 0` and ending
with the test `S ≤ 0`. All partial sums stay in `[-1, 1]`, so the fresh variables fit in the box.
-/

namespace Hull.Core

namespace NF

/-! ## Variables -/

/-- The core image of a variable of the general core. -/
def img : Var → Var
  | .re k => .re (2 * k)
  | .bit j => .bit j

/-- A code of a source of a halving chain: the constant one (`none`) or a variable. -/
def scode : Option Var → ℕ
  | none => 0
  | some (.re k) => 2 * k + 1
  | some (.bit j) => 2 * j + 2

/-- The inverse of `scode`. -/
def sdecode (s : ℕ) : Option Var :=
  if s = 0 then none else if s % 2 = 1 then some (.re (s / 2)) else some (.bit (s / 2 - 1))

theorem sdecode_scode (s : Option Var) : sdecode (scode s) = s := by
  rcases s with _ | (k | j)
  · rfl
  · simp only [sdecode, scode]
    rw [if_neg (by omega), if_pos (by omega)]
    congr 2
    omega
  · simp only [sdecode, scode]
    rw [if_neg (by omega), if_neg (by omega)]
    congr 2
    omega

/-- The fresh variable holding the constant one. -/
def oneVar : Var := .re 1

/-- The index of the fresh variable `H(s, j+1) = s / 2^(j+1)`. -/
def hIdx (s : Option Var) (j : ℕ) : ℕ := 2 * (3 * Nat.pair (scode s) j + 1) + 1

/-- The index of the fresh variable `S(t, k)`, the `k`-th partial sum of the test `t`. -/
def sIdx (t k : ℕ) : ℕ := 2 * (3 * Nat.pair t k + 2) + 1

/-- The variable `H(s, j)` holding `s / 2^j`. -/
def hv (s : Option Var) : ℕ → Var
  | 0 => s.elim oneVar img
  | j + 1 => .re (hIdx s j)

/-! ## Atoms -/

/-- An atom `± s / 2^j`: the sign, the source and the depth. -/
abbrev Atom := ℤ × Option Var × ℕ

/-- The depths `j` of the binary expansion `N / 2^p = ∑ 1 / 2^j`. -/
def digits : ℕ → ℕ → List ℕ
  | N, 0 => List.replicate N 0
  | N, p + 1 => (if N % 2 = 1 then [p + 1] else []) ++ digits (N / 2) p

/-- The common denominator of a linear form. -/
def den (T : Lin) : ℕ := ((T.2 :: T.1.map Prod.snd).map Rat.den).prod

/-- The integer `c L`, for a multiple `L` of the denominator of `c`. -/
def numer (L : ℕ) (c : ℚ) : ℤ := c.num * ((L / c.den : ℕ) : ℤ)

/-- The sign of an integer, with `sgn 0 = 1`. -/
def sgn (N : ℤ) : ℤ := if N < 0 then -1 else 1

/-- The atoms of the term `c s`. -/
def termAtoms (L p : ℕ) (s : Option Var) (c : ℚ) : List Atom :=
  (digits (numer L c).natAbs p).map fun j => (sgn (numer L c), s, j)

/-- The sum of the absolute values of the integer coefficients. -/
def mass (T : Lin) : ℕ :=
  (T.1.map fun u => (numer (den T) u.2).natAbs).sum + (numer (den T) T.2).natAbs

/-- The exponent `p` with `mass < 2^p`. -/
def depth (T : Lin) : ℕ := Nat.log 2 (mass T) + 1

/-- The atoms of a test. -/
def atoms (T : Lin) : List Atom :=
  T.1.flatMap (fun u => termAtoms (den T) (depth T) (some u.1) u.2) ++
    termAtoms (den T) (depth T) none T.2

/-! ## Tests -/

/-- The two tests of the equation `∑ (c/2) w = 0`. -/
def eqT (l : List (Var × ℤ)) : List Test := [(l, 0), (l.map fun t => (t.1, -t.2), 0)]

/-- The halving chain of the source `s` up to depth `p`. -/
def halving (s : Option Var) (p : ℕ) : List Test :=
  (List.range p).flatMap fun j => eqT [(hv s (j + 1), 4), (hv s j, -2)]

/-- The chain of partial sums of the test `t`, from the partial sum `k` on. -/
def chain (t : ℕ) : ℕ → List Atom → List Test
  | k, [] => [([(.re (sIdx t k), 2)], 0)]
  | k, a :: as =>
    eqT [(.re (sIdx t (k + 1)), 2), (.re (sIdx t k), -2), (hv a.2.1 a.2.2, -2 * a.1)] ++
      chain t (k + 1) as

/-- The normal-form tests of the test `T`, numbered `t`. -/
def compile (t : ℕ) (T : Lin) : List Test :=
  eqT [(.re (sIdx t 0), 2)] ++ (T.1.flatMap fun u => halving (some u.1) (depth T)) ++
    halving none (depth T) ++ chain t 0 (atoms T)

/-- The nonnegativity tests of an output. -/
def outTests (o : Out) : List Test := [([(.re (2 * o.1), -2)], 0), ([(.re (2 * o.2.1), -2)], 0)]

/-- The core image of an output. -/
def outImg (o : Out) : Out := (2 * o.1, 2 * o.2.1, o.2.2)

/-- The test `one ≥ 1`. -/
def oneTest : Test := ([(oneVar, -2)], 2)

end NF

open NF in
/-- **The normal-form compiler.** -/
def nf (G : Gen) : Instance :=
  ((oneTest :: (List.range G.1.length).flatMap (fun t => compile t (G.1.getD t ([], 0)))) ++
      G.2.1.flatMap outTests,
    G.2.1.map outImg, G.2.2)

namespace NF

/-! ## The normal form -/

theorem okCoef_neg {c : ℤ} (h : okCoef c) : okCoef (-c) := by
  unfold okCoef at *; omega

theorem okTest_eqT {l : List (Var × ℤ)} (h : okTest (l, 0)) : ∀ T ∈ eqT l, okTest T := by
  obtain ⟨h1, h2, h3, _⟩ := h
  simp only [eqT, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨⟨h1, h2, h3, by simp⟩, by simpa using h1, ?_, ?_, by simp⟩
  · simpa [List.map_map, Function.comp_def] using h2
  · intro t ht
    simp only [List.mem_map] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    exact okCoef_neg (h3 u hu)

theorem sIdx_ne {t k k' : ℕ} (h : k ≠ k') : sIdx t k ≠ sIdx t k' := by
  unfold sIdx
  intro e
  have : Nat.pair t k = Nat.pair t k' := by omega
  exact h (Nat.pair_eq_pair.1 this).2

theorem hv_ne_s (s : Option Var) (j t k : ℕ) : hv s j ≠ .re (sIdx t k) := by
  rcases j with _ | j
  · rcases s with _ | (i | i) <;> simp [hv, oneVar, img, sIdx]
    omega
  · simp only [hv, hIdx, sIdx, ne_eq, Var.re.injEq]
    omega

theorem hv_succ_ne (s : Option Var) (j : ℕ) : hv s (j + 1) ≠ hv s j := by
  rcases j with _ | j
  · rcases s with _ | (i | i) <;> simp [hv, oneVar, img, hIdx]
    omega
  · simp only [hv, hIdx, ne_eq, Var.re.injEq]
    intro e
    have : Nat.pair (scode s) (j + 1) = Nat.pair (scode s) j := by omega
    have := (Nat.pair_eq_pair.1 this).2
    omega

theorem okTest_halving (s : Option Var) (p : ℕ) : ∀ T ∈ halving s p, okTest T := by
  intro T hT
  simp only [halving, List.mem_flatMap, List.mem_range] at hT
  obtain ⟨j, _, hT⟩ := hT
  refine okTest_eqT ?_ T hT
  refine ⟨by simp, ?_, ?_, by simp⟩
  · simpa using hv_succ_ne s j
  · simp [okCoef]

theorem okTest_chain (t : ℕ) :
    ∀ (as : List Atom) (k : ℕ), (∀ a ∈ as, a.1 = 1 ∨ a.1 = -1) → ∀ T ∈ chain t k as, okTest T
  | [], k, _ => by
    simp only [chain, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact ⟨by simp, by simp, by simp [okCoef], by simp⟩
  | a :: as, k, ha => by
    intro T hT
    simp only [chain, List.mem_append] at hT
    rcases hT with hT | hT
    · refine okTest_eqT ?_ T hT
      refine ⟨by simp, ?_, ?_, by simp⟩
      · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
        refine ⟨⟨fun e => sIdx_ne (by omega : k + 1 ≠ k) (Var.re.inj e), ?_⟩, ?_, not_false⟩
        · exact fun e => hv_ne_s a.2.1 a.2.2 t (k + 1) e.symm
        · exact fun e => hv_ne_s a.2.1 a.2.2 t k e.symm
      · have := ha a (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro u (rfl | rfl | rfl) <;> (dsimp only; unfold okCoef; omega)
    · exact okTest_chain t as (k + 1) (fun b hb => ha b (by simp [hb])) T hT

theorem sgn_cases (N : ℤ) : sgn N = 1 ∨ sgn N = -1 := by
  unfold sgn; split_ifs <;> simp

theorem digits_le : ∀ {N p j : ℕ}, j ∈ digits N p → j ≤ p
  | N, 0, j, h => by
    simp only [digits, List.mem_replicate] at h
    omega
  | N, p + 1, j, h => by
    simp only [digits, List.mem_append] at h
    rcases h with h | h
    · split_ifs at h <;> simp at h; omega
    · have := digits_le h; omega

theorem mem_termAtoms {L p : ℕ} {s : Option Var} {c : ℚ} {a : Atom}
    (h : a ∈ termAtoms L p s c) : (a.1 = 1 ∨ a.1 = -1) ∧ a.2.1 = s ∧ a.2.2 ≤ p := by
  simp only [termAtoms, List.mem_map] at h
  obtain ⟨j, hj, rfl⟩ := h
  exact ⟨sgn_cases _, rfl, digits_le hj⟩

theorem mem_atoms {T : Lin} {a : Atom} (h : a ∈ atoms T) :
    (a.1 = 1 ∨ a.1 = -1) ∧ a.2.2 ≤ depth T ∧ (a.2.1 = none ∨ ∃ u ∈ T.1, a.2.1 = some u.1) := by
  simp only [atoms, List.mem_append, List.mem_flatMap] at h
  rcases h with ⟨u, hu, h⟩ | h
  · obtain ⟨h1, h2, h3⟩ := mem_termAtoms h
    exact ⟨h1, h3, Or.inr ⟨u, hu, h2⟩⟩
  · obtain ⟨h1, h2, h3⟩ := mem_termAtoms h
    exact ⟨h1, h3, Or.inl h2⟩

theorem okTest_compile (t : ℕ) (T : Lin) : ∀ T' ∈ compile t T, okTest T' := by
  intro T' hT'
  simp only [compile, List.mem_append, List.mem_flatMap] at hT'
  rcases hT' with ((h | ⟨u, _, h⟩) | h) | h
  · exact okTest_eqT ⟨by simp, by simp, by simp [okCoef], by simp⟩ T' h
  · exact okTest_halving _ _ T' h
  · exact okTest_halving _ _ T' h
  · exact okTest_chain t _ 0 (fun a ha => (mem_atoms ha).1) T' h

/-- The compiled core is in normal form. -/
theorem nf_WF (G : Gen) (hσ : ∀ o ∈ G.2.1, 0 < o.2.2 ∧ o.2.2 ≤ 1 / 10) (hG : |G.2.2| ≤ 2) :
    WF (nf G) := by
  refine ⟨?_, ?_, hG⟩
  · intro T hT
    simp only [nf, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range] at hT
    rcases hT with (rfl | ⟨t, _, hT⟩) | ⟨o, _, hT⟩
    · exact ⟨by simp [oneTest], by simp [oneTest], by simp [oneTest, okCoef], by simp [oneTest]⟩
    · exact okTest_compile _ _ T hT
    · simp only [outTests, List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl <;> exact ⟨by simp, by simp, by simp [okCoef], by simp⟩
  · intro o ho
    simp only [nf, List.mem_map] at ho
    obtain ⟨o, ho, rfl⟩ := ho
    refine ⟨(hσ o ho).1, (hσ o ho).2, ?_, ?_⟩ <;>
    · simp only [nf, outImg, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨o, ho, by simp [outTests]⟩

theorem nf_angles (G : Gen) : (nf G).2.1.map (fun o => o.2.2) = G.2.1.map (fun o => o.2.2) := by
  simp [nf, outImg, Function.comp_def]

end NF

end Hull.Core
