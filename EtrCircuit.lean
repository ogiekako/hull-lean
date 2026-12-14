import EtrInv
import ArtGallery.ETR.Reduction
open ConnLean

/-!
# From ETR to a system of gates by a stack machine

The formula of an `etr` instance is compiled into gates `x = 1`, `x + y = z`, `x · y = z`
(`ArtGallery.Gate`) by running a stack machine over an instruction list. The instruction list
is a `flatMap` over the postfix tokens of the formula, and the machine is a `foldl` with a
constant-size step, so that both are computed by the `PolyTM` combinators later.

Variables `0, …, n - 1` are those of the formula, `n` carries `1` and `n + 1` carries `0`.
A subformula `ψ` leaves two variables `p` (below) and `q` (top) on the stack: `p = 0` is
solvable exactly when `ψ` holds and `q = 0` exactly when it fails,
* `f = 0`: `p = f`, `q = f σ - 1`;
* `f ≥ 0`: `p = f - σ²`, `q = -f τ² - 1`;
* `ψ₁ ∧ ψ₂`: `p = p₁² + p₂²`, `q = q₁ q₂`; `ψ₁ ∨ ψ₂`: `p = p₁ p₂`, `q = q₁² + q₂²`; `¬ψ`: swap.

Soundness is stated for every solution of the gates; completeness is shown on a valuation
`runV` computed along with the machine, which picks the free variables `σ`, `τ`.
-/

namespace Hull.Inv

open ArtGallery

/-! ## Gates and templates -/

/-- A gate `(tag, x, y, z)`: tag `0` is `x = 1`, tag `1` is `x + y = z`, otherwise `x · y = z`. -/
abbrev G4 := ℕ × ℕ × ℕ × ℕ

def ofG4 : G4 → ArtGallery.Gate.Gate
  | (0, x, _, _) => .one x
  | (1, x, y, z) => .add x y z
  | (_ + 2, x, y, z) => .mul x y z

/-- The gate holds under `v`. -/
def Holds4 (v : ℕ → ℝ) (t : G4) : Prop := (ofG4 t).Holds v

/-- All gates hold. -/
def Sat (v : ℕ → ℝ) (g : List G4) : Prop := ∀ t ∈ g, Holds4 v t

/-- The indices of a gate are below `N`. -/
def Lt4 (N : ℕ) (t : G4) : Prop := t.2.1 < N ∧ t.2.2.1 < N ∧ t.2.2.2 < N

/-- A slot `(i, c)` of a template denotes `env[i] + c`. -/
abbrev Slot := ℕ × ℕ

/-- A gate template. -/
abbrev Tmpl := ℕ × Slot × Slot × Slot

def slot (env : List ℕ) (a : Slot) : ℕ := env.getD a.1 0 + a.2

def inst (env : List ℕ) (t : Tmpl) : G4 :=
  (t.1, slot env t.2.1, slot env t.2.2.1, slot env t.2.2.2)

/-! ## The machine -/

/-- An operation: the gates emitted, the slots pushed, the number of entries popped and the
number of fresh variables. In the environment `[N, t₀, t₁, t₂, t₃, n, arg]`, `N` is the first
fresh variable and `t₀` the top of the stack. -/
abbrev Op := List Tmpl × List Slot × ℕ × ℕ

/-- The operations: `0` push the variable `arg`, `1` push `1`, `2` push `0`, `3` fresh variable,
`4` add, `5` multiply, `6` subtract (`t₁ - t₀`), `7` duplicate, `8` swap, `9` and, `10` or. -/
def ops : List Op :=
  [([], [(6, 0)], 0, 0),
   ([], [(5, 0)], 0, 0),
   ([], [(5, 1)], 0, 0),
   ([], [(0, 0)], 0, 1),
   ([(1, (2, 0), (1, 0), (0, 0))], [(0, 0)], 2, 1),
   ([(2, (2, 0), (1, 0), (0, 0))], [(0, 0)], 2, 1),
   ([(1, (0, 0), (1, 0), (2, 0))], [(0, 0)], 2, 1),
   ([], [(1, 0)], 0, 0),
   ([], [(2, 0), (1, 0)], 2, 0),
   ([(2, (3, 0), (1, 0), (0, 3)), (1, (0, 0), (0, 1), (0, 2)), (2, (2, 0), (2, 0), (0, 1)),
      (2, (4, 0), (4, 0), (0, 0))], [(0, 3), (0, 2)], 4, 4),
   ([(1, (0, 1), (0, 2), (0, 3)), (2, (1, 0), (1, 0), (0, 2)), (2, (3, 0), (3, 0), (0, 1)),
      (2, (4, 0), (2, 0), (0, 0))], [(0, 3), (0, 0)], 4, 4)]

/-- An instruction `(op, arg)`. -/
abbrev Ins := ℕ × ℕ

/-- A state: the stack (top first), the next fresh variable and the gates (newest first). -/
abbrev St := List ℕ × ℕ × List G4

def env (n : ℕ) (st : St) (i : Ins) : List ℕ :=
  [st.2.1, st.1.getD 0 0, st.1.getD 1 0, st.1.getD 2 0, st.1.getD 3 0, n, i.2]

def step (n : ℕ) (st : St) (i : Ins) : St :=
  let o := ops.getD i.1 ([], [], 0, 0)
  (o.2.1.map (slot (env n st i)) ++ st.1.drop o.2.2.1, st.2.1 + o.2.2.2,
    o.1.map (inst (env n st i)) ++ st.2.2)

def run (n : ℕ) (st : St) (l : List Ins) : St := l.foldl (step n) st

theorem run_append (n : ℕ) (st : St) (l₁ l₂ : List Ins) :
    run n st (l₁ ++ l₂) = run n (run n st l₁) l₂ := List.foldl_append

theorem run_cons (n : ℕ) (st : St) (i : Ins) (l : List Ins) :
    run n st (i :: l) = run n (step n st i) l := rfl

theorem run_nil (n : ℕ) (st : St) : run n st [] = st := rfl

section Steps

variable (n : ℕ) (s : List ℕ) (N : ℕ) (g : List G4)

theorem step_var (a : ℕ) : step n (s, N, g) (0, a) = (a :: s, N, g) := rfl
theorem step_one (a : ℕ) : step n (s, N, g) (1, a) = (n :: s, N, g) := rfl
theorem step_zero (a : ℕ) : step n (s, N, g) (2, a) = ((n + 1) :: s, N, g) := rfl
theorem step_fresh (a : ℕ) : step n (s, N, g) (3, a) = (N :: s, N + 1, g) := rfl
theorem step_add (a : ℕ) :
    step n (s, N, g) (4, a) = (N :: s.drop 2, N + 1, (1, s.getD 1 0, s.getD 0 0, N) :: g) := rfl
theorem step_mul (a : ℕ) :
    step n (s, N, g) (5, a) = (N :: s.drop 2, N + 1, (2, s.getD 1 0, s.getD 0 0, N) :: g) := rfl
theorem step_sub (a : ℕ) :
    step n (s, N, g) (6, a) = (N :: s.drop 2, N + 1, (1, N, s.getD 0 0, s.getD 1 0) :: g) := rfl
theorem step_dup (a : ℕ) : step n (s, N, g) (7, a) = (s.getD 0 0 :: s, N, g) := rfl
theorem step_swap (a : ℕ) :
    step n (s, N, g) (8, a) = (s.getD 1 0 :: s.getD 0 0 :: s.drop 2, N, g) := rfl
theorem step_and (a : ℕ) :
    step n (s, N, g) (9, a) = ((N + 3) :: (N + 2) :: s.drop 4, N + 4,
      (2, s.getD 2 0, s.getD 0 0, N + 3) :: (1, N, N + 1, N + 2) ::
        (2, s.getD 1 0, s.getD 1 0, N + 1) :: (2, s.getD 3 0, s.getD 3 0, N) :: g) := rfl
theorem step_or (a : ℕ) :
    step n (s, N, g) (10, a) = ((N + 3) :: N :: s.drop 4, N + 4,
      (1, N + 1, N + 2, N + 3) :: (2, s.getD 0 0, s.getD 0 0, N + 2) ::
        (2, s.getD 2 0, s.getD 2 0, N + 1) :: (2, s.getD 3 0, s.getD 1 0, N) :: g) := rfl
theorem step_other (o a : ℕ) (h : 11 ≤ o) : step n (s, N, g) (o, a) = (s, N, g) := by
  have : ops.getD o ([], [], 0, 0) = ([], [], 0, 0) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show ops.length ≤ o by
      simp [ops]; omega), Option.getD_none]
  simp only [step, this]; simp

end Steps

/-! ## The valuation computed along the machine -/

/-- The value of a fresh variable, chosen from the top `a` of the stack: `a⁻¹`, `√a` or
`(√(-a))⁻¹`. -/
noncomputable def choose (c : ℕ) (a : ℝ) : ℝ :=
  if c = 0 then a⁻¹ else if c = 1 then Real.sqrt a else (Real.sqrt (-a))⁻¹

/-- The values of the fresh variables of an instruction. -/
noncomputable def newVals (V : ℕ → ℝ) (s : List ℕ) (i : Ins) : List ℝ :=
  if i.1 = 3 then [choose i.2 (V (s.getD 0 0))]
  else if i.1 = 4 then [V (s.getD 1 0) + V (s.getD 0 0)]
  else if i.1 = 5 then [V (s.getD 1 0) * V (s.getD 0 0)]
  else if i.1 = 6 then [V (s.getD 1 0) - V (s.getD 0 0)]
  else if i.1 = 9 then [V (s.getD 3 0) * V (s.getD 3 0), V (s.getD 1 0) * V (s.getD 1 0),
    V (s.getD 3 0) * V (s.getD 3 0) + V (s.getD 1 0) * V (s.getD 1 0),
    V (s.getD 2 0) * V (s.getD 0 0)]
  else if i.1 = 10 then [V (s.getD 3 0) * V (s.getD 1 0), V (s.getD 2 0) * V (s.getD 2 0),
    V (s.getD 0 0) * V (s.getD 0 0),
    V (s.getD 2 0) * V (s.getD 2 0) + V (s.getD 0 0) * V (s.getD 0 0)]
  else []

section NewVals

variable (V : ℕ → ℝ) (s : List ℕ) (a : ℕ)

theorem newVals_var : newVals V s (0, a) = [] := by simp [newVals]
theorem newVals_one : newVals V s (1, a) = [] := by simp [newVals]
theorem newVals_zero : newVals V s (2, a) = [] := by simp [newVals]
theorem newVals_dup : newVals V s (7, a) = [] := by simp [newVals]
theorem newVals_swap : newVals V s (8, a) = [] := by simp [newVals]
theorem newVals_fresh : newVals V s (3, a) = [choose a (V (s.getD 0 0))] := by simp [newVals]
theorem newVals_add : newVals V s (4, a) = [V (s.getD 1 0) + V (s.getD 0 0)] := by simp [newVals]
theorem newVals_mul : newVals V s (5, a) = [V (s.getD 1 0) * V (s.getD 0 0)] := by simp [newVals]
theorem newVals_sub : newVals V s (6, a) = [V (s.getD 1 0) - V (s.getD 0 0)] := by simp [newVals]
theorem newVals_and : newVals V s (9, a) = [V (s.getD 3 0) * V (s.getD 3 0),
    V (s.getD 1 0) * V (s.getD 1 0),
    V (s.getD 3 0) * V (s.getD 3 0) + V (s.getD 1 0) * V (s.getD 1 0),
    V (s.getD 2 0) * V (s.getD 0 0)] := by simp [newVals]
theorem newVals_or : newVals V s (10, a) = [V (s.getD 3 0) * V (s.getD 1 0),
    V (s.getD 2 0) * V (s.getD 2 0), V (s.getD 0 0) * V (s.getD 0 0),
    V (s.getD 2 0) * V (s.getD 2 0) + V (s.getD 0 0) * V (s.getD 0 0)] := by simp [newVals]

end NewVals

/-- `V` with the values `vs` at `N, N + 1, …`. -/
noncomputable def upd (V : ℕ → ℝ) (N : ℕ) (vs : List ℝ) (j : ℕ) : ℝ :=
  if N ≤ j then vs.getD (j - N) (V j) else V j

noncomputable def stepV (n : ℕ) (p : St × (ℕ → ℝ)) (i : Ins) : St × (ℕ → ℝ) :=
  (step n p.1 i, upd p.2 p.1.2.1 (newVals p.2 p.1.1 i))

noncomputable def runV (n : ℕ) (p : St × (ℕ → ℝ)) (l : List Ins) : St × (ℕ → ℝ) :=
  l.foldl (stepV n) p

theorem runV_fst (n : ℕ) (p : St × (ℕ → ℝ)) (l : List Ins) :
    (runV n p l).1 = run n p.1 l := by
  induction l generalizing p with
  | nil => rfl
  | cons i l ih => exact ih (stepV n p i)

theorem runV_append (n : ℕ) (p : St × (ℕ → ℝ)) (l₁ l₂ : List Ins) :
    runV n p (l₁ ++ l₂) = runV n (runV n p l₁) l₂ := List.foldl_append

theorem upd_lt {V : ℕ → ℝ} {N j : ℕ} (vs : List ℝ) (h : j < N) : upd V N vs j = V j := by
  simp [upd, Nat.not_le.2 h]

theorem upd_ge {V : ℕ → ℝ} {N j : ℕ} (vs : List ℝ) (h : N ≤ j) :
    upd V N vs j = vs.getD (j - N) (V j) := by
  simp [upd, h]

theorem upd_add (V : ℕ → ℝ) (N k : ℕ) (vs : List ℝ) :
    upd V N vs (N + k) = vs.getD k (V (N + k)) := by
  simp [upd]

theorem upd_self (V : ℕ → ℝ) (N : ℕ) (vs : List ℝ) : upd V N vs N = vs.getD 0 (V N) := by
  simpa using upd_add V N 0 vs

/-- The invariant of the machine: indices are below the next fresh variable, which is past the
constants, and `V` solves the gates. -/
def Good (n : ℕ) (p : St × (ℕ → ℝ)) : Prop :=
  n + 2 ≤ p.1.2.1 ∧ (∀ j ∈ p.1.1, j < p.1.2.1) ∧ (∀ t ∈ p.1.2.2, Lt4 p.1.2.1 t) ∧ Sat p.2 p.1.2.2

theorem holds4_congr {V W : ℕ → ℝ} {N : ℕ} {t : G4} (ht : Lt4 N t) (h : ∀ j < N, W j = V j) :
    Holds4 W t ↔ Holds4 V t := by
  obtain ⟨o, x, y, z⟩ := t
  obtain ⟨hx, hy, hz⟩ := ht
  rcases o with _ | _ | o <;> simp [Holds4, ofG4, Gate.Gate.Holds, h x hx, h y hy, h z hz]

theorem getD_lt {s : List ℕ} {N : ℕ} (hs : ∀ j ∈ s, j < N) (hN : 0 < N) (k : ℕ) :
    s.getD k 0 < N := by
  rw [List.getD_eq_getElem?_getD]
  cases h : s[k]? with
  | none => simpa using hN
  | some j => simpa using hs j (List.mem_of_getElem? h)

theorem mem_drop_lt {s : List ℕ} {N : ℕ} (hs : ∀ j ∈ s, j < N) (k : ℕ) :
    ∀ j ∈ s.drop k, j < N := fun j hj => hs j (List.mem_of_mem_drop hj)

set_option linter.unusedSimpArgs false in
/-- One step keeps the invariant, keeps the values below the old fresh index and does not
decrease it. -/
theorem stepV_inv {n : ℕ} {p : St × (ℕ → ℝ)} {i : Ins} (hi : i.1 = 0 → i.2 < n)
    (h : Good n p) :
    Good n (stepV n p i) ∧ (∀ j < p.1.2.1, (stepV n p i).2 j = p.2 j) ∧
      p.1.2.1 ≤ (stepV n p i).1.2.1 := by
  obtain ⟨⟨s, N, g⟩, V⟩ := p
  obtain ⟨o, a⟩ := i
  obtain ⟨hN, hs, hg, hV⟩ := h
  simp only at hN hs hg hV hi
  have hN0 : 0 < N := by omega
  have t0 := getD_lt hs hN0 0
  have t1 := getD_lt hs hN0 1
  have t2 := getD_lt hs hN0 2
  have t3 := getD_lt hs hN0 3
  have hd := mem_drop_lt hs
  have hagree : ∀ vs : List ℝ, ∀ j < N, upd V N vs j = V j := fun vs j hj => upd_lt vs hj
  have hold : ∀ vs : List ℝ, Sat (upd V N vs) g := fun vs t ht =>
    (holds4_congr (hg t ht) (hagree vs)).2 (hV t ht)
  have hold' : ∀ vs : List ℝ, ∀ N', N ≤ N' → ∀ t ∈ g, Lt4 N' t := fun vs N' hN' t ht => by
    obtain ⟨h1, h2, h3⟩ := hg t ht
    exact ⟨by omega, by omega, by omega⟩
  refine ⟨?_, fun j hj => upd_lt _ hj, ?_⟩
  rotate_left
  · simp [stepV, step]
  match o with
  | 0 =>
    dsimp only [stepV, Good, step_var]
    refine ⟨hN, ?_, hg, hold _⟩
    intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · have := hi rfl; omega
    · exact hs j hj
  | 1 =>
    dsimp only [stepV, Good, step_one]
    refine ⟨hN, ?_, hg, hold _⟩
    intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · omega
    · exact hs j hj
  | 2 =>
    dsimp only [stepV, Good, step_zero]
    refine ⟨hN, ?_, hg, hold _⟩
    intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · omega
    · exact hs j hj
  | 3 =>
    dsimp only [stepV, Good, step_fresh]
    refine ⟨by omega, ?_, hold' [] _ (by omega), hold _⟩
    intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · omega
    · have := hs j hj; omega
  | 4 | 5 | 6 =>
    dsimp only [stepV, Good, step_add, step_mul, step_sub]
    simp only [newVals_add, newVals_mul, newVals_sub]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.1 hj with rfl | hj
      · omega
      · have := hd 2 j hj; omega
    · intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega⟩
      · exact hold' [] _ (by omega) t ht
    · intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · simp only [Holds4, ofG4, Gate.Gate.Holds, upd_self, upd_lt _ t0, upd_lt _ t1,
          List.getD_cons_zero]
        try ring
      · exact hold _ t ht
  | 7 =>
    dsimp only [stepV, Good, step_dup]
    refine ⟨hN, ?_, hg, hold _⟩
    intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · exact t0
    · exact hs j hj
  | 8 =>
    dsimp only [stepV, Good, step_swap]
    refine ⟨hN, ?_, hg, hold _⟩
    intro j hj
    simp only [List.mem_cons] at hj
    rcases hj with rfl | rfl | hj
    · exact t1
    · exact t0
    · exact hd 2 j hj
  | 9 | 10 =>
    dsimp only [stepV, Good, step_and, step_or]
    simp only [newVals_and, newVals_or]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro j hj
      simp only [List.mem_cons] at hj
      rcases hj with rfl | rfl | hj
      · omega
      · omega
      · have := hd 4 j hj; omega
    · intro t ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | rfl | rfl | rfl | ht
      all_goals first
        | exact ⟨by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega⟩
        | exact hold' [] _ (by omega) t ht
    · intro t ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | rfl | rfl | rfl | ht
      all_goals first
        | exact hold _ t ht
        | simp only [Holds4, ofG4, Gate.Gate.Holds, upd_lt _ t0, upd_lt _ t1, upd_lt _ t2,
            upd_lt _ t3, upd_self, upd_add, List.getD_cons_zero, List.getD_cons_succ]
  | o + 11 =>
    dsimp only [stepV, Good]
    rw [step_other n s N g (o + 11) a (by omega)]
    exact ⟨hN, hs, hg, hold _⟩

/-- Instructions push only variables of the formula. -/
def Ok (n : ℕ) (l : List Ins) : Prop := ∀ i ∈ l, i.1 = 0 → i.2 < n

theorem runV_inv {n : ℕ} {l : List Ins} (hl : Ok n l) {p : St × (ℕ → ℝ)} (h : Good n p) :
    Good n (runV n p l) ∧ (∀ j < p.1.2.1, (runV n p l).2 j = p.2 j) ∧
      p.1.2.1 ≤ (runV n p l).1.2.1 := by
  induction l generalizing p with
  | nil => exact ⟨h, fun _ _ => rfl, le_rfl⟩
  | cons i l ih =>
    obtain ⟨h1, h2, h3⟩ := stepV_inv (hl i List.mem_cons_self) h
    obtain ⟨k1, k2, k3⟩ := ih (fun j hj => hl j (List.mem_cons_of_mem i hj)) h1
    refine ⟨k1, fun j hj => ?_, le_trans h3 k3⟩
    change (runV n (stepV n p i) l).2 j = p.2 j
    rw [k2 j (lt_of_lt_of_le hj h3), h2 j hj]

/-! ## Programs on the top of the stack -/

theorem sat_append {v : ℕ → ℝ} {a b : List G4} (h : Sat v (a ++ b)) : Sat v b :=
  fun t ht => h t (List.mem_append_right a ht)

theorem sat_cons {v : ℕ → ℝ} {t : G4} {b : List G4} (h : Sat v (t :: b)) :
    Holds4 v t ∧ Sat v b :=
  ⟨h t List.mem_cons_self, fun u hu => h u (List.mem_cons_of_mem t hu)⟩

/-- `l` replaces the top `a` of the stack by `r`, with `v r = F v (v a)` for every solution `v`
of the gates in which the constants have their values. -/
def Trans (n : ℕ) (l : List Ins) (F : (ℕ → ℝ) → ℝ → ℝ) : Prop :=
  ∀ a s N g, ∃ r N' new, run n (a :: s, N, g) l = (r :: s, N', new ++ g) ∧
    ∀ v, Sat v (new ++ g) → v n = 1 → v (n + 1) = 0 → v r = F v (v a)

/-- `l` pushes `r`, with `v r = f v` for every solution `v`. -/
def Push (n : ℕ) (l : List Ins) (f : (ℕ → ℝ) → ℝ) : Prop :=
  ∀ s N g, ∃ r N' new, run n (s, N, g) l = (r :: s, N', new ++ g) ∧
    ∀ v, Sat v (new ++ g) → v n = 1 → v (n + 1) = 0 → v r = f v

section Programs

variable {n : ℕ}

theorem Trans.congr {l : List Ins} {F G : (ℕ → ℝ) → ℝ → ℝ} (h : Trans n l F)
    (e : ∀ v x, v n = 1 → v (n + 1) = 0 → F v x = G v x) : Trans n l G := by
  intro a s N g
  obtain ⟨r, N', new, h1, h2⟩ := h a s N g
  exact ⟨r, N', new, h1, fun v hv h1 h0 => (h2 v hv h1 h0).trans (e v _ h1 h0)⟩

theorem Push.congr {l : List Ins} {f g : (ℕ → ℝ) → ℝ} (h : Push n l f)
    (e : ∀ v, v n = 1 → v (n + 1) = 0 → f v = g v) : Push n l g := by
  intro s N g
  obtain ⟨r, N', new, h1, h2⟩ := h s N g
  exact ⟨r, N', new, h1, fun v hv h1 h0 => (h2 v hv h1 h0).trans (e v h1 h0)⟩

theorem Trans.nil : Trans n [] (fun _ x => x) :=
  fun a _ N _ => ⟨a, N, [], rfl, fun _ _ _ _ => rfl⟩

theorem Trans.append {l₁ l₂ : List Ins} {F G : (ℕ → ℝ) → ℝ → ℝ} (h₁ : Trans n l₁ F)
    (h₂ : Trans n l₂ G) : Trans n (l₁ ++ l₂) (fun v x => G v (F v x)) := by
  intro a s N g
  obtain ⟨r₁, N₁, new₁, e₁, k₁⟩ := h₁ a s N g
  obtain ⟨r₂, N₂, new₂, e₂, k₂⟩ := h₂ r₁ s N₁ (new₁ ++ g)
  refine ⟨r₂, N₂, new₂ ++ new₁, by rw [run_append, e₁, e₂, List.append_assoc], ?_⟩
  intro v hv h1 h0
  rw [List.append_assoc] at hv
  rw [k₂ v hv h1 h0, k₁ v (sat_append hv) h1 h0]

theorem Push.trans {l₁ l₂ : List Ins} {f : (ℕ → ℝ) → ℝ} {G : (ℕ → ℝ) → ℝ → ℝ}
    (h₁ : Push n l₁ f) (h₂ : Trans n l₂ G) : Push n (l₁ ++ l₂) (fun v => G v (f v)) := by
  intro s N g
  obtain ⟨r₁, N₁, new₁, e₁, k₁⟩ := h₁ s N g
  obtain ⟨r₂, N₂, new₂, e₂, k₂⟩ := h₂ r₁ s N₁ (new₁ ++ g)
  refine ⟨r₂, N₂, new₂ ++ new₁, by rw [run_append, e₁, e₂, List.append_assoc], ?_⟩
  intro v hv h1 h0
  rw [List.append_assoc] at hv
  rw [k₂ v hv h1 h0, k₁ v (sat_append hv) h1 h0]

theorem Trans.flatMap {ι : Type} (L : List ι) {P : ι → List Ins} {F : ι → (ℕ → ℝ) → ℝ → ℝ}
    (h : ∀ j ∈ L, Trans n (P j) (F j)) :
    Trans n (L.flatMap P) (fun v x => L.foldl (fun acc j => F j v acc) x) := by
  induction L with
  | nil => exact Trans.nil
  | cons j L ih =>
    rw [List.flatMap_cons]
    exact (Trans.append (h j List.mem_cons_self)
      (ih fun k hk => h k (List.mem_cons_of_mem j hk)))

/-- Pushing `0`. -/
theorem push_zero : Push n [(2, 0)] (fun _ => 0) :=
  fun _ N _ => ⟨n + 1, N, [], rfl, fun _ _ _ h0 => h0⟩

/-- A pushed value added to the top. -/
theorem Push.add {l : List Ins} {f : (ℕ → ℝ) → ℝ} (h : Push n l f) :
    Trans n (l ++ [(4, 0)]) (fun v x => x + f v) := by
  intro a s N g
  obtain ⟨r, N₁, new, e, k⟩ := h (a :: s) N g
  refine ⟨N₁, N₁ + 1, (1, a, r, N₁) :: new, ?_, ?_⟩
  · rw [run_append, e]; rfl
  · intro v hv h1 h0
    obtain ⟨hg, hv⟩ := sat_cons hv
    show v N₁ = v a + f v
    rw [← k v hv h1 h0]
    exact hg.symm

/-- Multiplying the top by the variable `i`. -/
theorem mul_var (i : ℕ) : Trans n [(0, i), (5, 0)] (fun v x => x * v i) := by
  intro a _ N _
  refine ⟨N, N + 1, [(2, a, i, N)], rfl, fun v hv _ _ => ?_⟩
  exact (sat_cons hv).1.symm

/-- Negating the top. -/
theorem neg_top : Trans n [(2, 0), (8, 0), (6, 0)] (fun _ x => -x) := by
  intro a s N g
  refine ⟨N, N + 1, [(1, N, a, n + 1)], rfl, fun v hv _ h0 => ?_⟩
  have := (sat_cons hv).1
  simp only [Holds4, ofG4, Gate.Gate.Holds, h0] at this
  linarith

/-- One step of the Horner scheme: `x ↦ 2x + b`. -/
def bitIns (m j : ℕ) : List Ins := [(7, 0), (4, 0), (if m.testBit j then 1 else 2, 0), (4, 0)]

theorem bit_trans (m j : ℕ) :
    Trans n (bitIns m j) (fun _ x => x + x + if m.testBit j then 1 else 0) := by
  intro a s N g
  refine ⟨N + 1, N + 2, [(1, N, if m.testBit j then n else n + 1, N + 1), (1, a, a, N)],
    ?_, fun v hv h1 h0 => ?_⟩
  · by_cases hb : m.testBit j <;> simp [bitIns, hb, run, step_dup, step_add, step_one,
      step_zero]
  · obtain ⟨k1, hv⟩ := sat_cons hv
    obtain ⟨k2, -⟩ := sat_cons hv
    simp only [Holds4, ofG4, Gate.Gate.Holds] at k1 k2
    by_cases hb : m.testBit j <;> simp [hb] at k1 ⊢ <;> linarith

theorem horner_val (m L : ℕ) (x : ℝ) :
    (List.range L).reverse.foldl (fun acc j => acc + acc + if m.testBit j then 1 else 0) x =
      x * 2 ^ L + ((m % 2 ^ L : ℕ) : ℝ) := by
  induction L generalizing x with
  | zero => simp [Nat.mod_one]
  | succ L ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    have h2 := Nat.mod_lt (m / 2 ^ L) (show 0 < 2 by norm_num)
    rcases (show m / 2 ^ L % 2 = 0 ∨ m / 2 ^ L % 2 = 1 by omega) with hb | hb <;>
      simp [hb, pow_succ] <;> ring

/-- The binary digits of `m` from the top, on the top of the stack. -/
def bitsIns (m L : ℕ) : List Ins := (List.range L).reverse.flatMap (bitIns m)

theorem bits_trans (m L : ℕ) :
    Trans n (bitsIns m L) (fun _ x => x * 2 ^ L + ((m % 2 ^ L : ℕ) : ℝ)) :=
  (Trans.flatMap _ fun j _ => bit_trans m j).congr fun _ x _ _ => horner_val m L x

/-- Pushing an integer constant. -/
def constIns (c : ℤ) : List Ins :=
  ((2, 0) :: bitsIns c.natAbs (natBitLen c.natAbs)) ++
    if c < 0 then [(2, 0), (8, 0), (6, 0)] else []

theorem const_push (c : ℤ) : Push n (constIns c) (fun _ => (c : ℝ)) := by
  have hb : Push n ((2, 0) :: bitsIns c.natAbs (natBitLen c.natAbs)) (fun _ => (c.natAbs : ℝ)) :=
    (push_zero.trans (bits_trans _ _)).congr fun _ _ _ => by
      simp [Nat.mod_eq_of_lt (nat_lt_two_pow_natBitLen c.natAbs)]
  by_cases hc : c < 0
  · simp only [constIns, hc, if_true]
    refine (hb.trans neg_top).congr fun _ _ _ => ?_
    rw [Nat.cast_natAbs, abs_of_neg hc]
    push_cast
    ring
  · simp only [constIns, hc, if_false, List.append_nil]
    refine hb.congr fun _ _ _ => ?_
    rw [Nat.cast_natAbs, abs_of_nonneg (not_lt.1 hc)]

theorem foldl_mul_const (c x : ℝ) (e : ℕ) :
    (List.range e).foldl (fun acc (_ : ℕ) => acc * c) x = x * c ^ e := by
  induction e generalizing x with
  | zero => simp
  | succ e ih => rw [List.range_succ, List.foldl_append, ih]; simp [pow_succ, mul_assoc]

/-- Multiplying the top by `x_i ^ e`. -/
def powIns (i e : ℕ) : List Ins := (List.range e).flatMap fun _ => [(0, i), (5, 0)]

theorem pow_trans (i e : ℕ) : Trans n (powIns i e) (fun v x => x * v i ^ e) :=
  (Trans.flatMap _ fun _ _ => mul_var i).congr fun _ x _ _ => foldl_mul_const _ x e

theorem foldl_mul_prod {ι : Type} (L : List ι) (h : ι → ℝ) (x : ℝ) :
    L.foldl (fun acc j => acc * h j) x = x * (L.map h).prod := by
  induction L generalizing x with
  | nil => simp
  | cons j L ih => rw [List.foldl_cons, ih, List.map_cons, List.prod_cons]; ring

theorem foldl_add_sum {ι : Type} (L : List ι) (h : ι → ℝ) (x : ℝ) :
    L.foldl (fun acc j => acc + h j) x = x + (L.map h).sum := by
  induction L generalizing x with
  | nil => simp
  | cons j L ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring

end Programs

/-! ## Polynomials -/

theorem list_prod_range (n : ℕ) (h : ℕ → ℝ) :
    ((List.range n).map h).prod = ∏ i ∈ Finset.range n, h i := by
  rw [Finset.prod_eq_multiset_prod, Finset.range_val, Multiset.range, Multiset.map_coe,
    Multiset.prod_coe]

/-- The value of a monomial `(c, es)` in the first `n` variables. -/
noncomputable def monVal (n : ℕ) (v : ℕ → ℝ) (m : UMon) : ℝ :=
  m.1 * ((List.range n).map fun i => v i ^ m.2.getD i 0).prod

/-- The value of a polynomial. -/
noncomputable def polyVal (n : ℕ) (v : ℕ → ℝ) (f : UPoly) : ℝ := (f.map (monVal n v)).sum

def monIns (n : ℕ) (m : UMon) : List Ins :=
  constIns m.1 ++ (List.range n).flatMap fun i => powIns i (m.2.getD i 0)

def polyIns (n : ℕ) (f : UPoly) : List Ins := (2, 0) :: f.flatMap fun m => monIns n m ++ [(4, 0)]

theorem mon_push (n : ℕ) (m : UMon) : Push n (monIns n m) (fun v => monVal n v m) :=
  (Push.trans (const_push m.1) (Trans.flatMap _ fun i _ => pow_trans i _)).congr
    fun _ _ _ => by rw [foldl_mul_prod]; rfl

theorem poly_push (n : ℕ) (f : UPoly) : Push n (polyIns n f) (fun v => polyVal n v f) :=
  (Push.trans push_zero (Trans.flatMap _ fun m _ => (mon_push n m).add)).congr
    fun v _ _ => by rw [foldl_add_sum, zero_add]; rfl

theorem polyVal_uPolyOf {n : ℕ} (v : ℕ → ℝ) (f : SparsePoly n) :
    polyVal n v (uPolyOf f) = f.eval (fun i => v i) := by
  simp only [polyVal, uPolyOf, SparsePoly.eval, List.map_map]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  simp only [Function.comp_apply, monVal, uMonOf, SparseMonomial.eval]
  congr 1
  rw [list_prod_range, ← Fin.prod_univ_eq_prod_range (fun i => v i ^ (List.ofFn m.exps).getD i 0) n]
  simp

theorem polyVal_congr {n : ℕ} {v w : ℕ → ℝ} (h : ∀ j < n, v j = w j) (f : UPoly) :
    polyVal n v f = polyVal n w f := by
  have hm : ∀ m : UMon, monVal n v m = monVal n w m := fun m => by
    unfold monVal
    rw [List.map_congr_left (fun i hi => show v i ^ m.2.getD i 0 = w i ^ m.2.getD i 0 by
      rw [h i (List.mem_range.1 hi)])]
  simp only [polyVal]
  rw [show monVal n v = monVal n w from funext hm]

/-! ## Formulas -/

/-- `f = 0`: `p = f`, `q = f σ - 1`. -/
def eqTail : List Ins := [(7, 0), (3, 0), (5, 0), (1, 0), (6, 0)]

/-- `f ≥ 0`: `p = f - σ²`, `q = -f τ² - 1`. -/
def geTail : List Ins :=
  [(7, 0), (3, 1), (7, 0), (5, 0), (6, 0), (8, 0), (3, 2), (7, 0), (5, 0), (5, 0), (2, 0), (8, 0),
    (6, 0), (1, 0), (6, 0)]

/-- The instructions of a postfix token. -/
def tokIns (n : ℕ) (t : UQFToken) : List Ins :=
  if t.1 = 0 then polyIns n t.2 ++ eqTail
  else if t.1 = 1 then polyIns n t.2 ++ geTail
  else if t.1 = 2 then [(1, 0), (2, 0)]
  else if t.1 = 3 then [(2, 0), (1, 0)]
  else if t.1 = 4 then [(8, 0)]
  else if t.1 = 5 then [(9, 0)]
  else [(10, 0)]

/-- The instructions of a formula. -/
def insOf {n : ℕ} (ψ : QFFormula n) : List Ins := (uQFToRPN (uQFFormulaOf ψ)).flatMap (tokIns n)

/-- `l` pushes `p` and then `q`. For every solution, `p = 0` forces `P` and `q = 0` forces `¬P`;
on the valuation of the machine, `p = 0` if `P` holds and `q = 0` if it fails. -/
def FSpec (n : ℕ) (l : List Ins) (P : (ℕ → ℝ) → Prop) : Prop :=
  ∀ s N g, ∃ p q N' new, run n (s, N, g) l = (q :: p :: s, N', new ++ g) ∧
    (∀ v, Sat v (new ++ g) → v n = 1 → v (n + 1) = 0 → (v p = 0 → P v) ∧ (v q = 0 → ¬ P v)) ∧
    ∀ V, Good n ((s, N, g), V) → V n = 1 → V (n + 1) = 0 →
      (P V → (runV n ((s, N, g), V) l).2 p = 0) ∧ (¬ P V → (runV n ((s, N, g), V) l).2 q = 0)

/-- `P` depends only on the variables of the formula. -/
def Local (n : ℕ) (P : (ℕ → ℝ) → Prop) : Prop :=
  ∀ v w : ℕ → ℝ, (∀ j < n, v j = w j) → (P v ↔ P w)

theorem runV_cons (n : ℕ) (p : St × (ℕ → ℝ)) (i : Ins) (l : List Ins) :
    runV n p (i :: l) = runV n (stepV n p i) l := rfl

theorem runV_nil (n : ℕ) (p : St × (ℕ → ℝ)) : runV n p [] = p := rfl

theorem stepV_eq (n : ℕ) (s : List ℕ) (N : ℕ) (g : List G4) (V : ℕ → ℝ) (i : Ins) :
    stepV n ((s, N, g), V) i = (step n (s, N, g) i, upd V N (newVals V s i)) := rfl

theorem upd_nil (V : ℕ → ℝ) (N : ℕ) : upd V N [] = V := by
  funext j
  simp [upd]

theorem newVals_nil (V : ℕ → ℝ) (s : List ℕ) (o a : ℕ) (h3 : o ≠ 3) (h4 : o ≠ 4) (h5 : o ≠ 5)
    (h6 : o ≠ 6) (h9 : o ≠ 9) (h10 : o ≠ 10) : newVals V s (o, a) = [] := by
  simp [newVals, h3, h4, h5, h6, h9, h10]

/-- The state after a run, with the stack and gates given by the machine. -/
theorem runV_split {n : ℕ} {s : List ℕ} {N : ℕ} {g : List G4} {V : ℕ → ℝ} {l : List Ins}
    {st : St} (e : run n (s, N, g) l = st) :
    runV n ((s, N, g), V) l = (st, (runV n ((s, N, g), V) l).2) :=
  Prod.ext (by rw [runV_fst]; exact e) rfl

section FSpecs

variable {n : ℕ}

theorem FSpec.congr {l : List Ins} {P Q : (ℕ → ℝ) → Prop} (h : FSpec n l P)
    (e : ∀ v, P v ↔ Q v) : FSpec n l Q := by
  intro s N g
  obtain ⟨p, q, N', new, h1, h2, h3⟩ := h s N g
  refine ⟨p, q, N', new, h1, fun v hv k1 k0 => ?_, fun V hV k1 k0 => ?_⟩
  · rw [← e]; exact h2 v hv k1 k0
  · rw [← e]; exact h3 V hV k1 k0

theorem FSpec.not {l : List Ins} {P : (ℕ → ℝ) → Prop} (h : FSpec n l P) :
    FSpec n (l ++ [(8, 0)]) (fun v => ¬ P v) := by
  intro s N g
  obtain ⟨p, q, N', new, e, hs, hc⟩ := h s N g
  refine ⟨q, p, N', new, by rw [run_append, e]; rfl, fun v hv h1 h0 => ?_, fun V hV h1 h0 => ?_⟩
  · exact ⟨fun hq => (hs v hv h1 h0).2 hq, fun hp hnp => hnp ((hs v hv h1 h0).1 hp)⟩
  · rw [runV_append, runV_split e, runV_cons, runV_nil, stepV_eq,
      newVals_nil _ _ 8 0 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), upd_nil]
    exact ⟨fun hnP => (hc V hV h1 h0).2 hnP, fun hnnP => (hc V hV h1 h0).1 (not_not.1 hnnP)⟩

theorem good_const {s : List ℕ} {N : ℕ} {g : List G4} {V : ℕ → ℝ} (h : Good n ((s, N, g), V))
    (h1 : V n = 1) (h0 : V (n + 1) = 0) : n + 2 ≤ N ∧ V n = 1 ∧ V (n + 1) = 0 :=
  ⟨h.1, h1, h0⟩

theorem FSpec.and {l₁ l₂ : List Ins} {P₁ P₂ : (ℕ → ℝ) → Prop} (h₁ : FSpec n l₁ P₁)
    (h₂ : FSpec n l₂ P₂) (o₁ : Ok n l₁) (o₂ : Ok n l₂) (loc₂ : Local n P₂) :
    FSpec n (l₁ ++ l₂ ++ [(9, 0)]) (fun v => P₁ v ∧ P₂ v) := by
  intro s N g
  obtain ⟨p₁, q₁, N₁, new₁, e₁, s₁, c₁⟩ := h₁ s N g
  obtain ⟨p₂, q₂, N₂, new₂, e₂, s₂, c₂⟩ := h₂ (q₁ :: p₁ :: s) N₁ (new₁ ++ g)
  refine ⟨N₂ + 2, N₂ + 3, N₂ + 4, [(2, q₁, q₂, N₂ + 3), (1, N₂, N₂ + 1, N₂ + 2),
    (2, p₂, p₂, N₂ + 1), (2, p₁, p₁, N₂)] ++ new₂ ++ new₁, ?_, ?_, ?_⟩
  · rw [run_append, run_append, e₁, e₂]
    simp [run, step_and]
  · intro v hv h1 h0
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hv
    obtain ⟨k3, hv⟩ := sat_cons hv
    obtain ⟨k2, hv⟩ := sat_cons hv
    obtain ⟨k1, hv⟩ := sat_cons hv
    obtain ⟨k0, hv⟩ := sat_cons hv
    simp only [Holds4, ofG4, Gate.Gate.Holds] at k0 k1 k2 k3
    have t₂ := s₂ v hv h1 h0
    have t₁ := s₁ v (sat_append hv) h1 h0
    refine ⟨fun hp => ?_, fun hq hP => ?_⟩
    · have a1 : v p₁ * v p₁ = 0 := by nlinarith [mul_self_nonneg (v p₁), mul_self_nonneg (v p₂)]
      have a2 : v p₂ * v p₂ = 0 := by nlinarith [mul_self_nonneg (v p₁), mul_self_nonneg (v p₂)]
      exact ⟨t₁.1 (mul_self_eq_zero.1 a1), t₂.1 (mul_self_eq_zero.1 a2)⟩
    · rw [hq] at k3
      rcases mul_eq_zero.1 k3 with k | k
      · exact t₁.2 k hP.1
      · exact t₂.2 k hP.2
  · intro V hV h1 h0
    obtain ⟨g₁, a₁, -⟩ := runV_inv o₁ hV
    rw [runV_split e₁] at g₁ a₁
    dsimp only at g₁ a₁
    have hN := hV.1
    dsimp only at hN
    have v1 : (runV n ((s, N, g), V) l₁).2 n = 1 := by rw [a₁ n (by omega), h1]
    have v0 : (runV n ((s, N, g), V) l₁).2 (n + 1) = 0 := by rw [a₁ (n + 1) (by omega), h0]
    have hc₂ := c₂ _ g₁ v1 v0
    have hc₁ := c₁ V hV h1 h0
    have hp₁ : p₁ < N₁ := g₁.2.1 p₁ (by simp)
    have hq₁ : q₁ < N₁ := g₁.2.1 q₁ (by simp)
    have hloc : P₂ (runV n ((s, N, g), V) l₁).2 ↔ P₂ V :=
      loc₂ _ _ fun j hj => a₁ j (by omega)
    rw [hloc] at hc₂
    obtain ⟨-, a₂, -⟩ := runV_inv o₂ g₁
    dsimp only at a₂
    rw [runV_append, runV_append, runV_split e₁, runV_split e₂, runV_cons, runV_nil, stepV_eq,
      newVals_and]
    simp only [upd_add, List.getD_cons_zero, List.getD_cons_succ]
    rw [a₂ p₁ hp₁, a₂ q₁ hq₁]
    refine ⟨fun hP => ?_, fun hP => ?_⟩
    · rw [hc₁.1 hP.1, hc₂.1 hP.2]; ring
    · rcases not_and_or.1 hP with h | h
      · rw [hc₁.2 h]; ring
      · rw [hc₂.2 h]; ring

theorem FSpec.or {l₁ l₂ : List Ins} {P₁ P₂ : (ℕ → ℝ) → Prop} (h₁ : FSpec n l₁ P₁)
    (h₂ : FSpec n l₂ P₂) (o₁ : Ok n l₁) (o₂ : Ok n l₂) (loc₂ : Local n P₂) :
    FSpec n (l₁ ++ l₂ ++ [(10, 0)]) (fun v => P₁ v ∨ P₂ v) := by
  intro s N g
  obtain ⟨p₁, q₁, N₁, new₁, e₁, s₁, c₁⟩ := h₁ s N g
  obtain ⟨p₂, q₂, N₂, new₂, e₂, s₂, c₂⟩ := h₂ (q₁ :: p₁ :: s) N₁ (new₁ ++ g)
  refine ⟨N₂, N₂ + 3, N₂ + 4, [(1, N₂ + 1, N₂ + 2, N₂ + 3), (2, q₂, q₂, N₂ + 2),
    (2, q₁, q₁, N₂ + 1), (2, p₁, p₂, N₂)] ++ new₂ ++ new₁, ?_, ?_, ?_⟩
  · rw [run_append, run_append, e₁, e₂]
    simp [run, step_or]
  · intro v hv h1 h0
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hv
    obtain ⟨k3, hv⟩ := sat_cons hv
    obtain ⟨k2, hv⟩ := sat_cons hv
    obtain ⟨k1, hv⟩ := sat_cons hv
    obtain ⟨k0, hv⟩ := sat_cons hv
    simp only [Holds4, ofG4, Gate.Gate.Holds] at k0 k1 k2 k3
    have t₂ := s₂ v hv h1 h0
    have t₁ := s₁ v (sat_append hv) h1 h0
    refine ⟨fun hp => ?_, fun hq hP => ?_⟩
    · rw [hp] at k0
      rcases mul_eq_zero.1 k0 with k | k
      · exact Or.inl (t₁.1 k)
      · exact Or.inr (t₂.1 k)
    · have a1 : v q₁ * v q₁ = 0 := by nlinarith [mul_self_nonneg (v q₁), mul_self_nonneg (v q₂)]
      have a2 : v q₂ * v q₂ = 0 := by nlinarith [mul_self_nonneg (v q₁), mul_self_nonneg (v q₂)]
      rcases hP with h | h
      · exact t₁.2 (mul_self_eq_zero.1 a1) h
      · exact t₂.2 (mul_self_eq_zero.1 a2) h
  · intro V hV h1 h0
    obtain ⟨g₁, a₁, -⟩ := runV_inv o₁ hV
    rw [runV_split e₁] at g₁ a₁
    dsimp only at g₁ a₁
    have hN := hV.1
    dsimp only at hN
    have v1 : (runV n ((s, N, g), V) l₁).2 n = 1 := by rw [a₁ n (by omega), h1]
    have v0 : (runV n ((s, N, g), V) l₁).2 (n + 1) = 0 := by rw [a₁ (n + 1) (by omega), h0]
    have hc₂ := c₂ _ g₁ v1 v0
    have hc₁ := c₁ V hV h1 h0
    have hp₁ : p₁ < N₁ := g₁.2.1 p₁ (by simp)
    have hq₁ : q₁ < N₁ := g₁.2.1 q₁ (by simp)
    have hloc : P₂ (runV n ((s, N, g), V) l₁).2 ↔ P₂ V :=
      loc₂ _ _ fun j hj => a₁ j (by omega)
    rw [hloc] at hc₂
    obtain ⟨-, a₂, -⟩ := runV_inv o₂ g₁
    dsimp only at a₂
    rw [runV_append, runV_append, runV_split e₁, runV_split e₂, runV_cons, runV_nil, stepV_eq,
      newVals_or]
    simp only [upd_self, upd_add, List.getD_cons_zero, List.getD_cons_succ]
    rw [a₂ p₁ hp₁, a₂ q₁ hq₁]
    refine ⟨fun hP => ?_, fun hP => ?_⟩
    · rcases hP with h | h
      · rw [hc₁.1 h]; ring
      · rw [hc₂.1 h]; ring
    · rw [hc₁.2 fun h => hP (Or.inl h), hc₂.2 fun h => hP (Or.inr h)]; ring

theorem FSpec.false : FSpec n [(1, 0), (2, 0)] (fun _ => False) := by
  intro s N g
  refine ⟨n, n + 1, N, [], rfl, fun v _ h1 _ => ⟨fun h => by rw [h1] at h; simp at h,
    fun _ h => h⟩, fun V _ _ h0 => ⟨fun h => h.elim, fun _ => ?_⟩⟩
  simp only [runV_cons, runV_nil, stepV_eq, step_one, newVals_one, newVals_zero, upd_nil, h0]

theorem FSpec.true : FSpec n [(2, 0), (1, 0)] (fun _ => True) := by
  intro s N g
  refine ⟨n + 1, n, N, [], rfl, fun v _ h1 _ => ⟨fun _ => trivial,
    fun h _ => by rw [h1] at h; simp at h⟩, fun V _ _ h0 => ⟨fun _ => ?_, fun h => (h trivial).elim⟩⟩
  simp only [runV_cons, runV_nil, stepV_eq, step_zero, newVals_one, newVals_zero, upd_nil, h0]

theorem Ok.append {l₁ l₂ : List Ins} (h₁ : Ok n l₁) (h₂ : Ok n l₂) : Ok n (l₁ ++ l₂) :=
  fun i hi => (List.mem_append.1 hi).elim (h₁ i) (h₂ i)

theorem Ok.flatMap {ι : Type} {L : List ι} {P : ι → List Ins} (h : ∀ j ∈ L, Ok n (P j)) :
    Ok n (L.flatMap P) := fun i hi => by
  obtain ⟨j, hj, hi⟩ := List.mem_flatMap.1 hi
  exact h j hj i hi

theorem ok_polyIns (f : UPoly) : Ok n (polyIns n f) := by
  have hc : ∀ c : ℤ, Ok n (constIns c) := fun c => by
    refine Ok.append (fun i hi => ?_) ?_
    · rcases List.mem_cons.1 hi with rfl | hi
      · simp
      · obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hi
        by_cases hb : c.natAbs.testBit j <;> simp [bitIns, hb] at hj <;>
          rcases hj with rfl | rfl | rfl | rfl <;> simp
    · split <;> simp [Ok]
  have hp : ∀ i e, i < n → Ok n (powIns i e) := fun i e hi =>
    Ok.flatMap fun _ _ j hj => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
      rcases hj with rfl | rfl <;> simp [hi]
  refine fun i hi => ?_
  rcases List.mem_cons.1 hi with rfl | hi
  · simp
  · exact (Ok.flatMap fun m _ => Ok.append (Ok.append (hc m.1)
      (Ok.flatMap fun j hj => hp j _ (List.mem_range.1 hj))) (by simp [Ok])) i hi

theorem eq_spec (f : UPoly) : FSpec n (polyIns n f ++ eqTail) (fun v => polyVal n v f = 0) := by
  intro s N g
  obtain ⟨r, N₁, new₁, e₁, k₁⟩ := poly_push n f s N g
  refine ⟨r, N₁ + 2, N₁ + 3, [(1, N₁ + 2, n, N₁ + 1), (2, r, N₁, N₁ + 1)] ++ new₁,
    by rw [run_append, e₁]; rfl, fun v hv h1 h0 => ?_, fun V hV h1 h0 => ?_⟩
  · simp only [List.cons_append, List.nil_append] at hv
    obtain ⟨k3, hv⟩ := sat_cons hv
    obtain ⟨k2, hv⟩ := sat_cons hv
    simp only [Holds4, ofG4, Gate.Gate.Holds] at k2 k3
    have hr : v r = polyVal n v f := k₁ v hv h1 h0
    refine ⟨fun hp => show polyVal n v f = 0 by rw [← hr]; exact hp, fun hq hf => ?_⟩
    rw [hr, hf, zero_mul] at k2
    rw [hq, h1] at k3
    linarith
  · obtain ⟨g₁, a₁, -⟩ := runV_inv (ok_polyIns f) hV
    rw [runV_split e₁] at g₁ a₁
    dsimp only at g₁ a₁
    have hN := hV.1
    dsimp only at hN
    have hr : r < N₁ := g₁.2.1 r (by simp)
    have hN₁ : N ≤ N₁ := by
      have := (runV_inv (ok_polyIns f) hV).2.2
      rw [runV_split e₁] at this
      exact this
    have v1 : (runV n ((s, N, g), V) (polyIns n f)).2 n = 1 := by rw [a₁ n (by omega), h1]
    have v0 : (runV n ((s, N, g), V) (polyIns n f)).2 (n + 1) = 0 := by
      rw [a₁ (n + 1) (by omega), h0]
    have hval : (runV n ((s, N, g), V) (polyIns n f)).2 r = polyVal n V f := by
      rw [k₁ _ g₁.2.2.2 v1 v0]
      exact polyVal_congr (fun j hj => a₁ j (by omega)) f
    rw [runV_append, runV_split e₁]
    simp only [eqTail, runV_cons, runV_nil, stepV_eq, step_dup, step_fresh, step_mul, step_one,
      step_sub, newVals_dup, newVals_fresh, newVals_mul, newVals_one, newVals_sub, upd_nil,
      List.getD_cons_zero, List.getD_cons_succ]
    simp (disch := omega) only [upd, if_pos, if_neg, Nat.sub_self, Nat.add_sub_cancel_left,
      List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
    simp only [choose, if_true, v1, hval]
    refine ⟨fun h => h, fun h => ?_⟩
    rw [mul_inv_cancel₀ h]
    ring

theorem ge_spec (f : UPoly) : FSpec n (polyIns n f ++ geTail) (fun v => 0 ≤ polyVal n v f) := by
  intro s N g
  obtain ⟨r, M, new₁, e₁, k₁⟩ := poly_push n f s N g
  refine ⟨M + 2, M + 7, M + 8, [(1, M + 7, n, M + 6), (1, M + 6, M + 5, n + 1),
    (2, r, M + 4, M + 5), (2, M + 3, M + 3, M + 4), (1, M + 2, M + 1, r), (2, M, M, M + 1)] ++ new₁,
    by rw [run_append, e₁]; rfl, fun v hv h1 h0 => ?_, fun V hV h1 h0 => ?_⟩
  · simp only [List.cons_append, List.nil_append] at hv
    obtain ⟨k5, hv⟩ := sat_cons hv
    obtain ⟨k4, hv⟩ := sat_cons hv
    obtain ⟨k3, hv⟩ := sat_cons hv
    obtain ⟨k2, hv⟩ := sat_cons hv
    obtain ⟨k1, hv⟩ := sat_cons hv
    obtain ⟨k0, hv⟩ := sat_cons hv
    simp only [Holds4, ofG4, Gate.Gate.Holds] at k0 k1 k2 k3 k4 k5
    have hr : v r = polyVal n v f := k₁ v hv h1 h0
    show (v (M + 2) = 0 → 0 ≤ polyVal n v f) ∧ (v (M + 7) = 0 → ¬ 0 ≤ polyVal n v f)
    rw [← hr]
    refine ⟨fun hp => ?_, fun hq hge => ?_⟩
    · nlinarith [mul_self_nonneg (v M)]
    · rw [hq, h1] at k5
      rw [h0] at k4
      nlinarith [mul_nonneg hge (mul_self_nonneg (v (M + 3)))]
  · obtain ⟨g₁, a₁, -⟩ := runV_inv (ok_polyIns f) hV
    rw [runV_split e₁] at g₁ a₁
    dsimp only at g₁ a₁
    have hN := hV.1
    dsimp only at hN
    have hr : r < M := g₁.2.1 r (by simp)
    have hNM : N ≤ M := by
      have := (runV_inv (ok_polyIns f) hV).2.2
      rw [runV_split e₁] at this
      exact this
    have v1 : (runV n ((s, N, g), V) (polyIns n f)).2 n = 1 := by rw [a₁ n (by omega), h1]
    have v0 : (runV n ((s, N, g), V) (polyIns n f)).2 (n + 1) = 0 := by
      rw [a₁ (n + 1) (by omega), h0]
    have hval : (runV n ((s, N, g), V) (polyIns n f)).2 r = polyVal n V f := by
      rw [k₁ _ g₁.2.2.2 v1 v0]
      exact polyVal_congr (fun j hj => a₁ j (by omega)) f
    rw [runV_append, runV_split e₁]
    simp only [geTail, runV_cons, runV_nil, stepV_eq, step_dup, step_fresh, step_mul, step_one,
      step_zero, step_sub, step_swap, newVals_dup, newVals_fresh, newVals_mul, newVals_one,
      newVals_zero, newVals_sub, newVals_swap, upd_nil, List.getD_cons_zero,
      List.getD_cons_succ, List.drop_succ_cons, List.drop_zero]
    simp (disch := omega) only [upd_lt, upd_ge, Nat.sub_self, Nat.add_sub_cancel_left,
      Nat.add_sub_add_left, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
    simp only [choose, v1, v0, hval, one_ne_zero, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide, if_false, if_true]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [Real.mul_self_sqrt h]; ring
    · have hneg : 0 ≤ -polyVal n V f := by linarith
      have hs := Real.mul_self_sqrt hneg
      have hs0 : √(-polyVal n V f) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hs; linarith
      field_simp
      nlinarith [hs]

end FSpecs

theorem local_eval {n : ℕ} (ψ : QFFormula n) : Local n (fun v => ψ.eval (fun i => v i)) := by
  intro v w h
  have : (fun i : Fin n => v i) = (fun i : Fin n => w i) := funext fun i => h i i.2
  simp only [this]

theorem insOf_spec {n : ℕ} (ψ : QFFormula n) :
    Ok n (insOf ψ) ∧ FSpec n (insOf ψ) (fun v => ψ.eval (fun i => v i)) := by
  induction ψ with
  | atom a =>
    cases a with
    | eqZero f =>
      have e : insOf (.atom (.eqZero f)) = polyIns n (uPolyOf f) ++ eqTail := by
        simp [insOf, uQFFormulaOf, uQFToRPN, tokIns]
      rw [e]
      refine ⟨(ok_polyIns _).append (by simp [Ok, eqTail]), (eq_spec _).congr fun v => ?_⟩
      rw [polyVal_uPolyOf]
      rfl
    | geZero f =>
      have e : insOf (.atom (.geZero f)) = polyIns n (uPolyOf f) ++ geTail := by
        simp [insOf, uQFFormulaOf, uQFToRPN, tokIns]
      rw [e]
      refine ⟨(ok_polyIns _).append (by simp [Ok, geTail]), (ge_spec _).congr fun v => ?_⟩
      rw [polyVal_uPolyOf]
      rfl
  | const b =>
    cases b
    · have e : insOf (QFFormula.const (n := n) false) = [(1, 0), (2, 0)] := by
        simp [insOf, uQFFormulaOf, uQFToRPN, tokIns]
      rw [e]
      exact ⟨by simp [Ok], FSpec.false.congr fun v => by simp [QFFormula.eval]⟩
    · have e : insOf (QFFormula.const (n := n) true) = [(2, 0), (1, 0)] := by
        simp [insOf, uQFFormulaOf, uQFToRPN, tokIns]
      rw [e]
      exact ⟨by simp [Ok], FSpec.true.congr fun v => by simp [QFFormula.eval]⟩
  | not ψ ih =>
    have e : insOf (.not ψ) = insOf ψ ++ [(8, 0)] := by
      simp [insOf, uQFFormulaOf, uQFToRPN, tokIns]
    rw [e]
    exact ⟨ih.1.append (by simp [Ok]), ih.2.not.congr fun v => Iff.rfl⟩
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    have e : insOf (.and ψ₁ ψ₂) = insOf ψ₁ ++ insOf ψ₂ ++ [(9, 0)] := by
      simp [insOf, uQFFormulaOf, uQFToRPN, tokIns]
    rw [e]
    exact ⟨(ih₁.1.append ih₂.1).append (by simp [Ok]),
      (FSpec.and ih₁.2 ih₂.2 ih₁.1 ih₂.1 (local_eval ψ₂)).congr fun v => Iff.rfl⟩
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    have e : insOf (.or ψ₁ ψ₂) = insOf ψ₁ ++ insOf ψ₂ ++ [(10, 0)] := by
      simp [insOf, uQFFormulaOf, uQFToRPN, tokIns]
    rw [e]
    exact ⟨(ih₁.1.append ih₂.1).append (by simp [Ok]),
      (FSpec.or ih₁.2 ih₂.2 ih₁.1 ih₂.1 (local_eval ψ₂)).congr fun v => Iff.rfl⟩

/-! ## The system of gates of a formula -/

theorem runV_pair (n : ℕ) (p : St × (ℕ → ℝ)) (l : List Ins) :
    runV n p l = (run n p.1 l, (runV n p l).2) := Prod.ext (runV_fst n p l) rfl

/-- The start: the constants `x_n = 1` and `x_{n+1} + x_{n+1} = x_{n+1}`. -/
def init (n : ℕ) : St := ([], n + 2, [(1, n + 1, n + 1, n + 1), (0, n, 0, 0)])

/-- The gates of an instruction list, with `p = 0` for the residual `p` of the formula, and the
number of variables. -/
def circuit (n : ℕ) (l : List Ins) : List G4 × ℕ :=
  ((1, (run n (init n) l).1.getD 1 0, n + 1, n + 1) :: (run n (init n) l).2.2,
    (run n (init n) l).2.1)

theorem lt4_varsLt {N : ℕ} {t : G4} (h : Lt4 N t) : (ofG4 t).VarsLt N := by
  obtain ⟨o, x, y, z⟩ := t
  obtain ⟨hx, hy, hz⟩ := h
  rcases o with _ | _ | o <;> simp_all [ofG4, Gate.Gate.VarsLt]

theorem solves_iff (S : List G4) (v : ℕ → ℝ) : Gate.Solves (S.map ofG4) v ↔ Sat v S := by
  unfold Gate.Solves Sat Holds4
  exact List.forall_mem_map

theorem good_init (n : ℕ) (V : ℕ → ℝ) (h1 : V n = 1) (h0 : V (n + 1) = 0) :
    Good n (init n, V) := by
  show Good n (([], n + 2, [(1, n + 1, n + 1, n + 1), (0, n, 0, 0)]), V)
  refine ⟨le_rfl, by simp, ?_, ?_⟩
  · intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl <;> exact ⟨by (try dsimp only); omega, by (try dsimp only); omega,
      by (try dsimp only); omega⟩
  · intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl <;> simp [Holds4, ofG4, Gate.Gate.Holds, h1, h0]

/-- All variables of the system are below the number of variables. -/
theorem circuit_vars {n : ℕ} (ψ : QFFormula n) :
    ∀ g ∈ (circuit n (insOf ψ)).1.map ofG4, g.VarsLt (circuit n (insOf ψ)).2 := by
  let V : ℕ → ℝ := fun j => if j = n then 1 else 0
  have hg := (runV_inv (insOf_spec ψ).1 (good_init n V (by simp [V]) (by simp [V]))).1
  rw [runV_pair] at hg
  obtain ⟨hN, hs, hgates, -⟩ := hg
  intro g hg'
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hg'
  apply lt4_varsLt
  simp only [circuit, List.mem_cons] at ht ⊢
  dsimp only at hN hs hgates
  rcases ht with rfl | ht
  · exact ⟨getD_lt hs (by omega) 1, by dsimp only; omega, by dsimp only; omega⟩
  · exact hgates t ht

/-- **The formula is satisfiable iff its system of gates has a solution.** -/
theorem circuit_iff {n : ℕ} (ψ : QFFormula n) :
    (∃ x, ψ.eval x) ↔ ∃ v, Gate.Solves ((circuit n (insOf ψ)).1.map ofG4) v := by
  obtain ⟨hok, hspec⟩ := insOf_spec ψ
  obtain ⟨p, q, N', new, e, hs, hc⟩ := hspec [] (n + 2) [(1, n + 1, n + 1, n + 1), (0, n, 0, 0)]
  have e' : run n (init n) (insOf ψ) = ([q, p], N', new ++ [(1, n + 1, n + 1, n + 1), (0, n, 0, 0)]) := e
  simp only [solves_iff, circuit, e']
  constructor
  · rintro ⟨x, hx⟩
    let V : ℕ → ℝ := fun j => if h : j < n then x ⟨j, h⟩ else if j = n then 1 else 0
    have h1 : V n = 1 := by simp [V]
    have h0 : V (n + 1) = 0 := by simp [V]
    have hgood := good_init n V h1 h0
    have hP : ψ.eval (fun i => V i) := by
      have : (fun i : Fin n => V i) = x := funext fun i => by simp [V, i.2]
      rw [this]; exact hx
    have hp := (hc V hgood h1 h0).1 hP
    obtain ⟨hg, -⟩ := runV_inv hok hgood
    rw [runV_pair] at hg
    refine ⟨(runV n (init n, V) (insOf ψ)).2, fun t ht => ?_⟩
    rcases List.mem_cons.1 ht with rfl | ht
    · simp only [Holds4, ofG4, Gate.Gate.Holds, List.getD_cons_succ, List.getD_cons_zero]
      change (runV n (([], n + 2, [(1, n + 1, n + 1, n + 1), (0, n, 0, 0)]), V) (insOf ψ)).2 p
        + _ = _
      rw [hp, zero_add]
    · have := hg.2.2.2
      rw [e'] at this
      exact this t ht
  · rintro ⟨v, hv⟩
    obtain ⟨kp, hv⟩ := sat_cons hv
    have hz : Holds4 v (1, n + 1, n + 1, n + 1) := hv _ (by simp)
    have ho : Holds4 v (0, n, 0, 0) := hv _ (by simp)
    simp only [Holds4, ofG4, Gate.Gate.Holds, List.getD_cons_succ, List.getD_cons_zero] at kp hz ho
    have h0 : v (n + 1) = 0 := by linarith
    have hp : v p = 0 := by linarith
    exact ⟨_, (hs v hv ho h0).1 hp⟩

/-! ## The ETR-INV instance -/

/-- A constraint of `ArtGallery.ETRINV` as one of `etrInv`. -/
def conv : ETRINV.Constraint → InvConstraint
  | .one x => .one x
  | .add x y z => .add x y z
  | .inv x y => .inv x y

theorem conv_holds (Y : ℕ → ℝ) (c : ETRINV.Constraint) : (conv c).Holds Y ↔ c.Holds Y := by
  cases c <;> rfl

/-- The exponent `k` of the scaling `ε = 2^(-2^k)` for `m` gates on `N` variables. -/
def kOf (N m : ℕ) : ℕ := Gate.ballExp N m + 2

/-- The ETR-INV instance of a system of gates on `N` variables: scaling by `ε` (paper §4,
`Gate.scaleSystem`), then the gadgets of `Chain.invSystem`. -/
def invOf (S : List G4) (N : ℕ) : List InvConstraint :=
  (Chain.invSystem (N + kOf N S.length + 1 + S.length)
    (Gate.scaleSystem N (kOf N S.length) (S.map ofG4))).map conv

theorem invOf_iff (S : List G4) (N : ℕ) (hS : ∀ g ∈ S.map ofG4, g.VarsLt N) :
    (∃ v, Gate.Solves (S.map ofG4) v) ↔ etrInv.accepts (invOf S N) := by
  have hk : 2 ≤ kOf N S.length := by simp [kOf]
  have hlen : (S.map ofG4).length = S.length := List.length_map _
  show _ ↔ ∃ x : ℕ → ℝ, (∀ i, 1 / 2 ≤ x i ∧ x i ≤ 2) ∧ ∀ c ∈ invOf S N, c.Holds x
  simp only [invOf, List.forall_mem_map, conv_holds]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨w, hw, hwR⟩ := Gate.ball_bound (S.map ofG4) N hS ⟨v, hv⟩
    rw [hlen] at hwR
    obtain ⟨y, hy, hyr⟩ := Gate.scaleSystem_complete hk hS hw hwR (Gate.eps_mul_ball_le _)
    have hT := Gate.scaleSystem_vars hk hS
    rw [hlen] at hT
    obtain ⟨Y, hYr, hY, -, -⟩ := Chain.invSystem_complete hT hy hyr
    exact ⟨Y, hYr, hY⟩
  · rintro ⟨Y, -, hY⟩
    exact ⟨_, Gate.scaleSystem_sound hk _ (Chain.invSystem_sound hY)⟩

/-- The ETR-INV instance of an `etr` instance. -/
def reduce (X : Formula) : List InvConstraint :=
  invOf (circuit X.n (insOf X.φ)).1 (circuit X.n (insOf X.φ)).2

/-- **An `etr` instance is satisfiable iff its ETR-INV instance is.** -/
theorem reduce_iff (X : Formula) : etr.accepts X ↔ etrInv.accepts (reduce X) :=
  (circuit_iff X.φ).trans (invOf_iff _ _ (circuit_vars X.φ))

end Hull.Inv

#print axioms Hull.Inv.circuit_iff
#print axioms Hull.Inv.circuit_vars
#print axioms Hull.Inv.reduce_iff
