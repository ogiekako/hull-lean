import Cham.Concrete

/-!
# The signal system of an `ETR-INV` instance is well formed
-/

namespace Hull.Cham.Lay

open Sig

/-- Good terms: one to three, sorted, in range, with coefficients `±1/2, ±1`. -/
def GoodT (n : ℕ) (t : List (ℕ × ℚ)) : Prop :=
  1 ≤ t.length ∧ t.length ≤ 3 ∧ t.Pairwise (fun p q => p.1 < q.1) ∧
    ∀ p ∈ t, p.1 < n ∧ (p.2 = 1 / 2 ∨ p.2 = -1 / 2 ∨ p.2 = 1 ∨ p.2 = -1)

def GoodL (n : ℕ) (l : LinT) : Prop := GoodT n l.terms ∧ |l.c1| ≤ 2 ∧ |l.c2| ≤ 4

theorem goodT_neg {n : ℕ} {t : List (ℕ × ℚ)} (h : GoodT n t) :
    GoodT n (t.map fun p => (p.1, -p.2)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by simpa using h1, by simpa using h2, ?_, ?_⟩
  · rw [List.pairwise_map]; exact h3
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨a, b⟩ := h4 q hq
    refine ⟨a, ?_⟩
    rcases b with e | e | e | e <;> rw [e] <;> norm_num

theorem good_eqn {n : ℕ} {c1 c2 : ℚ} {t : List (ℕ × ℚ)} (ht : GoodT n t) (h1 : |c1| ≤ 2)
    (h2 : |c2| ≤ 4) : ∀ l ∈ eqn c1 c2 t, GoodL n l := by
  intro l hl
  simp only [eqn, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact ⟨ht, h1, h2⟩
  · exact ⟨goodT_neg ht, by rw [abs_neg]; exact h1, by rw [abs_neg]; exact h2⟩

theorem goodT_one {n a : ℕ} {e : ℚ} (ha : a < n)
    (he : e = 1 / 2 ∨ e = -1 / 2 ∨ e = 1 ∨ e = -1) : GoodT n [(a, e)] := by
  refine ⟨by simp, by simp, by simp, ?_⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp; exact ⟨ha, he⟩

theorem goodT_two {n a b : ℕ} {e f : ℚ} (hab : a < b) (hb : b < n)
    (he : e = 1 / 2 ∨ e = -1 / 2 ∨ e = 1 ∨ e = -1)
    (hf : f = 1 / 2 ∨ f = -1 / 2 ∨ f = 1 ∨ f = -1) : GoodT n [(a, e), (b, f)] := by
  refine ⟨by simp, by simp, by simpa using hab, ?_⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨by omega, he⟩
  · exact ⟨hb, hf⟩

theorem goodT_three {n a b c : ℕ} {e f g : ℚ} (hab : a < b) (hbc : b < c) (hc : c < n)
    (he : e = 1 / 2 ∨ e = -1 / 2 ∨ e = 1 ∨ e = -1)
    (hf : f = 1 / 2 ∨ f = -1 / 2 ∨ f = 1 ∨ f = -1)
    (hg : g = 1 / 2 ∨ g = -1 / 2 ∨ g = 1 ∨ g = -1) : GoodT n [(a, e), (b, f), (c, g)] := by
  refine ⟨by simp, by simp, ?_, ?_⟩
  · refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨?_, List.pairwise_singleton _ _⟩⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hab
      · exact hab.trans hbc
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst hx; exact hbc
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by omega, he⟩
    · exact ⟨by omega, hf⟩
    · exact ⟨hc, hg⟩

theorem good_sqLin {n a b o : ℕ} {e : ℚ} (hab : a < b) (hbo : b < o) (ho : o + 5 < n)
    (he : e = 1 ∨ e = -1) : ∀ l ∈ sqLin a b e o, GoodL n l := by
  have hme : -e = 1 / 2 ∨ -e = -1 / 2 ∨ -e = 1 ∨ -e = -1 := by
    rcases he with rfl | rfl <;> norm_num
  have hpe : e = 1 / 2 ∨ e = -1 / 2 ∨ e = 1 ∨ e = -1 := by
    rcases he with rfl | rfl <;> norm_num
  intro l hl
  simp only [sqLin, List.mem_append] at hl
  rcases hl with (hl | hl) | hl
  · exact good_eqn (goodT_three hab hbo (by omega) (by norm_num) hme (by norm_num))
      (by norm_num) (by norm_num) l hl
  · exact good_eqn (goodT_three hab (by omega) (by omega) (by norm_num) hpe (by norm_num))
      (by norm_num) (by norm_num) l hl
  · exact good_eqn (goodT_three (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
      (by norm_num)) (by norm_num) (by norm_num) l hl

theorem good_local {n k : ℕ} (hk : B * k + B ≤ n) (c : InvConstraint) :
    ∀ l ∈ localLin k c, GoodL n l := by
  have hB : B = 15 := rfl
  cases c with
  | one i =>
    exact good_eqn (goodT_one (by omega) (by norm_num)) (by norm_num) (by norm_num)
  | add i j m =>
    exact good_eqn (goodT_three (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
      (by norm_num)) (by norm_num) (by norm_num)
  | inv i j =>
    intro l hl
    simp only [localLin, List.mem_append] at hl
    rcases hl with (hl | hl) | hl
    · exact good_sqLin (by omega) (by omega) (by omega) (Or.inl rfl) l hl
    · exact good_sqLin (by omega) (by omega) (by omega) (Or.inr rfl) l hl
    · exact good_eqn (goodT_two (by omega) (by omega) (by norm_num) (by norm_num))
        (by norm_num) (by norm_num) l hl

theorem localLin_ne (k : ℕ) (c : InvConstraint) : localLin k c ≠ [] := by
  cases c <;> simp [localLin, eqn, sqLin]

theorem occ_lt {cs : List InvConstraint} {p : ℕ × ℕ} (hp : p ∈ occAt 0 cs) :
    p.1 < B * cs.length := by
  obtain ⟨k, c, hk, q, hq, rfl⟩ := of_mem_occAt hp
  have := Sig.slot_lt hq
  have hkl : k < cs.length := (List.getElem?_eq_some_iff.1 hk).1
  simp only [zero_add]
  have : B * k + B ≤ B * cs.length := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hkl
  omega

/-- **`sys cs` is well formed** for a nonempty instance. -/
theorem sys_WF {cs : List InvConstraint} (hcs : cs ≠ []) : WF (sys cs) (B * cs.length) := by
  have hlen : 0 < cs.length := List.length_pos_iff.2 hcs
  have hB : B = 15 := rfl
  have hgood : ∀ l ∈ (sys cs).lin, GoodL (B * cs.length) l := by
    intro l hl
    simp only [sys, List.mem_append] at hl
    rcases hl with (hl | hl) | hl
    · obtain ⟨k, c, hk, hl⟩ := of_mem_linAt hl
      have hkl : k < cs.length := (List.getElem?_eq_some_iff.1 hk).1
      refine good_local ?_ c l (by simpa using hl)
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hkl
    · simp only [bounds, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hl
      obtain ⟨p, hp, rfl | rfl⟩ := hl
      · exact ⟨goodT_one (occ_lt hp) (by norm_num), by norm_num, by norm_num⟩
      · exact ⟨goodT_one (occ_lt hp) (by norm_num), by norm_num, by norm_num⟩
    · simp only [links, List.mem_flatMap] at hl
      obtain ⟨p, hp, q, hq, hl⟩ := hl
      split_ifs at hl with h
      · exact good_eqn (goodT_two h.1 (occ_lt hq) (by norm_num) (by norm_num)) (by norm_num)
          (by norm_num) l hl
      · simp at hl
  refine
    { n1 := by rw [hB]; omega
      lin_ne := ?_
      len := fun l hl => ⟨(hgood l hl).1.1, (hgood l hl).1.2.1⟩
      sorted := fun l hl => (hgood l hl).1.2.2.1
      idx := fun l hl p hp => ((hgood l hl).1.2.2.2 p hp).1
      coef := fun l hl p hp => ((hgood l hl).1.2.2.2 p hp).2
      c1 := fun l hl => (hgood l hl).2.1
      c2 := fun l hl => (hgood l hl).2.2
      fs := ?_ }
  · obtain ⟨c, cs', rfl⟩ := List.exists_cons_of_ne_nil hcs
    simp only [sys, linAt]
    intro h
    have := localLin_ne 0 c
    simp_all
  · intro f hf
    obtain ⟨k, c, hk, hf⟩ := of_mem_fAt hf
    have hkl : k < cs.length := (List.getElem?_eq_some_iff.1 hk).1
    have : B * k + B ≤ B * cs.length := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hkl
    simp only [zero_add] at hf
    cases c with
    | one i => simp [localF] at hf
    | add i j m => simp [localF] at hf
    | inv i j =>
      simp only [localF, sqF, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> constructor <;> omega

end Hull.Cham.Lay
