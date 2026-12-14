import Relay
open Set
noncomputable section
namespace Hull.Tensor.Local

abbrev Kind := Fin 4

def four {β : Kind → Sort _} (a : β 0) (b : β 1) (c : β 2) (d : β 3) :
    (k : Kind) → β k :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun i => nomatch i))))

def Col : Kind → Type := four (β := fun _ => Type) Pair Pair Mixed Pair
def Row : Kind → Type := four (β := fun _ => Type) Three Three Index Three

instance cols (k : Kind) : Fintype (Col k) :=
  four (β := fun j => Fintype (Col j)) (inferInstance : Fintype Pair)
    (inferInstance : Fintype Pair) (inferInstance : Fintype Mixed) (inferInstance : Fintype Pair) k
instance rows (k : Kind) : Fintype (Row k) :=
  four (β := fun j => Fintype (Row j)) (inferInstance : Fintype Three)
    (inferInstance : Fintype Three) (inferInstance : Fintype Index) (inferInstance : Fintype Three) k

def val (m : Mode) (a b : ℝ) : ∀ k, Col k → ℝ :=
  four (β := fun j => Col j → ℝ) (disp (aux a)) (disp (aux b)) (data a b) (disp (result m a b))

def unit (a b : ℝ) : ∀ k, Row k → ℂ :=
  four (β := fun j => Row j → ℂ) (fun i => G a (pick i)) (fun i => G b (pick i))
    (form (X a) (X b) (data a b)) (fun _ => 1)

def diag : ∀ k, Row k → Col k → ℂ :=
  four (β := fun j => Row j → Col j → ℂ) (last ∘ pick) (last ∘ pick) coeff (last ∘ pick)

def group (m : Mode) {a b : ℝ} (ha : Small a) (hb : Small b) (k : Kind) : Block where
  D := Col k
  R := Row k
  dims := by
    fin_cases k
    · exact (auxBlock a ha).dims
    · exact (auxBlock b hb).dims
    · exact (mixBlock a b ha hb).dims
    · exact (relayBlock 1).dims
  y := val m a b k
  u := unit a b k
  c := diag k
  bounded := by
    fin_cases k
    · exact (auxBlock a ha).bounded
    · exact (auxBlock b hb).bounded
    · exact (mixBlock a b ha hb).bounded
    · exact (relayBlock 1).bounded
  unit := by
    fin_cases k
    · exact (auxBlock a ha).unit
    · exact (auxBlock b hb).unit
    · exact (mixBlock a b ha hb).unit
    · exact (relayBlock 1).unit
  ball := by
    fin_cases k
    · exact (auxBlock a ha).ball
    · exact (auxBlock b hb).ball
    · exact (mixBlock a b ha hb).ball
    · exact (relayBlock 1).ball

def line (m : Mode) : ∀ k, Row k → Line :=
  four (β := fun j => Row j → Line) left right mixed (fun i => relay i (output m))

def endCol : ∀ k, Row k → Pair → ℂ :=
  four (β := fun j => Row j → Pair → ℂ) 0 0 0 (last ∘ pick)

def localCol (m : Mode) (k : Kind) (i : Row k) : ∀ l, Col l → ℂ :=
  four (β := fun l => Col l → ℂ) (line m k i).h (line m k i).g (line m k i).t (endCol k i)

theorem diagonal (m : Mode) (k : Kind) (i : Row k) : localCol m k i k = diag k i := by
  fin_cases k
  · rfl
  · rfl
  · rcases i with ⟨a,b,s⟩; rfl
  · rfl

lemma later (m : Mode) (k : Kind) (i : Row k) (l : Kind) (lt : k < l) :
    localCol m k i l = 0 := by
  fin_cases k <;> fin_cases l <;> first | rfl | contradiction

theorem eval_line (m : Mode) (a b : ℝ) (k : Kind) (i : Row k) :
    (line m k i).eval a b + dot (endCol k i) (disp (result m a b)) = unit a b k i := by
  fin_cases k
  · change (left i).eval a b + dot 0 _ = _
    rw [dot_zero,add_zero,left_eval]; rfl
  · change (right i).eval a b + dot 0 _ = _
    rw [dot_zero,add_zero,right_eval]; rfl
  · change (mixed i).eval a b + dot 0 _ = _
    rw [dot_zero,add_zero,mixed_eval]; rfl
  · rw [← output_eval]; exact relay_eval i (output m) a b

lemma first_good (i : I) (a : Pair) : Box 3 (first i a) := by
  fin_cases a <;> exact (U_grid _ _).mono (by decide)

lemma last_good (i : I) (a : Pair) : Box 3 (last i a) := by
  fin_cases a <;> exact (U_grid _ _).mono (by decide)

lemma left_good (i : Three) : (left i).good 3 :=
  ⟨one_box _,first_good _,fun _ => zero_box _,last_good _,fun _ => zero_box _,fun _ => zero_box _⟩

lemma right_good (i : Three) : (right i).good 3 :=
  ⟨one_box _,fun _ => zero_box _,first_good _,fun _ => zero_box _,last_good _,fun _ => zero_box _⟩

lemma mixed_good (k : Index) : (mixed k).good 3 := by
  obtain ⟨i,j,s⟩ := k
  exact ⟨one_box _,first_good _,fun a => (first_good j a).twisted s,last_good _,
    fun a => (last_good j a).twisted s,coeff_grid _⟩

lemma output_good (m : Mode) : (output m).good 3 := by
  cases m
  · exact ⟨one_box _,fun _ => zero_box _,fun _ => zero_box _,fun _ => zero_box _,
      fun _ => zero_box _,fun _ => zero_box _⟩
  · exact ⟨seed_grid.mono (by decide),fun _ => zero_box _,fun _ => zero_box _,fun _ => zero_box _,
      fun _ => zero_box _,fun _ => zero_box _⟩
  · exact left_good _
  · exact mixed_good _

lemma line_good (m : Mode) (k : Kind) (i : Row k) : (line m k i).good 7 := by
  fin_cases k
  · exact (left_good i).mono (by decide)
  · exact (right_good i).mono (by decide)
  · exact (mixed_good i).mono (by decide)
  · exact relay_good i (output_good m)

lemma local_good (m : Mode) (k : Kind) (i : Row k) (l : Kind) (a : Col l) :
    Box 7 (localCol m k i l a) := by
  have h := line_good m k i
  fin_cases l
  · exact h.2.2.2.1 a
  · exact h.2.2.2.2.1 a
  · exact h.2.2.2.2.2 a
  fin_cases k
  · exact zero_box _
  · exact zero_box _
  · exact zero_box _
  · exact (last_good _ _).mono (by decide)

end Hull.Tensor.Local
#print axioms Hull.Tensor.Local.local_good
#print axioms Hull.Tensor.Local.eval_line
