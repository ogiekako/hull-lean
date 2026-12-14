import DifferenceWalk
open ConnLean Schoenflies
noncomputable section
namespace Hull.Difference
open QF.Ready

variable (d : ConnInstance)
def offset (i : Fin d.n) (a : GaussianInt) : ℚ × ℚ :=
  (a.re - (commonDenom d:ℚ)*(origin d i).1,a.im - (commonDenom d:ℚ)*(origin d i).2)

def cut (i j : Fin d.n) (A B : IntTriangle) (k : Fin 3) :=
  (List.finRange 3).map fun l =>
    test (commonDenom d) (anchor i.val) (anchor j.val)
      (offset d i (A.v k)) (offset d j (B.v l)) (A.sideVec k).im (-(A.sideVec k).re)

def pair (i j : Fin d.n) (A B : IntTriangle) : Clause :=
  (List.finRange 3).map (cut d i j A B) ++ (List.finRange 3).map (cut d j i B A)

def pieces (i j : Fin d.n) : List Clause :=
  if i = j then [] else
    (triList d i).flatMap fun A => (triList d j).map (pair d i j A)

def separate := (List.finRange d.n).flatMap fun i => (List.finRange d.n).flatMap (pieces d i)

variable (w : ℕ → Plane)
abbrev motion := rigidMotionsToPlacement (scaled d (Walk.anchored d (T d w)))

lemma shift_eq (i : Fin d.n) (a : GaussianInt) :
    shift (commonDenom d) (w (anchor i.val)) (offset d i a) =
      placePt ((motion d w).t i) ((motion d w).R i) a := by
  unfold motion rigidMotionsToPlacement scaled Walk.anchored Walk.origin
  simp only [RatSimplePolygon.verts_eq]
  apply Complex.ext <;> simp [shift,offset,origin,T,placePt] <;> ring

lemma normal_eq (i : Fin d.n) (z : GaussianInt) :
    (⟨((z.im:ℚ):ℝ),((-z.re:ℚ):ℝ)⟩ : ℂ) =
      -Complex.I * (motion d w).R i * z.toComplex := by
  apply Complex.ext <;> simp [motion,rigidMotionsToPlacement,scaled,Walk.anchored]

lemma cut_iff (i j : Fin d.n) (A B : IntTriangle) (k : Fin 3) :
    (∀ r ∈ cut d i j A B k, holds w r) ↔
      SideSeparates A ((motion d w).t i) ((motion d w).R i) k B
        ((motion d w).t j) ((motion d w).R j) := by
  simp only [cut,List.forall_mem_map,List.mem_finRange,forall_const,test_iff,shift_eq,SideSeparates]
  simp_rw [normal_eq d w i]

lemma sat_append (a b : Clause) : sat w (a++b) ↔ sat w a ∨ sat w b := by
  simp only [sat,List.mem_append,or_and_right,exists_or]

lemma pair_iff (i j : Fin d.n) (A B : IntTriangle) :
    sat w (pair d i j A B) ↔
    (∃ k, SideSeparates A ((motion d w).t i) ((motion d w).R i) k B
      ((motion d w).t j) ((motion d w).R j)) ∨
    (∃ k, SideSeparates B ((motion d w).t j) ((motion d w).R j) k A
      ((motion d w).t i) ((motion d w).R i)) := by
  simp only [pair,sat_append,sat_map,List.mem_finRange,true_and,cut_iff]

lemma separate_iff :
    all w (separate d) ↔ Separated (normalizeConn d) (motion d w) := by
  simp only [all,separate,List.forall_mem_flatMap,List.mem_finRange,forall_const,Separated]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  by_cases e : i = j
  · simp [pieces,e]
  rw [pieces,if_neg e]
  simp only [List.forall_mem_flatMap,List.forall_mem_map,pair_iff]
  exact ⟨fun h _ => h,fun h => h e⟩

end Hull.Difference
#print axioms Hull.Difference.separate_iff
