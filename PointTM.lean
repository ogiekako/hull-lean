import LogicTM
import Formula
open ConnLean
namespace Hull.QF
variable {D : Type} {e : Context D} {n : D → ℕ}

def BuildsPoint (e : Context D) {n : D → ℕ} (p : ∀ d, Point (n d)) :=
  Builds e (fun d => (p d).x) ∧ Builds e (fun d => (p d).y)

variable {p q z : ∀ d, Point (n d)} {l : ∀ d, Term (n d)}
lemma Arity.zero (h : Arity e n) : Builds e (fun d => (0 : Term (n d))) :=
  Builds.rat h (Fast.const e encRat 0)
lemma Arity.one (h : Arity e n) : Builds e (fun d => (1 : Term (n d))) :=
  Builds.rat h (Fast.const e encRat 1)

namespace BuildsPoint
lemma add (h : Arity e n) (a : BuildsPoint e p) (b : BuildsPoint e q) :
    BuildsPoint e (fun d => (p d).add (q d)) :=
  ⟨a.1.add h b.1,a.2.add h b.2⟩
lemma sub (h : Arity e n) (a : BuildsPoint e p) (b : BuildsPoint e q) :
    BuildsPoint e (fun d => p d - q d) :=
  ⟨a.1.sub h b.1,a.2.sub h b.2⟩
lemma mul (h : Arity e n) (a : BuildsPoint e p) (b : BuildsPoint e q) :
    BuildsPoint e (fun d => (p d).mul (q d)) :=
  ⟨(a.1.mul b.1).sub h (a.2.mul b.2),(a.2.mul b.1).add h (a.1.mul b.2)⟩
lemma equal (h : Arity e n) (a : BuildsPoint e p) (b : BuildsPoint e q) :
    Writes e (fun d => (p d).equal (q d)) :=
  (a.1.eq h b.1).and (a.2.eq h b.2)
lemma dot (h : Arity e n) (a : BuildsPoint e p) (b : BuildsPoint e q) :
    Builds e (fun d => (p d).dot (q d)) :=
  (a.1.mul b.1).add h (a.2.mul b.2)
lemma cross (h : Arity e n) (a : BuildsPoint e p) (b : BuildsPoint e q) :
    Builds e (fun d => (p d).cross (q d)) :=
  (a.1.mul b.2).sub h (a.2.mul b.1)
lemma between (h : Arity e n) (w : BuildsPoint e z) (a : BuildsPoint e p) (b : BuildsPoint e q) :
    Writes e (fun d => (z d).between (p d) (q d)) :=
  (((b.sub h a).cross h (w.sub h a)).eq h h.zero).and
    (((w.sub h a).dot h (w.sub h b)).le h h.zero)
lemma cost (c : Cost) (h : Arity e n) (w : BuildsPoint e z) (a : BuildsPoint e p)
    (b : BuildsPoint e q) (t : Builds e l) :
    Writes e (fun d => Point.cost c (z d) (p d) (q d) (l d)) := by
  cases c
  · have v := (a.sub h w).cross h (b.sub h w)
    exact (h.zero.le h t).and (((t.add h t).eq h v).or ((t.add h t).eq h (v.neg h)))
  · exact (h.zero.le h t).and ((t.mul t).eq h ((a.sub h b).dot h (a.sub h b)))

lemma unitTM (r : Motion) (h : Arity e n) (a : BuildsPoint e p) :
    Writes e (fun d => unit r (p d)) := by
  cases r
  · exact ((a.dot h a).eq h h.one).and ((a.1.eq h h.one).and (a.2.eq h h.zero))
  · have t : Writes e (fun d => QFFormula.const (n := n d) true) :=
      Fast.const e id [false,true,true]
    exact ((a.dot h a).eq h h.one).and t

lemma scale {k : D → ℕ} (h : Arity e n) (a : BuildsPoint e p) (hk : Fast e encNat k) :
    BuildsPoint e (fun d => (p d).scale (k d)) := by
  have t := Builds.rat h (((hk.comp PolyTM.intOfNat).comp PolyTM.ratOfInt).of_eq
    (h := fun d => (k d : ℚ)) (fun d => by simp))
  exact ⟨t.mul a.1,t.mul a.2⟩

lemma gaussRe : PolyTM encGaussianInt encInt GaussianInt.re := by
    obtain ⟨m⟩ := splitEncInt.fst_concat (eb := encInt)
    exact ⟨⟨m.toTM2ComputableAux,m.time,fun x => m.outputsFun (x.re,x.im)⟩⟩

lemma gaussIm : PolyTM encGaussianInt encInt GaussianInt.im := by
    obtain ⟨m⟩ := splitEncInt.snd_concat (eb := encInt)
    exact ⟨⟨m.toTM2ComputableAux,m.time,fun x => m.outputsFun (x.re,x.im)⟩⟩

lemma gauss {v : D → GaussianInt} (h : Arity e n) (g : Fast e encGaussianInt v) :
    BuildsPoint e (n := n) (fun d => Point.int (v d)) := by
  exact ⟨Builds.rat h ((g.comp gaussRe).comp PolyTM.ratOfInt),
    Builds.rat h ((g.comp gaussIm).comp PolyTM.ratOfInt)⟩

end BuildsPoint
end Hull.QF
