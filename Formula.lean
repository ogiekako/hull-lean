import EdgeFormula
import MotionFormula

open ConnLean Schoenflies
namespace Hull.QF

variable {n : ℕ}

def unit (r : Motion) (p : Point n) : QFFormula n :=
  .and ((p.dot p).eq 1) (match r with
  | .translation => .and (p.x.eq 1) (p.y.eq 0)
  | .rigid => .const true)

lemma unit_eval (r : Motion) (p : Point n) (u : Fin n → ℝ) :
    (unit r p).eval u ↔ p.ev u 0 ^ 2 + p.ev u 1 ^ 2 = 1 ∧
      match r with
      | .translation => p.ev u 0 = 1 ∧ p.ev u 1 = 0
      | .rigid => True := by
  cases r <;> simp only [unit,and_eval,Term.eq_eval,Term.ev_one,Term.ev_zero,Point.dot,
    Term.ev_add,Term.ev_mul,Point.ev,Plane.mk_zero,Plane.mk_one,pow_two]
  simp [QFFormula.eval]

def moved (d : ConnInstance) (R T : Fin d.n → Point n) (j : Index d) : Point n :=
  let a := (d.pieces j.1).verts j.2
  (T j.1).add ((R j.1).mul ⟨Term.rat a.1,Term.rat a.2⟩)

lemma moved_eval (d : ConnInstance) (R T : Fin d.n → Point n) (u : Fin n → ℝ)
    (m : Moves d) (hr : ∀ i, (R i).ev u = (m i).rot) (ht : ∀ i, (T i).ev u = (m i).trans)
    (j : Index d) : (moved d R T j).ev u = points d m j := by
  unfold points
  rw [RatSimplePolygon.verts_eq]
  unfold PlaneRigidMotion.apply PlaneRigidMotion.rotApply
  rw [← hr,← ht]
  ext i
  fin_cases i <;> simp [moved,Point.add,Point.mul,Point.ev,add_comm]

abbrev Slot (d : ConnInstance) := Slots (Index d)
abbrev Addr (d : ConnInstance) := (Fin d.n × Fin 4) ⊕ Fin 2 ⊕ (Slot d × Fin 5)
def count (d : ConnInstance) := d.n*4 + (2 + (Fintype.card (Index d))^2*5)
def num (d : ConnInstance) : Addr d ≃ Fin (count d) :=
  (Equiv.sumCongr finProdFinEquiv ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans
    finSumFinEquiv)).trans finSumFinEquiv

variable (d : ConnInstance)
def read (i : Addr d) := Term.var (num d i)
def rotation (i : Fin d.n) : Point (count d) :=
  ⟨read d (.inl (i,0)),read d (.inl (i,1))⟩
def shift (i : Fin d.n) : Point (count d) :=
  ⟨read d (.inl (i,2)),read d (.inl (i,3))⟩
def center : Point (count d) :=
  ⟨read d (.inr (.inl 0)),read d (.inr (.inl 1))⟩
def first (i : Slot d) : Point (count d) :=
  ⟨read d (.inr (.inr (i,0))),read d (.inr (.inr (i,1)))⟩
def last (i : Slot d) : Point (count d) :=
  ⟨read d (.inr (.inr (i,2))),read d (.inr (.inr (i,3)))⟩
def value (i : Slot d) := read d (.inr (.inr (i,4)))

def build (r : Motion) (c : Cost) (L : ℚ) : QFFormula (count d) :=
  .and ((0 : Term (count d)).le (.rat L)) <|
  .and (every fun i => unit r (rotation d i)) <|
  .and (separate d (rotation d) (shift d))
    (edges c (moved d (rotation d) (shift d)) (center d) (first d) (last d) (value d) L)

lemma legal (r : Motion) (u : Fin (count d) → ℝ) :
    (every fun i => unit r (rotation d i)).eval u ↔
      ∃ m : Moves d, (∀ i, r.allows (m i)) ∧
        (∀ i, (rotation d i).ev u = (m i).rot) ∧ (∀ i, (shift d i).ev u = (m i).trans) := by
  simp only [every_eval,unit_eval]
  constructor
  · intro h
    refine ⟨fun i => ⟨_, (h i).1,(shift d i).ev u⟩,fun i => ?_,fun _ => rfl,fun _ => rfl⟩
    cases r <;> exact (h i).2
  · rintro ⟨m,hm,hr,_⟩ i
    rw [hr]
    exact ⟨(m i).rot_unit, by cases r <;> exact hm i⟩

def assign (m : Moves d) (o : Plane) (p q : Slot d → Plane) (l : Slot d → ℝ) :
    Fin (count d) → ℝ :=
  (Sum.elim (fun i => ![(m i.1).rot 0,(m i.1).rot 1,(m i.1).trans 0,(m i.1).trans 1] i.2)
    (Sum.elim (fun k => o k)
      (fun i => ![p i.1 0,p i.1 1,q i.1 0,q i.1 1,l i.1] i.2))) ∘ (num d).symm

lemma assign_spec (m : Moves d) (o : Plane) (p q : Slot d → Plane) (l : Slot d → ℝ) :
    let u := assign d m o p q l
    (∀ i, (rotation d i).ev u = (m i).rot) ∧ (∀ i, (shift d i).ev u = (m i).trans) ∧
    (center d).ev u = o ∧ (∀ i, (first d i).ev u = p i) ∧
    (∀ i, (last d i).ev u = q i) ∧ (∀ i, (value d i).ev u = l i) := by
  have mk (x : Plane) : Plane.mk (x 0) (x 1) = x := by ext i; fin_cases i <;> simp
  simp [Point.ev,rotation,shift,center,first,last,value,read,assign,mk]

theorem build_correct {f : Family} (r : Motion) (c : Cost) (x : Input f) :
    Yes r c x ↔ ∃ u, (build x.data r c x.budget).eval u := by
  rw [finite_witness]
  simp only [build,and_eval,Term.le_eval,Term.ev_zero,Term.ev_rat,Rat.cast_nonneg,legal]
  constructor
  · rintro ⟨hb,m,h,hs,o,p,q,l,hE⟩
    let u := assign x.data m o p q l
    obtain ⟨hr,ht,ho,hp,hq,hl⟩ := assign_spec x.data m o p q l
    refine ⟨u,hb,⟨m,h,hr,ht⟩,(separate_eval _ _ _ _ m hr ht).mpr hs,?_⟩
    rw [edges_eval _ _ _ _ _ _ _ _ (fun _ => rfl)]
    simpa only [u,ho,hp,hq,hl,moved_eval _ _ _ _ m hr ht] using hE
  · rintro ⟨u,hb,⟨m,h,hr,ht⟩,hs,he⟩
    rw [edges_eval _ _ _ _ _ _ _ _ (fun _ => rfl)] at he
    simp only [moved_eval _ _ _ _ m hr ht] at he
    exact ⟨hb,m,h,(separate_eval _ _ _ _ m hr ht).mp hs,
      (center x.data).ev u,fun i => (first x.data i).ev u,fun i => (last x.data i).ev u,
      fun i => (value x.data i).ev u,he⟩

end Hull.QF

namespace Hull
def toETR {f : Family} (r : Motion) (c : Cost) (x : Input f) : Formula :=
  ⟨QF.count x.data,QF.build x.data r c x.budget⟩

theorem toETR_correct {f : Family} (r : Motion) (c : Cost) (x : Input f) :
    Yes r c x ↔ etr.accepts (toETR r c x) := QF.build_correct r c x

end Hull
#print axioms Hull.toETR_correct
