import Coordinates
open ConnLean Schoenflies
namespace Hull.QF

instance (d : ConnInstance) : Listed (Index d) where
  elems := (List.finRange d.n).flatMap fun i =>
    (List.finRange ((d.pieces i).m+3)).map fun k => ⟨i,k.val⟩
  complete := by
    rintro ⟨i,k⟩
    apply List.mem_flatMap.mpr
    refine ⟨i,by simp,List.mem_map.mpr ⟨⟨k.val, ZMod.val_lt k⟩, by simp,?_⟩⟩
    simp

variable {n : ℕ} {ι : Type} [Fintype ι] [Listed ι]

def edges (c : Cost) (v : ι → Point n) (o : Point n)
    (p q : Slots ι → Point n) (d : Slots ι → Term n) (L : ℚ) : QFFormula n :=
  .and (every fun i =>
    .and (someOf fun j => (p i).equal (v j)) <|
    .and (someOf fun j => (q i).equal (v j)) (Point.cost c o (p i) (q i) (d i))) <|
  .and (every fun a => every fun b =>
    .or ((v a).equal (v b)) <|
    .or (.not (every fun k => ((v b-v a).cross (v k-v a)).le 0))
      (someOf fun i => .and ((v a).between (p i) (q i)) ((v b).between (p i) (q i)))) <|
  (total d).le (Term.rat L)

theorem edges_eval (c : Cost) (v : ι → Point n) (o : Point n)
    (p q : Slots ι → Point n) (d : Slots ι → Term n) (L : ℚ) (u : Fin n → ℝ)
    (hd : ∀ i, (d i).d = 1) :
    (edges c v o p q d L).eval u ↔
    (∀ i, (∃ j, (p i).ev u = (v j).ev u) ∧ (∃ j, (q i).ev u = (v j).ev u) ∧
      ChargeTest c (o.ev u) ((p i).ev u) ((q i).ev u) ((d i).ev u)) ∧
    (∀ a b, (v a).ev u ≠ (v b).ev u →
      (∀ k, Plane.det ((v b).ev u-(v a).ev u) ((v k).ev u-(v a).ev u) ≤ 0) →
      ∃ i, (v a).ev u ∈ segment ℝ ((p i).ev u) ((q i).ev u) ∧
           (v b).ev u ∈ segment ℝ ((p i).ev u) ((q i).ev u)) ∧
    ∑ i, (d i).ev u ≤ L := by
  simp only [edges,and_eval,every_eval,some_eval,Point.equal_eval,Point.cost_eval,or_eval,
    not_eval,Term.le_eval,Point.cross_eval,Point.ev_sub,Term.ev_zero,Point.between_eval,
    total_eval d hd,Term.ev_rat, ne_eq,imp_iff_not_or,not_not]

end Hull.QF
