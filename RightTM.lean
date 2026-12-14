import MatrixCode
open ConnLean
noncomputable section
namespace Hull.Tensor.Local
open QF Calibration

def value (B : ℕ) : Tag CTag → ℕ
  | .inl none => B
  | .inl (some true) => 1
  | _ => 0

def realInt (v : ℕ) : GaussianInt := ⟨v,0⟩

def rightEntry (B : ℕ) (r : RowId) := realInt (2*value B r.2*base^10)

lemma realIntTM : PolyTM encNat encGaussianInt realInt := by
  have t := ((PolyTM.const encNat id [false]).concat (PolyTM.id encNat)).concat
    (PolyTM.const encNat encInt 0)
  obtain ⟨m⟩ := t
  refine ⟨⟨m.toTM2ComputableAux,m.time,fun v => ?_⟩⟩
  have h : encGaussianInt (realInt v) = ([false] ++ encNat v) ++ encInt 0 := by
    simp [encGaussianInt,realInt,encInt]
  rw [h]
  exact m.outputsFun v

lemma rhs_eq {a n : ℕ} (r : Eqn (Fin a) n) (B : ℕ) :
    (value B (rowKey r).2 : ℝ) = rhs B r := by
  rcases r with _ | (⟨j,t⟩|⟨x,b⟩)
  · rfl
  · exact Nat.cast_zero
  cases b
  · exact Nat.cast_zero
  exact Nat.cast_one

lemma clear_nat (v k : ℕ) :
    realInt (2*v*base^k) = integral (2*((v:ℝ):ℂ) * factor k) := by
  rw [factor,← Complex.ofReal_ofNat (n := 2),← Complex.ofReal_mul,← Complex.ofReal_mul]
  have h : (2:ℝ)*v*(base:ℝ)^k = ((2*v*base^k:ℕ):ℝ) := by push_cast; rfl
  rw [h]
  ext <;> simp only [realInt,integral,Complex.ofReal_re,Complex.ofReal_im,Int.floor_natCast,Int.floor_zero]

lemma right_eq {a n : ℕ} (r : Eqn (Fin a) n) (B : ℕ) :
    rightEntry B (rowKey r) = integral (2*(rhs B r:ℂ) * factor 10) := by
  unfold rightEntry
  rw [clear_nat,rhs_eq]

lemma valueTM : PolyTM (encProd encNat encRow) encNat (fun x => value x.1 x.2.2) := by
  let e : Context (ℕ × RowId) := ⟨_,encProd encNat encRow,id⟩
  have h : Fast e (encProd encNat encRow) id := ⟨_,PolyTM.id _,fun _ => rfl⟩
  have t := tagOf ((h.comp PolyTM.snd).comp PolyTM.snd)
  refine Fast.realize (e:=e) ?_ (PolyTM.id _)
  apply t ℕ encNat (fun i d => value d.1 i)
  rintro ((_ | (_|_)) | _)
  · exact h.comp PolyTM.fst
  · exact Fast.const _ _ 0
  · exact Fast.const _ _ 1
  exact Fast.const _ _ 0

lemma mulTM (k : ℕ) : PolyTM encNat encGaussianInt (fun v => realInt (2*v*k)) :=
  (PolyTM.comp₂ (PolyTM.natMulConst 2) (PolyTM.const _ encNat k) PolyTM.natMul).comp realIntTM

theorem rightPoly : PolyTM (encProd encNat (encList encRow)) (encList encGaussianInt)
    (fun x => x.2.map (rightEntry x.1)) :=
  PolyTM.listMap splitRow (f:=rightEntry) (valueTM.comp (mulTM (base^10)))

end Hull.Tensor.Local
#print axioms Hull.Tensor.Local.rightPoly
