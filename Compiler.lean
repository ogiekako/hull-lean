import IdentifierTM
open ConnLean
noncomputable section
namespace Hull.Tensor.Local
open SLPInput Calibration

/-- Only the commands and output addresses are serialized. -/
structure Realization {a : ℕ} (q : Fin a → Query) where
  n : ℕ
  cmd : Fin n → Cmd
  out : Fin a → Source
  x : Fin n → ℝ
  y : Fin n → ℝ
  run : Runs cmd x y
  correct : ∀ i, fetch (wires cmd x y) (out i) = z (query q i)

namespace Realization
variable {a : ℕ} {q : Fin a → Query} (w : Realization q)

def data := program w.cmd w.out

theorem machine_spec :
    ∃ P : IntCBP, compile w.data = P.code ∧ P.short (entryBits a (w.n*4) 9) ∧
      (P.yes ↔ ∀ i, (PosSLP.Accepted (q i).1 ↔ (q i).2 = true)) := by
  obtain ⟨r,f,hf⟩ := rows_list w.n a
  obtain ⟨s,g,hg⟩ := cols_list w.n a
  refine ⟨emit f g w.cmd w.out,?_,?_⟩
  · unfold compile
    rw [show w.data.1.length = w.n by simp [data,program],
        show w.data.2.length = a by simp [data,program],← hf,← hg]
    exact output_code f g w.cmd w.out
  simpa only [Fintype.card_fin] using w.run.emit_spec w.out f g w.correct

end Realization

def batchCheck : Problem :=
  ⟨List Query,batchCode,fun l => ∀ i : Fin l.length,
    (PosSLP.Accepted (l.get i).1 ↔ (l.get i).2 = true)⟩

theorem reduce_batch (w : ∀ l : List Query, Realization l.get)
    (h : PolyTM batchCode encProgram (fun l => (w l).data)) :
    Reduces batchCheck intCBP := by
  choose p hp using fun l => (w l).machine_spec
  obtain ⟨m⟩ := h.comp compileTM
  refine ⟨⟨p,fun l => (hp l).2.2.symm,⟨m.toTM2ComputableAux,m.time,fun l => ?_⟩⟩⟩
  have t := m.outputsFun l
  simp only [id_eq,Function.comp_apply] at t
  erw [(hp l).1] at t
  exact t

end Hull.Tensor.Local
#print axioms Hull.Tensor.Local.Realization.machine_spec
#print axioms Hull.Tensor.Local.reduce_batch
