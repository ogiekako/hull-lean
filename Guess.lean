import Classification
open ConnLean
namespace Hull

/-- One many-one query for each guess of the prescribed length. -/
def Guess (o a : Problem) :=
  ∃ (b : Polynomial ℕ) (f : a.domain × List Bool → o.domain),
    PolyTM (encProd a.code id) o.code f ∧ ∀ x, a.accepts x ↔
      ∃ w : List Bool, w.length = b.eval (a.code x).length ∧ o.accepts (f (x,w))

namespace Guess

def advance (l : List Bool) := if l.headD false then l else l.tail
def unpack (l : List Bool) := (advance^[l.length] l).tail

lemma unpackTM : PolyTM id id unpack := by
  have h : PolyTM id id advance := PolyTM.ite (PolyTM.headD false) (PolyTM.id id) PolyTM.tail
  have step (l : List Bool) : (advance l).length ≤ l.length := by
    unfold advance; split <;> simp
  have bound (l : List Bool) (k : ℕ) : (advance^[k] l).length ≤ l.length := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact (step _).trans ih
  have t := PolyTM.iter (PolyTM.id id) h PolyTM.listLength Polynomial.X Polynomial.X
    (fun _ => by simp) (fun l k _ => by simpa using bound l k)
  exact t.comp PolyTM.tail

lemma pad {w : List Bool} {n : ℕ} (h : w.length ≤ n) :
    ∃ u : List Bool, u.length = n+1 ∧ unpack u = w := by
  have e (t : ℕ) : advance^[t] (List.replicate t false ++ true :: w) = true :: w := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [List.replicate_succ,Function.iterate_succ_apply]
      exact ih
  refine ⟨List.replicate (n-w.length) false ++ true :: w,by simp; omega,?_⟩
  unfold unpack
  rw [List.length_append,List.length_replicate,Nat.add_comm,Function.iterate_add_apply,e,
    Function.iterate_fixed (show advance (true :: w) = true :: w from rfl)]
  rfl

def all (o : Problem) : Problem :=
  ⟨List o.domain,encList o.code,fun qs => ∀ x ∈ qs, o.accepts x⟩

lemma eliminate {o b : Problem} (f : List o.domain → b.domain)
    (h : PolyTM (encList o.code) b.code f) (z : b.domain) :
    PolyTM (encOption (encList o.code)) b.code (fun q => q.elim z f) := by
  have t := PolyTM.optionElim (ea:=fun _ : Unit => []) (encA:=encList o.code)
    (fSome:=fun p => f p.2) (PolyTM.const _ b.code z) ((PolyTM.snd (eb:=fun _ : Unit => [])).comp h)
  exact PolyTM.comp₂ (PolyTM.const _ (fun _ : Unit => []) ()) (PolyTM.id _) t

theorem of_batch {a o b : Problem}
    (ha : InNPOracleTM a.code o.code a.accepts o.accepts)
    (h : Reduces (all o) b) (z : b.domain) (hz : ¬ b.accepts z) : Guess b a := by
  obtain ⟨M⟩ := ha
  obtain ⟨r⟩ := h
  have f : PolyTM (all o).code b.code r.map := ⟨r.polyTime⟩
  have g := (PolyTM.prodMap (PolyTM.id a.code) unpackTM).comp M.polyTime
  have t := g.comp (eliminate (o:=o) (b:=b) r.map f z)
  refine ⟨M.bound + 1,_,t,fun x => ⟨fun hx => ?_,?_⟩⟩
  · obtain ⟨w,hw,qs,he,hq⟩ := M.complete x hx
    obtain ⟨u,hu,e⟩ := pad hw
    refine ⟨u,by simpa using hu,?_⟩
    change b.accepts ((M.gen (x,unpack u)).elim z r.map)
    rw [e,he]
    exact (r.correct qs).mp hq
  rintro ⟨u,_,hu⟩
  change b.accepts ((M.gen (x,unpack u)).elim z r.map) at hu
  cases he : M.gen (x,unpack u) with
  | none => rw [he] at hu; exact (hz hu).elim
  | some qs =>
    rw [he] at hu
    exact M.sound x _ qs he ((r.correct qs).mpr hu)

end Guess
end Hull
#print axioms Hull.Guess.of_batch
