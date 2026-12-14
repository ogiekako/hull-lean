import GapBits
noncomputable section
namespace Hull.Gap.Form

variable {ι κ : Type} [Fintype ι] {d a b : ℕ} {f g : Point ι → ℝ}

lemma constant (z : ℤ) (h : z.natAbs ≤ b) :
    Form (ι:=ι) d b (fun _ => (z:ℝ)) := by
  apply (term 0 z (by simp [deg]) h).changeFun
  simp [mon]

lemma linear (i : ι) (z : ℤ) (h : z.natAbs ≤ b) :
    Form 1 b (fun x => z*x i) := by
  apply (term (spike i 1) z (deg_spike ..).le h).changeFun
  simp [mon_spike]

lemma neg (h : Form d b f) : Form d b (fun x => - f x) := by
  induction h with
  | term a c hd hc =>
    apply (term a (-c) hd (by simpa using hc)).changeFun
    simp
  | add _ _ t i j =>
    apply (add i j t).changeFun
    intro x; ring

lemma plus (h : Form d a f) (k : Form d b g) : Form d (a+b) (fun x => f x + g x) :=
  h.add k le_rfl

lemma sub (h : Form d a f) (k : Form d b g) : Form d (a+b) (fun x => f x - g x) :=
  (h.plus k.neg).changeFun (fun _ => (sub_eq_add_neg ..).symm)

lemma scale (h : Form d a f) (z : ℤ) (hz : z.natAbs ≤ b) :
    Form d (b*a) (fun x => z*f x) := by
  have t : Form (ι:=ι) 0 b (fun _ => (z:ℝ)) := constant z hz
  simpa only [zero_add] using t.mul h

lemma sq (h : Form d b f) : Form (d+d) (b*b) (fun x => f x ^ 2) :=
  (h.mul h).changeFun (fun _ => (pow_two _).symm)

lemma sum [Fintype κ] {u : κ → Point ι → ℝ} (h : ∀ k, Form d b (u k)) :
    Form d (Fintype.card κ*b) (fun x => ∑ k, u k x) := by
  classical
  suffices ∀ s : Finset κ, Form d (s.card*b) (fun x => ∑ k ∈ s, u k x) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i s e ih =>
    rw [Finset.card_insert_of_notMem e,Nat.succ_mul,Nat.add_comm]
    exact ((h i).plus ih).changeFun fun x => by rw [Finset.sum_insert e]

end Hull.Gap.Form
