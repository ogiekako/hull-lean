import NewtonIteration
import PivotStep
open scoped Classical
noncomputable section
namespace Hull.Newton
variable {ι κ E F G : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {m : Model ι κ E F G} {s : Finset ι} {r C η ε : ℝ}

def Ready {A : Vec ι →ₗ[ℝ] G} (p : Pivot A s r C) (η ε : ℝ) (x : Vec ι) :=
  ‖x‖ ≤ ε ∧ ∀ τ : ℝ, 0 ≤ τ → (∀ i, p.level i ≤ τ) → ‖A x‖ ≤ τ * ε + 129*η

lemma transfer (p : Pivot m.A s r C) {x : Vec ι} {k : ℕ}
    {step : Vec ι → Vec ι} (ok : ∀ t, ‖t‖ ≤ 1/8 → m.Update η s t (step t))
    (hr : 0 < r) (hc : 1 ≤ C) (he : 0 ≤ η) (tiny : 129*η ≤ r*ε)
    (fine : tailError k * r ≤ η) (small : C*ε ≤ 1/16777216)
    (hx : ‖x‖ ≤ ε) (ax : ‖m.A x‖ ≤ r*ε + 129*η)
    {ε' : ℝ} (big : 512*C*ε ≤ ε') (dim : 129*Fintype.card ι*ε ≤ ε') :
    Ready p η ε' (step^[k] x) := by
  have hp := (norm_nonneg x).trans hx
  have cp : 0 < C := by linarith
  have dp : 0 < C/r := by positivity
  have y := (p.small x).trans (mul_le_mul_of_nonneg_left hx cp.le)
  have z : ‖m.A (p.Q x)‖ ≤ 2*(r*ε) := by linarith [p.contract x]
  have co : C/r*(r*ε) = C*ε := by field_simp
  have u := mul_le_mul_of_nonneg_left z dp.le
  have v := mul_le_mul_of_nonneg_left (show η ≤ r*ε by linarith) dp.le
  have a : m.Stage s (C/r) η x (p.Q x) := by
    refine ⟨dp,he,?_,by linarith,by linarith only [u,v,co,small],?_,?_⟩
    · intro h hh
      rw [div_mul_eq_mul_div,le_div_iff₀ hr,mul_comm]
      exact p.active hh
    · intro i hi; rw [Pi.sub_apply,p.keep _ _ hi,sub_self]
    have b : ‖m.A (x-p.Q x)‖ ≤ 4*(r*ε) := by
      rw [map_sub]; linarith [norm_sub_le (m.A x) (m.A (p.Q x))]
    linarith only [mul_le_mul_of_nonneg_left b dp.le,co,small]
  have f : tailError k ≤ C/r*η := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    exact fine.trans (le_mul_of_one_le_left he hc)
  obtain ⟨b,d⟩ := a.finish ok k f
  constructor
  · linarith only [b,y,u,v,co,big,mul_nonneg cp.le hp]
  intro τ ht bound
  have l : ‖m.A (p.Q x)‖ ≤ Fintype.card ι * ‖x‖ * τ :=
    columns (m.A.comp p.Q) bound x
  have j : Fintype.card ι * ‖x‖ * τ ≤ (Fintype.card ι:ℝ) * ε * τ := by gcongr
  linarith only [d,l,j,mul_le_mul_of_nonneg_right dim ht]

def growth (n : ℕ) : ℝ := 512 * (2+(n:ℝ))^n * (n+1)

theorem converge (m : Model ι κ E F G) {a R : ℝ} {k : ℕ}
    (step : Finset ι → Vec ι → Vec ι)
    (ok : ∀ s t, ‖t‖ ≤ 1/8 → m.Update η s t (step s t))
    (ha : 0 < a) (low : ∀ x, a * ‖x‖ ≤ ‖m.A x‖)
    (high : ∀ i, ‖m.A (axis i)‖ ≤ R)
    (he : 0 ≤ η) (tiny : 129*η ≤ a*ε)
    (fine : tailError k * R ≤ η)
    (small : (2+(Fintype.card ι:ℝ))^(Fintype.card ι) *
      (growth (Fintype.card ι)^(Fintype.card ι)*ε) ≤ 1/16777216)
    (x : Vec ι) (start : ((Fintype.card ι:ℝ)+1)*‖x‖ ≤ ε) :
    ∃ path : List (Finset ι), path.length = Fintype.card ι ∧
      a * ‖path.foldl (fun t s => (step s)^[k] t) x‖ ≤ 129*η := by
  let n := Fintype.card ι
  let c (j : ℕ) := (2+(n:ℝ))^j
  let e (j : ℕ) := growth n ^ j * ε
  have base : 1 ≤ 2+(n:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have cb (j) : 1 ≤ c j := one_le_pow₀ base
  have gg : 1 ≤ growth n := by
    change 1 ≤ 512 * c n * (n+1)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (cb n)) (by simp)
  have ep : 0 ≤ ε := le_trans (by positivity) start
  have mono : Monotone e := fun _ _ h =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ gg h) ep
  have cm : Monotone c := fun _ _ h => pow_le_pow_right₀ base h
  have chain (j : ℕ) (hj : j ≤ n) :
      ∃ (path : List (Finset ι)) (s : Finset ι) (r : ℝ) (p : Pivot m.A s r (c j)),
        path.length = j ∧ s.card = j ∧ r ≤ R ∧
        Ready p η (e j) (path.foldl (fun t b => (step b)^[k] t) x) := by
    induction j with
    | zero =>
      have h : e 0 = ε := by simp [e]
      have h' : c 0 = 1 := by simp [c]
      rw [h',h]
      refine ⟨[],∅,R,Pivot.start high,rfl,rfl,le_rfl,?_⟩
      change Ready (Pivot.start high) η ε x
      constructor
      · nlinarith [norm_nonneg x]
      intro τ ht b
      have l := columns m.A (r := τ) b x
      linarith only [l, mul_le_mul_of_nonneg_right start ht,
        mul_nonneg (norm_nonneg x) ht,he]
    | succ j ih =>
      obtain ⟨path,s,r,p,len,card,le,h⟩ := ih (by omega)
      have hs : s ≠ Finset.univ := by
        intro eq; rw [eq,Finset.card_univ] at card; unfold n at hj; omega
      obtain ⟨i,hi,ai,b⟩ := p.peak ha low hs
      have hr := ha.trans_le ai
      have cc : c (j+1) = Pivot.grow ι (c j) := by unfold c Pivot.grow n; rw [pow_succ']
      rw [cc]
      let q := p.advance (by linarith [cb j]) i hr b
      refine ⟨path ++ [insert i s],insert i s,p.level i,q,by simp [len],
        by rw [Finset.card_insert_of_notMem hi,card],(p.bound i).trans le,?_⟩
      rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
      have cn := cm hj
      have ej : ε ≤ e j := by simpa [e] using mono (Nat.zero_le j)
      have ejp := ep.trans ej
      have en : e (j+1) = 512 * c n * (n+1) * e j := by
        unfold e; rw [pow_succ',mul_assoc]; rfl
      have cp : 0 ≤ c n := by linarith [cb n]
      apply transfer q (ok _) hr
      · rw [← cc]; exact cb _
      · exact he
      · exact tiny.trans (mul_le_mul ai ej ep hr.le)
      · exact le_trans (mul_le_mul_of_nonneg_left ((p.bound i).trans le) (tail_bound k).1) fine
      · rw [← cc]
        exact le_trans (mul_le_mul cn (mono (Nat.le_of_succ_le hj)) ejp cp) small
      · exact h.1
      · exact h.2 _ hr.le b
      · rw [← cc,en]
        apply mul_le_mul_of_nonneg_right _ ejp
        exact (mul_le_mul_of_nonneg_left cn (by norm_num : (0:ℝ) ≤ 512)).trans
          (le_mul_of_one_le_right (by positivity) (by simp))
      · rw [en]
        apply mul_le_mul_of_nonneg_right _ ejp
        change 129*(n:ℝ) ≤ _
        nlinarith [cb n]
  obtain ⟨path,s,r,p,len,card,_,h⟩ := chain n le_rfl
  have hs : s = Finset.univ := Finset.eq_univ_of_card s card
  refine ⟨path,len,(low _).trans ?_⟩
  have b (i : ι) : p.level i ≤ 0 := by
    simp [Pivot.level,Pivot.residual,p.kill i (by simp [hs])]
  simpa only [zero_mul,zero_add] using h.2 0 le_rfl b

end Hull.Newton
#print axioms Hull.Newton.converge
