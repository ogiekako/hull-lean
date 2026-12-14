import Layer
open scoped ComplexConjugate
noncomputable section
namespace Hull.Tensor

/-- The cost counts parameter groups. A leaf reuses an earlier result. -/
inductive Builds (S : Set ℂ) : ℕ → ℂ → Prop where
  | leaf {x : ℂ} : x ∈ S → Builds S 0 x
  | zero : Builds S 0 (z 0)
  | seed : Builds S 0 (z (scale 0))
  | conj {i x} : Builds S i x → Builds S i (star x)
  | auxDir {i a} : Small a → Builds S i (z a) → Builds S (i+1) (aux a)
  | productDir {i j a b} : Small a → Small b → Builds S i (z a) → Builds S j (z b) →
      Builds S (i+j+3) (z a * z b)
  | pad {i j x} : Builds S i x → i ≤ j → Builds S j x

variable {S : Set ℂ} {i j : ℕ}

def argAux (a : ℝ) := 8*a/(10-5*a)

lemma aux_arg {a : ℝ} (ha : Small a) :
    aux a = z (argAux a) ∧ |argAux a| ≤ |a| := by
  have p : 8 ≤ 10-5*a := by linarith [abs_le.mp ha.1]
  have t : 0 < 10-5*a := by linarith
  constructor
  · exact circle_ratio t.ne' (by unfold argAux; rw [mul_div_cancel₀ _ t.ne'])
  rw [argAux,abs_div,abs_of_pos t,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 8),
    div_le_iff₀ t,mul_comm]
  exact mul_le_mul_of_nonneg_left p (abs_nonneg _)

abbrev radius : ℝ := 1/2^60

lemma small16 {a : ℝ} (ha : |a| ≤ 16*radius) : Small a :=
  small_of_bound (ha.trans (by norm_num [radius,tiny]))

lemma Builds.plusDir {a b : ℝ} (x : Builds S i (z a)) (y : Builds S j (z b))
    (ha : |a| ≤ radius) (hb : |b| ≤ radius) : Builds S (i+j+3) (z (plus a b)) := by
  have h := chart_bounds ha hb (by norm_num [radius])
  rw [← z_plus (by linarith [h.1] : 0 < 1-a*b)]
  exact productDir (small16 (by linarith [abs_nonneg a])) (small16 (by linarith [abs_nonneg b])) x y

theorem Builds.mixDir {a b : ℝ} (x : Builds S i (z a)) (y : Builds S j (z b))
    (ha : |a| ≤ radius) (hb : |b| ≤ radius) : Builds S (2*i+2*j+12) (z (mix a b)) := by
  have r : radius ≤ 1/64 := by norm_num [radius]
  have h := chart_bounds ha hb r
  have sa := small16 (show |a| ≤ 16*radius by linarith [abs_nonneg a])
  have sb := small16 (show |b| ≤ 16*radius by linarith [abs_nonneg b])
  have sc := small16 (show |plus a b| ≤ 16*radius by
    linarith [(plus_error ha hb r).1,abs_nonneg a])
  have ea := aux_arg sa
  have eb := aux_arg sb
  have ec := aux_arg sc
  have u := auxDir sa x
  have v := auxDir sb y
  have w := auxDir sc (x.plusDir y ha hb)
  rw [ea.1] at u
  rw [eb.1] at v
  rw [ec.1] at w
  have P := u.plusDir v (ea.2.trans ha) (eb.2.trans hb)
  have t : 0 < 1-argAux a*argAux b := by
    linarith [(chart_bounds (ea.2.trans ha) (eb.2.trans hb) r).1]
  rw [← mix_value (by linarith [h.1]) (by linarith [h.2.1]),ec.1,ea.1,eb.1,z_plus t,z_neg]
  rw [show 2*i+2*j+12 = (i+j+3+1)+(i+1+(j+1)+3)+3 by omega]
  refine productDir (small16 (ec.2.trans ?_)) (small16 ?_) w ?_
  · linarith [(plus_error ha hb r).1,abs_nonneg a]
  · rw [abs_neg]
    linarith [(plus_error (ea.2.trans ha) (eb.2.trans hb) r).1,abs_nonneg a]
  · rw [← z_neg]; exact P.conj

lemma scale_cost (n : ℕ) (h : z (scale n) ∈ S) : Builds S 12 (z (scale (n+1))) := by
  have b : |scale n| ≤ radius := by
    rw [abs_of_pos (scale_range n).1]
    exact (scale_range n).2.trans (by norm_num [radius])
  exact (Builds.leaf h).mixDir (.leaf h) b b

lemma computed_gate {m j : ℕ} {x y : ℤ} {a b : ℝ} (hj : j ≤ m) (op : Op)
    (ha : Valid m j x a) (hb : Valid m j y b)
    (ua : z a ∈ S) (ub : z b ∈ S) (us : z (unitAt m j) ∈ S) :
    Builds S 18 (z (op.run (unitAt m j) a b)) := by
  have sa := (stage hj).size ha.2 (ha.1.trans (height_mono hj))
  have sb := (stage hj).size hb.2 (hb.1.trans (height_mono hj))
  have t : 8*height m*unitAt m j ≤ radius := unit_small m j
  have a1 : |a| ≤ radius := by linarith [abs_nonneg a]
  have b1 : |b| ≤ radius := by linarith [abs_nonneg b]
  have sp := (unit_range m j).1
  have s : |unitAt m j| ≤ radius := by rw [abs_of_pos sp]; nlinarith [height_large m]
  have bs := Builds.leaf us
  have add {c : ℝ} (hc : Builds S 0 (z c)) (sc : |c| ≤ 2*height m*unitAt m j) :
      Builds S 18 (z (mix (plus a c) (unitAt m j))) := by
    have p := plus_error sa sc (by unfold radius at t; linarith [abs_nonneg a])
    exact ((Builds.leaf ua).plusDir hc a1 (by linarith [abs_nonneg c])).mixDir bs (by linarith [p.1]) s
  cases op
  · exact add (.leaf ub) sb
  · exact add (c := -b) (by rw [← z_neg]; exact (Builds.leaf ub).conj) (by rwa [abs_neg])
  · exact ((Builds.leaf ua).mixDir (.leaf ub) a1 b1).pad (by decide)
  · exact ((Builds.leaf ua).mixDir bs a1 s).pad (by decide)

end Hull.Tensor
#print axioms Hull.Tensor.computed_gate
