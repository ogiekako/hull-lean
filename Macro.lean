import MixCode
noncomputable section
namespace Hull.Tensor.Local.Trace

def gateCode (k : ℕ) (x y s : Source) :=
  product x y :: mixer (k+1) (reg (k+1)) s

lemma gate_length (k : ℕ) (x y s : Source) : (gateCode k x y s).length = 7 := rfl

variable {p : Trace} {x y s : Source} {a b c : ℝ} {m j : ℕ} {u v w : ℤ}

theorem gateStep (hj : j ≤ m) (hx : p.read x (z a)) (hy : p.read y (z b)) (hs : p.read s (z c))
    (ha : Valid m j u a) (hb : Valid m j v b) (hc : Valid m j w c) :
    ∃ q, p.Adds (gateCode p.n x y s) q ∧ q.read (reg (p.n+7)) (z (mix (plus a b) c)) := by
  have sa := (stage hj).size ha.2 (ha.1.trans (height_mono hj))
  have sb := (stage hj).size hb.2 (hb.1.trans (height_mono hj))
  have sc := (stage hj).size hc.2 (hc.1.trans (height_mono hj))
  have t : 8*height m*unitAt m j ≤ radius := unit_small m j
  have e := (plus_error sa sb (by unfold radius at t; linarith [abs_nonneg a])).1
  obtain ⟨r,h,d⟩ := mulStep hx hy (by linarith [abs_nonneg a]) (by linarith [abs_nonneg b])
  obtain ⟨q,k,l⟩ := mixStep d (h.keep hs) (by linarith) (by linarith [abs_nonneg c])
  rw [h.length] at k l
  exact ⟨q,h.trans k,l⟩

def opCode (k : ℕ) (op : Op) (x y s : Source) := match op with
  | .add => gateCode k x y s
  | .sub => gateCode k x (flip y) s
  | .mul => gateCode k x (reg 0) y
  | .copy => gateCode k x (reg 0) s

lemma validNeg (h : Valid m j u a) : Valid m j (-u) (-a) := by
  refine ⟨by simpa using h.1,?_⟩
  unfold Tracks
  rw [Int.cast_neg,mul_neg,← neg_sub_neg,neg_neg,neg_neg,abs_sub_comm]
  exact h.2

theorem opStep (hj : j ≤ m) (op : Op) (hx : p.read x (z a)) (hy : p.read y (z b))
    (hs : p.read s (z (unitAt m j))) (ha : Valid m j u a) (hb : Valid m j v b) :
    ∃ q, p.Adds (opCode p.n op x y s) q ∧
      q.read (reg (p.n+7)) (z (op.run (unitAt m j) a b)) := by
  have h0 : Valid m j 0 0 := valid_bit false
  have h1 : Valid m j 1 (unitAt m j) := valid_bit true
  have eq : plus a 0 = a := by simp [plus]
  cases op
  · exact gateStep hj hx hy hs ha hb h1
  · exact gateStep hj hx hy.neg hs ha (validNeg hb) h1
  · simpa only [eq,opCode,Op.run] using gateStep hj hx p.zero hy ha h0 hb
  · simpa only [eq,opCode,Op.run] using gateStep hj hx p.zero hs ha h0 h1

end Hull.Tensor.Local.Trace
#print axioms Hull.Tensor.Local.Trace.opStep
