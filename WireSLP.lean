import SLPBlocks
import WireCost
noncomputable section
namespace Hull.Rel

/-! A rational circuit becomes an integer one: every value is stored as a
    numerator over a positive denominator. -/

/-- A gate with a small tag and distances at most `n`. -/
def Small (n : ℕ) (g : G) : Prop := g.1 ≤ 4 ∧ g.2.1 ≤ n ∧ g.2.2 ≤ n

/-- The forward wire values of some gate list of small gates. -/
def Reach (vs : List ℤ) : Prop := ∃ W : List G, fwd W = vs ∧ ∀ g ∈ W, Small W.length g

lemma small_snoc {W : List G} (h : ∀ g ∈ W, Small W.length g) {g : G} (hg : Small (W.length+1) g) :
    ∀ g' ∈ W ++ [g], Small (W ++ [g]).length g' := by
  intro g' m
  rw [List.length_append,List.length_singleton]
  rcases List.mem_append.mp m with m | m
  · obtain ⟨a,b,c⟩ := h g' m
    exact ⟨a,by omega,by omega⟩
  · rw [List.mem_singleton.mp m]; exact hg

def Has (vs : List ℤ) (v : ℤ) : Prop := ∃ i < vs.length, vs.getD i 0 = v

def Rep (vs : List ℤ) (x : ℝ) : Prop := ∃ n e : ℤ, Has vs n ∧ Has vs e ∧ 0 < e ∧ x = n / e

variable {vs : List ℤ}

lemma Has.ext {v : ℤ} (h : Has vs v) (ext : List ℤ) : Has (vs ++ ext) v := by
  obtain ⟨i,hi,e⟩ := h
  exact ⟨i,by simp; omega,by rw [List.getD_append _ _ _ _ hi,e]⟩

lemma Has.last (v : ℤ) : Has (vs ++ [v]) v :=
  ⟨vs.length,by simp,by simp⟩

lemma Rep.ext {x : ℝ} (h : Rep vs x) (ext : List ℤ) : Rep (vs ++ ext) x := by
  obtain ⟨n,e,a,b,c,d⟩ := h
  exact ⟨n,e,a.ext ext,b.ext ext,c,d⟩

lemma fwd_read (W : List G) (i : ℕ) (h : i < W.length) :
    rd (run [] W) (W.length - i) = (fwd W).getD i 0 := by
  have t := run_read W W.length (W.length - i) le_rfl (by omega) (by omega)
  rw [List.take_length] at t
  rw [t]; congr 1; omega

lemma Reach.gate (h : Reach vs) (t : ℕ) (ht : 2 ≤ t) (ht4 : t ≤ 4) {x y : ℤ} (hx : Has vs x)
    (hy : Has vs y) : Reach (vs ++ [if t = 2 then x + y else if t = 3 then x - y else x * y]) := by
  obtain ⟨W,rfl,hs⟩ := h
  obtain ⟨i,hi,rfl⟩ := hx
  obtain ⟨j,hj,rfl⟩ := hy
  rw [fwd_length] at hi hj
  refine ⟨W ++ [(t,W.length-i,W.length-j)],?_,small_snoc hs ⟨ht4,by simp only; omega,by simp only; omega⟩⟩
  rw [fwd_snoc]
  congr 2
  have a := fwd_read W i hi
  have b := fwd_read W j hj
  unfold val
  rw [if_neg (by omega),if_neg (by omega),a,b]

lemma Reach.add (h : Reach vs) {x y : ℤ} (hx : Has vs x) (hy : Has vs y) : Reach (vs ++ [x+y]) := by
  simpa using h.gate 2 le_rfl (by omega) hx hy
lemma Reach.sub (h : Reach vs) {x y : ℤ} (hx : Has vs x) (hy : Has vs y) : Reach (vs ++ [x-y]) := by
  simpa using h.gate 3 (by omega) (by omega) hx hy
lemma Reach.mul (h : Reach vs) {x y : ℤ} (hx : Has vs x) (hy : Has vs y) : Reach (vs ++ [x*y]) := by
  simpa using h.gate 4 (by omega) le_rfl hx hy

lemma Reach.const (h : Reach vs) (c : Fin 2) : Reach (vs ++ [(c : ℤ)]) := by
  obtain ⟨W,rfl,hs⟩ := h
  refine ⟨W ++ [((c:ℕ),0,0)],?_,small_snoc hs ⟨by simp only; omega,by simp,by simp⟩⟩
  rw [fwd_snoc]
  fin_cases c <;> rfl

lemma base : Reach [0,1] := by
  have := (Reach.const (vs := []) ⟨[],rfl,by simp⟩ 0).const 1
  simpa using this

lemma gate_step (h : Reach vs) (h0 : Has vs 0) (h1 : Has vs 1) {T : Set ℝ}
    (hT : ∀ y ∈ T, Rep vs y) {x : ℝ} (g : Wire.Gate T x) :
    ∃ ext, Reach (vs ++ ext) ∧ ext.length ≤ 4 ∧ Rep (vs ++ ext) x := by
  cases g with
  | zero => exact ⟨[],by simpa using h,by simp,0,1,by simpa using h0,by simpa using h1,one_pos,by simp⟩
  | one => exact ⟨[],by simpa using h,by simp,1,1,by simpa using h1,by simpa using h1,one_pos,by simp⟩
  | add a b =>
    obtain ⟨A,B,hA,hB,pB,rfl⟩ := hT _ a
    obtain ⟨C,E,hC,hE,pE,rfl⟩ := hT _ b
    have r1 := h.mul hA hE
    have r2 := r1.mul (hC.ext _) (hB.ext _)
    have r3 := r2.add ((Has.last _).ext _) (Has.last _)
    have r4 := r3.mul (((hB.ext _).ext _).ext _) (((hE.ext _).ext _).ext _)
    have u := (Has.last (vs := vs ++ [A*E] ++ [C*B]) (A*E + C*B)).ext [B*E]
    have v := Has.last (vs := vs ++ [A*E] ++ [C*B] ++ [A*E+C*B]) (B*E)
    have b0 : (B:ℝ) ≠ 0 := by exact_mod_cast pB.ne'
    have e0 : (E:ℝ) ≠ 0 := by exact_mod_cast pE.ne'
    refine ⟨[A*E,C*B,A*E + C*B,B*E],by simpa using r4,by simp,A*E + C*B,B*E,by simpa using u,
      by simpa using v,mul_pos pB pE,?_⟩
    push_cast; field_simp
  | sub a b =>
    obtain ⟨A,B,hA,hB,pB,rfl⟩ := hT _ a
    obtain ⟨C,E,hC,hE,pE,rfl⟩ := hT _ b
    have r1 := h.mul hA hE
    have r2 := r1.mul (hC.ext _) (hB.ext _)
    have r3 := r2.sub ((Has.last _).ext _) (Has.last _)
    have r4 := r3.mul (((hB.ext _).ext _).ext _) (((hE.ext _).ext _).ext _)
    have u := (Has.last (vs := vs ++ [A*E] ++ [C*B]) (A*E - C*B)).ext [B*E]
    have v := Has.last (vs := vs ++ [A*E] ++ [C*B] ++ [A*E-C*B]) (B*E)
    have b0 : (B:ℝ) ≠ 0 := by exact_mod_cast pB.ne'
    have e0 : (E:ℝ) ≠ 0 := by exact_mod_cast pE.ne'
    refine ⟨[A*E,C*B,A*E - C*B,B*E],by simpa using r4,by simp,A*E - C*B,B*E,by simpa using u,
      by simpa using v,mul_pos pB pE,?_⟩
    push_cast; field_simp
  | mul a b =>
    obtain ⟨A,B,hA,hB,pB,rfl⟩ := hT _ a
    obtain ⟨C,E,hC,hE,pE,rfl⟩ := hT _ b
    have r1 := h.mul hA hC
    have r2 := r1.mul (hB.ext _) (hE.ext _)
    have u := (Has.last (vs := vs) (A*C)).ext [B*E]
    have v := Has.last (vs := vs ++ [A*C]) (B*E)
    refine ⟨[A*C,B*E],by simpa using r2,by simp,A*C,B*E,by simpa using u,by simpa using v,
      mul_pos pB pE,?_⟩
    push_cast; field_simp
  | div a b =>
    obtain ⟨A,B,hA,hB,pB,rfl⟩ := hT _ a
    obtain ⟨C,E,hC,hE,pE,rfl⟩ := hT _ b
    by_cases hc : C = 0
    · exact ⟨[],by simpa using h,by simp,0,1,by simpa using h0,by simpa using h1,one_pos,by simp [hc]⟩
    have r1 := h.mul hA hE
    have r2 := r1.mul (Has.last _) (hC.ext _)
    have r3 := r2.mul ((hC.ext _).ext _) ((hC.ext _).ext _)
    have r4 := r3.mul (((hB.ext _).ext _).ext _) (Has.last _)
    have u := ((Has.last (vs := vs ++ [A*E]) (A*E*C)).ext [C*C]).ext [B*(C*C)]
    have v := Has.last (vs := vs ++ [A*E] ++ [A*E*C] ++ [C*C]) (B*(C*C))
    have b0 : (B:ℝ) ≠ 0 := by exact_mod_cast pB.ne'
    have e0 : (E:ℝ) ≠ 0 := by exact_mod_cast pE.ne'
    have c0 : (C:ℝ) ≠ 0 := by exact_mod_cast hc
    refine ⟨[A*E,A*E*C,C*C,B*(C*C)],by simpa using r4,by simp,A*E*C,B*(C*C),by simpa using u,
      by simpa using v,mul_pos pB (mul_self_pos.mpr hc),?_⟩
    push_cast; field_simp

theorem path_rep {k : ℕ} {U : Set ℝ} (p : Wire.Path ∅ k U) :
    ∃ vs, Reach vs ∧ vs.length ≤ 4*k+2 ∧ Has vs 0 ∧ Has vs 1 ∧ ∀ x ∈ U, Rep vs x := by
  induction p with
  | nil => exact ⟨[0,1],base,by simp,⟨0,by simp,rfl⟩,⟨1,by simp,rfl⟩,fun x hx => by simp at hx⟩
  | step _ g ih =>
    obtain ⟨vs,h,l,h0,h1,hU⟩ := ih
    obtain ⟨ext,r,le,rx⟩ := gate_step h h0 h1 hU g
    refine ⟨vs ++ ext,r,by simp; omega,h0.ext _,h1.ext _,?_⟩
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact rx
    · exact (hU y hy).ext _

lemma prod_list (h : Reach vs) (a : ℤ) (ha : Has vs a) (fs : List ℤ) (hf : ∀ f ∈ fs, Has vs f) :
    ∃ ext, Reach (vs ++ ext) ∧ ext.length = fs.length ∧ Has (vs ++ ext) (a * fs.prod) := by
  induction fs generalizing vs a with
  | nil => exact ⟨[],by simpa using h,rfl,by simpa using ha⟩
  | cons f fs ih =>
    have r := h.mul ha (hf f (by simp))
    obtain ⟨ext,r',l,hx⟩ := ih r (a*f) (Has.last _) (fun g hg => (hf g (by simp [hg])).ext _)
    refine ⟨a*f :: ext,by simpa using r',by simp [l],?_⟩
    simpa [mul_assoc] using hx

lemma prod_jobs (h : Reach vs) (jobs : List (ℤ × List ℤ))
    (hj : ∀ jb ∈ jobs, Has vs jb.1 ∧ ∀ f ∈ jb.2, Has vs f) :
    ∃ ext, Reach (vs ++ ext) ∧ ext.length = (jobs.map (fun jb => jb.2.length)).sum ∧
      ∀ jb ∈ jobs, Has (vs ++ ext) (jb.1 * jb.2.prod) := by
  induction jobs generalizing vs with
  | nil => exact ⟨[],by simpa using h,rfl,by simp⟩
  | cons jb jobs ih =>
    obtain ⟨a,hf⟩ := hj jb (by simp)
    obtain ⟨e1,r1,l1,x1⟩ := prod_list h jb.1 a jb.2 hf
    obtain ⟨e2,r2,l2,x2⟩ := ih r1 (fun jb' m => ⟨(hj jb' (by simp [m])).1.ext _,
      fun f hf' => ((hj jb' (by simp [m])).2 f hf').ext _⟩)
    refine ⟨e1 ++ e2,by simpa using r2,by simp [l1,l2],?_⟩
    intro jb' m
    rcases List.mem_cons.mp m with rfl | m
    · simpa using x1.ext e2
    · simpa using x2 jb' m

lemma copies (h : Reach vs) (h0 : Has vs 0) (outs : List ℤ) (ho : ∀ v ∈ outs, Has vs v) :
    Reach (vs ++ outs) := by
  induction outs using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton outs v ih =>
    have r := ih (fun w hw => ho w (by simp [hw]))
    have t := r.add ((ho v (by simp)).ext outs) (h0.ext outs)
    simpa using t

lemma prod_erase (es : List ℤ) (q : ℕ) (hq : q < es.length) :
    es.prod = es.getD q 0 * (es.eraseIdx q).prod := by
  induction es generalizing q with
  | nil => simp at hq
  | cons e es ih =>
    rcases q with _ | q
    · simp
    simp only [List.length_cons] at hq
    simp [ih q (by omega)]; ring

theorem tail_rep (h : Reach vs) (h0 : Has vs 0) (h1 : Has vs 1) (s : ℕ) (t : ℕ → ℝ)
    (ht : ∀ q < s, Rep vs (t q)) :
    ∃ vs', Reach vs' ∧ vs'.length ≤ vs.length + (s+1)*(s+1) ∧ 0 < vs'.reverse.getD 0 0 ∧
      ∀ q < s, t q = vs'.reverse.getD (s-q) 0 / vs'.reverse.getD 0 0 := by
  choose! n e hn he pe hx using ht
  let es := (List.range s).map e
  have ges (q : ℕ) (hq : q < s) : es.getD q 0 = e q := by simp [es,hq]
  have mes (f : ℤ) (m : f ∈ es) : Has vs f ∧ 0 < f := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
    exact ⟨he q (List.mem_range.mp hq),pe q (List.mem_range.mp hq)⟩
  let jobs := (1,es) :: (List.range s).map (fun q => (n q,es.eraseIdx q))
  obtain ⟨ext,r,l,x⟩ := prod_jobs h jobs (by
    intro jb m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨h1,fun f hf => (mes f hf).1⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
    exact ⟨hn q (List.mem_range.mp hq),fun f hf => (mes f (List.mem_of_mem_eraseIdx hf)).1⟩)
  let N := fun q => n q * (es.eraseIdx q).prod
  let outs := (List.range s).map N ++ [es.prod]
  have hD : Has (vs ++ ext) es.prod := by simpa [jobs] using x (1,es) (by simp [jobs])
  have hN (q : ℕ) (hq : q < s) : Has (vs ++ ext) (N q) :=
    x _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q,List.mem_range.mpr hq,rfl⟩))
  have rc := copies r (h0.ext ext) outs (by
    intro v m
    rcases List.mem_append.mp m with m | m
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
      exact hN q (List.mem_range.mp hq)
    · simp at m; rw [m]; exact hD)
  have pos : 0 < es.prod := List.prod_pos (fun f hf => (mes f hf).2)
  have small : ext.length ≤ s*s + s := by
    rw [l]
    simp only [jobs,List.map_cons,List.sum_cons,List.map_map]
    have b : ((List.range s).map ((fun jb : ℤ × List ℤ => jb.2.length) ∘
        (fun q => (n q,es.eraseIdx q)))).sum ≤ s * s := by
      have := List.sum_le_card_nsmul ((List.range s).map ((fun jb : ℤ × List ℤ => jb.2.length) ∘
        (fun q => (n q,es.eraseIdx q)))) s (by
          intro v m
          obtain ⟨q,_,rfl⟩ := List.mem_map.mp m
          simp only [es,Function.comp,List.length_eraseIdx,List.length_map,List.length_range]
          split_ifs <;> omega)
      simpa using this
    simp [es] at b ⊢; omega
  refine ⟨vs ++ ext ++ outs,rc,by simp [outs]; nlinarith,?_,?_⟩
  · simp [outs,pos]
  intro q hq
  have g : (vs ++ ext ++ outs).reverse.getD (s-q) 0 = N q := by
    rw [List.reverse_append,List.getD_append _ _ _ _ (by simp [outs])]
    simp only [outs,List.reverse_append,List.reverse_singleton,List.singleton_append]
    rw [show s - q = (s - q - 1) + 1 by omega,List.getD_cons_succ,List.getD_eq_getElem?_getD,
      List.getElem?_reverse (by simp; omega)]
    simp [show s - 1 - (s - q - 1) = q by omega,hq]
  have d : (vs ++ ext ++ outs).reverse.getD 0 0 = es.prod := by simp [outs]
  rw [g,d,hx q hq,prod_erase es q (by simp [es]; exact hq),ges q hq]
  have p0 : (((es.eraseIdx q).prod : ℤ) : ℝ) ≠ 0 := by
    have : es.prod ≠ 0 := pos.ne'
    rw [prod_erase es q (by simp [es]; exact hq)] at this
    exact_mod_cast right_ne_zero_of_mul this
  have e0 : ((e q : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (pe q hq).ne'
  simp only [N,Int.cast_mul]; field_simp

end Hull.Rel
#print axioms Hull.Rel.tail_rep
#print axioms Hull.Rel.path_rep
