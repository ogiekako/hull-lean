import SLPDefect
import Smooth
open ConnLean
noncomputable section
namespace Hull.Rel

/-! The PosSLP questions for one integer CBP instance. The witness circuit ends with
    `L_0..L_{C-1}, X_0,Y_0,...,X_{C-1},Y_{C-1}, d`; the questions say exactly that
    `z_j = (X_j + i Y_j)/d` and `l_j = L_j/d` are accepted. -/

lemma dotAt_cons (C : ℕ) (S : List ℤ) (κ0 : ℕ) (a : ℤ) (l : List ℤ) :
    dotAt C S κ0 (a :: l) = a * vv C S κ0 + dotAt C S (κ0+1) l := by
  simp [dotAt,List.zipIdx_cons]

lemma dotAt_nil (C : ℕ) (S : List ℤ) (κ0 : ℕ) : dotAt C S κ0 [] = 0 := by simp [dotAt]

lemma dot_pairs (C : ℕ) (S : List ℤ) (n κ0 : ℕ) (f g : Fin n → ℤ) (tl : List ℤ) :
    dotAt C S κ0 ((List.ofFn fun j => [f j, g j]).flatten ++ tl) =
      (∑ j : Fin n, (f j * vv C S (κ0+2*j) + g j * vv C S (κ0+2*j+1))) + dotAt C S (κ0+2*n) tl := by
  induction n generalizing κ0 with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.append_assoc,List.cons_append,List.cons_append,
      List.nil_append,dotAt_cons,dotAt_cons,ih (κ0+1+1) (fun j => f j.succ) (fun j => g j.succ),
      Fin.sum_univ_succ]
    simp only [Fin.val_succ,Fin.val_zero]
    rw [show κ0+1+1+2*n = κ0+2*(n+1) by ring]
    have e (j : ℕ) : κ0+1+1+2*j = κ0+2*(j+1) := by ring
    simp only [e,mul_zero,add_zero]
    ring

lemma range_sum {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

variable (p : IntCBP)
local notation "N" => p.code.length

def reRow (r : Fin p.rows) : List ℤ :=
  (List.ofFn fun j => [(p.mat r j).re, -(p.mat r j).im]).flatten ++ [-(p.rhs r).re]
def imRow (r : Fin p.rows) : List ℤ :=
  (List.ofFn fun j => [(p.mat r j).im, (p.mat r j).re]).flatten ++ [-(p.rhs r).im]
def realRows : List (List ℤ) := (List.ofFn fun r => [reRow p r, imRow p r]).flatten

def kk := IntCBP.precision N + 1
def bp := natBitLen (kk p)
def b0 := N + 1

def rest : List (List G × Bool) :=
  ((List.range p.cols).flatMap fun j => [(sufL p.cols j,false),(sufN p.cols j,false)]) ++
    [(sufB p.cols (bp p) (kk p) (b0 p) p.cap,false),
     (sufE p.cols (b0 p) (bp p) (kk p) (realRows p),false)]

def queries : List (List G × Bool) := ([],true) :: rest p

variable (S : List ℤ)

def dd : ℤ := S.getD 0 0
def zS (j : Fin p.cols) : ℂ := ⟨vv p.cols S (2*j) / dd S, vv p.cols S (2*j+1) / dd S⟩
def lS (j : Fin p.cols) : ℝ := lv p.cols S j / dd S

lemma kk_mod : kk p % 2^bp p = kk p := Nat.mod_eq_of_lt (lt_two_pow_natBitLen _)

lemma tol_half : IntCBP.tolerance N / 2 = ((2:ℝ)^kk p)⁻¹ := by
  rw [IntCBP.tolerance,kk,pow_succ]; field_simp

lemma rows_ok : ∀ row ∈ realRows p, row.length = 2*p.cols+1 ∧ ∀ m ∈ row, m.natAbs < 2^b0 p := by
  have lt (x : ℤ) (h : x.natAbs ≤ 2^N) : x.natAbs < 2^b0 p :=
    h.trans_lt (Nat.pow_lt_pow_right (by decide) (by simp [b0]))
  intro row m
  simp only [realRows,List.mem_flatten,List.mem_ofFn] at m
  obtain ⟨_,⟨r,rfl⟩,m⟩ := m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl
  · refine ⟨by simp [reRow,List.length_flatten,Function.comp_def]; ring,?_⟩
    intro m hm
    simp only [reRow,List.mem_append,List.mem_flatten,List.mem_ofFn,List.mem_singleton] at hm
    rcases hm with ⟨_,⟨j,rfl⟩,hm⟩ | rfl
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl | rfl
      · exact lt _ (p.mat_size r j).1
      · exact lt _ (by simpa using (p.mat_size r j).2)
    · exact lt _ (by simpa using (p.rhs_size r).1)
  · refine ⟨by simp [imRow,List.length_flatten,Function.comp_def]; ring,?_⟩
    intro m hm
    simp only [imRow,List.mem_append,List.mem_flatten,List.mem_ofFn,List.mem_singleton] at hm
    rcases hm with ⟨_,⟨j,rfl⟩,hm⟩ | rfl
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl | rfl
      · exact lt _ (p.mat_size r j).2
      · exact lt _ (p.mat_size r j).1
    · exact lt _ (by simpa using (p.rhs_size r).2)

lemma vv_last : vv p.cols S (2*p.cols) = dd S := by simp [vv,dd]

lemma error_re (r : Fin p.rows) (hd : dd S ≠ 0) :
    (p.error (zS p S) r).re = dotAt p.cols S 0 (reRow p r) / dd S := by
  rw [reRow,dot_pairs,dotAt_cons,dotAt_nil]
  simp only [zero_add,add_zero,vv_last]
  have d0 : (dd S : ℝ) ≠ 0 := by exact_mod_cast hd
  simp only [IntCBP.error,Complex.sub_re,Complex.re_sum,Complex.mul_re,GaussianInt.toComplex_re,
    GaussianInt.toComplex_im,zS]
  push_cast
  rw [eq_div_iff d0,sub_mul,Finset.sum_mul]
  have e (j : Fin p.cols) : ((((p.mat r j).re:ℝ) * (vv p.cols S (2*j) / dd S) -
      (p.mat r j).im * (vv p.cols S (2*j+1) / dd S)) * dd S) =
      (p.mat r j).re * vv p.cols S (2*j) + -(p.mat r j).im * vv p.cols S (2*j+1) := by
    field_simp; ring
  rw [Finset.sum_congr rfl fun j _ => e j]
  ring

lemma error_im (r : Fin p.rows) (hd : dd S ≠ 0) :
    (p.error (zS p S) r).im = dotAt p.cols S 0 (imRow p r) / dd S := by
  rw [imRow,dot_pairs,dotAt_cons,dotAt_nil]
  simp only [zero_add,add_zero,vv_last]
  have d0 : (dd S : ℝ) ≠ 0 := by exact_mod_cast hd
  simp only [IntCBP.error,Complex.sub_im,Complex.im_sum,Complex.mul_im,GaussianInt.toComplex_re,
    GaussianInt.toComplex_im,zS]
  push_cast
  rw [eq_div_iff d0,sub_mul,Finset.sum_mul]
  have e (j : Fin p.cols) : ((((p.mat r j).re:ℝ) * (vv p.cols S (2*j+1) / dd S) +
      (p.mat r j).im * (vv p.cols S (2*j) / dd S)) * dd S) =
      (p.mat r j).im * vv p.cols S (2*j) + (p.mat r j).re * vv p.cols S (2*j+1) := by
    field_simp; ring
  rw [Finset.sum_congr rfl fun j _ => e j]
  ring

lemma defect_eq (hd : dd S ≠ 0) :
    p.defect (zS p S) = (defect p.cols S (realRows p) : ℝ) / (dd S)^2 := by
  have d0 : (dd S : ℝ) ≠ 0 := by exact_mod_cast hd
  simp only [IntCBP.defect,Complex.sq_norm,Complex.normSq_apply,error_re p S _ hd,
    error_im p S _ hd,defect,realRows,List.map_flatten,List.sum_flatten,List.map_ofFn,
    List.sum_ofFn,Function.comp_def,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  field_simp; ring

lemma lS_sum :
    ∑ j, lS p S j = (((List.range p.cols).map (lv p.cols S)).sum : ℤ) / (dd S : ℝ) := by
  simp only [lS]
  rw [← Finset.sum_div,range_sum]
  push_cast
  rw [Fin.sum_univ_eq_sum_range (fun j => ((lv p.cols S j : ℤ) : ℝ))]

lemma norm_zS (j : Fin p.cols) (hd : dd S ≠ 0) :
    ‖zS p S j‖^2 = ((vv p.cols S (2*j))^2 + (vv p.cols S (2*j+1))^2 : ℤ) / (dd S : ℝ)^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [zS]
  push_cast
  field_simp

theorem checks_iff (hd : 0 < dd S) :
    (∀ q ∈ rest p, ¬ 0 < (run S q.1).headD 0) ↔ p.accept (zS p S) (lS p S) := by
  have d0 : (dd S : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have dp : (0:ℝ) < dd S := by exact_mod_cast hd
  have d2 : (0:ℝ) < (dd S)^2 := by positivity
  have k0 : (0:ℝ) < 2^kk p := by positivity
  have hc : (p.cap:ℤ).natAbs < 2^b0 p :=
    by rw [Int.natAbs_natCast]
       exact p.shape.2.2.trans_lt (Nat.pow_lt_pow_right (by decide) (by simp [b0]))
  simp only [rest,List.mem_append,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,
    or_false]
  have eB := sufB_val p.cols S (bp p) (kk p) (b0 p) hc
  have eE := sufE_val p.cols (b0 p) S (bp p) (kk p) (realRows p) (rows_ok p)
  rw [kk_mod] at eB eE
  have gL (j : ℕ) (hj : j < p.cols) : ¬ 0 < (run S (sufL p.cols j)).headD 0 ↔ 0 ≤ lS p S ⟨j,hj⟩ := by
    rw [sufL_val _ _ hj,lS,div_nonneg_iff]
    constructor
    · intro h; exact Or.inl ⟨by exact_mod_cast (by omega : 0 ≤ lv p.cols S j),dp.le⟩
    · rintro (⟨h,_⟩ | ⟨_,h⟩)
      · have : 0 ≤ lv p.cols S j := by exact_mod_cast h
        omega
      · linarith
  have gN (j : ℕ) (hj : j < p.cols) :
      ¬ 0 < (run S (sufN p.cols j)).headD 0 ↔ ‖zS p S ⟨j,hj⟩‖^2 ≤ (lS p S ⟨j,hj⟩)^2 := by
    rw [sufN_val _ _ hj,norm_zS p S _ hd.ne',lS,div_pow,div_le_div_iff_of_pos_right d2,not_lt,
      sub_nonpos]
    simp only
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  constructor
  · intro h
    refine ⟨fun i => ⟨(gL i i.2).mp (h _ (Or.inl ⟨i,i.2,Or.inl rfl⟩)),
      (gN i i.2).mp (h _ (Or.inl ⟨i,i.2,Or.inr rfl⟩))⟩,?_,?_⟩
    · have b := h _ (Or.inr (Or.inl rfl))
      simp only [eB,not_lt,sub_nonpos] at b
      have b' : (2:ℝ)^kk p * ((((List.range p.cols).map (lv p.cols S)).sum : ℤ) : ℝ) ≤
          (p.cap * 2^kk p + 1) * dd S := by exact_mod_cast b
      rw [lS_sum p S,tol_half,div_le_iff₀ dp]
      rw [← mul_le_mul_iff_of_pos_left k0]
      calc _ ≤ _ := b'
        _ = _ := by field_simp
    · have b := h _ (Or.inr (Or.inr rfl))
      simp only [eE,not_lt,sub_nonpos] at b
      have b' : (2:ℝ)^kk p * (defect p.cols S (realRows p) : ℝ) ≤ (dd S)^2 := by
        rw [dd]; exact_mod_cast b
      rw [defect_eq p S hd.ne',tol_half,div_le_iff₀ d2]
      rw [← mul_le_mul_iff_of_pos_left k0]
      calc _ ≤ _ := b'
        _ = _ := by field_simp
  · rintro ⟨t,b,e⟩
    rintro q (⟨j,hj,hq | hq⟩ | hq | hq) <;> subst hq
    · exact (gL j hj).mpr (t ⟨j,hj⟩).1
    · exact (gN j hj).mpr (t ⟨j,hj⟩).2
    · simp only [eB,not_lt,sub_nonpos]
      rw [lS_sum p S,tol_half,div_le_iff₀ dp] at b
      have b' : (2:ℝ)^kk p * ((((List.range p.cols).map (lv p.cols S)).sum : ℤ) : ℝ) ≤
          (p.cap * 2^kk p + 1) * dd S := by
        calc _ ≤ (2:ℝ)^kk p * ((p.cap + (2^kk p)⁻¹) * dd S) := by gcongr
          _ = _ := by field_simp
      exact_mod_cast b'
    · simp only [eE,not_lt,sub_nonpos]
      rw [defect_eq p S hd.ne',tol_half,div_le_iff₀ d2] at e
      have b' : (2:ℝ)^kk p * (defect p.cols S (realRows p) : ℝ) ≤ (dd S)^2 := by
        calc _ ≤ (2:ℝ)^kk p * ((2^kk p)⁻¹ * (dd S)^2) := by gcongr
          _ = _ := by field_simp
      rw [dd] at b'; exact_mod_cast b'

end Hull.Rel
#print axioms Hull.Rel.checks_iff
