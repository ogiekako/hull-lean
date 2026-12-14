import CBPVerify
import WirePolynomial
open ConnLean
noncomputable section
namespace Hull.Rel

/-! The witness bit string: one chunk per gate, holding `pair t (pair dx dy)` in binary.
    Every bit string decodes to some gate list. -/

def gcode (g : G) : ℕ := Nat.pair g.1 (Nat.pair g.2.1 g.2.2)
def gdec (n : ℕ) : G := ((Nat.unpair n).1, Nat.unpair (Nat.unpair n).2)

lemma gdec_gcode (g : G) : gdec (gcode g) = g := by simp [gdec,gcode]

def decode (w : List Bool) : List G := (parseChunks w).map fun c => gdec (lsbVal c)
def encodeW (W : List G) : List Bool := encChunks (W.map fun g => natBitsLSB (gcode g))

lemma decode_encodeW (W : List G) : decode (encodeW W) = W := by
  rw [decode,encodeW,parseChunks_encChunks,List.map_map]
  conv_rhs => rw [← List.map_id W]
  congr 1; funext g
  simp [lsbVal_natBitsLSB,gdec_gcode]

lemma bits_le (n : ℕ) : (natBitsLSB n).length ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | m
    · simp [natBitsLSB]
    · rw [natBitsLSB,List.length_cons]
      have := ih ((m+1)/2) (by omega)
      omega

lemma gcode_le {n : ℕ} {g : G} (h : Small n g) : gcode g ≤ ((n+1)^2+5)^2 := by
  obtain ⟨a,b,c⟩ := h
  have u := Nat.pair_lt_max_add_one_sq g.2.1 g.2.2
  have v := Nat.pair_lt_max_add_one_sq g.1 (Nat.pair g.2.1 g.2.2)
  have w : (max g.2.1 g.2.2 + 1)^2 ≤ (n+1)^2 := Nat.pow_le_pow_left (by omega) 2
  have x : (max g.1 (Nat.pair g.2.1 g.2.2) + 1)^2 ≤ ((n+1)^2+5)^2 :=
    Nat.pow_le_pow_left (by omega) 2
  unfold gcode; omega

lemma encodeW_length (W : List G) (B : ℕ) (h : ∀ g ∈ W, gcode g ≤ B) :
    (encodeW W).length ≤ W.length * (2*B+1) := by
  induction W with
  | nil => simp [encodeW,encChunks]
  | cons g W ih =>
    have a := ih (fun g' m => h g' (List.mem_cons_of_mem _ m))
    have b := bits_le (gcode g)
    have c := h g List.mem_cons_self
    simp only [encodeW,List.map_cons,encChunks_length_cons] at a ⊢
    simp only [List.length_cons]
    nlinarith

def wpoly (C0 d0 : ℕ) : Polynomial ℕ :=
  let M : Polynomial ℕ := 4 * (Polynomial.C C0 * (Polynomial.X + 1)^d0) + 2 +
    (3 * Polynomial.X + 1) * (3 * Polynomial.X + 1)
  M * (2 * ((M + 1)^2 + 5)^2 + 1)

theorem witness_poly : ∃ P : Polynomial ℕ, ∀ p : IntCBP, p.yes → ∃ w : List Bool,
    w.length ≤ P.eval p.code.length ∧
      ∀ a ∈ answers p (decode w), (transcript posSLP).accepts a := by
  obtain ⟨C0,d0,hb⟩ := IntCBP.budget_poly
  refine ⟨wpoly C0 d0,fun p hy => ?_⟩
  obtain ⟨W,len,hs,ok⟩ := answers_complete p hy
  refine ⟨encodeW W,?_,by rw [decode_encodeW]; exact ok⟩
  have hc := p.shape.1
  have b := hb p
  have sq : (3*p.cols+1)*(3*p.cols+1) ≤ (3*p.code.length+1)*(3*p.code.length+1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hW : W.length ≤ 4 * (C0 * (p.code.length+1)^d0) + 2 +
      (3*p.code.length+1)*(3*p.code.length+1) := by omega
  have hg : ∀ g ∈ W, gcode g ≤ ((4 * (C0 * (p.code.length+1)^d0) + 2 +
      (3*p.code.length+1)*(3*p.code.length+1) + 1)^2+5)^2 := fun g m =>
    (gcode_le (hs g m)).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) 2) 5) 2)
  have e := encodeW_length W _ hg
  simp only [wpoly,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat]
  exact e.trans (Nat.mul_le_mul_right _ hW)

end Hull.Rel
#print axioms Hull.Rel.witness_poly
