import BoxStationary
open Polynomial
open scoped Classical
noncomputable section
namespace Hull.Gap

abbrev Small (ι : Type) := ι → Fin 7
def powers {ι : Type} (i : Small ι) : Power ι := fun j => (i j).val
variable {ι : Type} [Fintype ι]

lemma deg_small (i : Small ι) : deg (powers i) ≤ 6*Fintype.card ι := by
  have h (j) : powers i j ≤ 6 := Nat.le_of_lt_succ (i j).isLt
  simpa [deg,Nat.mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => h j)

def Rep (z : ℝ → Point ι) (K : ℕ) (v : ℝ → ℝ) :=
  ∃ p : Small ι → ℤ[X], (∀ j, Mass.integer.poly.val (p j) ≤ K) ∧
    ∀ u, ∑ j, atReal u (p j) * mon (powers j) (z u) = v u

namespace Rep
variable {z : ℝ → Point ι} {K L : ℕ} {v w : ℝ → ℝ}

lemma change (h : Rep z K v) (b : K ≤ L) (e : ∀ u, v u = w u) : Rep z L w := by
  obtain ⟨p,hp,r⟩ := h
  exact ⟨p,fun i => (hp i).trans b,fun u => (r u).trans (e u)⟩

lemma add (h : Rep z K v) (g : Rep z L w) : Rep z (K+L) (fun u => v u + w u) := by
  obtain ⟨p,hp,r⟩ := h
  obtain ⟨q,hq,t⟩ := g
  refine ⟨fun i => p i + q i,fun i => (Mass.add ..).trans (Nat.add_le_add (hp i) (hq i)),?_⟩
  intro u; simp only [map_add,add_mul,Finset.sum_add_distrib,r,t]

lemma mul (h : Rep z K v) (a : ℤ[X]) (ha : Mass.integer.poly.val a ≤ L) :
    Rep z (L*K) (fun u => atReal u a * v u) := by
  obtain ⟨p,hp,r⟩ := h
  refine ⟨fun i => a * p i,fun i => (Mass.mul ..).trans (Nat.mul_le_mul ha (hp i)),?_⟩
  intro u; simp only [map_mul,mul_assoc,← Finset.mul_sum,r]

lemma scale (h : Rep z K v) (a : ℤ) (ha : a.natAbs ≤ L) :
    Rep z (L*K) (fun u => a * v u) := by
  have g := h.mul (C a) (show Mass.integer.poly.val (C a) ≤ L by rw [Mass.C_val]; exact ha)
  exact g.change le_rfl (fun u => by simp [atReal])

lemma timesX (h : Rep z K v) : Rep z K (fun u => u * v u) := by
  apply (h.mul X (Mass.integer.X_val.le)).change (one_mul _).le
  intro u; simp [atReal]

lemma basic (z : ℝ → Point ι) (a : Power ι) (h : ∀ i, a i < 7) (k : ℕ) :
    Rep z 1 (fun u => u^k * mon a (z u)) := by
  let j : Small ι := fun i => ⟨a i,h i⟩
  refine ⟨fun i => if i = j then X^k else 0,fun i => ?_,fun u => ?_⟩
  all_goals dsimp only
  · split
    · simpa only [Mass.X_val,one_pow] using Mass.integer.poly.pow X k
    rw [Mass.zero]; omega
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl,map_pow]
    rw [show powers j = a by rfl]; simp [atReal]
  · intro i _ hi; simp [hi]
  simp

lemma expand {d b : ℕ} {f : Point ι → ℝ} (h : Form d b f)
    (t : ∀ a : Power ι, deg a ≤ d → Rep z K (fun u => w u * mon a (z u))) :
    Rep z (b*K) (fun u => w u * f (z u)) := by
  induction h with
  | term a c hd hc =>
    apply ((t a hd).scale c hc).change le_rfl
    intro u; ring
  | add _ _ s i j =>
    apply (i.add j).change (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ s)
    intro u; ring

end Rep
end Hull.Gap
#print axioms Hull.Gap.Rep.expand
