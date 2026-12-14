import Pivot
open scoped Classical
noncomputable section
namespace Hull.Newton

variable {ι : Type}

abbrev Form (ι : Type) := Vec ι →ₗ[ℝ] Vec ι →ₗ[ℝ] ℝ
abbrev Force (ι : Type) := Vec ι →ₗ[ℝ] ℝ

structure Frame (ι : Type) where
  d : Vec ι
  v : ι → Vec ι

def initial (ι : Type) : Frame ι := ⟨0,axis⟩

variable (H : Form ι) (g : Force ι)

def eliminate (f : Frame ι) (i : ι) : Frame ι :=
  let u := f.v i
  ⟨f.d - ((H f.d u + g u) / H u u) • u,
   fun j => f.v j - (H (f.v j) u / H u u) • u⟩

def solve (s : Finset ι) := (s.toList.foldl (eliminate H g) (initial ι)).d

structure Valid (s : Finset ι) (f : Frame ι) : Prop where
  act : Supported s f.d
  keep : ∀ j k, k ∉ s → f.v j k = axis j k
  solved : ∀ h, Supported s h → H f.d h + g h = 0
  orth : ∀ j h, Supported s h → H (f.v j) h = 0

lemma support_zero {x : Vec ι} (a : Supported ∅ x) : x = 0 :=
  funext fun i => a i (by simp)

lemma initial_valid : Valid H g ∅ (initial ι) := by
  refine ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun h a => ?_,fun _ h a => ?_⟩ <;>
    simp [support_zero a]

lemma valid_step (pos : ∀ x, x ≠ 0 → 0 < H x x)
    {s : Finset ι} {f : Frame ι} (a : Valid H g s f) {i : ι} (hi : i ∉ s) :
    Valid H g (insert i s) (eliminate H g f i) := by
  let u := f.v i
  have ui : u i = 1 := by simp [u,a.keep i i hi,axis]
  have nz : H u u ≠ 0 := (pos u (fun e => by simp [e] at ui)).ne'
  have out (k) (hk : k ∉ insert i s) : u k = 0 := by
    simp only [Finset.mem_insert,not_or] at hk
    simp [u,a.keep i k hk.2,axis,hk.1]
  have split (h) (hh : Supported (insert i s) h) : Supported s (h - h i • u) := by
    intro k hk
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    by_cases eq : k = i
    · simp [eq,ui]
    have b : k ∉ insert i s := by simp [eq,hk]
    rw [hh k b,out k b,mul_zero,sub_zero]
  refine ⟨?_,?_,?_,?_⟩
  · intro k hk
    change (f.d - _ • u) k = 0
    rw [Pi.sub_apply,Pi.smul_apply,out k hk,smul_zero,sub_zero]
    exact a.act k (fun e => hk (Finset.mem_insert_of_mem e))
  · intro j k hk
    change (f.v j - _ • u) k = _
    rw [Pi.sub_apply,Pi.smul_apply,out k hk,smul_zero,sub_zero]
    exact a.keep j k (fun e => hk (Finset.mem_insert_of_mem e))
  · intro h hh
    have b := a.solved _ (split h hh)
    have c := a.orth i _ (split h hh)
    change H u _ = 0 at c
    simp only [map_sub,map_smul,smul_eq_mul] at b c
    change H (f.d - ((H f.d u + g u) / H u u) • u) h + g h = 0
    rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
      sub_eq_zero.mp c,mul_left_comm,div_mul_cancel₀ _ nz]
    linarith
  · intro j h hh
    have b := a.orth j _ (split h hh)
    have c := a.orth i _ (split h hh)
    change H u _ = 0 at c
    simp only [map_sub,map_smul,smul_eq_mul] at b c
    change H (f.v j - (H (f.v j) u / H u u) • u) h = 0
    rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
      sub_eq_zero.mp c,mul_left_comm,div_mul_cancel₀ _ nz]
    linarith

theorem solve_spec (pos : ∀ x, x ≠ 0 → 0 < H x x) (s : Finset ι) :
    Supported s (solve H g s) ∧ ∀ h, Supported s h → H (solve H g s) h + g h = 0 := by
  have aux (l : List ι) (hl : l.Nodup) :
      Valid H g l.toFinset (l.foldl (eliminate H g) (initial ι)) := by
    induction l using List.reverseRecOn with
    | nil => exact initial_valid H g
    | append_singleton l i ih =>
      simp only [List.nodup_append,List.nodup_singleton] at hl
      simp only [List.toFinset_append,List.toFinset_cons,List.toFinset_nil,
        List.foldl_append,List.foldl_cons,List.foldl_nil]
      rw [show l.toFinset ∪ insert i ∅ = insert i l.toFinset by ext; simp]
      exact valid_step H g pos (i := i) (ih hl.1) (fun h => hl.2.2 i (List.mem_toFinset.mp h) i (by simp) rfl)
  have v := aux s.toList s.nodup_toList
  rw [Finset.toList_toFinset] at v
  exact ⟨v.act,v.solved⟩

end Hull.Newton
#print axioms Hull.Newton.solve_spec
