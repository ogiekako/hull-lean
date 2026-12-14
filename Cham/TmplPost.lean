import Cham.TmplFrame

/-!
# After the frame lemma

Once the base and the walls are fixed and the union is `B₀`, every other piece lies in the grid
rectangle `R` (its interior avoids the base and the walls), and a point of a facet of such a piece
that is not at the top of the piece is interior to the union. We also list the normals of all
pieces, for the uniqueness of mates.
-/

namespace Hull.Cham

open Set Matrix

noncomputable section

theorem vec_smul_eq {x y c d μ : ℝ} (h : (![x, y] : P) = μ • ![c, d]) : x = μ * c ∧ y = μ * d :=
  ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩

theorem coord_lt {y z : P} {ε : ℝ} (h : ‖z - y‖ < ε) (i : Fin 2) : |z i - y i| < ε := by
  have := norm_le_pi_norm (z - y) i
  rw [Real.norm_eq_abs] at this
  simpa using this.trans_lt h

theorem hSet_place_zero {ι : Type*} {L0 : ι → RRep} {t : ι → P} {k : ι} (ht : t k = 0) :
    HSet (place L0 t k) = HSet (L0 k) := by
  rw [place, hSet_shift, ht, shift_zero]

namespace Tmpl

variable {τ : Tmpl} {β γ : ℝ}

/-- A tiling by translates of the template pieces, after the frame lemma. -/
structure Post (τ : Tmpl) (t : Pc τ → P) : Prop where
  disj : Disj (place τ.L0 t)
  union : Union (place τ.L0 t) = HSet (B0Rep τ.W τ.H τ.T)
  base : t .base = 0
  wl : t .wl = 0
  wr : t .wr = 0

theorem isClosed_R : IsClosed τ.R := by
  have c0 : Continuous fun y : P => y 0 := continuous_apply 0
  have c1 : Continuous fun y : P => y 1 := continuous_apply 1
  simp only [R, setOf_and]
  exact (isClosed_le continuous_const c0).inter ((isClosed_le c0 continuous_const).inter
    ((isClosed_le continuous_const c1).inter (isClosed_le c1 continuous_const)))

theorem NF.ne_base {k : Pc τ} (hk : NF k) : k ≠ .base := by rintro rfl; exact hk

theorem NF.ne_wl {k : Pc τ} (hk : NF k) : k ≠ .wl := by rintro rfl; exact hk

theorem NF.ne_wr {k : Pc τ} (hk : NF k) : k ≠ .wr := by rintro rfl; exact hk

namespace OK

variable (h : τ.OK β γ)
include h

omit h in
/-- An open subset of `B₀` avoiding the interiors of the base and the walls lies in `R`. -/
theorem open_sub_R {O : Set P} (hO : IsOpen O) (hB : O ⊆ HSet (B0Rep τ.W τ.H τ.T))
    (h0 : Disjoint O (interior (HSet (baseRep τ.W τ.T))))
    (h1 : Disjoint O (interior (HSet (wallLRep τ.H))))
    (h2 : Disjoint O (interior (HSet (wallRRep τ.W τ.H)))) : O ⊆ τ.R := by
  have hball : ∀ y ∈ O, ∀ ε > 0, ∃ ε' > 0, ε' ≤ ε ∧ ∀ z, ‖z - y‖ < ε' → z ∈ O := by
    intro y hy ε hε
    obtain ⟨ε', hε', hb⟩ := Metric.isOpen_iff.1 hO y hy
    refine ⟨min ε ε', lt_min hε hε', min_le_left _ _, fun z hz => hb ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    exact hz.trans_le (min_le_right _ _)
  have hint : ∀ {S : Set P} {y : P} {ε : ℝ}, 0 < ε → (∀ z, ‖z - y‖ < ε → z ∈ S) →
      y ∈ interior S := by
    intro S y ε hε hS
    refine interior_maximal (fun z hz => hS z ?_) Metric.isOpen_ball (Metric.mem_ball_self hε)
    rwa [Metric.mem_ball, dist_eq_norm] at hz
  -- above the base
  have hy1 : ∀ y ∈ O, 0 ≤ y 1 := by
    intro y hy
    by_contra hneg
    push Not at hneg
    obtain ⟨ε, hε, hεl, hb⟩ := hball y hy (-y 1) (by linarith)
    refine Set.disjoint_left.1 h0 hy (hint hε fun z hz => ?_)
    have hzB := hB (hb z hz)
    have hz1 := abs_lt.1 (coord_lt hz 1)
    rw [mem_B0] at hzB
    obtain ⟨b1, b2, -, -, -, b6, b7⟩ := hzB
    rw [mem_base]
    exact ⟨b1, b2, by linarith, b6, b7⟩
  refine fun y hy => ⟨?_, ?_, hy1 y hy, ?_⟩
  · by_contra hneg
    push Not at hneg
    obtain ⟨ε, hε, hεl, hb⟩ := hball y hy (-y 0) (by linarith)
    refine Set.disjoint_left.1 h1 hy (hint hε fun z hz => ?_)
    have hzO := hb z hz
    have hzB := hB hzO
    have hz0 := abs_lt.1 (coord_lt hz 0)
    rw [mem_B0] at hzB
    obtain ⟨b1, -, -, b4, -, -, -⟩ := hzB
    rw [mem_wallL]
    exact ⟨b1, by linarith, hy1 z hzO, b4⟩
  · by_contra hneg
    push Not at hneg
    obtain ⟨ε, hε, hεl, hb⟩ := hball y hy (y 0 - τ.W) (by linarith)
    refine Set.disjoint_left.1 h2 hy (hint hε fun z hz => ?_)
    have hzO := hb z hz
    have hzB := hB hzO
    have hz0 := abs_lt.1 (coord_lt hz 0)
    rw [mem_B0] at hzB
    obtain ⟨-, b2, -, -, b5, -, -⟩ := hzB
    rw [mem_wallR]
    exact ⟨b2, by linarith, hy1 z hzO, b5⟩
  · exact ((mem_B0.1 (hB hy)).2.2.1)

theorem interior_B0 {z : P} (hz : z ∈ τ.R) (hz1 : z 1 < τ.H) :
    z ∈ interior (HSet (B0Rep τ.W τ.H τ.T)) := by
  have hT := h.T0
  obtain ⟨z1, z2, z3, -⟩ := hz
  apply mem_interior_of_lt
  simp only [B0Rep, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, dot_vec]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

variable {t : Pc τ → P} (hp : Post τ t)
include hp

omit h in
theorem sub_B0_placed (k : Pc τ) : HSet (place τ.L0 t k) ⊆ HSet (B0Rep τ.W τ.H τ.T) := by
  rw [← hp.union]; exact subset_iUnion (fun k => HSet (place τ.L0 t k)) k

/-- **The pieces other than the base and the walls stay in the grid rectangle.** -/
theorem placed_sub_R {k : Pc τ} (hk : NF k) : HSet (place τ.L0 t k) ⊆ τ.R := by
  have hd := hp.disj
  have hi : interior (HSet (place τ.L0 t k)) ⊆ τ.R := by
    refine open_sub_R isOpen_interior (interior_subset.trans (sub_B0_placed hp k)) ?_ ?_ ?_
    · have := hd k .base hk.ne_base
      rwa [hSet_place_zero hp.base] at this
    · have := hd k .wl hk.ne_wl
      rwa [hSet_place_zero hp.wl] at this
    · have := hd k .wr hk.ne_wr
      rwa [hSet_place_zero hp.wr] at this
  have hne : (interior (HSet (place τ.L0 t k))).Nonempty := by
    rw [interior_place]
    obtain ⟨y, hy⟩ := h.interior_ne k
    exact ⟨y + t k, by simpa [Shift] using hy⟩
  calc HSet (place τ.L0 t k) = closure (interior (HSet (place τ.L0 t k))) := by
        rw [(convex_hSet _).closure_interior_eq_closure_of_nonempty_interior hne,
          (isClosed_hSet _).closure_eq]
    _ ⊆ closure τ.R := closure_mono hi
    _ = τ.R := isClosed_R.closure_eq

/-- **A facet point below the top of its piece is interior to the union.** -/
theorem hint {a : Pc τ} (ha : NF a) {p1 p2 : P} (hp1 : p1 ∈ HSet (τ.L0 a))
    (hp2 : p2 ∈ HSet (τ.L0 a)) (hne : p1 1 ≠ p2 1) :
    ∀ x ∈ openSegment ℝ p1 p2, ∃ δ > 0, ∀ y, ‖y - (x + t a)‖ < δ →
      y ∈ Union (place τ.L0 t) := by
  intro x hx
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hx
  have hzR := h.placed_sub_R hp ha
    (add_mem_place (t := t) ((convex_hSet _) hp1 hp2 hu.le hv.le huv))
  have e1 := (h.placed_sub_R hp ha (add_mem_place (t := t) hp1)).2.2.2
  have e2 := (h.placed_sub_R hp ha (add_mem_place (t := t) hp2)).2.2.2
  simp only [Pi.add_apply] at e1 e2
  have hz1 : (u • p1 + v • p2 + t a) 1 < τ.H := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases lt_or_gt_of_ne hne with hl | hl
    · have := mul_lt_mul_of_pos_left hl hu
      have : u * p2 1 + v * p2 1 = p2 1 := by rw [← add_mul, huv, one_mul]
      linarith
    · have := mul_lt_mul_of_pos_left hl hv
      have : u * p1 1 + v * p1 1 = p1 1 := by rw [← add_mul, huv, one_mul]
      linarith
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 isOpen_interior _ (h.interior_B0 hzR hz1)
  refine ⟨δ, hδ, fun y hy => ?_⟩
  rw [hp.union]
  exact interior_subset (hb (by rwa [Metric.mem_ball, dist_eq_norm]))

end OK

/-! ## The normals of the pieces -/

theorem normal_cases {k : Pc τ} {q : P × ℝ} (hq : q ∈ τ.L0 k) :
    (q.1 0 = 0 ∨ q.1 1 = 0) ∨
    (q.1 = ![-1, -5] ∨ q.1 = ![1, -5] ∨ q.1 = ![-1, 7] ∨ q.1 = ![1, 7]) ∨
    (∃ c : Cell τ.D, k = .cell c ∧ 1 ≤ (c 1 : ℕ) ∧ 1 ≤ (c 0 : ℕ) ∧ q = τ.BL (c 0) (c 1)) ∨
    (∃ c : Cell τ.D, k = .cell c ∧ (c 1 : ℕ) + 1 < τ.H ∧ (c 0 : ℕ) + 1 < τ.W ∧
      q = τ.TR (c 0) (c 1)) ∨
    (∃ c : Cell τ.D, ∃ i, k = .cell c ∧ (c 0 : ℕ) = 0 ∧ τ.ar i = (c 1 : ℕ) + 1 ∧ q = τ.cutLlo i) ∨
    (∃ c : Cell τ.D, ∃ i, k = .cell c ∧ (c 0 : ℕ) = 0 ∧ τ.ar i = (c 1 : ℕ) ∧ q = τ.cutLup i) ∨
    (∃ c : Cell τ.D, ∃ i, k = .cell c ∧ (c 0 : ℕ) + 1 = τ.W ∧ τ.ar i = (c 1 : ℕ) + 1 ∧
      q = τ.cutRlo i) ∨
    (∃ c : Cell τ.D, ∃ i, k = .cell c ∧ (c 0 : ℕ) + 1 = τ.W ∧ τ.ar i = (c 1 : ℕ) ∧
      q = τ.cutRup i) ∨
    (∃ c : Cell τ.D, ∃ j, k = .cell c ∧ (c 1 : ℕ) + 1 = τ.H ∧ τ.tc j = (c 0 : ℕ) + 1 ∧
      q = τ.cutTl j) ∨
    (∃ c : Cell τ.D, ∃ j, k = .cell c ∧ (c 1 : ℕ) + 1 = τ.H ∧ τ.tc j = (c 0 : ℕ) ∧
      q = τ.cutTr j) ∨
    (∃ i, k = .ancL i ∧ (q.1 = ![1, -τ.aL i] ∨ q.1 = ![1, τ.aL i])) ∨
    (∃ i, k = .ancR i ∧ (q.1 = ![-1, -τ.aR i] ∨ q.1 = ![-1, τ.aR i])) ∨
    (∃ j, k = .top j ∧ (q.1 = ![-τ.g j, -1] ∨ q.1 = ![τ.g j, -1])) := by
  cases k with
  | base =>
    simp only [L0, baseRep, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp
  | wl =>
    simp only [L0, wallLRep, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> simp
  | wr =>
    simp only [L0, wallRRep, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> simp
  | cell c =>
    rw [L0, cell, List.mem_append] at hq
    rcases hq with hq | hq
    · simp only [full, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_ite_nil_right] at hq
      rcases hq with ((rfl | rfl | rfl | rfl) | ⟨⟨hr1, hs1⟩, rfl⟩ | ⟨⟨hr1, hs1⟩, rfl⟩)
      · simp
      · simp
      · simp
      · simp
      · exact Or.inr (Or.inr (Or.inl ⟨c, rfl, hr1, hs1, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl, hr1, hs1, rfl⟩)))
    · rcases mem_extra_iff.1 hq with ⟨i, hi⟩ | ⟨j, hj⟩
      · rcases hi with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, i, rfl, h1, h2, rfl⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, i, rfl, h1, h2, rfl⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨c, i, rfl, h1, h2, rfl⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨c, i, rfl, h1, h2, rfl⟩)))))))
      · rcases hj with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨c, j, rfl, h1, h2, rfl⟩))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨c, j, rfl, h1, h2, rfl⟩)))))))))
  | ancL i =>
    simp only [L0, Tmpl.ancL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · simp
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, rfl, Or.inl rfl⟩))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, rfl, Or.inr rfl⟩))))))))))
  | ancR i =>
    simp only [L0, Tmpl.ancR, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · simp
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨i, rfl, Or.inl rfl⟩)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨i, rfl, Or.inr rfl⟩)))))))))))
  | top j =>
    simp only [L0, Tmpl.top, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · simp
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr ⟨j, rfl, Or.inl rfl⟩)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr ⟨j, rfl, Or.inr rfl⟩)))))))))))

end Tmpl

end

end Hull.Cham
