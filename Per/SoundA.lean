import Per.TopVal
import Per.Nom
import Per.BudMk
import Per.ExactB

/-!
# Soundness of the perimeter reduction: from the contact inequalities to a solution of the core

The numeric half of the soundness proof (`sec:alsbound`). The input is the contact inequalities
`I : PIneqs` of the cells of the upper pocket (in the adjusted coordinates, with the floors `pfl`
of a distribution `tall` of the plugs, one tall plug per bit) and a record `d : Dsp` of the
displacements of the chain points, tied to `I` at the posts, the right filler and the tips, and
bounded by the contacts at the cut triangles, the right filler and the bottom filler. The
geometric half supplies the bound `hW`: for every choice of the split directions `φ` of the cuts,
the weighted sum of the chain at the actual points is at most the budget.

The proof:

* the tips (`tip_lift`) and the cut supports (`cut_supp`) give the roof hypotheses `RoofHyp`, with
  errors `pe ≤ Cp E` and the join residuals `J` (`join_le`);
* the accounting (`twtI_vec`, `roof_bd`) and the budget (`budHyp_mk`, `acct_budget`) bound the
  positive parts of the tests and the cut terms;
* `exact_of_acct` concludes that the core instance has a solution.
-/

namespace Hull.Per

open Hull.Core Hull.Core.Expand Real ConnLean Schoenflies

noncomputable section

namespace Sys

variable {C : Instance} {k : ℕ} {σ αη : ℚ} {P : LPar}

/-- The plug bonuses of a distribution with one tall plug per bit are those of an assignment of
the bits. -/
theorem bitBon_tall (tall : Fin (nB C) → Fin 2 → Bool) (htall : ∀ b, tall b 1 = !tall b 0) :
    ∃ Bb : ℕ → Bool, BitBon C Bb (bonT (nB C) tall) := by
  classical
  refine ⟨fun j => if hj : j ∈ bitList C then
    tall ⟨(bitList C).idxOf j, idxOf_lt hj⟩ 0 else false, fun i hi => ?_⟩
  have hi' : i < (bitList C).length := hi
  have hget : bitAt C i = (bitList C)[i] := by
    unfold bitAt; rw [List.getD_eq_getElem _ _ hi']
  have hmem : bitAt C i ∈ bitList C := by rw [hget]; exact List.getElem_mem hi'
  have hidx : (bitList C).idxOf (bitAt C i) = i := by
    rw [hget]; exact (List.nodup_dedup _).idxOf_getElem i hi'
  have e1 : (⟨(bitList C).idxOf (bitAt C i), idxOf_lt hmem⟩ : Fin (nB C)) = ⟨i, hi⟩ :=
    Fin.ext hidx
  simp only [dif_pos hmem, e1]
  have h0 : bonT (nB C) tall (2 * i) = if tall ⟨i, hi⟩ 0 then 1 else 0 := by
    unfold bonT
    rw [dif_pos (by omega)]
    have : (⟨2 * i / 2, by omega⟩ : Fin (nB C)) = ⟨i, hi⟩ := Fin.ext (by simp)
    rw [this]
    have : (⟨2 * i % 2, by omega⟩ : Fin 2) = 0 := Fin.ext (by simp)
    rw [this]
  have h1 : bonT (nB C) tall (2 * i + 1) = if tall ⟨i, hi⟩ 1 then 1 else 0 := by
    unfold bonT
    rw [dif_pos (by omega)]
    have : (⟨(2 * i + 1) / 2, by omega⟩ : Fin (nB C)) = ⟨i, hi⟩ := Fin.ext (by simp; omega)
    rw [this]
    have : (⟨(2 * i + 1) % 2, by omega⟩ : Fin 2) = 1 := Fin.ext (by simp)
    rw [this]
  rw [h0, h1, htall]
  cases tall ⟨i, hi⟩ 0 <;> simp [bitVal]

/-- The tests beyond the last one contribute nothing. -/
theorem sum_Tp (bon U : ℕ → ℝ) {nc m : ℕ} (hm : nc + (tests C k).length ≤ m)
    (hb : ∀ i, (tests C k).length ≤ i → bon i = 0) :
    (∑ j ∈ Finset.range m, if nc ≤ j then tpos C k bon U (j - nc) else 0) = Rsum C k bon U := by
  have hz : ∀ j, nc + (tests C k).length ≤ j → tpos C k bon U (j - nc) = 0 := by
    intro j hj
    unfold tpos
    rw [List.getD_eq_default _ _ (by omega)]
    unfold tv gt0
    simp [hb (j - nc) (by omega)]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Finset.sum_range_add, sum_tests bon U rfl (fun j _ _ => rfl)]
  rw [Finset.sum_eq_zero fun j _ => by rw [if_pos (by omega), hz _ (by omega)], add_zero]

/-- The floor of a column of an unused block is `0`. -/
theorem flo_unused {j : ℕ} (hj : nO C + (tests C k).length ≤ j) {s : ℕ}
    (h1 : 12 * j + 1 ≤ s) (h2 : s ≤ 12 * j + 12) :
    (sys C k σ αη).flo P.F s = 0 := by
  unfold GSys.flo
  rw [if_neg (by omega), show (s - 1) / 12 = j by omega]
  have hc : (sys C k σ αη).cuts.length = nO C := length_cuts C k
  rw [hc, if_neg (by omega)]
  have : (sys C k σ αη).tests[j - nO C]? = none :=
    List.getElem?_eq_none (by show (tests C k).length ≤ _; omega)
  rw [this]

theorem slope_travel {f : ℚ} {B E α : ℝ} (hf : f ≤ 7 / 20) (hf0 : 0 ≤ f) (hB0 : 0 ≤ B)
    (hB : B ≤ (1 + α) * E) : (f : ℝ) * (2 * B) ≤ 7 / 10 * (1 + α) * E := by
  have h1 : (f : ℝ) ≤ 7 / 20 := by
    have : ((f : ℚ) : ℝ) ≤ ((7 / 20 : ℚ) : ℝ) := Rat.cast_le.2 hf
    simpa using this
  have h2 : (0 : ℝ) ≤ f := Rat.cast_nonneg.2 hf0
  nlinarith

/-- The error constant of the roof hypotheses: the path error and the horizontal travel at a cut
support. -/
def Ce (α Mf : ℝ) : ℝ := 44 * 2 ^ 12 * (1 + α) + Mf + 7 / 10 * (1 + α)

set_option maxHeartbeats 1000000 in
/-- **Soundness, numeric half.** -/
theorem yes_of_ineqs (h : SysPar C k σ αη P) (hrp : RoofPar (sys C k σ αη) P)
    (hσc : ∀ o ∈ C.2.1, o.2.2 = σ) (hε : (0 : ℝ) < P.ε)
    (tall : Fin ((sys C k σ αη).play P).nB → Fin 2 → Bool) (htall : ∀ b, tall b 1 = !tall b 0)
    {wm fm : ℚ} (ho : ((sys C k σ αη).play P).OutOK wm fm)
    {A : AncMap ((sys C k σ αη).play P) (nSig C k)} {sl : ℕ → Bool} {Mf : ℝ}
    (I : PIneqs ((sys C k σ αη).play P) (nSig C k) A
      (fun s => (((sys C k σ αη).play P).pfl tall s : ℝ)) sl Mf)
    {α : ℝ} (hR : I.ReadOK α) (d : Dsp) (w xb hb hr : ℚ)
    (hrf : d.rf = I.rf) (hX0 : d.X0 = I.X 0 (P.N - 1)) (hY0 : d.Y0 = I.Y 0 (P.N - 1))
    (hX1 : d.X1 = I.X (P.N - 1) (P.N - 1)) (hY1 : d.Y1 = I.Y (P.N - 1) (P.N - 1))
    (hxy : ∀ j, nO C ≤ j → j < P.m →
      d.x j = I.X (GSys.ctr j) (P.N - 1) ∧ d.y j = I.Y (GSys.ctr j) (P.N - 1))
    (hyRF : 12 / 5 * d.rf ≤ d.yRF)
    (hcL : ∀ j < nO C,
      I.Y (GSys.ctr j - 1) (P.N - 1) + (cfL (nC C k) j (cutT σ j) : ℝ) *
          I.X (GSys.ctr j - 1) (P.N - 1) ≤ d.yL j + (cfL (nC C k) j (cutT σ j) : ℝ) * d.xL j ∧
        I.Y (GSys.ctr j) (P.N - 1) - (cgL (nC C k) j (cutT σ j) : ℝ) * I.X (GSys.ctr j) (P.N - 1) ≤
          d.yL j - (cgL (nC C k) j (cutT σ j) : ℝ) * d.xL j)
    (hcR : ∀ j < nO C,
      I.Y (GSys.ctr j + 1) (P.N - 1) + (cgR (nC C k) j (cutT σ (j + 1)) : ℝ) *
          I.X (GSys.ctr j + 1) (P.N - 1) ≤
          d.yR j + (cgR (nC C k) j (cutT σ (j + 1)) : ℝ) * d.xR j ∧
        I.Y (GSys.ctr j + 2) (P.N - 1) - (cfR (nC C k) j (cutT σ (j + 1)) : ℝ) *
          I.X (GSys.ctr j + 2) (P.N - 1) ≤
          d.yR j - (cfR (nC C k) j (cutT σ (j + 1)) : ℝ) * d.xR j)
    (hσ : 0 ≤ d.σ) (hxB : 0 ≤ d.xB) (hyB : 12 / 5 * d.xB ≤ d.yB)
    {ρ : ℝ} (hρ : ρ = (1 / 2) ^ k)
    (hW : ∀ φ : ℕ → ℝ, (∀ j < (sys C k σ αη).cuts.length,
        θr (sys C k σ αη) P (j + 1) ≤ φ j ∧ φ j ≤ θr (sys C k σ αη) P j) →
      twtI (chainW κF (θa P) (θR1 P) (θb P) (θr (sys C k σ αη) P) φ (sys C k σ αη).cuts.length
          P.m) ((sys C k σ αη).ζ0 P w xb hb hr + d.vec (12 / 5)) ≤
        ((sys C k σ αη).P0q P w xb hb hr : ℝ) + 8 * P.ε * (ρ * C.2.2))
    (hturn : (P.m : ℝ) * (4 * σ + P.D) * (Ce α Mf + 1) ≤ P.p / 100) (hD : 32 * (σ : ℝ) ≤ P.D)
    (hEx : ExactPar C ρ (4 * σ) (P.D / 4 / 16)) : yes C := by
  have hc : (sys C k σ αη).cuts.length = nO C := length_cuts C k
  have hN : ((sys C k σ αη).play P).N = P.N := rfl
  have hNm : P.N = 12 * P.m + 6 := rfl
  have hblk := h.blocks
  have hrows := h.rows
  have hcm : nO C ≤ P.m := by omega
  have hrow : 3 * nSig C k + 2 ≤ ((sys C k σ αη).play P).N - 1 := by rw [hN]; omega
  have hMl : (0 : ℝ) ≤ 2 ^ 12 := by positivity
  have hPath := h.pathOK
  have hE0 := PIneqs.E_nonneg hR
  have hBle := PIneqs.B_le hR
  have hB0 := PIneqs.B_nonneg hR
  have hα0 := hR.α0
  have hMf := hR.Mf0
  have hrf0 := hR.rf0
  have hp := hrp.angP_pos
  have hp1 := hrp.angP_le
  have hpe : ∀ s, I.pe α (2 ^ 12) s ≤ (44 * 2 ^ 12 * (1 + α) + Mf) * I.E := fun s =>
    PIneqs.pe_le hR hMl s
  have hpe0 : ∀ s, 0 ≤ I.pe α (2 ^ 12) s := fun s => by unfold PIneqs.pe; positivity
  have hCe : (44 * 2 ^ 12 * (1 + α) + Mf) * I.E ≤ Ce α Mf * I.E := by
    unfold Ce; nlinarith
  have hCe0 : 0 ≤ Ce α Mf := by unfold Ce; positivity
  have hEd : I.E = d.rf + d.Y0 + d.Y1 := by
    unfold PIneqs.E PIneqs.Z; rw [hrf, hY0, hY1, hN]; ring
  -- the bits
  obtain ⟨Bb, hBb⟩ := bitBon_tall (C := C) tall htall
  set bon := bonT (nB C) tall with hbon
  have hbon0 : ∀ i, 2 * nB C ≤ i → bon i = 0 := fun i hi => by
    rw [hbon]; unfold bonT; rw [dif_neg (by omega)]
  have hlen : 2 * nB C ≤ (tests C k).length := by rw [length_tests]; omega
  set U := uhat αη P.ε I.U with hU
  set Tp : ℕ → ℝ := fun j => tpos C k bon U (j - nO C) with hTp
  set A' : ℕ → ℝ := fun j => ((sys C k σ αη).γB j : ℝ) * P.ε * Tp j with hA'
  set Jr : ℕ → ℝ := fun j => J (C := C) (k := k) bon U j with hJr
  set e : ℕ → ℝ := fun j => if j < nO C then Ce α Mf * I.E + P.ε * Jr j
    else I.pe α (2 ^ 12) (GSys.ctr j) with he
  have hJ0 : ∀ j, 0 ≤ Jr j := fun j => by
    simp only [hJr, J]; exact add_nonneg (tpos_nonneg _ _ _) (tpos_nonneg _ _ _)
  have hsum : (∑ j ∈ Finset.range P.m, if nO C ≤ j then Tp j else 0) = Rsum C k bon U :=
    sum_Tp bon U hblk fun i hi => hbon0 i (by omega)
  -- the top row
  have hXr : ∀ s, s < P.N → 0 ≤ I.X s (P.N - 1) ∧ I.X s (P.N - 1) ≤ I.rf := by
    intro s hs
    have hN1 : P.N - 1 < ((sys C k σ αη).play P).N := by rw [hN]; omega
    have hun : ¬(2 ≤ P.N - 1 ∧ P.N - 1 < 3 * nSig C k + 2 ∧ (P.N - 1) % 3 ≠ 1) := by omega
    have h1 := I.wl (P.N - 1) hN1 hun
    have h2 := I.wr (P.N - 1) hN1 hun
    have h3 := I.row_mono (s := 0) (s' := s) (r := P.N - 1) (Nat.zero_le _) (by rw [hN]; omega)
      hN1
    have h4 := I.row_mono (s := s) (s' := P.N - 1) (r := P.N - 1) (by omega) (by rw [hN]; omega)
      hN1
    exact ⟨h1.trans h3, h4.trans h2⟩
  have hY0' := (PIneqs.Y_edge hR (s := 0) (r := P.N - 1) (Or.inl rfl) (by rw [hN]; omega)).1
  have hY1' := (PIneqs.Y_edge hR (s := P.N - 1) (r := P.N - 1) (Or.inr rfl)
    (by rw [hN]; omega)).1
  -- the tips
  have htip : ∀ j < P.m, nO C ≤ j → A' j - e j ≤ d.y j ∧ 0 ≤ Tp j ∧
      e j = I.pe α (2 ^ 12) (GSys.ctr j) := by
    intro j hj hcj
    have hej : e j = I.pe α (2 ^ 12) (GSys.ctr j) := by simp only [he]; rw [if_neg (by omega)]
    refine ⟨?_, tpos_nonneg _ _ _, hej⟩
    rw [hej, (hxy j hcj hj).2]
    by_cases hi : j - nO C < (tests C k).length
    · obtain ⟨T, hT⟩ : ∃ T, (tests C k)[j - nO C]? = some T :=
        ⟨_, List.getElem?_eq_getElem hi⟩
      have hl := tip_lift h ho tall (I := I) hR hPath hε hT
      rw [show nO C + (j - nO C) = j by omega] at hl
      have hγ : (sys C k σ αη).γB j = T.γ := by
        unfold GSys.γB
        rw [hc, if_neg (by omega)]
        show (match (tests C k)[j - nO C]? with | some T => T.γ | none => 1) = T.γ
        rw [hT]
      have hTpj : Tp j = max 0 (tv T (bonT ((sys C k σ αη).play P).nB tall (j - nO C)) U) := by
        simp only [hTp, tpos]
        rw [List.getD_eq_getElem?_getD, hT, Option.getD_some]
        rfl
      simp only [hA']
      rw [hγ, hTpj]
      linarith
    · have hTpj : Tp j = 0 := by
        simp only [hTp, tpos]
        rw [List.getD_eq_default _ _ (by omega)]
        unfold tv gt0
        simp [hbon0 (j - nO C) (by omega)]
      simp only [hA']
      rw [hTpj, mul_zero, zero_sub]
      have hcj' : GSys.ctr j < ((sys C k σ αη).play P).N := by
        rw [hN]; unfold GSys.ctr; omega
      have hV := PIneqs.top_Y hR hPath hcj'
      have hfl := PathVal.fl_le_Vp (L := (sys C k σ αη).play P) (nS := nSig C k) (U := I.U)
        (fl := fun s => (((sys C k σ αη).play P).pfl tall s : ℝ)) (P.N - 1) (GSys.ctr j)
      have hz : (((sys C k σ αη).play P).pfl tall (GSys.ctr j) : ℝ) = 0 := by
        have hpb : ((sys C k σ αη).play P).pbon tall (GSys.ctr j) = 0 :=
          Sys.pbon_none tall fun b e => by rw [sc_eq]; unfold GSys.ctr; omega
        have hfj : (sys C k σ αη).flo P.F (GSys.ctr j) = 0 :=
          flo_unused (j := j) (by omega) (by unfold GSys.ctr; omega)
            (by unfold GSys.ctr; omega)
        have : (((sys C k σ αη).play P).pfl tall (GSys.ctr j) : ℝ) =
            P.ε * ((sys C k σ αη).flo P.F (GSys.ctr j) : ℝ) +
              ((sys C k σ αη).play P).pbon tall (GSys.ctr j) := by
          simp only [PLay.pfl, GSys.play]; push_cast; ring
        rw [this, hpb, hfj]; simp
      rw [hz] at hfl
      rw [hN] at hV
      linarith
  -- the cuts
  have hsl := h.cutSlopes
  have hnc := h.nO_le_nC
  have hcut : ∀ j < nO C,
      (let xs := -(8 * P.ε * U (hX C k j k)) * cos (θr (sys C k σ αη) P j)
       let ys := -(8 * P.ε * U (hX C k j k)) * sin (θr (sys C k σ αη) P j)
       ys + (cfL (nC C k) j (cutT σ j) : ℝ) * xs - e j ≤
          d.yL j + (cfL (nC C k) j (cutT σ j) : ℝ) * d.xL j ∧
        ys - (cgL (nC C k) j (cutT σ j) : ℝ) * xs - e j ≤
          d.yL j - (cgL (nC C k) j (cutT σ j) : ℝ) * d.xL j) ∧
      (let xs := 8 * P.ε * U (hY C k j k) * cos (θr (sys C k σ αη) P (j + 1))
       let ys := 8 * P.ε * U (hY C k j k) * sin (θr (sys C k σ αη) P (j + 1))
       ys + (cgR (nC C k) j (cutT σ (j + 1)) : ℝ) * xs - e j ≤
          d.yR j + (cgR (nC C k) j (cutT σ (j + 1)) : ℝ) * d.xR j ∧
        ys - (cfR (nC C k) j (cutT σ (j + 1)) : ℝ) * xs - e j ≤
          d.yR j - (cfR (nC C k) j (cutT σ (j + 1)) : ℝ) * d.xR j) := by
    intro j hj
    have hej : e j = Ce α Mf * I.E + P.ε * Jr j := by simp only [he]; rw [if_pos hj]
    have hpn : j < nC C k := lt_of_lt_of_le hj hnc
    obtain ⟨s1, s2, s3, s4⟩ := cut_supp h hrp tall (I := I) hR hPath hε hj
    obtain ⟨l1, l2⟩ := hcL j hj
    obtain ⟨r1, r2⟩ := hcR j hj
    have hjl := join_le (C := C) (k := k) bon U (fun i hi => hbon0 i (by unfold jBase at hi; omega)) hj
    have hεJ := mul_le_mul_of_nonneg_left hjl hε.le
    have sfL := hsl.fL j hpn
    have sgL := hsl.gL j hpn
    have sgR := hsl.gR j hpn
    have sfR := hsl.fR j hpn
    have b1 : ∀ f : ℚ, f ≤ 7 / 20 → 0 ≤ f → (f : ℝ) * (2 * I.B α) ≤ 7 / 10 * (1 + α) * I.E :=
      fun f hf hf0 => slope_travel hf hf0 hB0 hBle
    have e1 := b1 _ sfL.2 (by linarith [sfL.1])
    have e2 := b1 (cgL (nC C k) j (cutT σ j)) (by linarith [sgL.2]) (by linarith [sgL.1])
    have e3 := b1 (cgR (nC C k) j (cutT σ (j + 1))) (by linarith [sgR.2]) (by linarith [sgR.1])
    have e4 := b1 _ sfR.2 (by linarith [sfR.1])
    have p1 := hpe (GSys.ctr j - 1)
    have p2 := hpe (GSys.ctr j)
    have p3 := hpe (GSys.ctr j + 1)
    have p4 := hpe (GSys.ctr j + 2)
    have hCe' : Ce α Mf * I.E = (44 * 2 ^ 12 * (1 + α) + Mf) * I.E + 7 / 10 * (1 + α) * I.E := by
      unfold Ce; ring
    have hεJ0 : 0 ≤ P.ε * Jr j := mul_nonneg hε.le (hJ0 j)
    simp only [hU] at s1 s2 s3 s4 hεJ ⊢
    rw [hej]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  -- the roof hypotheses
  have hRoof : ∀ φ : ℕ → ℝ, (∀ j < (sys C k σ αη).cuts.length,
      θr (sys C k σ αη) P (j + 1) ≤ φ j ∧ φ j ≤ θr (sys C k σ αη) P j) →
      d.RoofHyp κF (θa P) (θR1 P) (θb P) (θr (sys C k σ αη) P) φ (sys C k σ αη).cuts.length P.m
        (12 / 5) P.ε (9 / 100) A' e (fun j => U (hX C k j k)) (fun j => U (hY C k j k))
        (fun j => (cfL (nC C k) j (cutT σ j) : ℝ)) (fun j => (cgL (nC C k) j (cutT σ j) : ℝ))
        (fun j => (cgR (nC C k) j (cutT σ (j + 1)) : ℝ))
        (fun j => (cfR (nC C k) j (cutT σ (j + 1)) : ℝ)) := by
    intro φ hφ
    have hθ : ∀ j ≤ P.m, |θr (sys C k σ αη) P j| ≤ 9 / 100 / 2 := fun j hj => by
      have := hrp.abs_θr_le hj; linarith
    refine
      { ord := hrp.chainOrd hφ
        ncb := hrp.cuts
        g₀4 := by norm_num
        sθ := hθ
        sφ := fun j hj => ?_
        sa := by have := hrp.abs_θa_le; linarith
        sR1 := by have := hrp.abs_θR1_le; linarith
        sb := by have := hrp.abs_θb_le; linarith
        rf0 := by rw [hrf]; exact hrf0
        X0 := by rw [hX0, hrf]; exact hXr 0 (by omega)
        X1 := by rw [hX1, hrf]; exact hXr (P.N - 1) (by omega)
        Y0 := by rw [hY0]; exact hY0'
        Y1 := by rw [hY1]; exact hY1'
        m0 := by norm_num
        yRF := hyRF
        blk := fun j hj hcj => ?_
        cut := fun j hj => ?_ }
    · obtain ⟨a1, a2⟩ := hφ j hj
      have b1 := hθ j (by omega)
      have b2 := hθ (j + 1) (by omega)
      rw [abs_le] at b1 b2 ⊢
      constructor <;> linarith
    · rw [hc] at hcj
      obtain ⟨t1, t2, t3⟩ := htip j hj hcj
      obtain ⟨x1, x2⟩ := hxy j hcj hj
      have hγ := hrp.γ1 j
      have hγ' : (1 : ℝ) ≤ (sys C k σ αη).γB j := by exact_mod_cast hγ
      refine ⟨?_, ?_, t1, ?_, ?_⟩
      · rw [x1]; exact (hXr _ (by unfold GSys.ctr; omega)).1
      · rw [x1, hrf]; exact (hXr _ (by unfold GSys.ctr; omega)).2
      · simp only [hA']; positivity
      · rw [t3]; exact hpe0 _
    · rw [hc] at hj
      have hej : e j = Ce α Mf * I.E + P.ε * Jr j := by simp only [he]; rw [if_pos hj]
      have hpn : j < nC C k := lt_of_lt_of_le hj hnc
      have sfL := hsl.fL j hpn
      have sgL := hsl.gL j hpn
      have sgR := hsl.gR j hpn
      have sfR := hsl.fR j hpn
      have c9 : ∀ f : ℚ, 9 / 100 ≤ f → (9 / 100 : ℝ) ≤ f := fun f hf => by
        have : ((9 / 100 : ℚ) : ℝ) ≤ ((f : ℚ) : ℝ) := Rat.cast_le.2 hf
        simpa using this
      refine ⟨?_, c9 _ (by linarith [sfL.1]), c9 _ sgL.1, c9 _ sgR.1, c9 _ (by linarith [sfR.1]),
        (hcut j hj).1, (hcut j hj).2⟩
      rw [hej]
      have := hJ0 j
      positivity
  -- the accounting against the budget, for every split direction
  have hacc : ∀ φ : ℕ → ℝ, (∀ p < nO C, φ p ∈ Set.Icc (θr (sys C k σ αη) P (p + 1))
      (θr (sys C k σ αη) P p)) →
      P.D / 4 / 2 * Rsum C k bon U + 8 * ∑ p ∈ Finset.range (nO C),
        (U (hX C k p k) * (cos (φ p - θr (sys C k σ αη) P p) - 1) +
          U (hY C k p k) * (cos (φ p - θr (sys C k σ αη) P (p + 1)) - 1)) ≤
        8 * (ρ * C.2.2) := by
    intro φ hφ
    have hφ' : ∀ j < (sys C k σ αη).cuts.length,
        θr (sys C k σ αη) P (j + 1) ≤ φ j ∧ φ j ≤ θr (sys C k σ αη) P j := fun j hj => by
      rw [hc] at hj; exact hφ j hj
    have hRH := hRoof φ hφ'
    have hW' := hW φ hφ'
    rw [twtI_add, d.twtI_vec (12 / 5) _ _ _ _ _ _ _ _ hRH.ord, GSys.P0q_cast] at hW'
    have hrb := d.roof_bd hRH
    have hBud := hrp.budHyp_mk (ε := (P.ε : ℝ)) (Ce := Ce α Mf) (rf := d.rf) (Y0 := d.Y0)
      (Y1 := d.Y1) (A := A') (e := e) (Tp := Tp) (J := Jr) hε (by rw [hrf]; exact hrf0)
      (by rw [hY0]; exact hY0') (by rw [hY1]; exact hY1') hCe0 hturn hD
      (fun j hj hcj => by
        rw [hc] at hcj
        obtain ⟨-, t2, t3⟩ := htip j hj hcj
        refine ⟨t2, rfl, ?_⟩
        rw [t3, ← hEd]
        exact (hpe _).trans hCe)
      (fun j hj => by
        rw [hc] at hj
        have hej : e j = Ce α Mf * I.E + P.ε * Jr j := by simp only [he]; rw [if_pos hj]
        refine ⟨hJ0 j, ?_⟩
        rw [hej, hEd])
      (by
        rw [hc, hsum]
        exact sumJ_le (C := C) (k := k) bon U)
    have hσc : 0 ≤ (2 * cos (θb P) - 2 * (12 / 5) * (sin (θa P) + sin (θb P))) * d.σ := by
      have := hrp.frame_σ
      exact mul_nonneg (by linarith) hσ
    have hbf := bf_nonneg hrp.frame_bf hrp.frame_sin_nonneg hxB hyB
    have hab := acct_budget (φ := φ) (u := fun j => U (hX C k j k)) (v := fun j => U (hY C k j k))
      (P₀ := ((sys C k σ αη).P0q P w xb hb hr : ℝ)) (ρG := ρ * C.2.2)
      (Wq := ((sys C k σ αη).P0q P w xb hb hr : ℝ) + 8 * P.ε * (ρ * C.2.2)) hBud hσc hbf
      (by unfold Dsp.roofLow; linarith) le_rfl
    have h2 : (∑ j ∈ Finset.range P.m, if (sys C k σ αη).cuts.length ≤ j then Tp j else 0) =
        Rsum C k bon U := by rw [hc]; exact hsum
    rw [h2, hc] at hab
    exact hab
  exact exact_of_acct h.hC hσc hBb hbon0 hρ hEx
    (α := θr (sys C k σ αη) P) (β := fun p => θr (sys C k σ αη) P (p + 1))
    (fun p hp => hrp.cos_θr_cut (by rw [hc]; exact hp))
    (fun p hp => by
      have := hrp.θr_cut_bounds (j := p) (by rw [hc]; exact hp)
      exact ⟨by linarith, this.2⟩)
    hacc

end Sys

end

end Hull.Per
