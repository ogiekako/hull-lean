import Per.SoundD
import Per.PContF

/-!
# Soundness of the perimeter reduction: from a placement of the output to the contact data

Helpers for the geometric half of the soundness proof:

* `bot_small`: after the lock, the bottom filler is translated by at most `7 N s` in each
  coordinate (its template shrunk by `s` and translated stays in the bottom pocket);
* `hSet_pieceV_pc`: the output pieces of the upper pocket as sets are `oset`;
* `close_pieceV_pc`: each template piece is close to its output piece;
* `sysAnc`: the anchor map of the core layout;
* `RigPar`, `LockPar`: the numeric hypotheses of the rigidity (`exists_pplace`) and of the frame
  lock (`lock`), bundled.

`yes_of_out`: a placement of the output of `outIn` within the budget `Bq` gives a yes of the core
instance. The steps: the frame lock (`lock`); the rigidity, which turns the placement into a
`PPlace` with the plugs relabelled bit by bit (`exists_pplace_lock`); the contact inequalities
(`ineqsAdj` with the lift `Δ = q - (12/5) σ`); the reading hypotheses (`ReadOK`); the contacts of
the fillers and of the cut triangles (Per/PContF.lean); and the numeric half `yes_of_ineqs`
(Per/SoundA.lean). The chain bound is the hypothesis `hchain` (proved by `chain_W`,
Per/SoundW.lean, and discharged in Per/Sound.lean).
-/

namespace Hull.Per

open Hull.Cham Hull.Core Hull.Core.Expand Real ConnLean Schoenflies

noncomputable section

/-- **The bottom filler barely moves**: if the bottom pocket shrunk by `s` towards a point `c` of
it and translated by `v` stays in the pocket, then `|v i| ≤ 7 N s`. -/
theorem bot_small {w N s : ℝ} {c v : P} (hc : c ∈ HSet (pkBot w N)) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hsub : HSet (((pkBot w N).shrink c s).shift v) ⊆ HSet (pkBot w N)) : ∀ i, |v i| ≤ 7 * N * s := by
  have himg : ∀ x ∈ HSet (pkBot w N), c + (1 - s) • (x - c) + v ∈ HSet (pkBot w N) := by
    intro x hx
    apply hsub
    rw [hSet_shift, hSet_shrink hs1]
    show c + (1 - s) • (x - c) + v - v ∈ (fun x => c + (1 - s) • (x - c)) '' HSet (pkBot w N)
    rw [add_sub_cancel_right]
    exact ⟨x, hx, rfl⟩
  obtain ⟨c0, c1, c2⟩ := mem_pkBot.1 hc
  have hA : (![0, N - 10 * w] : P) ∈ HSet (pkBot w N) := by
    rw [mem_pkBot]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨le_rfl, le_rfl, by linarith⟩
  have hN : 0 ≤ N := by linarith
  have hB : (![17 * N / 12, N - 10 * w] : P) ∈ HSet (pkBot w N) := by
    rw [mem_pkBot]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨by positivity, le_rfl, by linarith⟩
  obtain ⟨a0, a1, -⟩ := mem_pkBot.1 (himg _ hA)
  obtain ⟨-, -, b2⟩ := mem_pkBot.1 (himg _ hB)
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] at a0 a1 b2
  have k0 : 0 ≤ s * c 0 := mul_nonneg hs0 c0
  have k1 : 0 ≤ s * (c 1 - (N - 10 * w)) := mul_nonneg hs0 (by linarith)
  have k2 : s * c 0 ≤ s * (17 * N / 12) := mul_le_mul_of_nonneg_left (by linarith) hs0
  have k3 : s * (c 1 - (N - 10 * w)) ≤ s * (17 * N / 5) := mul_le_mul_of_nonneg_left (by linarith) hs0
  have k4 : s * (22 * N - 50 * w - 12 * c 0 - 5 * c 1) ≤ s * (17 * N) :=
    mul_le_mul_of_nonneg_left (by linarith) hs0
  have k5 : 0 ≤ N * s := mul_nonneg hN hs0
  intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> rw [abs_le] <;> constructor <;> nlinarith

namespace PLay

variable {L : PLay} (hP : L.POK) (tall : Fin L.nB → Fin 2 → Bool) (hr : ℚ) (hr0 : 0 < hr) (w : ℚ)
  (hw : 17 * (L.N : ℚ) < 12 * w) (xb hb : ℚ) (hx0 : 0 < xb) (hx1 : xb < 17 * (L.N : ℚ) / 12)
  (hb0 : 0 < hb) (hg : ∀ s r, s < L.N → r < L.N → (L.ocell true s r).Good)

/-- The output pieces of the upper pocket, as sets, are `oset`. -/
theorem hSet_pieceV_pc (k : PPc L.pt) :
    HSet (L.pieceV hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg (.pc k)).rows = L.oset hP tall hr hr0 k := by
  rw [VL.hSet]
  cases k with
  | cell k =>
    show ((L.ocell true (k 0) (k 1)).toVL (hg _ _ (k 0).isLt (k 1).isLt)).set =
      HSet (L.ocell true (k 0) (k 1)).natRows
    rw [PCellG.hSet_toVL]
  | _ => rfl

/-- Each template piece is close to its output piece, with margin `p + fm`. -/
theorem close_pieceV_pc {η ρ M gm δ wm κ fm : ℚ} (h : L.OK η ρ M gm δ wm κ) (ho : L.OutOK wm fm)
    (k : PPc L.pt) {δc : ℝ} (hδ : ((L.p + fm : ℚ) : ℝ) ≤ δc) :
    Close (L.pt.L0 k) (L.pieceV hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg (.pc k)).rows δc := by
  have hδ0 : (0 : ℝ) ≤ δc := by
    have h1 := PLay.fm0 ho
    have h2 : (0 : ℚ) ≤ L.p + fm := by
      have := ho.p0; linarith
    exact (by exact_mod_cast h2 : (0 : ℝ) ≤ ((L.p + fm : ℚ) : ℝ)).trans hδ
  cases k with
  | cell k =>
    have hc := (close_cell h ho (k 0).isLt (k 1).isLt).mono hδ
    intro y hy
    have := hc hy
    show y ∈ HSet ((L.ocell true (k 0) (k 1)).toVL (hg _ _ (k 0).isLt (k 1).isLt)).rows
    rw [VL.hSet, ← PCellG.hSet_toVL]; exact this
  | _ => exact close_outV_of_nonneg hP tall hr hr0 rfl hδ0

end PLay

/-- The numeric hypotheses of `pocket_rigid` and of the bounds of `exists_pplace` for a shrink
`s ≤ τ ^ 2` and a margin `r`, with the bound `δt` of the translations of the placement. -/
structure RigPar (pt : PT) (β gm δ M wm κ Vs τ s r δt : ℝ) : Prop where
  τ0 : 0 < τ
  τ2 : τ ≤ 1 / 2
  sτ : s ≤ τ ^ 2
  τc : τ * pt.Kc M δ ≤ wm / 2
  τj : τ * pt.Kc (M ^ 2 + 12 * M + 5) δ ≤ wm / 2
  τH : τ * pt.KH M ≤ 1 / 16
  hEb : pt.Eb M δ τ Vs ≤ κ / 4
  hρ : τ * pt.Kj M δ ≤ 1 / 10
  τM : τ * M ≤ 1 / 10
  cl : 12 * pt.Eb M δ τ Vs + 4 * pt.N * τ ^ 2 ≤ 1 / 10
  τP : τ * pt.Kc (M ^ 2 + 12 * M + 5) δ * M < pt.pl
  rr : 4 * (τ * M * (pt.Kc (M ^ 2 + 12 * M + 5) δ + 1)) < r
  δf : τ * pt.Kf M ≤ δt
  δn : 12 * pt.Eb M δ τ Vs + τ * pt.Kn M δ ≤ δt
  δp : 12 * pt.Eb M δ τ Vs + 4 * pt.N * τ ^ 2 + τ * M * (pt.Kc (M ^ 2 + 12 * M + 5) δ + 1) + s * pt.N ≤
    δt

/-- The numeric hypotheses of the frame lock `lock` (Per/Lock.lean) for the budget slack `η`. -/
structure LockPar (w N η D ξ ε ρ r s δc : ℝ) : Prop where
  N0 : 0 < N
  w7 : 7 * N ≤ w
  η0 : 0 ≤ η
  r0 : 0 < r
  s0 : 0 ≤ s
  s1 : s < 1 / 2
  hD : 24 * w + η ≤ D
  hξ : 16 * D * η ≤ ξ ^ 2
  ξ0 : 0 ≤ ξ
  hε : w * η + η ^ 2 / 4 ≤ ε ^ 2
  ε0 : 0 ≤ ε
  εw : 5 * ε ≤ 12 * w
  hρ : 4 * (η / 2 + ε + ξ) < ρ
  ρδ : ρ + δc ≤ s * r

namespace Sys

variable {C : Instance} {k : ℕ} {σ αη : ℚ} {Pa : LPar}

/-- The anchors of the core layout: anchor `a` at row `3 a + 3`. -/
def sysAnc (C : Instance) (k : ℕ) (σ αη : ℚ) (Pa : LPar) :
    AncMap ((sys C k σ αη).play Pa) (nSig C k) where
  idx a h := ⟨a, h⟩
  row _ _ := rfl

set_option maxHeartbeats 4000000 in
/-- **Soundness of the perimeter reduction** (up to the chain bound `hchain`, Per/SoundW.lean):
if the output of the core layout is a yes-instance, so is the core instance. -/
theorem yes_of_out (h : SysPar C k σ αη Pa) (hrp : RoofPar (sys C k σ αη) Pa) (hop : OutPar Pa)
    (hσc : ∀ o ∈ C.2.1, o.2.2 = σ) (hε : (0 : ℝ) < Pa.ε)
    (hP : ((sys C k σ αη).play Pa).POK)
    (tall : Fin ((sys C k σ αη).play Pa).nB → Fin 2 → Bool) (htall : ∀ b, tall b 1 = !tall b 0)
    (hr : ℚ) (hr0 : 0 < hr) (w : ℚ) (hw : 17 * (((sys C k σ αη).play Pa).N : ℚ) < 12 * w)
    (xb hb : ℚ) (hx0 : 0 < xb) (hx1 : xb < 17 * (((sys C k σ αη).play Pa).N : ℚ) / 12)
    (hb0 : 0 < hb)
    (hg : ∀ s r, s < ((sys C k σ αη).play Pa).N → r < ((sys C k σ αη).play Pa).N →
      (((sys C k σ αη).play Pa).ocell true s r).Good)
    {n : ℕ} (e : Fin n ≃ LPc ((sys C k σ αη).play Pa).pt) (hn : 1 ≤ n) (Bq : ℚ)
    {ρ : ℝ} (hρ : ρ = (1 / 2) ^ k)
    (hBq : (Bq : ℝ) ≤ ((sys C k σ αη).P0q Pa w xb hb hr : ℝ) + 8 * Pa.ε * (ρ * C.2.2))
    (hchain : ∀ {f₁ f₂ : P} {t : PPc ((sys C k σ αη).play Pa).pt → P} {tB : P},
      Budget (placed (w : ℝ) (((sys C k σ αη).play Pa).N : ℝ)
        (fun j => (((sys C k σ αη).play Pa).pieceV hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg
          (.pc j)).rows)
        (((sys C k σ αη).play Pa).lowBV hP w xb hb hx0 hx1 hb0).rows f₁ f₂ t tB) Bq →
      ∀ {f : P} {sg q : ℝ}, ((f = f₁ ∧ f₂ = f + ![(w : ℝ) + sg, q]) ∨
        (f = f₂ ∧ f₁ = f + ![(w : ℝ) + sg, q])) →
      ∀ {T : PPc ((sys C k σ αη).play Pa).pt → P}, (∀ j, (∀ b e, j ≠ .plug b e) → T j = t j - f) →
      ∀ φ : ℕ → ℝ, (∀ j < (sys C k σ αη).cuts.length,
        θr (sys C k σ αη) Pa (j + 1) ≤ φ j ∧ φ j ≤ θr (sys C k σ αη) Pa j) →
      twtI (chainW κF (θa Pa) (θR1 Pa) (θb Pa) (θr (sys C k σ αη) Pa) φ
          (sys C k σ αη).cuts.length Pa.m)
        ((sys C k σ αη).ζ0 Pa w xb hb hr +
          (((sys C k σ αη).play Pa).dspOf sg q (tB - f) T).vec (12 / 5)) ≤ Bq)
    -- the frame lock
    {c : PPc ((sys C k σ αη).play Pa).pt → P} {cB : P} {ηl Dl ξ εl ρl r s δc : ℝ}
    (hηl : ηl = Bq - perK w Pa.N - 2 * w)
    (hL : LockPar w Pa.N ηl Dl ξ εl ρl r s δc)
    (hnz : ∀ j, ∀ q ∈ ((sys C k σ αη).play Pa).pt.L0 j, q.1 ≠ 0)
    (hm : ∀ j, Margin (((sys C k σ αη).play Pa).pt.L0 j) (c j) r)
    (hmB : Margin (pkBot w Pa.N) cB r)
    (hδc : ((((sys C k σ αη).play Pa).p + Pa.ε * (1024 * (Pa.F + 2)) : ℚ) : ℝ) ≤ δc)
    (hvol : ∀ j, ENNReal.ofReal (3 * s) * MeasureTheory.volume (HSet (pkBot w Pa.N)) <
      ENNReal.ofReal ((1 - s) ^ 2) *
        MeasureTheory.volume (HSet (((sys C k σ αη).play Pa).pt.L0 j)))
    -- the rigidity
    {τ δt : ℝ}
    (hR : RigPar ((sys C k σ αη).play Pa).pt
      (((sys C k σ αη).play Pa).grid.β (Pa.N * Pa.η) Pa.ρl (2 ^ 14)) (9 / 100 : ℚ)
      (δL C k αη Pa) (2 ^ 14 : ℚ) Pa.ρl ((2 * Pa.η : ℚ) : ℝ) ((sys C k σ αη).play Pa).Vs τ s r δt)
    -- the contacts
    (hsA : 2400 * δt < δL C k αη Pa) (hsJ : 120 * δt < Pa.ρl)
    (hsP : 8 * (2 ^ 14 : ℝ) * δt < Pa.pl) (hs1 : 120 * δt < 1)
    (hση : ηl / 2 ≤ δt) (hqε : εl ≤ δt) (hsB : 7 * Pa.N * s ≤ δt)
    -- the accounting
    (hturn : (Pa.m : ℝ) * (4 * σ + Pa.D) * (Ce (Pa.δa * (1 + 2 * nSig C k)) 4 + 1) ≤ Pa.p / 100)
    (hD : 32 * (σ : ℝ) ≤ Pa.D) (hEx : ExactPar C ρ (4 * σ) (Pa.D / 4 / 16))
    (hyes : Yes .translation .perimeter
      (((sys C k σ αη).play Pa).outIn hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg e hn Bq)) :
    yes C := by
  obtain ⟨f₁, f₂, t, tB, hdisj, hbud⟩ := PLay.yes_lock hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg e hn Bq hyes
  have hok := h.ok
  have hoo := h.outOK hop hrp
  have hNN : (((sys C k σ αη).play Pa).N : ℝ) = Pa.N := rfl
  have hbud' : Budget (placed (w : ℝ) (((sys C k σ αη).play Pa).N : ℝ)
      (fun j => (((sys C k σ αη).play Pa).pieceV hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg
        (.pc j)).rows)
      (((sys C k σ αη).play Pa).lowBV hP w xb hb hx0 hx1 hb0).rows f₁ f₂ t tB)
      (perK w (((sys C k σ αη).play Pa).N : ℝ) + 2 * w + ηl) := by
    have e : perK w (Pa.N : ℝ) + 2 * w + ηl = Bq := by rw [hηl]; ring
    show Budget _ (perK w (Pa.N : ℝ) + 2 * w + ηl)
    rw [e]; exact hbud
  have hδc0 : 0 ≤ δc := by
    have h1 := PLay.fm0 hoo
    have h2 : (0 : ℚ) ≤ ((sys C k σ αη).play Pa).p + Pa.ε * (1024 * (Pa.F + 2)) := by
      have := hoo.p0; linarith
    exact (by exact_mod_cast h2 : (0 : ℝ) ≤ _).trans hδc
  obtain ⟨f, sg, q, hf, hsg0, hsg1, hq2, -, hCfg, hBot⟩ :=
    lock hL.N0 hL.w7 rfl hL.η0 hdisj hbud' hnz hm
      (fun j => PLay.close_pieceV_pc hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg hok hoo j hδc) hmB
      ((PLay.close_lowBV hP w xb hb hx0 hx1 hb0).mono hδc0) hL.r0 hL.s0 hL.s1 hL.hD hL.hξ hL.ξ0
      hL.hε hL.ε0 hL.εw hL.hρ hL.ρδ hvol
  have hff : f = f₁ ∨ f = f₂ := hf.imp (fun h => h.1) (fun h => h.1)
  obtain ⟨σp, Q, hQ1, -⟩ := PLay.exists_pplace_lock hP tall hr hr0
    (fun j => PLay.hSet_pieceV_pc hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg j) hdisj hff hCfg
    hok.good hok.plugOK hR.τ0 hR.τ2 hR.sτ hR.τc hR.τj hR.τH hR.hEb hR.hρ hR.τM hR.cl hR.τP hR.rr
    hR.δf hR.δn hR.δp
  -- the disjointness relative to the left frame
  set V := ((sys C k σ αη).play Pa).pieceV hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg with hV
  let tt : LPc ((sys C k σ αη).play Pa).pt → P := fun a => match a with
    | .fr1 => f₁
    | .fr2 => f₂
    | .pc j => t j
    | .bot => tB
  have hdisj' : ∀ a b, a ≠ b →
      Disjoint (interior (Shift (V a).set (tt a - f))) (interior (Shift (V b).set (tt b - f))) := by
    intro a b hab
    have := hdisj a b hab
    rw [show f₁ = tt .fr1 from rfl, show f₂ = tt .fr2 from rfl, show t = fun j => tt (.pc j) from rfl,
      show tB = tt .bot from rfl, PLay.hSet_placed, PLay.hSet_placed] at this
    exact disjoint_shift_sub this f
  have hK : (V .fr1).set = HSet (frameK (w : ℝ) (Pa.N : ℝ)) :=
    (PLay.hSet_frameV hP w hw).symm
  have hK2 : (V .fr2).set = HSet (frameK (w : ℝ) (Pa.N : ℝ)) :=
    (PLay.hSet_frameV hP w hw).symm
  have hLeft : ∀ a, a ≠ .fr1 → a ≠ .fr2 →
      Disjoint (interior (HSet (frameK (w : ℝ) (Pa.N : ℝ)))) (interior (Shift (V a).set (tt a - f))) := by
    intro a h1 h2
    rcases hf with ⟨e1, -⟩ | ⟨e2, -⟩
    · have := hdisj' .fr1 a (Ne.symm h1)
      rwa [hK, show tt .fr1 - f = 0 by show f₁ - f = 0; rw [e1, sub_self], shift_zero] at this
    · have := hdisj' .fr2 a (Ne.symm h2)
      rwa [hK2, show tt .fr2 - f = 0 by show f₂ - f = 0; rw [e2, sub_self], shift_zero] at this
  have hRight : ∀ a, a ≠ .fr1 → a ≠ .fr2 →
      Disjoint (interior (Shift (HSet (frameK (w : ℝ) (Pa.N : ℝ))) ![(w : ℝ) + sg, q]))
        (interior (Shift (V a).set (tt a - f))) := by
    intro a h1 h2
    rcases hf with ⟨-, e2⟩ | ⟨-, e1⟩
    · have := hdisj' .fr2 a (Ne.symm h2)
      rwa [hK2, show tt .fr2 - f = ![(w : ℝ) + sg, q] by show f₂ - f = _; rw [e2]; abel] at this
    · have := hdisj' .fr1 a (Ne.symm h1)
      rwa [hK, show tt .fr1 - f = ![(w : ℝ) + sg, q] by show f₁ - f = _; rw [e1]; abel] at this
  -- the smallness of the frame and of the bottom filler
  have hsgd : |sg| ≤ δt := by rw [abs_of_nonneg hsg0]; linarith
  have hqd : |q| ≤ δt := by
    have h1 := sq_le_sq.1 (hq2.trans hL.hε)
    rw [abs_of_nonneg hL.ε0] at h1
    linarith
  have hcB : cB ∈ HSet (pkBot (w : ℝ) (Pa.N : ℝ)) := fun q hq => by
    have := hmB q hq
    have := mul_nonneg hL.r0.le (wt_nonneg q.1)
    linarith
  have hBs := bot_small hcB hL.s0 (by linarith [hL.s1]) hBot
  have hBd : ∀ i, |(tB - f) i| ≤ δt := fun i => (hBs i).trans hsB
  have hw7 : 7 * (((sys C k σ αη).play Pa).N : ℝ) ≤ (w : ℝ) := hL.w7
  -- the lower filler
  have hTf : ∀ j, (∀ b e, j ≠ .plug b e) → tt (.pc j) - f = Q.T j := fun j hj => (hQ1 j hj).symm
  have hLow : 0 ≤ Q.T .fLow 0 ∧ (q - 12 / 5 * sg) + 12 / 5 * Q.T .fLow 0 ≤ Q.T .fLow 1 := by
    have h1 := PContF.fLow_wall hP hw7 (Q.small .fLow) hs1 (Q.frame .fLow)
    have hd := hRight (.pc .fLow) nofun nofun
    rw [hTf .fLow nofun] at hd
    have h2 := PContF.fLow_cut hP hw7 (Q.small .fLow) hsgd hqd hs1 hd
    exact ⟨h1, by linarith⟩
  have hfs : ∀ b e, ((sys C k σ αη).play Pa).flo (((sys C k σ αη).play Pa).sc b e) +
      ((sys C k σ αη).play Pa).sh b e ≤ 0 := fun b e => (flo_slot b e).le
  have hMf : ∀ b, ((((sys C k σ αη).play Pa).sg b : ℚ) : ℝ) ≤ 4 := fun b => by
    have hb : (b : ℕ) < nB C := b.isLt
    have : (((sys C k σ αη).play Pa).sg b : ℚ) ≤ 4 := by
      show 3 + (b : ℚ) / (nB C + 1) ≤ 4
      have : (b : ℚ) / (nB C + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (b : ℚ) < nB C := by exact_mod_cast hb
        linarith
      linarith
    exact_mod_cast this
  have hpair : ∀ r, r < ((sys C k σ αη).play Pa).N →
      ¬(2 ≤ r ∧ r < 3 * nSig C k + 2 ∧ r % 3 ≠ 1) → ((sys C k σ αη).play Pa).paired r = false :=
    fun r _ hr => decide_eq_false hr
  have hsP' : 8 * ((2 ^ 14 : ℚ) : ℝ) * δt < ((sys C k σ αη).play Pa).pl := by
    push_cast; exact hsP
  set I := Q.ineqsAdj hok hoo hw7 hsA hsJ hsP' (sysAnc C k σ αη Pa) hMf (q - 12 / 5 * sg) hLow hfs
    hpair with hI
  -- the reading hypotheses
  have hrows := h.rows
  have hblk := h.blocks
  have hlen : 2 * nB C ≤ (tests C k).length := by rw [length_tests]; omega
  have hNm : Pa.N = 12 * Pa.m + 6 := rfl
  have hslot : ∀ s, (∀ b e, ((sys C k σ αη).play Pa).sc b e ≠ s) →
      (((sys C k σ αη).play Pa).oSlot s).isSome = false := fun s hs => by
    rcases hsl : ((sys C k σ αη).play Pa).oSlot s with _ | be
    · rfl
    · exact absurd (PLay.oSlot_spec hsl) (hs be.1 be.2)
  have hsc0 : ∀ (b : Fin ((sys C k σ αη).play Pa).nB) (e : Fin 2),
      ((sys C k σ αη).play Pa).sc b e ≠ 0 := fun b e => by rw [sc_eq]; omega
  have hscN : ∀ (b : Fin ((sys C k σ αη).play Pa).nB) (e : Fin 2),
      ((sys C k σ αη).play Pa).sc b e ≠ Pa.N - 1 := fun b e => by
    have hb : (b : ℕ) < nB C := b.isLt
    have he := e.isLt
    rw [sc_eq]; omega
  have hpfl : ∀ s, (∀ (b : Fin ((sys C k σ αη).play Pa).nB) (e : Fin 2),
      ((sys C k σ αη).play Pa).sc b e ≠ s) →
      (((sys C k σ αη).play Pa).pfl (((sys C k σ αη).play Pa).rtall tall σp) s : ℝ) =
        Pa.ε * ((sys C k σ αη).flo Pa.F s : ℝ) := fun s hs => by
    have hpb := Sys.pbon_none (P := Pa) (((sys C k σ αη).play Pa).rtall tall σp) hs
    have : (((sys C k σ αη).play Pa).pfl (((sys C k σ αη).play Pa).rtall tall σp) s : ℝ) =
        Pa.ε * ((sys C k σ αη).flo Pa.F s : ℝ) +
          ((sys C k σ αη).play Pa).pbon (((sys C k σ αη).play Pa).rtall tall σp) s := by
      simp only [PLay.pfl, GSys.play]; push_cast; ring
    rw [this, hpb]; simp
  have hδa := h.δa0
  have hRd : I.ReadOK (Pa.δa * (1 + 2 * nSig C k)) :=
    { N2 := by show 2 ≤ Pa.N; omega
      rows := by show 3 * nSig C k + 2 ≤ Pa.N; omega
      fl0 := by
        show (((sys C k σ αη).play Pa).pfl _ 0 : ℝ) = 0
        rw [hpfl 0 hsc0]
        unfold GSys.flo; simp
      flN := by
        show (((sys C k σ αη).play Pa).pfl _ (Pa.N - 1) : ℝ) = 0
        rw [hpfl _ hscN, flo_unused (j := Pa.m) hblk (by omega) (by omega)]; simp
      sl0 := hslot 0 hsc0
      slN := hslot _ hscN
      rf0 := Q.rf_nonneg hok hoo hw7 hsA (hpair 0 (by show 0 < Pa.N; omega) (by omega))
      aL := fun a ha => by
        show 0 ≤ ((Pa.δa * (1 + a) : ℚ) : ℝ) ∧ ((Pa.δa * (1 + a) : ℚ) : ℝ) ≤ _
        have : (a : ℝ) ≤ nSig C k := by exact_mod_cast ha.le
        have hδ : (0 : ℝ) ≤ Pa.δa := by exact_mod_cast hδa.le
        push_cast
        constructor <;> nlinarith
      aR := fun a ha => by
        show 0 ≤ ((Pa.δa * (1 + nSig C k + a) : ℚ) : ℝ) ∧ ((Pa.δa * (1 + nSig C k + a) : ℚ) : ℝ) ≤ _
        have : (a : ℝ) ≤ nSig C k := by exact_mod_cast ha.le
        have hδ : (0 : ℝ) ≤ Pa.δa := by exact_mod_cast hδa.le
        push_cast
        constructor <;> nlinarith
      α0 := by
        have hδ : (0 : ℝ) ≤ Pa.δa := by exact_mod_cast hδa.le
        positivity
      Mf0 := by norm_num }
  -- one tall plug per bit after the relabelling
  have htall' : ∀ b, ((sys C k σ αη).play Pa).rtall tall σp b 1 =
      !((sys C k σ αη).play Pa).rtall tall σp b 0 := fun b => by
    simp only [PLay.rtall]
    have hne : (σp b).symm 1 ≠ (σp b).symm 0 := fun e => by
      have := (σp b).symm.injective e; exact absurd this (by decide)
    have hall : ∀ x y : Fin 2, x ≠ y → tall b y = !tall b x := by
      intro x y hxy
      fin_cases x <;> fin_cases y
      · exact absurd rfl hxy
      · exact htall b
      · simp [htall b]
      · exact absurd rfl hxy
    exact hall _ _ hne.symm
  -- the right filler
  have hyRF : 12 / 5 * Q.T .fRight 0 ≤ Q.T .fRight 1 - (q - 12 / 5 * sg) := by
    have hd := hRight (.pc .fRight) nofun nofun
    rw [hTf .fRight nofun] at hd
    exact PContF.fRight_cut hP hr0 hw7 (Q.small .fRight) hsgd hqd hs1 hd
  -- the bottom filler
  have hN1 : (1 : ℝ) ≤ (Pa.N : ℝ) := by
    have : 1 ≤ Pa.N := by omega
    exact_mod_cast this
  have hsubB := PLay.pkBot_sub_lowBV hP w xb hb hx0 hx1 hb0
  have hxB : 0 ≤ (tB - f) 0 :=
    PContF.bot_wall hN1 hL.w7 (VL.convex _) hsubB hBd hs1 (hLeft .bot nofun nofun)
  have hyB := PContF.bot_cut hN1 hL.w7 (VL.convex _) hsubB hBd hsgd hqd hs1 (hRight .bot nofun nofun)
  -- the cuts
  have hcc : ((sys C k σ αη).play Pa).nC = nO C := length_cuts C k
  have hNt : Pa.N - 1 < ((sys C k σ αη).play Pa).N := by show Pa.N - 1 < Pa.N; omega
  have hcut : ∀ j (hj : j < nO C),
      let c : Fin ((sys C k σ αη).play Pa).nC := ⟨j, by rw [hcc]; exact hj⟩
      Q.T (((sys C k σ αη).play Pa).pcell (s := GSys.ctr j - 1)
          (by show _ < Pa.N; unfold GSys.ctr; omega) hNt) 1 +
          (cfL (nC C k) j (cutT σ j) : ℝ) * Q.T (((sys C k σ αη).play Pa).pcell
            (s := GSys.ctr j - 1) (by show _ < Pa.N; unfold GSys.ctr; omega) hNt) 0 ≤
        Q.T (.triL c) 1 + (cfL (nC C k) j (cutT σ j) : ℝ) * Q.T (.triL c) 0 ∧
      Q.T (((sys C k σ αη).play Pa).pcell (s := GSys.ctr j)
          (by show _ < Pa.N; unfold GSys.ctr; omega) hNt) 1 -
          (cgL (nC C k) j (cutT σ j) : ℝ) * Q.T (((sys C k σ αη).play Pa).pcell
            (s := GSys.ctr j) (by show _ < Pa.N; unfold GSys.ctr; omega) hNt) 0 ≤
        Q.T (.triL c) 1 - (cgL (nC C k) j (cutT σ j) : ℝ) * Q.T (.triL c) 0 ∧
      Q.T (((sys C k σ αη).play Pa).pcell (s := GSys.ctr j + 1)
          (by show _ < Pa.N; unfold GSys.ctr; omega) hNt) 1 +
          (cgR (nC C k) j (cutT σ (j + 1)) : ℝ) * Q.T (((sys C k σ αη).play Pa).pcell
            (s := GSys.ctr j + 1) (by show _ < Pa.N; unfold GSys.ctr; omega) hNt) 0 ≤
        Q.T (.triR c) 1 + (cgR (nC C k) j (cutT σ (j + 1)) : ℝ) * Q.T (.triR c) 0 ∧
      Q.T (((sys C k σ αη).play Pa).pcell (s := GSys.ctr j + 2)
          (by show _ < Pa.N; unfold GSys.ctr; omega) hNt) 1 -
          (cfR (nC C k) j (cutT σ (j + 1)) : ℝ) * Q.T (((sys C k σ αη).play Pa).pcell
            (s := GSys.ctr j + 2) (by show _ < Pa.N; unfold GSys.ctr; omega) hNt) 0 ≤
        Q.T (.triR c) 1 - (cfR (nC C k) j (cutT σ (j + 1)) : ℝ) * Q.T (.triR c) 0 := by
    intro j hj c
    have e1 : ((sys C k σ αη).play Pa).cc c - 2 = GSys.ctr j - 1 := by
      show GSys.ctr j + 1 - 2 = _; unfold GSys.ctr; omega
    have e2 : ((sys C k σ αη).play Pa).cc c - 1 = GSys.ctr j := by
      show GSys.ctr j + 1 - 1 = _; omega
    have e3 : ((sys C k σ αη).play Pa).cc c = GSys.ctr j + 1 := rfl
    have e4 : ((sys C k σ αη).play Pa).cc c + 1 = GSys.ctr j + 2 := rfl
    have q1 : GSys.ctr j - 1 < ((sys C k σ αη).play Pa).N := by
      show _ < Pa.N; unfold GSys.ctr; omega
    have q2 : GSys.ctr j < ((sys C k σ αη).play Pa).N := by
      show _ < Pa.N; unfold GSys.ctr; omega
    have q3 : GSys.ctr j + 1 < ((sys C k σ αη).play Pa).N := by
      show _ < Pa.N; unfold GSys.ctr; omega
    have q4 : GSys.ctr j + 2 < ((sys C k σ αη).play Pa).N := by
      show _ < Pa.N; unfold GSys.ctr; omega
    have d1 := Q.disj (.triL c) (((sys C k σ αη).play Pa).pcell q1 hNt) (by simp [PLay.pcell])
    have d2 := Q.disj (.triL c) (((sys C k σ αη).play Pa).pcell q2 hNt) (by simp [PLay.pcell])
    have d3 := Q.disj (.triR c) (((sys C k σ αη).play Pa).pcell q3 hNt) (by simp [PLay.pcell])
    have d4 := Q.disj (.triR c) (((sys C k σ αη).play Pa).pcell q4 hNt) (by simp [PLay.pcell])
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact PContF.cutLo hok hoo hP c (Q.small _) (Q.small _) hsJ (by rw [e1]; exact d1)
    · exact PContF.cutLi hok hoo hP c (Q.small _) (Q.small _) hsJ (by rw [e2]; exact d2)
    · exact PContF.cutRi hok hoo hP c (Q.small _) (Q.small _) hsJ (by rw [e3]; exact d3)
    · exact PContF.cutRo hok hoo hP c (Q.small _) (Q.small _) hsJ (by rw [e4]; exact d4)
  -- the links of the record with the contact inequalities
  set d := ((sys C k σ αη).play Pa).dspOf sg q (tB - f) Q.T with hd
  have hxy : ∀ s (hs : s < ((sys C k σ αη).play Pa).N),
      I.X s (Pa.N - 1) = Q.T (((sys C k σ αη).play Pa).pcell hs hNt) 0 ∧
      I.Y s (Pa.N - 1) = Q.T (((sys C k σ αη).play Pa).pcell hs hNt) 1 - (q - 12 / 5 * sg) :=
    fun s hs => ⟨Q.X_eq hs hNt, by show Q.Y _ _ - _ = _; rw [Q.Y_eq hs hNt]⟩
  have htL : ∀ j (hj : j < ((sys C k σ αη).play Pa).nC),
      let c : Fin ((sys C k σ αη).play Pa).nC := ⟨j, hj⟩
      d.xL j = Q.T (.triL c) 0 ∧ d.yL j = Q.T (.triL c) 1 - (q - 12 / 5 * sg) ∧
      d.xR j = Q.T (.triR c) 0 ∧ d.yR j = Q.T (.triR c) 1 - (q - 12 / 5 * sg) :=
    fun j hj => by
      intro c
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [hd, PLay.dspOf, PLay.tL, PLay.tR, dif_pos hj] <;> rfl
  have hctr : ∀ j < nO C, GSys.ctr j + 2 < ((sys C k σ αη).play Pa).N := fun j hj => by
    show _ < Pa.N; unfold GSys.ctr; omega
  refine yes_of_ineqs h hrp hσc hε (((sys C k σ αη).play Pa).rtall tall σp) htall' hoo I hRd d w xb
    hb hr rfl rfl rfl rfl rfl (fun j _ _ => ⟨rfl, rfl⟩) hyRF ?_ ?_ hsg0 hxB ?_ hρ ?_ hturn hD hEx
  · intro j hj
    obtain ⟨c1, c2, -, -⟩ := hcut j hj
    have hjc : j < ((sys C k σ αη).play Pa).nC := by rw [hcc]; exact hj
    obtain ⟨x1, y1⟩ := hxy (GSys.ctr j - 1) (by have := hctr j hj; omega)
    obtain ⟨x2, y2⟩ := hxy (GSys.ctr j) (by have := hctr j hj; omega)
    obtain ⟨l1, l2, -, -⟩ := htL j hjc
    rw [x1, y1, x2, y2, l1, l2]
    constructor <;> linarith
  · intro j hj
    obtain ⟨-, -, c3, c4⟩ := hcut j hj
    have hjc : j < ((sys C k σ αη).play Pa).nC := by rw [hcc]; exact hj
    obtain ⟨x3, y3⟩ := hxy (GSys.ctr j + 1) (by have := hctr j hj; omega)
    obtain ⟨x4, y4⟩ := hxy (GSys.ctr j + 2) (hctr j hj)
    obtain ⟨-, -, r1, r2⟩ := htL j hjc
    rw [x3, y3, x4, y4, r1, r2]
    constructor <;> linarith
  · show 12 / 5 * (tB - f) 0 ≤ q + 12 / 5 * sg - (tB - f) 1
    linarith
  · intro φ hφ
    exact (hchain hbud hf (fun j hj => hQ1 j hj) φ hφ).trans hBq


end Sys

end

end Hull.Per
