import Per.SoundW
import Per.SoundG

/-!
# Soundness of the perimeter reduction

`sound`: if the perimeter output of the core layout (`outIn`, Per/OutIn.lean) is a yes-instance, so
is the core instance, under the numeric hypotheses of the frame lock (`LockPar`), of the rigidity
(`RigPar`), of the contacts and of the accounting. It is `yes_of_out` (Per/SoundG.lean) with the
chain bound `chain_W` (Per/SoundW.lean).
-/

namespace Hull.Per

open Hull.Cham Hull.Core Hull.Core.Expand Real ConnLean Schoenflies

noncomputable section

namespace Sys

variable {C : Instance} {k : ℕ} {σ αη : ℚ} {Pa : LPar}

/-- **Soundness of the perimeter reduction.** -/
theorem sound (h : SysPar C k σ αη Pa) (hrp : RoofPar (sys C k σ αη) Pa) (hop : OutPar Pa)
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
    yes C :=
  yes_of_out h hrp hop hσc hε hP tall htall hr hr0 w hw xb hb hx0 hx1 hb0 hg e hn Bq hρ hBq
    (fun {_ _ _ _} hbud {_ _ _} hf {_} hT φ hφ =>
      chain_W h hrp hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg hbud hf hT φ hφ)
    hηl hL hnz hm hmB hδc hvol hR hsA hsJ hsP hs1 hση hqε hsB hturn hD hEx hyes

end Sys

end

end Hull.Per
