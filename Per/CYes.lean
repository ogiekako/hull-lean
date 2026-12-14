import Per.CSig
import Per.CDisj
import Per.CEnv

/-!
# Completeness of the perimeter reduction

If the core instance `C` is a yes-instance (`Core.yes`), so is the perimeter output `outIn` of
`sys C k σ αη` (Per/OutIn.lean), for any choice `tall` of one tall and one short plug per bit and
any budget `Bq` at least `P0q + 8 ε (ρ G₀)` with `ρ = (1/2)^k`.

* `PLay.yes_of_tall`: swapping the tall and short plugs of a bit moves each plug horizontally by
  the difference of the right sides of its two slots, so the answer does not depend on `tall`;
* `Sys.sig`: the signals `sigOf` (Per/CSig.lean) cut off at `nSig C k`, so that `|u a| ≤ 2` for
  all `a`, every test holds with the bit bonuses of `tallβ`, and the last halvings are
  `z X / 2^k ≥ 0`, `z Y / 2^k ≥ 0`;
* `Sys.clip_sum_sig`: by homogeneity of `Core.clip` (`Core.clip_smul`), the clip increments of the
  cuts sum to `(1/2)^k · clipSum C.2.1 z ≤ ρ G₀`;
* `Sys.complete`: at `tallβ` the intended placement `CData.tpl` of `Sys.cdat` has pairwise
  disjoint interiors (`CData.dj_all`, Per/CDisj.lean) and lies in the clipped outline (`Sys.env`,
  Per/CEnv.lean), whose perimeter is `P0q + 8 ε ∑ clip ≤ Bq` (`CLen.per_le`, Per/CLen.lean).
  `PLay.yes_of_tall` transfers this to any `tall`.
-/

namespace Hull.Per

open Hull.Cham Hull.Cham.Lay Hull.Core Hull.Core.Expand Set Matrix ConnLean Schoenflies

noncomputable section

/-! ## Plug relabelling -/

namespace PLay

variable {L : PLay}

private theorem shift_shift (S : Set P) (a b : P) : Shift (Shift S a) b = Shift S (a + b) := by
  ext x
  simp only [Shift, mem_setOf_eq]
  rw [show x - b - a = x - (a + b) by abel]

private theorem plug_shift (px px' l sg : ℚ) (hl : 0 < l) (hs : 0 < sg) :
    (Pp.plug px' l sg hl hs).set = Shift (Pp.plug px l sg hl hs).set ![(px' : ℝ) - px, 0] := by
  rw [Pp.set_plug, Pp.set_plug]
  ext y
  simp only [Shift, HSet, mem_setOf_eq, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, dot_vec, Pi.sub_apply, cons_val_zero,
    cons_val_one]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩

/-- The other slot of a bit. -/
private def flip2 (e : Fin 2) : Fin 2 := if e = 0 then 1 else 0

private theorem flip2_invol (e : Fin 2) : flip2 (flip2 e) = e := by
  fin_cases e <;> rfl

private theorem tall_sw {n : ℕ} {tall tall' : Fin n → Fin 2 → Bool}
    (ht : ∀ b, tall b 1 = !tall b 0) (ht' : ∀ b, tall' b 1 = !tall' b 0) (b : Fin n) (e : Fin 2) :
    tall' b e = tall b (if tall b 0 = tall' b 0 then e else flip2 e) := by
  fin_cases e
  · by_cases h : tall b 0 = tall' b 0
    · simp [h]
    · simp only [h, ↓reduceIte, flip2, Fin.isValue]
      have htb := ht b
      cases h1 : tall b 0 <;> cases h2 : tall' b 0 <;> simp_all
  · by_cases h : tall b 0 = tall' b 0
    · simp [h, ht b, ht' b]
    · simp only [h, ↓reduceIte, flip2, Fin.isValue]
      have htb := ht' b
      cases h1 : tall b 0 <;> cases h2 : tall' b 0 <;> simp_all

/-- Swap the two plugs of every bit where `tall` and `tall'` disagree. -/
private def swPlug (tall tall' : Fin L.nB → Fin 2 → Bool) : LPc L.pt → LPc L.pt
  | .pc (.plug b e) => .pc (.plug b (if tall b 0 = tall' b 0 then e else flip2 e))
  | a => a

private theorem swPlug_invol (tall tall' : Fin L.nB → Fin 2 → Bool) :
    Function.Involutive (swPlug (L := L) tall tall') := by
  intro a
  cases a with
  | fr1 => rfl
  | fr2 => rfl
  | bot => rfl
  | pc j =>
    cases j with
    | plug b e =>
      simp only [swPlug]
      split_ifs
      · rfl
      · rw [flip2_invol]
    | _ => rfl

/-- The horizontal offset when swapping the plugs between `tall` and `tall'`. -/
private def plugOff (tall tall' : Fin L.nB → Fin 2 → Bool) : LPc L.pt → P
  | .pc (.plug b e) =>
    ![(L.pxq b (if tall b 0 = tall' b 0 then e else flip2 e) : ℝ) - L.pxq b e, 0]
  | _ => 0

/-- **Plug relabelling**: changing `tall` while keeping one tall and one short plug per bit does
not change whether the perimeter output is a yes-instance. -/
theorem yes_of_tall (hP : L.POK) {tall tall' : Fin L.nB → Fin 2 → Bool}
    (ht : ∀ b, tall b 1 = !tall b 0) (ht' : ∀ b, tall' b 1 = !tall' b 0)
    (hr : ℚ) (hr0 : 0 < hr) (w : ℚ) (hw : 17 * (L.N : ℚ) < 12 * w)
    (xb hb : ℚ) (hx0 : 0 < xb) (hx1 : xb < 17 * (L.N : ℚ) / 12) (hb0 : 0 < hb)
    (hg : ∀ s r, s < L.N → r < L.N → (L.ocell true s r).Good)
    {n : ℕ} (e : Fin n ≃ LPc L.pt) (hn : 1 ≤ n) (B : ℚ)
    (hy : Yes .translation .perimeter (L.outIn hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg e hn B)) :
    Yes .translation .perimeter (L.outIn hP tall' hr hr0 w hw xb hb hx0 hx1 hb0 hg e hn B) := by
  obtain ⟨hB, t, hd, hper⟩ :=
    (L.yes_iff hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg e hn B).1 hy
  refine (L.yes_iff hP tall' hr hr0 w hw xb hb hx0 hx1 hb0 hg e hn B).2 ⟨hB, ?_⟩
  let σ : Equiv.Perm (LPc L.pt) := (swPlug_invol (L := L) tall tall').toPerm _
  let t' : LPc L.pt → P := fun a => t (σ a) + L.plugOff tall tall' a
  have hS : ∀ a,
      Shift (L.pieceV hP tall' hr hr0 w hw xb hb hx0 hx1 hb0 hg a).set (t' a) =
        Shift (L.pieceV hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg (σ a)).set (t (σ a)) := by
    intro a
    cases a with
    | fr1 => simp [t', σ, swPlug, plugOff, pieceV]
    | fr2 => simp [t', σ, swPlug, plugOff, pieceV]
    | bot => simp [t', σ, swPlug, plugOff, pieceV]
    | pc j =>
      cases j with
      | plug b e =>
        set e' := if tall b 0 = tall' b 0 then e else flip2 e
        have hte : tall' b e = tall b e' := tall_sw ht ht' b e
        have hσ : σ (.pc (.plug b e)) = .pc (.plug b e') := rfl
        have hset :
            (L.pieceV hP tall' hr hr0 w hw xb hb hx0 hx1 hb0 hg (.pc (.plug b e))).set =
              Shift (L.pieceV hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg (.pc (.plug b e'))).set
                ![(L.pxq b e : ℝ) - L.pxq b e', 0] := by
          simp only [pieceV, pcV, hte]
          split_ifs
          · exact plug_shift _ _ _ _ _ _
          · exact plug_shift _ _ _ _ _ _
        rw [hset, shift_shift, hσ]
        congr 1
        funext i
        fin_cases i
        · change (![(L.pxq b e : ℝ) - L.pxq b e', 0] + t' (.pc (.plug b e))) 0 =
            t (σ (.pc (.plug b e))) 0
          simp only [Pi.add_apply, cons_val_zero, t', plugOff, hσ, e']
          ring
        · change (![(L.pxq b e : ℝ) - L.pxq b e', 0] + t' (.pc (.plug b e))) 1 =
            t (σ (.pc (.plug b e))) 1
          simp only [Pi.add_apply, cons_val_one, cons_val_zero, t', plugOff, hσ, e']
          ring
      | _ => simp [t', σ, swPlug, plugOff, pieceV, pcV]
  refine ⟨t', fun a b hab => ?_, ?_⟩
  · rw [hS a, hS b]
    exact hd (σ a) (σ b) (σ.injective.ne hab)
  · have hU :
        (⋃ a, Shift (L.pieceV hP tall' hr hr0 w hw xb hb hx0 hx1 hb0 hg a).set (t' a)) =
          ⋃ a, Shift (L.pieceV hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg a).set (t a) := by
      simp_rw [hS]
      exact σ.surjective.iUnion_comp fun a =>
        Shift (L.pieceV hP tall hr hr0 w hw xb hb hx0 hx1 hb0 hg a).set (t a)
    rw [hU]
    exact hper

end PLay

/-! ## The truncated signals and plug choice at a core solution -/

namespace Sys

variable {C : Instance} {k : ℕ} {σ αη : ℚ} {Pa : LPar}

/-- The signals `sigOf` cut off at `nSig C k`, so that they vanish outside the system and satisfy
`|u a| ≤ 2` everywhere. -/
def sig (C : Instance) (k : ℕ) (z : ℕ → ℝ) (β : ℕ → Bool) (a : ℕ) : ℝ :=
  if a < nSig C k then sigOf C k z β a else 0

theorem halvAll_length (C : Instance) (k : ℕ) : (halvAll C k).length = 4 * k * nO C := by
  unfold halvAll
  rw [List.length_flatMap]
  simp only [List.length_flatMap, List.length_append, halvRaw, List.length_cons, List.length_nil,
    List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  ring

theorem nO_le_nOrd (C : Instance) {k : ℕ} (hk : 1 ≤ k) : nO C ≤ nOrd C k := by
  have h1 : (halvAll C k).length ≤ nOrd C k := by
    unfold nOrd ordRaw; rw [List.length_append]; omega
  rw [halvAll_length] at h1
  nlinarith

/-- Every truncated signal has absolute value at most `2`. -/
theorem abs_sig_le (hk : 1 ≤ k) {z : ℕ → ℝ} (hz : ∀ j, |z j| ≤ 1) (β : ℕ → Bool) (a : ℕ) :
    |sig C k z β a| ≤ 2 := by
  unfold sig
  split_ifs with hlt
  · unfold sigOf
    split_ifs with h1 h2 h3
    · exact (abs_lift_le hz β a).trans (by norm_num)
    · have hpow : (1 : ℝ) ≤ 2 ^ ((a - nS C) % (2 * k + 1) + 1) :=
        one_le_pow₀ (by norm_num)
      rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ ((a - nS C) % (2 * k + 1) + 1))]
      exact (div_le_one_of_le₀ ((abs_lift_le hz β _).trans hpow) (by positivity)).trans
        (by norm_num)
    · set p := (a - nS C) / (2 * k + 1)
      have hp : p < nO C := by
        unfold nSig at hlt
        have hdiv : (a - nS C) / (2 * k + 1) < nO C := by
          rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm]
          omega
        exact hdiv
      have hnO : nO C ≤ nOrd C k := nO_le_nOrd C hk
      have h2p : 2 * p + 1 ≤ nC C k := by unfold nC; omega
      have hpn : p < nC C k := by omega
      obtain ⟨hu0, hu1⟩ := ccu_bd hpn
      obtain ⟨hv0, hv1⟩ := ccv_bd h2p
      have hu0' : (0 : ℝ) ≤ (ccu (nC C k) p : ℝ) := by exact_mod_cast hu0
      have hu1' : (ccu (nC C k) p : ℝ) ≤ 1 := by exact_mod_cast hu1
      have hv0' : (0 : ℝ) ≤ (ccv (nC C k) p : ℝ) := by exact_mod_cast hv0
      have hv1' : (ccv (nC C k) p : ℝ) ≤ 1 := by exact_mod_cast hv1
      have hpow : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have hly : |lift C z β (ySig C p) / 2 ^ k| ≤ 1 := by
        rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ k)]
        exact div_le_one_of_le₀ ((abs_lift_le hz β _).trans hpow) (by positivity)
      have hlx : |lift C z β (xSig C p) / 2 ^ k| ≤ 1 := by
        rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ k)]
        exact div_le_one_of_le₀ ((abs_lift_le hz β _).trans hpow) (by positivity)
      have h1' : |(ccv (nC C k) p : ℝ) * (lift C z β (ySig C p) / 2 ^ k)| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hv0']
        exact mul_le_one₀ hv1' (abs_nonneg _) hly
      have h2' : |(ccu (nC C k) p : ℝ) * (lift C z β (xSig C p) / 2 ^ k)| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hu0']
        exact mul_le_one₀ hu1' (abs_nonneg _) hlx
      calc |(ccv (nC C k) p : ℝ) * (lift C z β (ySig C p) / 2 ^ k) -
              (ccu (nC C k) p : ℝ) * (lift C z β (xSig C p) / 2 ^ k)|
          ≤ |(ccv (nC C k) p : ℝ) * (lift C z β (ySig C p) / 2 ^ k)| +
              |(ccu (nC C k) p : ℝ) * (lift C z β (xSig C p) / 2 ^ k)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add h1' h2'
        _ = 2 := by norm_num
    · have hpow : (1 : ℝ) ≤ 2 ^ ((a - nS C) % (2 * k + 1) - k) :=
        one_le_pow₀ (by norm_num)
      rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ ((a - nS C) % (2 * k + 1) - k))]
      exact (div_le_one_of_le₀ ((abs_lift_le hz β _).trans hpow) (by positivity)).trans
        (by norm_num)
  · simp

/-- The plug choice induced by the bit assignment `β`. -/
def tallβ (C : Instance) (k : ℕ) (σ αη : ℚ) (Pa : LPar) (β : ℕ → Bool) :
    Fin ((sys C k σ αη).play Pa).nB → Fin 2 → Bool :=
  fun b e => if e = 0 then β (bitAt C b) else !β (bitAt C b)

theorem tallβ_flip (β : ℕ → Bool) (b : Fin ((sys C k σ αη).play Pa).nB) :
    tallβ C k σ αη Pa β b 1 = !tallβ C k σ αη Pa β b 0 := by
  simp [tallβ]

theorem bitBon_tallβ (β : ℕ → Bool) :
    BitBon C β (bonT ((sys C k σ αη).play Pa).nB (tallβ C k σ αη Pa β)) := by
  intro i hi
  have hnB : ((sys C k σ αη).play Pa).nB = nB C := rfl
  constructor
  · unfold bonT
    rw [dif_pos (by omega)]
    simp only [tallβ, show (2 * i) % 2 = 0 by omega, show (2 * i) / 2 = i by omega]
    cases β (bitAt C i) <;> simp [bitVal]
  · unfold bonT
    rw [dif_pos (by omega)]
    simp only [tallβ, show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega,
      Fin.mk_one, Fin.one_eq_zero_iff]
    cases β (bitAt C i) <;> simp [bitVal]

theorem bonT_ge (tall : Fin ((sys C k σ αη).play Pa).nB → Fin 2 → Bool) {i : ℕ}
    (hi : 2 * nB C ≤ i) : bonT ((sys C k σ αη).play Pa).nB tall i = 0 := by
  have hnB : ((sys C k σ αη).play Pa).nB = nB C := rfl
  unfold bonT
  rw [dif_neg (by omega)]

/-- Every test of the system holds at the truncated signals `sig` with the bonuses of `tallβ`. -/
theorem tv_sig_trunc (hC : WF C) (hk : 1 ≤ k) {z : ℕ → ℝ} (hz : ∀ j, |z j| ≤ 1) {β : ℕ → Bool}
    (hT : ∀ T ∈ C.1, evalT T z β ≤ 0) {i : ℕ} {T : GTest} (h : (tests C k)[i]? = some T) :
    tv T (bonT ((sys C k σ αη).play Pa).nB (tallβ C k σ αη Pa β) i) (sig C k z β) ≤ 0 := by
  have heq : tv T (bonT ((sys C k σ αη).play Pa).nB (tallβ C k σ αη Pa β) i) (sig C k z β) =
      tv T (bonT ((sys C k σ αη).play Pa).nB (tallβ C k σ αη Pa β) i) (sigOf C k z β) := by
    unfold tv
    congr 2
    refine List.map_congr_left fun t ht => ?_
    have hlt := ((termsOK hC hk h).2 t ht).2.2
    simp only [sig, if_pos hlt]
  rw [heq]
  exact tv_sig hz hT (bitBon_tallβ (k := k) (σ := σ) (αη := αη) (Pa := Pa) β)
    (fun j hj => bonT_ge (tallβ C k σ αη Pa β) hj) h

theorem sig_hX_val {z : ℕ → ℝ} {β : ℕ → Bool} {p : ℕ} (hp : p < nO C) :
    sig C k z β (hX C k p k) = z (C.2.1[p]'hp).1 / 2 ^ k := by
  unfold sig
  rw [if_pos (hX_lt C k hp le_rfl), sig_hX hp le_rfl, lift_xSig z β hp]

theorem sig_hY_val {z : ℕ → ℝ} {β : ℕ → Bool} {p : ℕ} (hp : p < nO C) :
    sig C k z β (hY C k p k) = z (C.2.1[p]'hp).2.1 / 2 ^ k := by
  unfold sig
  rw [if_pos (hY_lt C k hp le_rfl), sig_hY hp le_rfl, lift_ySig z β hp]

theorem sig_hX_nonneg (hC : WF C) {z : ℕ → ℝ} {β : ℕ → Bool}
    (hT : ∀ T ∈ C.1, evalT T z β ≤ 0) {p : ℕ} (hp : p < nO C) :
    0 ≤ sig C k z β (hX C k p k) := by
  rw [sig_hX_val hp]
  have hm := (hC.2.1 (C.2.1[p]'hp) (List.getElem_mem hp)).2.2.1
  have hv := hT _ hm
  simp only [evalT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val] at hv
  push_cast at hv
  exact div_nonneg (by linarith) (by positivity)

theorem sig_hY_nonneg (hC : WF C) {z : ℕ → ℝ} {β : ℕ → Bool}
    (hT : ∀ T ∈ C.1, evalT T z β ≤ 0) {p : ℕ} (hp : p < nO C) :
    0 ≤ sig C k z β (hY C k p k) := by
  rw [sig_hY_val hp]
  have hm := (hC.2.1 (C.2.1[p]'hp) (List.getElem_mem hp)).2.2.2
  have hv := hT _ hm
  simp only [evalT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val] at hv
  push_cast at hv
  exact div_nonneg (by linarith) (by positivity)

/-! ## The clip sum at the signals -/

private theorem sum_range_getD {α : Type*} (L : List α) (d : α) (f : α → ℝ) :
    ∑ j ∈ Finset.range L.length, f (L.getD j d) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, add_comm]
    simpa using congrArg (f a + ·) ih

/-- **The clip sum of the cuts** at the signals `sig` is `(1/2)^k` times `clipSum C.2.1 z`. -/
theorem clip_sum_sig (hσc : ∀ o ∈ C.2.1, o.2.2 = σ) (z : ℕ → ℝ) (β : ℕ → Bool) :
    ∑ j ∈ Finset.range (sys C k σ αη).cuts.length,
        Core.clip (sys C k σ αη).σ (sig C k z β (hX C k j k)) (sig C k z β (hY C k j k)) =
      (1 / 2 : ℝ) ^ k * clipSum C.2.1 z := by
  have hlen : (sys C k σ αη).cuts.length = nO C := length_cuts C k
  rw [hlen, clipSum, ← sum_range_getD C.2.1 (0, 0, 0), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < nO C := Finset.mem_range.1 hj
  have hget : C.2.1.getD j (0, 0, 0) = C.2.1[j]'hj' := by
    rw [List.getD_eq_getElem _ _ hj']
  rw [hget, sig_hX_val hj', sig_hY_val hj',
    show z (C.2.1[j]'hj').1 / 2 ^ k = (1 / 2 : ℝ) ^ k * z (C.2.1[j]'hj').1 by
      rw [one_div, inv_pow, div_eq_mul_inv, mul_comm],
    show z (C.2.1[j]'hj').2.1 / 2 ^ k = (1 / 2 : ℝ) ^ k * z (C.2.1[j]'hj').2.1 by
      rw [one_div, inv_pow, div_eq_mul_inv, mul_comm]]
  have hσj : (C.2.1[j]'hj').2.2 = σ := hσc _ (List.getElem_mem hj')
  show Core.clip σ _ _ = _
  rw [hσj, Core.clip_smul σ (by positivity)]

private theorem plen_nonneg (L : List (ℝ × ℝ)) : 0 ≤ plen L := by
  unfold plen
  exact List.sum_nonneg fun x hx => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
    exact Real.sqrt_nonneg _

/-! ## Completeness -/

/-- **Completeness of the perimeter reduction.** -/
theorem complete (h : SysPar C k σ αη Pa) (hrp : RoofPar (sys C k σ αη) Pa) (ho : OutPar Pa)
    (hσc : ∀ o ∈ C.2.1, o.2.2 = σ) (hε : 0 < Pa.ε) (hF : 26 ≤ Pa.F)
    (hp : Pa.ε * (1024 * (Pa.F + 50)) + 2 ^ 14 * Pa.ε ≤ Pa.p)
    (hP : ((sys C k σ αη).play Pa).POK)
    (tall : Fin ((sys C k σ αη).play Pa).nB → Fin 2 → Bool) (htall : ∀ b, tall b 1 = !tall b 0)
    (hr0 : 0 < (sys C k σ αη).h₀ Pa + (sys C k σ αη).J Pa)
    (hw : 17 * (((sys C k σ αη).play Pa).N : ℚ) < 12 * (sys C k σ αη).wF Pa)
    (hx0 : 0 < (sys C k σ αη).xb Pa)
    (hx1 : (sys C k σ αη).xb Pa < 17 * (((sys C k σ αη).play Pa).N : ℚ) / 12)
    (hb0 : 0 < (sys C k σ αη).hb Pa)
    (hg : ∀ s r, s < ((sys C k σ αη).play Pa).N → r < ((sys C k σ αη).play Pa).N →
      (((sys C k σ αη).play Pa).ocell true s r).Good)
    {n : ℕ} (e : Fin n ≃ LPc ((sys C k σ αη).play Pa).pt) (hn : 1 ≤ n) (Bq : ℚ)
    {ρ : ℝ} (hρ : ρ = (1 / 2) ^ k)
    (hBq : ((sys C k σ αη).P0q Pa ((sys C k σ αη).wF Pa) ((sys C k σ αη).xb Pa)
        ((sys C k σ αη).hb Pa) ((sys C k σ αη).h₀ Pa + (sys C k σ αη).J Pa) : ℝ) +
        8 * Pa.ε * (ρ * C.2.2) ≤ Bq)
    (hyes : yes C) :
    Yes .translation .perimeter
      (((sys C k σ αη).play Pa).outIn hP tall
        ((sys C k σ αη).h₀ Pa + (sys C k σ αη).J Pa) hr0
        ((sys C k σ αη).wF Pa) hw ((sys C k σ αη).xb Pa) ((sys C k σ αη).hb Pa)
        hx0 hx1 hb0 hg e hn Bq) := by
  obtain ⟨z, hz, β, hT, hcs⟩ := hyes
  let tβ := tallβ C k σ αη Pa β
  refine ((sys C k σ αη).play Pa).yes_of_tall hP (tallβ_flip β) htall _ hr0 _ hw _ _ hx0 hx1 hb0
    hg e hn Bq ?_
  let u := sig C k z β
  let D := cdat C k σ αη Pa tβ u
  let L := (sys C k σ αη).play Pa
  let hr := (sys C k σ αη).h₀ Pa + (sys C k σ αη).J Pa
  let w := (sys C k σ αη).wF Pa
  let xb := (sys C k σ αη).xb Pa
  let hb := (sys C k σ αη).hb Pa
  let V := L.pieceV hP tβ hr hr0 w hw xb hb hx0 hx1 hb0 hg
  have hu : ∀ a, |u a| ≤ 2 := abs_sig_le h.hk hz β
  have hX0 : ∀ p < nO C, 0 ≤ u (hX C k p k) := fun p hp' => sig_hX_nonneg h.hC hT hp'
  have hY0 : ∀ p < nO C, 0 ≤ u (hY C k p k) := fun p hp' => sig_hY_nonneg h.hC hT hp'
  have htv : ∀ i T, (tests C k)[i]? = some T → tv T (bonT L.nB tβ i) u ≤ 0 :=
    fun _ _ ht => tv_sig_trunc h.hC h.hk hz hT ht
  have hok := h.ok
  have hout := h.outOK ho hrp
  have hν0 : 0 ≤ Pa.ε * (1024 * (Pa.F + 50)) := mul_nonneg hε.le (by linarith only [hF])
  have hwm : 2 * Pa.ε ≤ Pa.ρl := by
    have h1 : Pa.p ≤ Pa.ρl / 100 := hout.pw
    have h2 := h.ρ0
    linarith only [h1, h2, hp, hν0, hε]
  have hc := cdat_cpar_out h hrp ho hF hp hwm tβ hu hX0 hY0 htv
  have hε1 : 16 * Pa.ε ≤ 1 := by
    have h1 := hrp.p_le
    linarith only [h1, hp, hν0, hε]
  have hcl := clipOK (C := C) (k := k) (σ := σ) (αη := αη) hε hε1 hu hX0 hY0
  have hclip_eq :
      ∑ j ∈ Finset.range (sys C k σ αη).cuts.length,
          Core.clip (sys C k σ αη).σ (u (hX C k j k)) (u (hY C k j k)) =
        ρ * clipSum C.2.1 z := by
    rw [hρ]; exact clip_sum_sig hσc z β
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hε' : (0 : ℝ) < Pa.ε := by exact_mod_cast hε
  have hbound :
      ((sys C k σ αη).P0q Pa w xb hb hr : ℝ) +
          8 * (Pa.ε : ℝ) * ∑ j ∈ Finset.range (sys C k σ αη).cuts.length,
            Core.clip (sys C k σ αη).σ (u (hX C k j k)) (u (hY C k j k)) ≤ (Bq : ℝ) := by
    rw [hclip_eq]
    have h1 : 8 * (Pa.ε : ℝ) * (ρ * clipSum C.2.1 z) ≤ 8 * (Pa.ε : ℝ) * (ρ * (C.2.2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs hρ0) (by positivity)
    exact (add_le_add le_rfl h1).trans hBq
  have hBq0 : 0 ≤ (Bq : ℝ) := by
    have h0 : 0 ≤ ((sys C k σ αη).P0q Pa w xb hb hr : ℝ) +
        8 * (Pa.ε : ℝ) * ∑ j ∈ Finset.range (sys C k σ αη).cuts.length,
          Core.clip (sys C k σ αη).σ (u (hX C k j k)) (u (hY C k j k)) := by
      rw [← CLen.len_eq' hrp hcl]
      have h1 := plen_nonneg (CLen.Uc (sys C k σ αη) Pa (8 * (Pa.ε : ℝ))
        (fun j => u (hX C k j k)) (fun j => u (hY C k j k)))
      have h2 := plen_nonneg (CLen.Lc (sys C k σ αη) Pa)
      have h3 := CLen.V6_le_V1 hrp
      have h4 := CLen.V4_le_V3 hrp
      exact add_nonneg (add_nonneg (add_nonneg h1 h2) (sub_nonneg.2 h3)) (sub_nonneg.2 h4)
    exact h0.trans hbound
  refine (L.yes_iff hP tβ hr hr0 w hw xb hb hx0 hx1 hb0 hg e hn Bq).2 ⟨hBq0, D.tpl w, ?_, ?_⟩
  · intro a b hab
    exact D.dj_all hok hout hc hg hP hr hr0 w hw xb hb hx0 hx1 hb0 hab
  · set F : Set P := ⋃ a, Shift (V a).pts (D.tpl w a)
    have hFfin : F.Finite := Set.finite_iUnion fun a => by
      rw [shift_eq_image]
      exact (V a).finite_pts.image _
    have hU : convexHull ℝ F = convexHull ℝ (⋃ a, Shift (V a).set (D.tpl w a)) :=
      convexHull_iUnion_shift V (D.tpl w)
    have hint : (interior (convexHull ℝ F)).Nonempty := by
      rw [hU]
      have hN : (0 : ℝ) < L.N := by exact_mod_cast hP.Nq0
      have hw' : 17 * (L.N : ℝ) < 12 * (w : ℝ) := by exact_mod_cast hw
      obtain ⟨u0, hu0⟩ := interior_frameK_nonempty hN hw'
      refine ⟨u0 + D.tpl w .fr1, interior_mono
        ((subset_iUnion (fun a => Shift (V a).set (D.tpl w a)) .fr1).trans
          (subset_convexHull ℝ _)) (mem_interior_shift ?_)⟩
      rw [add_sub_cancel_right]
      rw [L.hSet_frameV hP w hw] at hu0
      exact hu0
    have henv : ∀ x ∈ F,
        CEnv.Env (CLen.Uc (sys C k σ αη) Pa (8 * (Pa.ε : ℝ))
            (fun j => u (hX C k j k)) (fun j => u (hY C k j k)))
          (CLen.Lc (sys C k σ αη) Pa) (w : ℝ) (x 0) (x 1) := by
      intro x hx
      obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
      have ha' : x ∈ Shift (V a).set (D.tpl w a) := subset_convexHull ℝ _ ha
      exact env h hrp ho hε hF hp hP tβ hr0 hw hx0 hx1 hb0 hg hu hX0 hY0 htv a x ha'
    rw [← hU]
    exact (CLen.per_le hrp hcl hFfin hint
      (fun x hx => ⟨(henv x hx).1, (henv x hx).2.1⟩)
      (fun x hx => (henv x hx).2.2.1)
      (fun x hx => (henv x hx).2.2.2)).trans (ENNReal.ofReal_le_ofReal hbound)

end Sys

end

end Hull.Per
