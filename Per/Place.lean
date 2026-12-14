import Per.PFloor
import Per.RigPlug
import Per.Lock

/-!
# From the rigidity of the upper pocket to a placement of the output

The bridge from the frame lock (`lock`, Per/Lock.lean) and the rigidity of the upper pocket
(`Cfg.pocket_rigid`, Per/RigPlug.lean) to a placement `PPlace` (Per/PCont.lean), the structure
consumed by the contact inequalities (Per/PCont.lean, Per/PContF.lean, Per/PFloor.lean).

The output pieces `O k` of the upper pocket (the sets `PLay.oset` with the tall flags `tall`) are
placed at `t k`, and the left frame `frameK w N` at `f`. After the common translation by `-f`,
rigidity places every piece other than a plug near its template position, and the plug `(b, e)`
near the slot `σ b e` for a permutation `σ b` of the two slots of the bit `b`. The plugs are
therefore **relabelled**: the plug sitting in the slot `e'` is the plug `(b, σ⁻¹ e')`, so

* the tall flags become `PLay.rtall tall σ b e' = tall b (σ⁻¹ e')`;
* the translations become `PLay.rT σ t f`: `t j - f` for a piece other than a plug, and
  `t (b, e) - f - (pxq b e' - pxq b e, 0)` for the plug in the slot `e' = σ b e`.

A plug of a slot is the plug of the other slot of the bit moved horizontally by the difference of
the right sides `pxq` (`Pp.plug_shift`, `PLay.oset_plug_shift`), so each relabelled piece is, as a
set, a placed piece (`PLay.shift_rT`): the relabelling only permutes the plugs within each bit
(`PLay.rpc`), and the disjointness carries over (`PPlace.relabel`).

* `PPlace.relabel`: the placement from the disjointness of the placed pieces and a bound on the
  relabelled translations.
* `PLay.exists_pplace`: the bound from `Cfg.pocket_rigid`; the translation of a plug differs from
  the rigidity bound by `s (pxq b e' - pxq b e)`, at most `s N` (`PT.px_abs_sub`).

The disjointness is asked of the placed pieces of the upper pocket and of the left frame
(`exists_pplace`); `exists_pplace_lock` takes it from `Disj (placed w N O OB f₁ f₂ t tB)`, the left
frame being one of the two placed frames.
-/

namespace Hull.Per

open Hull.Cham Set Matrix

noncomputable section

/-! ## Translations of sets -/

/-- Translating twice is translating by the sum. -/
theorem shift_shift (S : Set P) (a b : P) : Shift (Shift S a) b = Shift S (a + b) := by
  ext x
  simp only [Shift, mem_setOf_eq]
  rw [show x - b - a = x - (a + b) by abel]

/-- **A common translation keeps the interiors disjoint.** -/
theorem disjoint_shift_sub {A B : Set P} {a b : P}
    (h : Disjoint (interior (Shift A a)) (interior (Shift B b))) (v : P) :
    Disjoint (interior (Shift A (a - v))) (interior (Shift B (b - v))) := by
  have e : ∀ (S : Set P) (u : P), Shift S (u - v) = Shift (Shift S u) (-v) := fun S u => by
    rw [shift_shift, sub_eq_add_neg]
  have hp : ∀ X : Set P, Shift X (-v) = (fun x => x + v) ⁻¹' X := fun X => by
    ext x; simp [Shift]
  rw [e A a, e B b, interior_shift (Shift A a) (-v), interior_shift (Shift B b) (-v), hp, hp]
  exact h.preimage _

/-! ## The plugs of the two slots of a bit -/

/-- **A plug moved horizontally**: the plug with right side `px'` is the plug with right side `px`
moved by `(px' - px, 0)`. -/
theorem Pp.plug_shift (px px' l sg : ℚ) (hl : 0 < l) (hs : 0 < sg) :
    (Pp.plug px' l sg hl hs).set = Shift (Pp.plug px l sg hl hs).set ![(px' : ℝ) - px, 0] := by
  rw [Pp.set_plug, Pp.set_plug]
  ext y
  simp only [Shift, HSet, mem_setOf_eq, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, dot_vec, Pi.sub_apply, cons_val_zero,
    cons_val_one]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩

/-- The right sides of the slots lie in `[0, N]`. -/
theorem PT.px_mem {π : PT} {β δ : ℝ} (hG : GridOK π.g β) (hPl : π.PlugOK δ) (b : Fin π.nB)
    (e : Fin 2) : 0 ≤ π.px b e ∧ π.px b e ≤ π.N :=
  ⟨hG.X_nonneg (hPl.scW b e), hG.X_leW (hPl.scW b e)⟩

/-- The right sides of two slots of a bit differ by at most `N`. -/
theorem PT.px_abs_sub {π : PT} {β δ : ℝ} (hG : GridOK π.g β) (hPl : π.PlugOK δ) (b : Fin π.nB)
    (e e' : Fin 2) : |π.px b e' - π.px b e| ≤ π.N := by
  obtain ⟨a1, a2⟩ := PT.px_mem hG hPl b e
  obtain ⟨b1, b2⟩ := PT.px_mem hG hPl b e'
  rw [abs_le]; constructor <;> linarith

namespace PLay

variable {L : PLay} (hP : L.POK) {hr : ℚ} (hr0 : 0 < hr)

/-- **The output plug of a slot is the output plug of the same height in another slot of the bit,
moved by the difference of the right sides.** -/
theorem oset_plug_shift {tall tall' : Fin L.nB → Fin 2 → Bool} {b : Fin L.nB} {e e' : Fin 2}
    (h : tall' b e' = tall b e) :
    L.oset hP tall' hr hr0 (.plug b e') =
      Shift (L.oset hP tall hr hr0 (.plug b e)) ![(L.pxq b e' : ℝ) - L.pxq b e, 0] := by
  rw [oset_plug, oset_plug, h]
  split_ifs
  · exact Pp.plug_shift _ _ _ _ _ _
  · exact Pp.plug_shift _ _ _ _ _ _

/-- The tall flags matter only for the plugs. -/
theorem oset_tall (tall tall' : Fin L.nB → Fin 2 → Bool) {j : PPc L.pt}
    (hj : ∀ b e, j ≠ .plug b e) : L.oset hP tall' hr hr0 j = L.oset hP tall hr hr0 j := by
  cases j with
  | plug b e => exact absurd rfl (hj b e)
  | _ => rfl

/-! ## The relabelling of the plugs -/

variable (L)

/-- The tall flags after relabelling: the slot `e'` of the bit `b` holds the plug `(b, σ⁻¹ e')`. -/
def rtall (tall : Fin L.nB → Fin 2 → Bool) (σ : Fin L.nB → Equiv.Perm (Fin 2)) :
    Fin L.nB → Fin 2 → Bool :=
  fun b e' => tall b ((σ b).symm e')

/-- The piece of the placement sitting at the piece `j` of the relabelled output: the plug
`(b, σ⁻¹ e')` for the plug `(b, e')`, the piece `j` itself otherwise. -/
def rpc (σ : Fin L.nB → Equiv.Perm (Fin 2)) : PPc L.pt → PPc L.pt
  | .plug b e' => .plug b ((σ b).symm e')
  | j => j

/-- The inverse relabelling: the plug `(b, e)` goes to the slot `σ b e`. -/
def fpc (σ : Fin L.nB → Equiv.Perm (Fin 2)) : PPc L.pt → PPc L.pt
  | .plug b e => .plug b (σ b e)
  | j => j

/-- **The relabelled translations**: `t j - f` for a piece other than a plug, and for the plug in
the slot `e'` of the bit `b` the translation of the plug `(b, e)`, `e = σ⁻¹ e'`, corrected by the
difference `(pxq b e' - pxq b e, 0)` of the right sides of the two slots. -/
def rT (σ : Fin L.nB → Equiv.Perm (Fin 2)) (t : PPc L.pt → P) (f : P) : PPc L.pt → P
  | .plug b e' =>
    t (.plug b ((σ b).symm e')) - f - ![(L.pxq b e' : ℝ) - L.pxq b ((σ b).symm e'), 0]
  | j => t j - f

variable {L}

@[simp] theorem rtall_apply (tall : Fin L.nB → Fin 2 → Bool) (σ : Fin L.nB → Equiv.Perm (Fin 2))
    (b : Fin L.nB) (e : Fin 2) : L.rtall tall σ b (σ b e) = tall b e := by
  simp [rtall]

theorem fpc_rpc (σ : Fin L.nB → Equiv.Perm (Fin 2)) (j : PPc L.pt) : L.fpc σ (L.rpc σ j) = j := by
  cases j <;> simp [rpc, fpc]

/-- The relabelling of the pieces is injective. -/
theorem rpc_injective (σ : Fin L.nB → Equiv.Perm (Fin 2)) : Function.Injective (L.rpc σ) :=
  Function.LeftInverse.injective (fpc_rpc σ)

/-- A piece other than a plug is translated by `t j - f`. -/
theorem rT_of_ne (σ : Fin L.nB → Equiv.Perm (Fin 2)) (t : PPc L.pt → P) (f : P)
    {j : PPc L.pt} (hj : ∀ b e, j ≠ .plug b e) : L.rT σ t f j = t j - f := by
  cases j with
  | plug b e => exact absurd rfl (hj b e)
  | _ => rfl

/-- The plug `(b, e)` sits in the slot `σ b e`, moved by the difference of the right sides. -/
theorem rT_plug (σ : Fin L.nB → Equiv.Perm (Fin 2)) (t : PPc L.pt → P) (f : P) (b : Fin L.nB)
    (e : Fin 2) : L.rT σ t f (.plug b (σ b e)) =
      t (.plug b e) - f - ![(L.pxq b (σ b e) : ℝ) - L.pxq b e, 0] := by
  simp only [rT, Equiv.symm_apply_apply]

/-- **Each relabelled piece is a placed piece**, moved by `-f`. -/
theorem shift_rT (tall : Fin L.nB → Fin 2 → Bool) (σ : Fin L.nB → Equiv.Perm (Fin 2))
    (t : PPc L.pt → P) (f : P) (j : PPc L.pt) :
    Shift (L.oset hP (L.rtall tall σ) hr hr0 j) (L.rT σ t f j) =
      Shift (L.oset hP tall hr hr0 (L.rpc σ j)) (t (L.rpc σ j) - f) := by
  cases j with
  | plug b e' =>
    show Shift (L.oset hP (L.rtall tall σ) hr hr0 (.plug b e'))
        (t (.plug b ((σ b).symm e')) - f - ![(L.pxq b e' : ℝ) - L.pxq b ((σ b).symm e'), 0]) =
      Shift (L.oset hP tall hr hr0 (.plug b ((σ b).symm e'))) (t (.plug b ((σ b).symm e')) - f)
    rw [oset_plug_shift hP hr0 (tall := tall) (tall' := L.rtall tall σ) (e := (σ b).symm e')
      (e' := e') rfl, shift_shift]
    congr 1
    abel
  | _ => rfl

end PLay

/-! ## The placement -/

namespace PPlace

variable {L : PLay} {hP : L.POK} {tall : Fin L.nB → Fin 2 → Bool} {hr : ℚ} {hr0 : 0 < hr}
  {w δt : ℝ}

/-- **The relabelled placement.** The output pieces of the upper pocket at `t k` have pairwise
disjoint interiors, disjoint from the left frame at `f`; the relabelled translations
`PLay.rT σ t f` are bounded by `δt`. Then they place the relabelled output (tall flags
`PLay.rtall tall σ`). -/
def relabel (σ : Fin L.nB → Equiv.Perm (Fin 2)) {t : PPc L.pt → P} {f : P}
    (hpc : ∀ k k', k ≠ k' → Disjoint (interior (Shift (L.oset hP tall hr hr0 k) (t k)))
      (interior (Shift (L.oset hP tall hr hr0 k') (t k'))))
    (hfr : ∀ k, Disjoint (interior (Shift (HSet (frameK w L.N)) f))
      (interior (Shift (L.oset hP tall hr hr0 k) (t k))))
    (hsm : ∀ j i, |L.rT σ t f j i| ≤ δt) : PPlace L hP (L.rtall tall σ) hr hr0 w δt where
  T := L.rT σ t f
  small := hsm
  disj j j' hjj' := by
    rw [PLay.shift_rT, PLay.shift_rT]
    exact disjoint_shift_sub (hpc _ _ ((PLay.rpc_injective σ).ne hjj')) f
  frame j := by
    rw [PLay.shift_rT]
    have := disjoint_shift_sub (hfr (L.rpc σ j)) f
    rwa [sub_self, shift_zero] at this

end PPlace

/-! ## The placement from rigidity -/

namespace PLay

variable {L : PLay}

/-- **From rigidity to a placement of the output.** The output pieces `O k` of the upper pocket
(as sets the pieces `L.oset hP tall hr hr0 k`) placed at `t k` have pairwise disjoint interiors,
disjoint from the left frame placed at `f`, and the template pieces shrunken by `s` about `c k`
and moved by `t k - f` satisfy `Cfg.OK r` (as given by `lock`). Under the design conditions of the
upper pocket and the numeric conditions of `Cfg.pocket_rigid`, with `δt` above all its bounds plus
`s N` (the shift of a relabelled plug), there is a permutation `σ b` of the slots of each bit such
that the translations `t j - f`, with the plug `(b, e)` moved to the slot `σ b e`, place the
output with the tall flags `rtall tall σ` (`tall b e` in the slot `σ b e`). -/
theorem exists_pplace (hP : L.POK) (tall : Fin L.nB → Fin 2 → Bool) (hr : ℚ) (hr0 : 0 < hr)
    {w δt : ℝ} {O : PPc L.pt → RRep} {t : PPc L.pt → P} {f : P}
    (hO : ∀ k, HSet (O k) = L.oset hP tall hr hr0 k)
    (hpc : ∀ k k', k ≠ k' → Disjoint (interior (HSet ((O k).shift (t k))))
      (interior (HSet ((O k').shift (t k')))))
    (hfr : ∀ k, Disjoint (interior (HSet ((frameK w L.N).shift f)))
      (interior (HSet ((O k).shift (t k)))))
    {c : PPc L.pt → P} {s r : ℝ}
    (hC : ({ t := fun k => t k - f, c := c, s := s } : Cfg L.pt).OK r)
    {β gm δ M wm κ Vs τ : ℝ} (hG : L.pt.Good β gm δ M wm κ Vs) (hPl : L.pt.PlugOK δ)
    (hτ : 0 < τ) (hτ2 : τ ≤ 1 / 2) (hs : s ≤ τ ^ 2) (hτc : τ * L.pt.Kc M δ ≤ wm / 2)
    (hτj : τ * L.pt.Kc (M ^ 2 + 12 * M + 5) δ ≤ wm / 2)
    (hτH : τ * L.pt.KH M ≤ 1 / 16) (hEb : L.pt.Eb M δ τ Vs ≤ κ / 4)
    (hρ : τ * L.pt.Kj M δ ≤ 1 / 10) (hτM : τ * M ≤ 1 / 10)
    (hcl : 12 * L.pt.Eb M δ τ Vs + 4 * L.pt.N * τ ^ 2 ≤ 1 / 10)
    (hτP : τ * L.pt.Kc (M ^ 2 + 12 * M + 5) δ * M < L.pt.pl)
    (hrr : 4 * (τ * M * (L.pt.Kc (M ^ 2 + 12 * M + 5) δ + 1)) < r)
    (hδf : τ * L.pt.Kf M ≤ δt) (hδn : 12 * L.pt.Eb M δ τ Vs + τ * L.pt.Kn M δ ≤ δt)
    (hδp : 12 * L.pt.Eb M δ τ Vs + 4 * L.pt.N * τ ^ 2 +
      τ * M * (L.pt.Kc (M ^ 2 + 12 * M + 5) δ + 1) + s * L.N ≤ δt) :
    ∃ (σ : Fin L.nB → Equiv.Perm (Fin 2)) (Q : PPlace L hP (L.rtall tall σ) hr hr0 w δt),
      (∀ j, (∀ b e, j ≠ .plug b e) → Q.T j = t j - f) ∧
      ∀ b e, Q.T (.plug b (σ b e)) =
        t (.plug b e) - f - ![(L.pxq b (σ b e) : ℝ) - L.pxq b e, 0] := by
  obtain ⟨hF, hK, hZ, σ, hB⟩ :=
    Cfg.pocket_rigid hC hG hPl hτ hτ2 hs hτc hτj hτH hEb hρ hτM hcl hτP hrr
  have hs0 : 0 ≤ s := hC.s0
  have hKn : 0 ≤ τ * L.pt.Kn M δ := by
    have := hG.Kc0; have := hG.N0
    unfold PT.Kn; positivity
  have hN : (L.N : ℝ) = L.pt.N := by rw [pt_NQ, Rat.cast_natCast]
  have hsm : ∀ j i, |L.rT σ t f j i| ≤ δt := by
    intro j i
    cases j with
    | fLow => exact (hF i).1.trans hδf
    | fRight => exact (hF i).2.trans hδf
    | cell k => exact (hK k i).trans (by linarith)
    | ancL a => exact (hZ (.inr (a, .llo)) i).trans hδn
    | ancR a => exact (hZ (.inr (a, .rlo)) i).trans hδn
    | triL c' => exact (hZ (.inl (c', .li)) i).trans hδn
    | triR c' => exact (hZ (.inl (c', .ri)) i).trans hδn
    | plug b e' =>
      set e := (σ b).symm e' with he
      have he' : σ b e = e' := Equiv.apply_symm_apply _ _
      have h1 := hB b e i
      rw [he', pt_px, pt_px] at h1
      set d : P := ![(L.pxq b e' : ℝ) - L.pxq b e, 0] with hd
      have hdi : |d i| ≤ L.N := by
        rw [hN]
        have := PT.px_abs_sub hG.cov.grid hPl b e e'
        rw [pt_px, pt_px] at this
        fin_cases i
        · simpa [hd] using this
        · simp [hd]
      have e1 : L.rT σ t f (.plug b e') i =
          (t (.plug b e) - f - (1 - s) • d) i - s * d i := by
        simp only [rT, ← he, ← hd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [e1]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hs0]
      have := mul_le_mul_of_nonneg_left hdi hs0
      exact (add_le_add h1 this).trans hδp
  refine ⟨σ, PPlace.relabel σ (fun k k' h => ?_) (fun k => ?_) hsm,
    fun j hj => PLay.rT_of_ne σ t f hj, fun b e => PLay.rT_plug σ t f b e⟩
  · have := hpc k k' h
    rwa [hSet_shift, hSet_shift, hO, hO] at this
  · have := hfr k
    rwa [hSet_shift, hSet_shift, hO] at this

/-- `exists_pplace` from the disjointness of all placed pieces (`placed`, Per/Lock.lean), the left
frame at `f ∈ {f₁, f₂}`. -/
theorem exists_pplace_lock (hP : L.POK) (tall : Fin L.nB → Fin 2 → Bool) (hr : ℚ) (hr0 : 0 < hr)
    {w δt : ℝ} {O : PPc L.pt → RRep} {OB : RRep} {f₁ f₂ tB : P} {t : PPc L.pt → P} {f : P}
    (hO : ∀ k, HSet (O k) = L.oset hP tall hr hr0 k)
    (hdisj : Disj (placed w L.N O OB f₁ f₂ t tB)) (hf : f = f₁ ∨ f = f₂)
    {c : PPc L.pt → P} {s r : ℝ}
    (hC : ({ t := fun k => t k - f, c := c, s := s } : Cfg L.pt).OK r)
    {β gm δ M wm κ Vs τ : ℝ} (hG : L.pt.Good β gm δ M wm κ Vs) (hPl : L.pt.PlugOK δ)
    (hτ : 0 < τ) (hτ2 : τ ≤ 1 / 2) (hs : s ≤ τ ^ 2) (hτc : τ * L.pt.Kc M δ ≤ wm / 2)
    (hτj : τ * L.pt.Kc (M ^ 2 + 12 * M + 5) δ ≤ wm / 2)
    (hτH : τ * L.pt.KH M ≤ 1 / 16) (hEb : L.pt.Eb M δ τ Vs ≤ κ / 4)
    (hρ : τ * L.pt.Kj M δ ≤ 1 / 10) (hτM : τ * M ≤ 1 / 10)
    (hcl : 12 * L.pt.Eb M δ τ Vs + 4 * L.pt.N * τ ^ 2 ≤ 1 / 10)
    (hτP : τ * L.pt.Kc (M ^ 2 + 12 * M + 5) δ * M < L.pt.pl)
    (hrr : 4 * (τ * M * (L.pt.Kc (M ^ 2 + 12 * M + 5) δ + 1)) < r)
    (hδf : τ * L.pt.Kf M ≤ δt) (hδn : 12 * L.pt.Eb M δ τ Vs + τ * L.pt.Kn M δ ≤ δt)
    (hδp : 12 * L.pt.Eb M δ τ Vs + 4 * L.pt.N * τ ^ 2 +
      τ * M * (L.pt.Kc (M ^ 2 + 12 * M + 5) δ + 1) + s * L.N ≤ δt) :
    ∃ (σ : Fin L.nB → Equiv.Perm (Fin 2)) (Q : PPlace L hP (L.rtall tall σ) hr hr0 w δt),
      (∀ j, (∀ b e, j ≠ .plug b e) → Q.T j = t j - f) ∧
      ∀ b e, Q.T (.plug b (σ b e)) =
        t (.plug b e) - f - ![(L.pxq b (σ b e) : ℝ) - L.pxq b e, 0] :=
  exists_pplace hP tall hr hr0 hO (fun k k' h => hdisj (.pc k) (.pc k') (fun e => h (LPc.pc.inj e)))
    (fun k => hf.elim (fun e => e ▸ hdisj .fr1 (.pc k) nofun) (fun e => e ▸ hdisj .fr2 (.pc k) nofun))
    hC hG hPl hτ hτ2 hs hτc hτj hτH hEb hρ hτM hcl hτP hrr hδf hδn hδp

end PLay

end

end Hull.Per
