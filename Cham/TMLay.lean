import Cham.TMSys

/-!
# The layout of an instance, by machine: the context

The context of an instance collects the blocks (as tuples), the sizes `|lin|`, `nT`, `W`, `H`,
`n`, the base `N`, the scale `τ = N^{-Kτ}` and the parameters `par k = N^{-k}` for
`k < K₀ = (W + 1)(H + 1)`. The powers are computed with exponents bounded by a polynomial in the
input length (`kBound`).
-/

namespace Hull.Cham.TM

open ConnLean Sig Lay

abbrev encCs : List InvConstraint → List Bool := encList InvConstraint.code

/-- A block as a tuple `(tag, test, r, t, σ)`. -/
abbrev BlkP := ℕ × LinP × ℕ × ℕ × Bool
abbrev encBlkP : BlkP → List Bool :=
  encProd encNat (encProd encLinP (encProd encNat (encProd encNat encBool)))

lemma splitBlkP : HasPolySplitter encBlkP :=
  HasPolySplitter.prod (HasPolySplitter.prod (HasPolySplitter.prod (HasPolySplitter.prod splitEncBool)))

def lin0 : LinP := (0, 0, [])

def blkP : Blk → BlkP
  | .lin l => (0, linP l, 0, 0, false)
  | .fP r t σ => (1, lin0, r, t, σ)
  | .fB r t σ => (2, lin0, r, t, σ)

/-- The tuple of a missing block. -/
def blkNone : BlkP := (3, lin0, 0, 0, false)

def fBlks (f : ℕ × ℕ) : List BlkP :=
  [(1, lin0, f.1, f.2, true), (2, lin0, f.1, f.2, true), (1, lin0, f.1, f.2, false),
    (2, lin0, f.1, f.2, false)]

theorem blocks_map (S : Sys) :
    (blocks S).map blkP = (S.lin.map linP).map (fun l => (0, l, 0, 0, false)) ++ S.fs.flatMap fBlks := by
  simp [blocks, List.map_flatMap, blkP, Function.comp_def]; rfl

/-- The instance's system and size. -/
def Sof (cs : List InvConstraint) : Sys := sys (Lay.nz cs)
def nOf (cs : List InvConstraint) : ℕ := B * (Lay.nz cs).length

/-- **The context.** -/
structure Ctx where
  bl : List BlkP
  lL : ℕ
  nT : ℕ
  W : ℕ
  H : ℕ
  n : ℕ
  N : ℕ
  τ : ℚ
  pl : List ℚ

def Ctx.toP (c : Ctx) :=
  (c.bl, c.lL, c.nT, c.W, c.H, c.n, c.N, c.τ, c.pl)

abbrev encCtx (c : Ctx) : List Bool :=
  encProd (encList encBlkP) (encProd encNat (encProd encNat (encProd encNat (encProd encNat
    (encProd encNat (encProd encNat (encProd encRat (encList encRat)))))))) c.toP

lemma splitCtx : HasPolySplitter encCtx :=
  HasPolySplitter.of_map Ctx.toP (fun _ => rfl)
    (HasPolySplitter.prod (HasPolySplitter.prod (HasPolySplitter.prod (HasPolySplitter.prod
      (HasPolySplitter.prod (HasPolySplitter.prod (HasPolySplitter.prod (HasPolySplitter.prod
        (splitEncList splitEncRat)))))))))

def ctxOf (cs : List InvConstraint) : Ctx :=
  ⟨(blocks (Sof cs)).map blkP, (Sof cs).lin.length, nT (Sof cs), W (Sof cs), H (nOf cs), nOf cs,
    Nb (Sof cs) (nOf cs), τo (Sof cs) (nOf cs),
    (List.range ((W (Sof cs) + 1) * (H (nOf cs) + 1))).map (par (Sof cs) (nOf cs))⟩

/-! ## Projections -/

section Proj

variable {γ : Type} {eg : γ → List Bool} {c : γ → Ctx}

lemma ctxP : PolyTM encCtx (encProd (encList encBlkP) (encProd encNat (encProd encNat (encProd encNat
    (encProd encNat (encProd encNat (encProd encNat (encProd encRat (encList encRat))))))))) Ctx.toP :=
  PolyTM.reindex (fun _ => rfl)

lemma blT (h : PolyTM eg encCtx c) : PolyTM eg (encList encBlkP) (fun x => (c x).bl) :=
  fstT (PolyTM.comp h ctxP)
lemma lLT (h : PolyTM eg encCtx c) : PolyTM eg encNat (fun x => (c x).lL) :=
  fstT (sndT (PolyTM.comp h ctxP))
lemma nTT (h : PolyTM eg encCtx c) : PolyTM eg encNat (fun x => (c x).nT) :=
  fstT (sndT (sndT (PolyTM.comp h ctxP)))
lemma WT (h : PolyTM eg encCtx c) : PolyTM eg encNat (fun x => (c x).W) :=
  fstT (sndT (sndT (sndT (PolyTM.comp h ctxP))))
lemma HT (h : PolyTM eg encCtx c) : PolyTM eg encNat (fun x => (c x).H) :=
  fstT (sndT (sndT (sndT (sndT (PolyTM.comp h ctxP)))))
lemma nT' (h : PolyTM eg encCtx c) : PolyTM eg encNat (fun x => (c x).n) :=
  fstT (sndT (sndT (sndT (sndT (sndT (PolyTM.comp h ctxP))))))
lemma NT (h : PolyTM eg encCtx c) : PolyTM eg encNat (fun x => (c x).N) :=
  fstT (sndT (sndT (sndT (sndT (sndT (sndT (PolyTM.comp h ctxP)))))))
lemma τT (h : PolyTM eg encCtx c) : PolyTM eg encRat (fun x => (c x).τ) :=
  fstT (sndT (sndT (sndT (sndT (sndT (sndT (sndT (PolyTM.comp h ctxP))))))))
lemma plT (h : PolyTM eg encCtx c) : PolyTM eg (encList encRat) (fun x => (c x).pl) :=
  sndT (sndT (sndT (sndT (sndT (sndT (sndT (sndT (PolyTM.comp h ctxP))))))))

end Proj

/-! ## The size bound -/

/-- The size measure `M`. -/
def Mof (Q1 Q2 : Polynomial ℕ) (cs : List InvConstraint) : ℕ :=
  Q1.eval (encCs cs).length + Q2.eval (encCs cs).length + (encCs cs).length + 2

/-- A bound on the sizes in terms of the input length. -/
theorem sizes_le {Q1 Q2 : Polynomial ℕ}
    (h1 : ∀ cs, (encList encLinP ((Sof cs).lin.map linP)).length ≤ Q1.eval (encCs cs).length)
    (h2 : ∀ cs, (encList encFT (Sof cs).fs).length ≤ Q2.eval (encCs cs).length) (cs : List InvConstraint) :
    nB (Sof cs) ≤ 5 * Mof Q1 Q2 cs ∧ nOf cs ≤ 15 * Mof Q1 Q2 cs ∧ nT (Sof cs) ≤ 4 * Mof Q1 Q2 cs := by
  have hM : Mof Q1 Q2 cs =
      Q1.eval (encCs cs).length + Q2.eval (encCs cs).length + (encCs cs).length + 2 := rfl
  have a1 := encList_length_ge encLinP ((Sof cs).lin.map linP)
  have a2 := encList_length_ge encFT (Sof cs).fs
  have a3 := encList_length_ge InvConstraint.code cs
  have b1 := h1 cs
  have b2 := h2 cs
  rw [List.length_map] at a1
  have hnz : (Lay.nz cs).length ≤ cs.length + 1 := by
    unfold Lay.nz; split_ifs with h
    · subst h; simp
    · omega
  have hnB : nB (Sof cs) = (Sof cs).lin.length + 4 * (Sof cs).fs.length := by
    unfold nB blocks
    simp only [List.length_append, List.length_map, List.length_flatMap, List.length_cons,
      List.length_nil]
    simp
    ring
  have hc : (encCs cs).length = (encList InvConstraint.code cs).length := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hnB]; omega
  · unfold nOf; show B * _ ≤ _; rw [show B = 15 from rfl]; omega
  · unfold nT; omega

theorem Km_le_M {W H M : ℕ} (hW : W ≤ 60 * M + 1) (hH : H ≤ 45 * M + 4) (hM : 1 ≤ M) :
    (W + 1) * (H + 1) ≤ 3100 * M ^ 2 := by
  have h1 : W + 1 ≤ 62 * M := by omega
  have h2 : H + 1 ≤ 50 * M := by omega
  calc (W + 1) * (H + 1) ≤ (62 * M) * (50 * M) := Nat.mul_le_mul h1 h2
    _ = 3100 * M ^ 2 := by ring

theorem Nb_le_M {nT W H M : ℕ} (hW : W ≤ 60 * M + 1) (hH : H ≤ 45 * M + 4) (hT : nT ≤ 4 * M)
    (hM : 1 ≤ M) :
    10 ^ 4 * (1760 * (nT + 1) * ((H - 1) * (W - 1) + 1)) * ((W + 1) * (H + 1)) ^ 2 ≤
      10 ^ 4 * 1760 * 5 * 3100 ^ 3 * M ^ 7 := by
  have hK := Km_le_M hW hH hM
  have hT' : nT + 1 ≤ 5 * M := by omega
  have hd : (H - 1) * (W - 1) + 1 ≤ (W + 1) * (H + 1) := by
    have : (H - 1) * (W - 1) ≤ H * W := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    nlinarith
  generalize (W + 1) * (H + 1) = K at *
  generalize (H - 1) * (W - 1) + 1 = D at *
  calc 10 ^ 4 * (1760 * (nT + 1) * D) * K ^ 2 ≤ 10 ^ 4 * (1760 * (5 * M) * K) * K ^ 2 := by
        gcongr
    _ = 10 ^ 4 * 1760 * 5 * (M * K ^ 3) := by ring
    _ ≤ 10 ^ 4 * 1760 * 5 * (M * (3100 * M ^ 2) ^ 3) := by gcongr
    _ = 10 ^ 4 * 1760 * 5 * 3100 ^ 3 * M ^ 7 := by ring

/-- The polynomial bound on the exponents. -/
noncomputable def kBound (Q1 Q2 : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C (1000 * (10 ^ 4 * 1760 * 5 * 3100 ^ 3) ^ 2 + 3100) *
    (Q1 + Q2 + Polynomial.X + Polynomial.C 2) ^ 14

theorem exps_le {Q1 Q2 : Polynomial ℕ}
    (h1 : ∀ cs, (encList encLinP ((Sof cs).lin.map linP)).length ≤ Q1.eval (encCs cs).length)
    (h2 : ∀ cs, (encList encFT (Sof cs).fs).length ≤ Q2.eval (encCs cs).length) (cs : List InvConstraint) :
    Kτ (Sof cs) (nOf cs) ≤ (kBound Q1 Q2).eval (encCs cs).length ∧
      (W (Sof cs) + 1) * (H (nOf cs) + 1) ≤ (kBound Q1 Q2).eval (encCs cs).length := by
  obtain ⟨a, b, c⟩ := sizes_le h1 h2 cs
  have hMd : Mof Q1 Q2 cs =
      Q1.eval (encCs cs).length + Q2.eval (encCs cs).length + (encCs cs).length + 2 := rfl
  rw [hMd] at a b c
  have hev : (kBound Q1 Q2).eval (encCs cs).length =
      (1000 * (10 ^ 4 * 1760 * 5 * 3100 ^ 3) ^ 2 + 3100) *
        (Q1.eval (encCs cs).length + Q2.eval (encCs cs).length + (encCs cs).length + 2) ^ 14 := by
    simp [kBound]
  rw [hev]
  have hM : 1 ≤ Q1.eval (encCs cs).length + Q2.eval (encCs cs).length + (encCs cs).length + 2 := by
    omega
  generalize Q1.eval (encCs cs).length + Q2.eval (encCs cs).length + (encCs cs).length + 2 = M at *
  have hW : W (Sof cs) ≤ 60 * M + 1 := by unfold W; omega
  have hH : H (nOf cs) ≤ 45 * M + 4 := by unfold H; omega
  have hN := Nb_le_M hW hH c hM
  have hK := Km_le_M hW hH hM
  have hNb : Nb (Sof cs) (nOf cs) ≤ 10 ^ 4 * 1760 * 5 * 3100 ^ 3 * M ^ 7 := by
    unfold Nb Dlam; exact hN
  generalize W (Sof cs) = w at *
  generalize H (nOf cs) = h at *
  have hM14 : M ^ 2 ≤ M ^ 14 := Nat.pow_le_pow_right hM (by norm_num)
  constructor
  · unfold Kτ
    generalize Nb (Sof cs) (nOf cs) = N at *
    calc 1000 * N ^ 2 ≤ 1000 * (10 ^ 4 * 1760 * 5 * 3100 ^ 3 * M ^ 7) ^ 2 := by gcongr
      _ = 1000 * (10 ^ 4 * 1760 * 5 * 3100 ^ 3) ^ 2 * M ^ 14 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · calc (w + 1) * (h + 1) ≤ 3100 * M ^ 2 := hK
      _ ≤ 3100 * M ^ 14 := Nat.mul_le_mul_left _ hM14
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

/-! ## The context machine -/

theorem W_eq (cs : List InvConstraint) : W (Sof cs) = 12 * ((blocks (Sof cs)).map blkP).length + 1 := by
  unfold W nB; simp

theorem nOf_eq (cs : List InvConstraint) : nOf cs = 15 * (nzT cs).length := by
  unfold nOf nzT; rw [List.length_map]; rfl

theorem τo_eq' (cs : List InvConstraint) :
    τo (Sof cs) (nOf cs) = 1 / ((Nb (Sof cs) (nOf cs) ^ (1000 * Nb (Sof cs) (nOf cs) ^ 2) : ℕ) : ℚ) := by
  unfold τo par Kτ; rw [one_div_pow]; push_cast; rfl

theorem pl_eq (cs : List InvConstraint) :
    (List.range ((W (Sof cs) + 1) * (H (nOf cs) + 1))).map (par (Sof cs) (nOf cs)) =
      (List.range ((W (Sof cs) + 1) * (H (nOf cs) + 1))).map (fun k =>
        1 / ((Nb (Sof cs) (nOf cs) ^ (min k ((W (Sof cs) + 1) * (H (nOf cs) + 1))) : ℕ) : ℚ)) := by
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  rw [min_eq_left hk.le]
  unfold par; rw [one_div_pow]; push_cast; rfl

lemma linTM' : PolyTM encCs (encList encLinP) (fun cs => (Sof cs).lin.map linP) := sysLinTM
lemma fsTM : PolyTM encCs (encList encFT) (fun cs => (Sof cs).fs) := sysFsTM

lemma blTM : PolyTM encCs (encList encBlkP) (fun cs => (blocks (Sof cs)).map blkP) := by
  have h1 : PolyTM encCs (encList encBlkP)
      (fun cs => ((Sof cs).lin.map linP).map (fun l => ((0 : ℕ), l, (0 : ℕ), (0 : ℕ), false))) :=
    mapT (ea := encNat) (f := fun (_ : ℕ) l => ((0 : ℕ), l, (0 : ℕ), (0 : ℕ), false)) splitLinP (cT 0)
      linTM' (pairT (cT 0) (pairT PolyTM.snd (pairT (cT 0) (pairT (cT 0) (cT false)))))
  have h2 : PolyTM encCs (encList encBlkP) (fun cs => (Sof cs).fs.flatMap fBlks) := by
    have hf : PolyTM (encProd encNat encFT) (encList encBlkP) (fun p => fBlks p.2) := by
      have a : PolyTM (encProd encNat encFT) encNat (fun p => p.2.1) := fstT PolyTM.snd
      have b : PolyTM (encProd encNat encFT) encNat (fun p => p.2.2) := sndT PolyTM.snd
      exact consT (pairT (cT 1) (pairT (cT lin0) (pairT a (pairT b (cT true)))))
        (consT (pairT (cT 2) (pairT (cT lin0) (pairT a (pairT b (cT true)))))
          (consT (pairT (cT 1) (pairT (cT lin0) (pairT a (pairT b (cT false)))))
            (consT (pairT (cT 2) (pairT (cT lin0) (pairT a (pairT b (cT false))))) (cT []))))
    exact flatMapT (ea := encNat) (f := fun (_ : ℕ) f => fBlks f) splitFT (cT 0) fsTM hf
  exact PolyTM.of_eq (fun cs => (blocks_map _).symm) (appT h1 h2)

lemma lLTM : PolyTM encCs encNat (fun cs => (Sof cs).lin.length) :=
  PolyTM.of_eq (fun cs => by simp) (lenT splitLinP linTM')

lemma nTTM : PolyTM encCs encNat (fun cs => nT (Sof cs)) :=
  PolyTM.of_eq (fun _ => rfl) (mulT (cT 4) (lenT splitFT fsTM))

lemma WTM : PolyTM encCs encNat (fun cs => W (Sof cs)) :=
  PolyTM.of_eq (fun cs => (W_eq cs).symm) (addT (mulT (cT 12) (lenT splitBlkP blTM)) (cT 1))

lemma nTM : PolyTM encCs encNat nOf :=
  PolyTM.of_eq (fun cs => (nOf_eq cs).symm) (mulT (cT 15) (lenT splitTup nzTM))

lemma HTM : PolyTM encCs encNat (fun cs => H (nOf cs)) :=
  PolyTM.of_eq (fun _ => rfl) (addT (mulT (cT 3) nTM) (cT 4))

lemma KmTM : PolyTM encCs encNat (fun cs => (W (Sof cs) + 1) * (H (nOf cs) + 1)) :=
  mulT (addT WTM (cT 1)) (addT HTM (cT 1))

theorem Nb_eq (cs : List InvConstraint) :
    10 ^ 4 * (1760 * (nT (Sof cs) + 1) * ((H (nOf cs) - 1) * (W (Sof cs) - 1) + 1)) *
      ((W (Sof cs) + 1) * (H (nOf cs) + 1) * ((W (Sof cs) + 1) * (H (nOf cs) + 1))) =
    Nb (Sof cs) (nOf cs) := by
  unfold Nb Dlam; rw [sq]

lemma NTM : PolyTM encCs encNat (fun cs => Nb (Sof cs) (nOf cs)) := by
  have h := mulT (mulT (cT (10 ^ 4)) (mulT (mulT (cT 1760) (addT nTTM (cT 1)))
      (addT (mulT (subT HTM (cT 1)) (subT WTM (cT 1))) (cT 1)))) (mulT KmTM KmTM)
  exact PolyTM.of_eq Nb_eq h

lemma τTM : PolyTM encCs encRat (fun cs => τo (Sof cs) (nOf cs)) := by
  obtain ⟨Q1, hQ1⟩ := PolyTM.output_poly linTM'
  obtain ⟨Q2, hQ2⟩ := PolyTM.output_poly fsTM
  have hE := exps_le (Q1 := Q1) (Q2 := Q2) hQ1 hQ2
  have hp := PolyTM.natPow_on NTM (mulT (cT 1000) (mulT NTM NTM)) (kBound Q1 Q2) (fun cs => by
    have := (hE cs).1; unfold Kτ at this; rw [sq] at this; exact this)
  refine PolyTM.of_eq (fun cs => ?_) (rdivT (cT 1) (castT hp))
  rw [τo_eq', sq]

lemma minTM : PolyTM (encProd encCs encNat) encNat
    (fun p => min p.2 ((W (Sof p.1) + 1) * (H (nOf p.1) + 1))) :=
  PolyTM.of_eq (fun p => by
      by_cases h : p.2 ≤ (W (Sof p.1) + 1) * (H (nOf p.1) + 1)
      · simp [h]
      · simp [h, min_eq_right (le_of_not_ge h)])
    (iteT (bleT PolyTM.snd (onFst KmTM)) PolyTM.snd (onFst KmTM))

theorem pow_bound {Q1 Q2 : Polynomial ℕ}
    (h1 : ∀ cs, (encList encLinP ((Sof cs).lin.map linP)).length ≤ Q1.eval (encCs cs).length)
    (h2 : ∀ cs, (encList encFT (Sof cs).fs).length ≤ Q2.eval (encCs cs).length)
    (p : List InvConstraint × ℕ) :
    min p.2 ((W (Sof p.1) + 1) * (H (nOf p.1) + 1)) ≤
      (kBound Q1 Q2).eval (encProd encCs encNat p).length := by
  have hE := (exps_le h1 h2 p.1).2
  have hl : (encCs p.1).length ≤ (encProd encCs encNat p).length := by
    rw [encProd_length]; omega
  exact le_trans (min_le_right _ _) (le_trans hE (poly_eval_mono _ hl))

lemma powTM : PolyTM (encProd encCs encNat) encNat
    (fun p => Nb (Sof p.1) (nOf p.1) ^ (min p.2 ((W (Sof p.1) + 1) * (H (nOf p.1) + 1)))) := by
  obtain ⟨Q1, hQ1⟩ := PolyTM.output_poly linTM'
  obtain ⟨Q2, hQ2⟩ := PolyTM.output_poly fsTM
  have hN : PolyTM (encProd encCs encNat) encNat (fun p => Nb (Sof p.1) (nOf p.1)) := onFst NTM
  exact PolyTM.natPow_on hN minTM (kBound Q1 Q2) (pow_bound hQ1 hQ2)

lemma rangeTM : PolyTM encCs (encList encNat)
    (fun cs => List.range ((W (Sof cs) + 1) * (H (nOf cs) + 1))) := by
  obtain ⟨Q1, hQ1⟩ := PolyTM.output_poly linTM'
  obtain ⟨Q2, hQ2⟩ := PolyTM.output_poly fsTM
  have hE := exps_le (Q1 := Q1) (Q2 := Q2) hQ1 hQ2
  exact PolyTM.listRange KmTM (kBound Q1 Q2) (fun cs => (hE cs).2)

lemma plTM : PolyTM encCs (encList encRat) (fun cs =>
    (List.range ((W (Sof cs) + 1) * (H (nOf cs) + 1))).map (par (Sof cs) (nOf cs))) := by
  have he := rdivT (cT 1) (castT powTM)
  refine PolyTM.of_eq (fun cs => (pl_eq cs).symm) ?_
  exact mapT (f := fun cs k => 1 / ((Nb (Sof cs) (nOf cs) ^
    (min k ((W (Sof cs) + 1) * (H (nOf cs) + 1))) : ℕ) : ℚ)) splitEncNat (PolyTM.id _) rangeTM he

lemma ctxTM : PolyTM encCs encCtx ctxOf :=
  PolyTM_of_out (g := Ctx.toP) (fun _ => rfl)
    (pairT blTM (pairT lLTM (pairT nTTM (pairT WTM (pairT HTM (pairT nTM (pairT NTM (pairT τTM plTM))))))))

end Hull.Cham.TM
