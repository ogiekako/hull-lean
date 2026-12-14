import GuessALS
open ConnLean

/-!
# A guessed integer CBP reduces to ALS: polynomial time

The verifier `V` and the instance `instOf` are computed by `PolyTM` combinators. Index ranges are
lists `range D` kept in the context, so that powers `2^k` with `k ≤ D` are polynomial in the
context length.
-/

namespace Hull.Lower

open Hull.Rel (Mof bof addTM mulTM cTM reTM imTM)

variable {α : Type} {e : α → List Bool}

lemma natDivTM {f g : α → ℕ} (hf : PolyTM e encNat f) (hg : PolyTM e encNat g) :
    PolyTM e encNat (fun a => f a / g a) := PolyTM.comp₂ hf hg PolyTM.natDiv

lemma natModTM {f g : α → ℕ} (hf : PolyTM e encNat f) (hg : PolyTM e encNat g) :
    PolyTM e encNat (fun a => f a % g a) := PolyTM.comp₂ hf hg PolyTM.natMod

lemma natSubTM {f g : α → ℕ} (hf : PolyTM e encNat f) (hg : PolyTM e encNat g) :
    PolyTM e encNat (fun a => f a - g a) := PolyTM.comp₂ hf hg PolyTM.natSub

lemma natLtTM {f g : α → ℕ} (hf : PolyTM e encNat f) (hg : PolyTM e encNat g) :
    PolyTM e encBool (fun a => decide (f a < g a)) := PolyTM.comp₂ hf hg PolyTM.natBlt

lemma natEqTM {f g : α → ℕ} (hf : PolyTM e encNat f) (hg : PolyTM e encNat g) :
    PolyTM e encBool (fun a => f a == g a) := PolyTM.comp₂ hf hg PolyTM.natBeq

lemma toNatTM {z : α → ℤ} (hz : PolyTM e encInt z) : PolyTM e encNat (fun a => (z a).toNat) := by
  have hneg : PolyTM e encBool (fun a => decide (z a < 0)) :=
    PolyTM.comp₂ hz (PolyTM.const e encInt 0) PolyTM.intBlt
  refine PolyTM.of_eq (fun a => ?_) (PolyTM.ite hneg (cTM 0) (hz.comp PolyTM.intNatAbs))
  by_cases h : z a < 0
  · simp [h]; omega
  · simp [h]; omega

lemma partTM {g : α → GaussianInt} {q : α → ℕ} (hg : PolyTM e encGaussianInt g)
    (hq : PolyTM e encNat q) : PolyTM e encNat (fun a => part (g a) (q a)) := by
  have hre := hg.comp reTM
  have him := hg.comp imTM
  have h := PolyTM.ite (natEqTM hq (cTM 0)) (toNatTM hre)
    (PolyTM.ite (natEqTM hq (cTM 1)) (toNatTM (hre.comp PolyTM.intNeg))
      (PolyTM.ite (natEqTM hq (cTM 2)) (toNatTM him) (toNatTM (him.comp PolyTM.intNeg))))
  refine PolyTM.of_eq (fun a => ?_) h
  rcases hqa : q a with _ | _ | _ | n <;> simp [part]

lemma entryLTM {M : α → List (List GaussianInt)} {r i : α → ℕ}
    (hM : PolyTM e (encList (encList encGaussianInt)) M) (hr : PolyTM e encNat r)
    (hi : PolyTM e encNat i) : PolyTM e encGaussianInt (fun a => entryL (M a) (r a) (i a)) :=
  PolyTM.comp₂ (PolyTM.comp₂ hM hr (PolyTM.listGetD (splitEncList splitEncGaussianInt) []))
    hi (PolyTM.listGetD splitEncGaussianInt 0)

lemma testBitTM {n k : α → ℕ} (hn : PolyTM e encNat n) (hk : PolyTM e encNat k) :
    PolyTM e encBool (fun a => (n a).testBit (k a)) := PolyTM.comp₂ hn hk PolyTM.natTestBit

lemma bitAtTM {D cap j : α → ℕ} {M : α → List (List GaussianInt)} {bb : α → List GaussianInt}
    (hD : PolyTM e encNat D) (hM : PolyTM e (encList (encList encGaussianInt)) M)
    (hb : PolyTM e (encList encGaussianInt) bb) (hcap : PolyTM e encNat cap)
    (hj : PolyTM e encNat j) :
    PolyTM e encBool (fun a => bitAt (D a) (M a) (bb a) (cap a) (j a)) := by
  have hB : PolyTM e encNat (fun a => blk (D a)) := mulTM (cTM 4) hD
  have hE : PolyTM e encNat (fun a => D a * D a * blk (D a)) := mulTM (mulTM hD hD) hB
  have hC : PolyTM e encNat (fun a => capBase (D a)) := addTM hE (mulTM hD hB)
  have h1 := testBitTM (partTM (entryLTM hM (natDivTM (natDivTM hj hB) hD)
      (natModTM (natDivTM hj hB) hD)) (natDivTM (natModTM hj hB) hD)) (natModTM hj hD)
  have hj' := natSubTM hj hE
  have h2 := testBitTM (partTM (PolyTM.comp₂ hb (natDivTM hj' hB)
      (PolyTM.listGetD splitEncGaussianInt 0)) (natDivTM (natModTM hj' hB) hD)) (natModTM hj' hD)
  have h3 := testBitTM hcap (natSubTM hj hC)
  exact PolyTM.of_eq (fun a => by simp only [bitAt, decide_eq_true_eq])
    (PolyTM.ite (natLtTM hj hE) h1 (PolyTM.ite (natLtTM hj hC) h2 h3))

/-! ### The verifier -/

lemma listToBitsTM : PolyTM (encList encBool) _root_.id _root_.id := by
  have h := PolyTM.fst (eb := _root_.id) (ec := fun _ : Unit => ([] : List Bool))
  obtain ⟨m⟩ := h
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun w => ?_⟩⟩
  simpa [Hull.Tableau.encList_encBool'] using m.outputsFun (w, ())

/-- Polynomial bounds on the sizes. -/
noncomputable def DDpoly (bp Q : Polynomial ℕ) : Polynomial ℕ :=
  Q.comp (2 * Polynomial.X + 1 + bp) + 1

noncomputable def bitLenPoly : Polynomial ℕ :=
  4 * Polynomial.X ^ 3 + 4 * Polynomial.X ^ 2 + Polynomial.X

lemma bitLen_eq (D : ℕ) : bitLen D = bitLenPoly.eval D := by
  simp only [bitLen, capBase, blk, bitLenPoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
  ring

lemma DD_eq {a : Problem} (bp Q : Polynomial ℕ) (x : a.domain) :
    DD bp Q x = (DDpoly bp Q).eval (a.code x).length := by
  simp only [DD, Lw, DDpoly, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]

section V

variable {a : Problem} (bp Q : Polynomial ℕ) {f : a.domain × List Bool → IntCBP}

abbrev EX (a : Problem) := encProd a.code (_root_.id : List Bool → List Bool)

lemma pOfTM (hf : PolyTM (EX a) IntCBP.code f) :
    PolyTM (EX a) IntCBP.code (fun q => pOf bp f q.1 q.2) := by
  have hx : PolyTM (EX a) a.code Prod.fst := PolyTM.fst
  have hN : PolyTM (EX a) encNat (fun q => (a.code q.1).length) := hx.comp (PolyTM.encLen a.code)
  have hLw : PolyTM (EX a) encNat (fun q => Lw bp q.1) := Hull.Tableau.polyEvalTM bp hN
  have hzl : PolyTM (EX a) (encList encBool) Prod.snd :=
    (PolyTM.snd (eb := a.code) (ec := _root_.id)).comp Hull.Tableau.bitsToListTM
  have htake := PolyTM.comp₂ hzl hLw (PolyTM.listTake splitEncBool)
  have hy : PolyTM (EX a) (EX a) (fun q => (q.1, q.2.take (Lw bp q.1))) :=
    PolyTM.pair hx (htake.comp listToBitsTM)
  exact PolyTM.of_eq (fun _ => rfl) (hy.comp hf)

lemma VTM (hf : PolyTM (EX a) IntCBP.code f) : PolyTM (EX a) encBool (V bp f Q) := by
  have hx : PolyTM (EX a) a.code Prod.fst := PolyTM.fst
  have hN : PolyTM (EX a) encNat (fun q => (a.code q.1).length) := hx.comp (PolyTM.encLen a.code)
  have hLw : PolyTM (EX a) encNat (fun q => Lw bp q.1) := Hull.Tableau.polyEvalTM bp hN
  have hDD : PolyTM (EX a) encNat (fun q => DD bp Q q.1) :=
    PolyTM.of_eq (fun q => (DD_eq bp Q q.1).symm) (Hull.Tableau.polyEvalTM (DDpoly bp Q) hN)
  have hzl : PolyTM (EX a) (encList encBool) Prod.snd :=
    (PolyTM.snd (eb := a.code) (ec := _root_.id)).comp Hull.Tableau.bitsToListTM
  have hP := (pOfTM bp hf).comp Hull.Rel.parseTM
  have h1 := hP.comp (PolyTM.snd_cat splitEncUnary)
  have hM : PolyTM (EX a) (encList (encList encGaussianInt)) (fun q => Mof (pOf bp f q.1 q.2)) :=
    h1.comp (PolyTM.fst_cat (splitEncList (splitEncList splitEncGaussianInt)))
  have h2 := h1.comp (PolyTM.snd_cat (splitEncList (splitEncList splitEncGaussianInt)))
  have hb : PolyTM (EX a) (encList encGaussianInt) (fun q => bof (pOf bp f q.1 q.2)) :=
    h2.comp (PolyTM.fst_cat (splitEncList splitEncGaussianInt))
  have hcap : PolyTM (EX a) encNat (fun q => (pOf bp f q.1 q.2).cap) :=
    h2.comp (PolyTM.snd_cat (splitEncList splitEncGaussianInt))
  -- the filtered positions
  let E2 := encProd (EX a) encNat
  have f1 : PolyTM E2 (EX a) Prod.fst := PolyTM.fst
  have hj : PolyTM E2 encNat Prod.snd := PolyTM.snd
  have hzj : PolyTM E2 encBool (fun r => r.1.2.getD (Lw bp r.1.1 + r.2) false) :=
    PolyTM.comp₂ (f1.comp hzl) (addTM (f1.comp hLw) hj) (PolyTM.listGetD splitEncBool false)
  have hbit := bitAtTM (f1.comp hDD) (f1.comp hM) (f1.comp hb) (f1.comp hcap) hj
  have hpred : PolyTM E2 encBool (fun r => !(r.1.2.getD (Lw bp r.1.1 + r.2) false ==
      bitAt (DD bp Q r.1.1) (Mof (pOf bp f r.1.1 r.1.2)) (bof (pOf bp f r.1.1 r.1.2))
        (pOf bp f r.1.1 r.1.2).cap r.2)) :=
    (PolyTM.comp₂ hzj hbit PolyTM.beqBool).comp PolyTM.bnot
  have hfil := PolyTM.listFilter (pred := fun (q : a.domain × List Bool) (j : ℕ) =>
    !(q.2.getD (Lw bp q.1 + j) false == bitAt (DD bp Q q.1) (Mof (pOf bp f q.1 q.2))
      (bof (pOf bp f q.1 q.2)) (pOf bp f q.1 q.2).cap j)) splitEncNat hpred
  have hR : PolyTM (EX a) (encList encNat) (fun q => List.range (bitLen (DD bp Q q.1))) := by
    have hbl : PolyTM (EX a) encNat (fun q => bitLen (DD bp Q q.1)) :=
      PolyTM.of_eq (fun q => (bitLen_eq _).symm) (Hull.Tableau.polyEvalTM bitLenPoly hDD)
    refine PolyTM.listRange hbl (bitLenPoly.comp (DDpoly bp Q)) fun q => ?_
    rw [bitLen_eq, DD_eq, ← Polynomial.eval_comp]
    refine poly_eval_mono _ ?_
    simp only [EX, encProd, encPair_length]
    omega
  have h := PolyTM.comp₂ (PolyTM.id (EX a)) hR hfil
  exact PolyTM.of_eq (fun _ => rfl) (h.comp (PolyTM.listIsEmpty encNat))

end V

/-! ### The instance -/

section Inst

open Hull.Tableau (consTM singleTM nilTM appTM constFlatMap encLit encCl splitLit splitCl pairTM)

variable {a : Problem} (bp Q : Polynomial ℕ)

/-- A context from which `x` is computed, with `x` no longer than the context. -/
structure Ctx (e : α → List Bool) (X : α → a.domain) : Prop where
  tm : PolyTM e a.code X
  len : ∀ c, (a.code (X c)).length ≤ (e c).length

lemma Ctx.ext {X : α → a.domain} (h : Ctx e X) :
    Ctx (encProd e encNat) (fun c => X c.1) :=
  ⟨PolyTM.fst.comp h.tm, fun c => by
    have := h.len c.1
    simp only [encProd, encPair_length]
    omega⟩

lemma ctx_top : Ctx (a := a) a.code id := ⟨PolyTM.id a.code, fun _ => le_rfl⟩

variable {X : α → a.domain}

lemma Ctx.dTM (h : Ctx e X) : PolyTM e encNat (fun c => DD bp Q (X c)) :=
  PolyTM.of_eq (fun c => (DD_eq bp Q (X c)).symm)
    (Hull.Tableau.polyEvalTM (DDpoly bp Q) (h.tm.comp (PolyTM.encLen a.code)))

lemma Ctx.lwTM (h : Ctx e X) : PolyTM e encNat (fun c => Lw bp (X c)) :=
  Hull.Tableau.polyEvalTM bp (h.tm.comp (PolyTM.encLen a.code))

lemma Ctx.D_le (h : Ctx e X) (c : α) : DD bp Q (X c) ≤ (DDpoly bp Q).eval (e c).length := by
  rw [DD_eq]
  exact poly_eval_mono _ (h.len c)

lemma Ctx.powD (h : Ctx e X) : PolyTM e encNat (fun c => 2 ^ DD bp Q (X c)) :=
  PolyTM.natPow_on (cTM 2) (h.dTM bp Q) (DDpoly bp Q) (h.D_le bp Q)

lemma Ctx.powK (h : Ctx e X) {K : α → ℕ} (hK : PolyTM e encNat K) :
    PolyTM e encNat (fun c => 2 ^ min (K c) (DD bp Q (X c))) := by
  have hmin : PolyTM e encNat (fun c => min (K c) (DD bp Q (X c))) :=
    PolyTM.of_eq (fun c => by simp only [min_def, decide_eq_true_eq])
      (PolyTM.ite (PolyTM.comp₂ hK (h.dTM bp Q) PolyTM.natBle) hK (h.dTM bp Q))
  exact PolyTM.natPow_on (cTM 2) hmin (DDpoly bp Q) fun c =>
    (min_le_right _ _).trans (h.D_le bp Q c)

lemma Ctx.range (h : Ctx e X) : PolyTM e (encList encNat) (fun c => List.range (DD bp Q (X c))) :=
  PolyTM.listRange (h.dTM bp Q) (DDpoly bp Q) (h.D_le bp Q)

variable {pos : a.domain → ℕ → ℕ}

lemma Ctx.β (h : Ctx e X) (hpos : PolyTM (encProd a.code encNat) encNat (fun q => pos q.1 q.2))
    {J : α → ℕ} (hJ : PolyTM e encNat J) :
    PolyTM e encNat (fun c => pos (X c) (Lw bp (X c) + J c)) :=
  (PolyTM.pair h.tm (addTM (h.lwTM bp) hJ)).comp hpos

lemma intTM {f : α → ℕ} (hf : PolyTM e encNat f) : PolyTM e encInt (fun c => (f c : ℤ)) :=
  hf.comp PolyTM.intOfNat

lemma cIntTM (z : ℤ) : PolyTM e encInt (fun _ => z) := PolyTM.const e encInt z

lemma termTM {v : α → ℕ} {z : α → ℤ} (hv : PolyTM e encNat v) (hz : PolyTM e encInt z) :
    PolyTM e (encProd encNat encInt) (fun c => (v c, z c)) := PolyTM.pair hv hz

lemma formTM {t1 t2 : α → List (ℕ × ℤ)} {z : α → ℤ} (h1 : PolyTM e ALS.encTerms t1)
    (h2 : PolyTM e ALS.encTerms t2) (hz : PolyTM e encInt z) :
    PolyTM e ALS.encForm (fun c => (t1 c, t2 c, z c)) := PolyTM.pair h1 (PolyTM.pair h2 hz)

lemma intMulTM {f g : α → ℤ} (hf : PolyTM e encInt f) (hg : PolyTM e encInt g) :
    PolyTM e encInt (fun c => f c * g c) := PolyTM.comp₂ hf hg PolyTM.intMul

lemma entOffTM {D r i k : α → ℕ} (q : ℕ) (hD : PolyTM e encNat D) (hr : PolyTM e encNat r)
    (hi : PolyTM e encNat i) (hk : PolyTM e encNat k) :
    PolyTM e encNat (fun c => entOff (D c) (r c) (i c) q (k c)) :=
  PolyTM.of_eq (fun _ => rfl) (addTM (mulTM (addTM (mulTM hr hD) hi) (mulTM (cTM 4) hD))
    (addTM (mulTM (cTM q) hD) hk))

lemma pVarTM {j : α → ℕ} (w : ℕ) (hj : PolyTM e encNat j) :
    PolyTM e encNat (fun c => pVar (j c) w) :=
  PolyTM.of_eq (fun _ => rfl) (Hull.Rel.linTM (pairTM hj (cTM w)) 2 1)

lemma uVarTM {i : α → ℕ} (w : ℕ) (hi : PolyTM e encNat i) :
    PolyTM e encNat (fun c => uVar (i c) w) :=
  PolyTM.of_eq (fun _ => rfl) (Hull.Rel.linTM (pairTM hi (cTM w)) 2 0)

end Inst

section Rows

open Hull.Tableau (consTM singleTM nilTM appTM constFlatMap constMap map_eq_flatMap_single encLit
  encCl splitLit splitCl)

variable {a : Problem} (bp Q : Polynomial ℕ) {X : α → a.domain} {pos : a.domain → ℕ → ℕ}

/-- A `map` over `range D` in a context computing `x`. -/
lemma mapRangeTM {β : Type} {eb : β → List Bool} (h : Ctx e X) {g : α → ℕ → β}
    (hg : PolyTM (encProd e encNat) eb (fun c => g c.1 c.2)) :
    PolyTM e (encList eb) (fun c => (List.range (DD bp Q (X c))).map (g c)) := by
  have := s2p_flatMapOn splitEncNat (fun c k => [g c k]) (PolyTM.id e) (h.range bp Q)
    (singleTM hg)
  exact PolyTM.of_eq (fun c => (map_eq_flatMap_single _ _).symm) this

/-- A `flatMap` over `range D` in a context computing `x`. -/
lemma flatMapRangeTM {β : Type} {eb : β → List Bool} (h : Ctx e X) {g : α → ℕ → List β}
    (hg : PolyTM (encProd e encNat) (encList eb) (fun c => g c.1 c.2)) :
    PolyTM e (encList eb) (fun c => (List.range (DD bp Q (X c))).flatMap (g c)) :=
  s2p_flatMapOn splitEncNat g (PolyTM.id e) (h.range bp Q) hg

lemma rowTermsTM (h : Ctx e X) {r : α → ℕ} (hr : PolyTM e encNat r) (hh : ℕ) :
    PolyTM e ALS.encTerms (fun c => rowTerms (DD bp Q (X c)) (r c) hh) := by
  have h1 := h.ext
  have h2 := h1.ext
  have hterm : ∀ q : ℕ, PolyTM (encProd (encProd e encNat) encNat) (encProd encNat encInt)
      (fun c => (pVar (entOff (DD bp Q (X c.1.1)) (r c.1.1) c.1.2 q c.2) (wv hh q),
        sg hh q * 2 ^ DD bp Q (X c.1.1) * 2 ^ min c.2 (DD bp Q (X c.1.1)))) := fun q => by
    have hr2 : PolyTM (encProd (encProd e encNat) encNat) encNat (fun c => r c.1.1) :=
      (PolyTM.fst_of PolyTM.fst).comp hr
    have hi2 : PolyTM (encProd (encProd e encNat) encNat) encNat (fun c => c.1.2) :=
      PolyTM.snd_of PolyTM.fst
    have hk2 : PolyTM (encProd (encProd e encNat) encNat) encNat (fun c => c.2) := PolyTM.snd
    refine termTM (pVarTM _ (entOffTM q (h2.dTM bp Q) hr2 hi2 hk2)) ?_
    exact PolyTM.of_eq (fun c => by push_cast; ring)
      (intMulTM (cIntTM (sg hh q)) (intTM (mulTM (h2.powD bp Q) (h2.powK bp Q hk2))))
  have hk := fun q => mapRangeTM (g := fun (c : α × ℕ) k =>
    (pVar (entOff (DD bp Q (X c.1)) (r c.1) c.2 q k) (wv hh q),
      sg hh q * 2 ^ DD bp Q (X c.1) * 2 ^ min k (DD bp Q (X c.1)))) bp Q h1 (hterm q)
  have hq := constFlatMap (List.range 4) hk
  exact PolyTM.of_eq (fun _ => rfl) (flatMapRangeTM (g := fun c i => (List.range 4).flatMap fun q =>
    (List.range (DD bp Q (X c))).map fun k =>
      (pVar (entOff (DD bp Q (X c)) (r c) i q k) (wv hh q),
        sg hh q * 2 ^ DD bp Q (X c) * 2 ^ min k (DD bp Q (X c)))) bp Q h hq)

lemma rhsTermsTM (h : Ctx e X) (hpos : PolyTM (encProd a.code encNat) encNat (fun q => pos q.1 q.2))
    {r : α → ℕ} (hr : PolyTM e encNat r) (hh : ℕ) :
    PolyTM e ALS.encTerms (fun c => rhsTerms (DD bp Q (X c)) (fun j => pos (X c) (Lw bp (X c) + j))
      (r c) hh) := by
  have h1 := h.ext
  have hr1 : PolyTM (encProd e encNat) encNat (fun c => r c.1) := PolyTM.fst.comp hr
  have hk1 : PolyTM (encProd e encNat) encNat (fun c => c.2) := PolyTM.snd
  have hoff : ∀ q : ℕ, PolyTM (encProd e encNat) encNat
      (fun c => rhsOff (DD bp Q (X c.1)) (r c.1) q c.2) := fun q =>
    PolyTM.of_eq (fun _ => rfl) (addTM (mulTM (mulTM (h1.dTM bp Q) (h1.dTM bp Q))
      (mulTM (cTM 4) (h1.dTM bp Q))) (addTM (mulTM hr1 (mulTM (cTM 4) (h1.dTM bp Q)))
        (addTM (mulTM (cTM q) (h1.dTM bp Q)) hk1)))
  have hp := h1.powK bp Q hk1
  have hneg : PolyTM (encProd e encNat) encInt (fun c => -(2 : ℤ) ^ min c.2 (DD bp Q (X c.1))) :=
    PolyTM.of_eq (fun c => by simp only [Function.comp_apply]; push_cast; ring)
      ((intTM hp).comp PolyTM.intNeg)
  have hpos' : PolyTM (encProd e encNat) encInt (fun c => (2 : ℤ) ^ min c.2 (DD bp Q (X c.1))) :=
    PolyTM.of_eq (fun c => by push_cast; ring) (intTM hp)
  have hg := consTM (termTM (h1.β bp hpos (hoff (2 * hh))) hneg)
    (singleTM (termTM (h1.β bp hpos (hoff (2 * hh + 1))) hpos'))
  exact PolyTM.of_eq (fun _ => rfl) (flatMapRangeTM (g := fun c k =>
    [(pos (X c) (Lw bp (X c) + rhsOff (DD bp Q (X c)) (r c) (2 * hh) k), -(2 : ℤ) ^ min k (DD bp Q (X c))),
     (pos (X c) (Lw bp (X c) + rhsOff (DD bp Q (X c)) (r c) (2 * hh + 1) k),
      (2 : ℤ) ^ min k (DD bp Q (X c)))]) bp Q h hg)

lemma eqRowsTM (h : Ctx e X) (hpos : PolyTM (encProd a.code encNat) encNat (fun q => pos q.1 q.2)) :
    PolyTM e (encList ALS.encForm)
      (fun c => eqRows (DD bp Q (X c)) (fun j => pos (X c) (Lw bp (X c) + j))) := by
  have h1 := h.ext
  have hr : PolyTM (encProd e encNat) encNat (fun c => c.2) := PolyTM.snd
  have hf : ∀ hh : ℕ, PolyTM (encProd e encNat) ALS.encForm (fun c =>
      (rowTerms (DD bp Q (X c.1)) c.2 hh,
        rhsTerms (DD bp Q (X c.1)) (fun j => pos (X c.1) (Lw bp (X c.1) + j)) c.2 hh, (0 : ℤ))) :=
    fun hh => formTM (rowTermsTM bp Q h1 hr hh) (rhsTermsTM bp Q h1 hpos hr hh) (cIntTM 0)
  exact PolyTM.of_eq (fun _ => rfl) (flatMapRangeTM (g := fun c r =>
    [(rowTerms (DD bp Q (X c)) r 0,
        rhsTerms (DD bp Q (X c)) (fun j => pos (X c) (Lw bp (X c) + j)) r 0, (0 : ℤ)),
     (rowTerms (DD bp Q (X c)) r 1,
        rhsTerms (DD bp Q (X c)) (fun j => pos (X c) (Lw bp (X c) + j)) r 1, (0 : ℤ))])
    bp Q h (consTM (hf 0) (singleTM (hf 1))))

lemma prodRowsTM {P u bv : α → ℕ} (hP : PolyTM e encNat P) (hu : PolyTM e encNat u)
    (hb : PolyTM e encNat bv) :
    PolyTM e (encList ALS.encForm) (fun c => prodRows (P c) (u c) (bv c)) := by
  have t := fun (v : α → ℕ) (hv : PolyTM e encNat v) (z : ℤ) => termTM hv (cIntTM (e := e) z)
  have f1 := formTM (singleTM (t _ hP 1)) (singleTM (t _ hb (-1))) (cIntTM 0)
  have f2 := formTM (singleTM (t _ hP (-1))) (singleTM (t _ hb (-1))) (cIntTM 0)
  have f3 := formTM (consTM (t _ hP 1) (singleTM (t _ hu (-1)))) (singleTM (t _ hb 1)) (cIntTM (-1))
  have f4 := formTM (consTM (t _ hu 1) (singleTM (t _ hP (-1)))) (singleTM (t _ hb 1)) (cIntTM (-1))
  exact PolyTM.of_eq (fun _ => rfl) (consTM f1 (consTM f2 (consTM f3 (singleTM f4))))

lemma prodAllTM (h : Ctx e X) (hpos : PolyTM (encProd a.code encNat) encNat (fun q => pos q.1 q.2)) :
    PolyTM e (encList ALS.encForm)
      (fun c => prodAll (DD bp Q (X c)) (fun j => pos (X c) (Lw bp (X c) + j))) := by
  have h1 := h.ext
  have h2 := h1.ext
  have h3 := h2.ext
  let E3 := encProd (encProd (encProd e encNat) encNat) encNat
  have hr : PolyTM E3 encNat (fun c => c.1.1.2) := PolyTM.snd_of (PolyTM.fst_of PolyTM.fst)
  have hi : PolyTM E3 encNat (fun c => c.1.2) := PolyTM.snd_of PolyTM.fst
  have hk : PolyTM E3 encNat (fun c => c.2) := PolyTM.snd
  have hrows : ∀ q w : ℕ, PolyTM E3 (encList ALS.encForm) (fun c =>
      prodRows (pVar (entOff (DD bp Q (X c.1.1.1)) c.1.1.2 c.1.2 q c.2) w) (uVar c.1.2 w)
        (pos (X c.1.1.1) (Lw bp (X c.1.1.1) + entOff (DD bp Q (X c.1.1.1)) c.1.1.2 c.1.2 q c.2))) :=
    fun q w => by
      have hj := entOffTM q (h3.dTM bp Q) hr hi hk
      exact prodRowsTM (pVarTM w hj) (uVarTM w hi) (h3.β bp hpos hj)
  have hw := fun q => constFlatMap (List.range 2) (hrows q)
  let G := fun (x : a.domain) (r i q k w : ℕ) => prodRows (pVar (entOff (DD bp Q x) r i q k) w)
    (uVar i w) (pos x (Lw bp x + entOff (DD bp Q x) r i q k))
  have hkl := fun q => flatMapRangeTM (g := fun (c : (α × ℕ) × ℕ) k =>
    (List.range 2).flatMap fun w => G (X c.1.1) c.1.2 c.2 q k w) bp Q h2 (hw q)
  have hq := constFlatMap (List.range 4) hkl
  have hil := flatMapRangeTM (g := fun (c : α × ℕ) i => (List.range 4).flatMap fun q =>
    (List.range (DD bp Q (X c.1))).flatMap fun k => (List.range 2).flatMap fun w =>
      G (X c.1) c.2 i q k w) bp Q h1 hq
  exact PolyTM.of_eq (fun _ => rfl) (flatMapRangeTM (g := fun c r =>
    (List.range (DD bp Q (X c))).flatMap fun i => (List.range 4).flatMap fun q =>
      (List.range (DD bp Q (X c))).flatMap fun k => (List.range 2).flatMap fun w =>
        G (X c) r i q k w) bp Q h hil)

lemma mapsTM (h : Ctx e X) (hpos : PolyTM (encProd a.code encNat) encNat (fun q => pos q.1 q.2)) :
    PolyTM e (encList (encProd ALS.encForm ALS.encForm))
      (fun c => maps (DD bp Q (X c)) (fun j => pos (X c) (Lw bp (X c) + j))) := by
  have h1 := h.ext
  have hi : PolyTM (encProd e encNat) encNat (fun c => c.2) := PolyTM.snd
  have hpD1 : PolyTM (encProd e encNat) encInt (fun c => ((2 ^ DD bp Q (X c.1) : ℕ) : ℤ)) :=
    intTM (h1.powD bp Q)
  have hnil : PolyTM (encProd e encNat) ALS.encTerms (fun _ => []) := nilTM _
  have hm : PolyTM (encProd e encNat) (encProd ALS.encForm ALS.encForm) (fun c =>
      (([(uVar c.2 0, 2 ^ DD bp Q (X c.1))], [], 0), ([(uVar c.2 1, 2 ^ DD bp Q (X c.1))], [], 0))) :=
    PolyTM.of_eq (fun c => by push_cast; rfl)
      (PolyTM.pair (formTM (singleTM (termTM (uVarTM 0 hi) hpD1)) hnil (cIntTM 0))
        (formTM (singleTM (termTM (uVarTM 1 hi) hpD1)) hnil (cIntTM 0)))
  have hcapT : PolyTM (encProd e encNat) (encProd encNat encInt) (fun c =>
      (pos (X c.1) (Lw bp (X c.1) + capOff (DD bp Q (X c.1)) c.2),
        -(2 : ℤ) ^ min c.2 (DD bp Q (X c.1)))) := by
    have hoff : PolyTM (encProd e encNat) encNat (fun c => capOff (DD bp Q (X c.1)) c.2) :=
      PolyTM.of_eq (fun _ => rfl) (addTM (addTM (mulTM (mulTM (h1.dTM bp Q) (h1.dTM bp Q))
        (mulTM (cTM 4) (h1.dTM bp Q))) (mulTM (h1.dTM bp Q) (mulTM (cTM 4) (h1.dTM bp Q)))) hi)
    exact termTM (h1.β bp hpos hoff)
      (PolyTM.of_eq (fun c => by simp only [Function.comp_apply]; push_cast; ring)
        ((intTM (h1.powK bp Q hi)).comp PolyTM.intNeg))
  have hcap : PolyTM e (encProd ALS.encForm ALS.encForm) (fun c =>
      capMap (DD bp Q (X c)) (fun j => pos (X c) (Lw bp (X c) + j))) :=
    PolyTM.of_eq (fun c => by push_cast; rfl)
      (PolyTM.pair (formTM (nilTM _) (mapRangeTM (g := fun c k =>
          (pos (X c) (Lw bp (X c) + capOff (DD bp Q (X c)) k), -(2 : ℤ) ^ min k (DD bp Q (X c))))
          bp Q h hcapT) (intTM (h.powD bp Q)))
        (formTM (nilTM _) (nilTM _) (cIntTM 0)))
  exact PolyTM.of_eq (fun _ => rfl) (appTM (mapRangeTM (g := fun c i =>
    (([(uVar i 0, (2 : ℤ) ^ DD bp Q (X c))], [], (0 : ℤ)),
      ([(uVar i 1, (2 : ℤ) ^ DD bp Q (X c))], [], (0 : ℤ)))) bp Q h hm) (singleTM hcap))

lemma negCount_eq (c : List (Bool × ℕ)) : negCount c = (c.filter fun l => !l.1).length := rfl

lemma clauseRowTM : PolyTM encCl ALS.encForm clauseRow := by
  have hl : PolyTM encLit (encProd encNat encInt) (fun l => (l.2, if l.1 then -1 else 1)) :=
    termTM PolyTM.snd (PolyTM.ite PolyTM.fst (cIntTM (-1)) (cIntTM 1))
  have hmap : PolyTM encCl ALS.encTerms (fun c => c.map fun l => (l.2, if l.1 then -1 else 1)) :=
    PolyTM.of_eq (fun c => (map_eq_flatMap_single _ _).symm) (s2p_flatMap0 splitLit (PolyTM.id _)
      (singleTM hl))
  have hpred : PolyTM (encProd encCl encLit) encBool (fun p => !p.2.1) :=
    (PolyTM.fst_of PolyTM.snd).comp PolyTM.bnot
  have hfil := PolyTM.comp₂ (PolyTM.id encCl) (PolyTM.id encCl)
    (PolyTM.listFilter (pred := fun (_ : List (Bool × ℕ)) (l : Bool × ℕ) => !l.1) splitLit hpred)
  have hneg : PolyTM encCl encInt (fun c => 1 - (negCount c : ℤ)) :=
    PolyTM.comp₂ (cIntTM 1) (intTM (hfil.comp (PolyTM.listLen splitLit))) PolyTM.intSub
  exact PolyTM.of_eq (fun _ => rfl) (formTM (nilTM _) hmap hneg)

theorem instTM {cnf : a.domain → List (List (Bool × ℕ))}
    (hcnf : PolyTM a.code (encList encCl) cnf)
    (hpos : PolyTM (encProd a.code encNat) encNat (fun q => pos q.1 q.2)) :
    PolyTM a.code ALS.code (instOf (bp := bp) (Q := Q) cnf pos) := by
  have h := ctx_top (a := a)
  have hcl : PolyTM a.code (encList ALS.encForm) (fun x => (cnf x).map clauseRow) :=
    PolyTM.of_eq (fun x => (map_eq_flatMap_single _ _).symm)
      (s2p_flatMap0 splitCl hcnf (singleTM clauseRowTM))
  have hT : PolyTM a.code encInt (fun x => ((2 ^ DD bp Q x : ℕ) : ℤ)) := intTM (h.powD bp Q)
  exact PolyTM.of_eq (fun x => by simp [instOf, inst])
    (PolyTM.pair (eqRowsTM bp Q h hpos) (PolyTM.pair (appTM hcl (prodAllTM bp Q h hpos))
      (PolyTM.pair (mapsTM bp Q h hpos) hT)))

end Rows

/-! ### The reduction -/

/-- Every problem with a guessed many-one reduction to the integer CBP reduces to `ALS`. -/
theorem guess_als {a : Problem} (hg : Guess intCBP a) : Reduces a als := by
  obtain ⟨bp, f, hf, hiff⟩ := hg
  obtain ⟨Q, hQ⟩ := PolyTM.output_poly hf
  have h := ctx_top (a := a)
  have hL : PolyTM a.code encNat (fun x => Lw bp x + bitLen (DD bp Q x)) :=
    addTM (h.lwTM bp) (PolyTM.of_eq (fun x => (bitLen_eq _).symm)
      (Hull.Tableau.polyEvalTM bitLenPoly (h.dTM bp Q)))
  obtain ⟨cnf, pos, hcnf, hpos, hsound, hcomp⟩ := Hull.Tableau.cookLevin (VTM bp Q hf) hL
    (bp + bitLenPoly.comp (DDpoly bp Q)) (fun x => by
      simp only [Lw, bitLen_eq, DD_eq, Polynomial.eval_add, Polynomial.eval_comp]
      rfl)
  obtain ⟨m⟩ := instTM bp Q hcnf hpos
  exact ⟨⟨_, fun x => instOf_iff hiff hQ cnf pos hsound hcomp x, m⟩⟩

end Hull.Lower

#print axioms Hull.Lower.bitAtTM
#print axioms Hull.Lower.VTM
#print axioms Hull.Lower.instTM
#print axioms Hull.Lower.guess_als
