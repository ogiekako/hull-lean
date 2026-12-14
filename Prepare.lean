import Formula

open ConnLean
open private connToRaw encodeConn_eq_encRawConn rawCommonDenom_eq from ConnLean.TM2Triangulate
namespace Hull

variable {f : Family}
theorem data_tm : PolyTM (@encode f) encodeConn Input.data := by
  have sp : HasPolySplitter encRawConn :=
    splitEncNat.append (splitEncList splitEncRawRatPoly)
  obtain ⟨m⟩ := sp.fst_concat (eb := encRat)
  refine ⟨⟨m.toTM2ComputableAux,m.time,fun x => ?_⟩⟩
  simpa only [encode,encodeConn_eq_encRawConn] using m.outputsFun (connToRaw x.data,x.budget)

theorem budget_tm : PolyTM (@encode f) encRat Input.budget := by
  have sp : HasPolySplitter encRawConn :=
    splitEncNat.append (splitEncList splitEncRawRatPoly)
  obtain ⟨m⟩ := sp.snd_concat (eb := encRat)
  refine ⟨⟨m.toTM2ComputableAux,m.time,fun x => ?_⟩⟩
  simpa only [encode,encodeConn_eq_encRawConn] using m.outputsFun (connToRaw x.data,x.budget)

theorem triangles_tm : PolyTM (@encode f) encodeNormalizedConn
    (fun x => normalizeConn x.data) :=
  data_tm.comp normalizeConn_polyTM

private lemma raw_tm : PolyTM encodeConn encRawConn connToRaw := by
  obtain ⟨m⟩ := PolyTM.id encodeConn
  refine ⟨⟨m.toTM2ComputableAux,m.time,fun x => ?_⟩⟩
  simpa only [id,encodeConn_eq_encRawConn] using m.outputsFun x

private lemma polys_tm : PolyTM encodeConn (encList encRawRatPoly) (fun d => (connToRaw d).2) :=
  raw_tm.comp (splitEncNat.snd_concat (eb := encList encRawRatPoly))

theorem denominator_tm : PolyTM (@encode f) encNat (fun x => commonDenom x.data) :=
  data_tm.comp (PolyTM.of_eq rawCommonDenom_eq (polys_tm.comp rawCommonDenom_polyTM))

theorem pieceCount_tm : PolyTM encodeConn encNat ConnInstance.n :=
  raw_tm.comp (splitEncNat.fst_concat (eb := encList encRawRatPoly))

private lemma vertices_tm : PolyTM encodeConn (encList encRawRatPt)
    (fun d => (connToRaw d).2.flatMap Prod.snd) := by
  have h : PolyTM (encProd encodeConn encRawRatPoly) (encList encRawRatPt)
      (fun p => p.2.2) := PolyTM.snd.comp (splitEncNat.snd_concat (eb := encList encRawRatPt))
  exact ((PolyTM.id encodeConn).pair polys_tm).comp
    (PolyTM.listFlatMap splitEncRawRatPoly (f := fun _ p => p.2) h)

lemma index_count (d : ConnInstance) :
    Fintype.card (Index d) = ((connToRaw d).2.flatMap Prod.snd).length := by
  simp [Index,connToRaw,List.length_flatMap,Function.comp_def,← List.ofFn_eq_map,List.sum_ofFn]

theorem vertexCount_tm : PolyTM encodeConn encNat (fun d => Fintype.card (Index d)) :=
  PolyTM.of_eq (fun d => (index_count d).symm) (vertices_tm.comp (PolyTM.listLen splitEncRawRatPt))

theorem count_bound {r : Motion} {c : Cost} (x : Input f) :
    (toETR r c x).n ≤ (encode x).length * 4 + (2 + (encode x).length ^ 2 * 5) := by
  have h (l : List RawRatPoly) :
      (l.flatMap Prod.snd).length ≤ (encList encRawRatPoly l).length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have := encList_length_ge encRawRatPt a.2
      simp only [List.flatMap_cons,List.length_append,encList,encRawRatPoly,List.length_cons]
      omega
  change QF.count x.data ≤ _
  rw [QF.count,index_count,encode,encodeConn_eq_encRawConn]
  have hn : x.data.n ≤ (encList encRawRatPoly (connToRaw x.data).2).length := by
    have hh := encList_length_ge encRawRatPoly (connToRaw x.data).2
    have hl : (connToRaw x.data).2.length = x.data.n := by simp [connToRaw]
    omega
  have hh := h (connToRaw x.data).2
  simp only [encRawConn,List.length_append]
  gcongr <;> omega

theorem variableCount_tm : PolyTM (@encode f) encUnary (fun x => QF.count x.data) := by
  have mul := fun (z : ℕ) => PolyTM.const encodeConn encNat z
  have n4 := PolyTM.comp₂ pieceCount_tm (mul 4) PolyTM.natMul
  have v2 := PolyTM.comp₂ vertexCount_tm vertexCount_tm PolyTM.natMul
  have v5 := PolyTM.comp₂ v2 (mul 5) PolyTM.natMul
  have cnt : PolyTM encodeConn encNat QF.count :=
    PolyTM.of_eq (fun d => by simp [QF.count,sq])
      (PolyTM.comp₂ n4 (PolyTM.comp₂ (mul 2) v5 PolyTM.natAdd) PolyTM.natAdd)
  refine PolyTM.natToUnary (data_tm.comp cnt)
    (Polynomial.X * Polynomial.C 4 + (Polynomial.C 2 + Polynomial.X ^ 2 * Polynomial.C 5)) ?_
  intro x
  simpa [toETR] using count_bound (r := .rigid) (c := .area) x

end Hull
#print axioms Hull.triangles_tm
#print axioms Hull.variableCount_tm
