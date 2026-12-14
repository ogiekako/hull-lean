import SquareInput
open ConnLean
open private connToRaw encodeConn_eq_encRawConn from ConnLean.TM2Triangulate
open private polys_tm from Prepare

namespace Hull.Cuts

variable {α β γ : Type} {a : α → List Bool} {b : β → List Bool} {c : γ → List Bool}

lemma emit {f : α → β} (h : PolyTM a b f) : PolyTM a id (fun x => b (f x)) := by
  obtain ⟨m⟩ := h
  exact ⟨⟨m.toTM2ComputableAux,m.time,fun x => m.outputsFun x⟩⟩

lemma combine {δ : Type} {d : δ → List Bool} {f : α → β} {g : α → γ} {u : α → δ}
    (h : PolyTM a b f) (k : PolyTM a c g) (eq : ∀ x, d (u x) = b (f x) ++ c (g x)) :
    PolyTM a d u := by
  obtain ⟨m⟩ := PolyTM.append_bits (emit h) (emit k)
  refine ⟨⟨m.toTM2ComputableAux,m.time,fun x => ?_⟩⟩
  rw [eq]
  exact m.outputsFun x

lemma map_tm {f : α → List β} {g : β → γ}
    (sp : HasPolySplitter b) (h : PolyTM a (encList b) f) (k : PolyTM b c g) :
    PolyTM a (encList c) (fun x => (f x).map g) :=
  ((PolyTM.id a).pair h).comp (PolyTM.listMap (f := fun _ y => g y) sp (PolyTM.snd.comp k))

def pointScale (q : ℚ) (p : RawRatPt) : RawRatPt := (q * p.1,q * p.2)
def polyScale (q : ℚ) (p : RawRatPoly) : RawRatPoly := (p.1,p.2.map (pointScale q))

lemma pointScale_tm (q : ℚ) : PolyTM encRawRatPt encRawRatPt (pointScale q) := by
  have l : PolyTM encRawRatPt encRat Prod.fst := splitEncRat.fst_concat
  have r : PolyTM encRawRatPt encRat Prod.snd := splitEncRat.snd_concat
  have v := PolyTM.const encRawRatPt encRat q
  exact combine (PolyTM.comp₂ v l PolyTM.ratMul) (PolyTM.comp₂ v r PolyTM.ratMul) (fun _ => rfl)

lemma polyScale_tm (q : ℚ) : PolyTM encRawRatPoly encRawRatPoly (polyScale q) := by
  have n : PolyTM encRawRatPoly encNat Prod.fst := splitEncNat.fst_concat
  have v : PolyTM encRawRatPoly (encList encRawRatPt) Prod.snd := splitEncNat.snd_concat
  exact combine n (map_tm splitEncRawRatPt v (pointScale_tm q)) (fun _ => rfl)

def rawPoly (p : RatSimplePolygon) : RawRatPoly :=
  (p.m,(List.finRange (p.m+3)).map fun i => p.verts (i.val : ZMod (p.m+3)))

lemma raw_list (d : ConnInstance) : (connToRaw d).2 = List.ofFn (fun i => rawPoly (d.pieces i)) := by
  rw [List.ofFn_eq_map]
  rfl

lemma shrink_tm (q : ℚ) (h : 0 < q) : PolyTM encodeConn encodeConn (ConnInstance.scale q h) := by
  apply combine pieceCount_tm (map_tm splitEncRawRatPoly polys_tm (polyScale_tm q))
  intro d
  rw [encodeConn_eq_encRawConn,encRawConn,raw_list,raw_list,List.map_ofFn]
  simp only [ConnInstance.scale,Function.comp_def,rawPoly,polyScale,RatSimplePolygon.scale,
    List.map_map,pointScale]
  rfl

lemma prepend_tm (p : RatSimplePolygon) : PolyTM encodeConn encodeConn (prepend p) := by
  have n := PolyTM.comp₂ pieceCount_tm (PolyTM.const encodeConn encNat 1) PolyTM.natAdd
  have l := PolyTM.comp₂ (PolyTM.const encodeConn encRawRatPoly (rawPoly p)) polys_tm
    (PolyTM.listCons encRawRatPoly)
  apply combine n l
  intro d
  rw [encodeConn_eq_encRawConn,encRawConn]
  change _ = encNat (d.n+1) ++ encList encRawRatPoly (rawPoly p :: (connToRaw d).2)
  rw [raw_list,raw_list]
  simp only [prepend,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]
  rfl

lemma Frames.triangle_tm (k : Frames) :
    PolyTM squarePacking.code encodeConn (fun x : ConvexInput => (k.triangle x).data) := by
  have start : PolyTM (fun x : ConvexInput => encodeConn x.data) encodeConn ConvexInput.data := by
    obtain ⟨m⟩ := PolyTM.id encodeConn
    exact ⟨⟨m.toTM2ComputableAux,m.time,fun x => m.outputsFun x.data⟩⟩
  have h := shrink_tm k.q k.pos
  exact ((start.comp h).comp (prepend_tm k.right.polygon)).comp (prepend_tm k.left.polygon)

lemma Frames.area_tm (k : Frames) : PolyTM squarePacking.code (@encode .convex) k.area := by
  have r := ((k.triangle_tm.comp (shrink_tm k.q k.pos)).comp (prepend_tm k.second.polygon)).comp (prepend_tm k.first.polygon)
  exact combine r (PolyTM.const _ encRat 6) (fun _ => rfl)

theorem square_reduction : Reduces squarePacking (problem .rigid .area .convex) := by
  obtain ⟨k⟩ := frames_exist
  exact ⟨⟨k.area,k.correct,Classical.choice k.area_tm⟩⟩


theorem square_upper_etr : Reduces squarePacking etr :=
  square_reduction.trans (etr_upper _ _ _)

end Hull.Cuts
#print axioms Hull.Cuts.square_reduction
#print axioms Hull.Cuts.square_upper_etr
