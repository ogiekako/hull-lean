import Cham.TMCellM
import Cham.Yes

/-!
# The output pieces in order

An explicit listing `pcs` of the pieces of the template (base, walls, cells row by row, anchors,
tops), and the vertices of each output piece as a function of the context (`ptsAll`), equal to
the vertex lists of `outV` along `pcs` (`pcs_pts`).
-/

namespace Hull.Cham.TM

open ConnLean Sig Lay

/-! ## Lists over `Fin` -/

theorem fin_map {β : Type} (m : ℕ) (g : ℕ → β) :
    (List.finRange m).map (fun i : Fin m => g i.val) = (List.range m).map g := by
  apply List.ext_getElem <;> simp

theorem fin_val (m : ℕ) : (List.finRange m).map (fun i : Fin m => i.val) = List.range m := by
  apply List.ext_getElem <;> simp

theorem fin_flatMap {β : Type} (m : ℕ) (g : ℕ → List β) :
    (List.finRange m).flatMap (fun i : Fin m => g i.val) = (List.range m).flatMap g := by
  rw [← fin_val m, List.flatMap_map]

theorem fin_grid {β : Type} (h w : ℕ) (g : ℕ → ℕ → β) :
    (List.finRange h).flatMap (fun r : Fin h => (List.finRange w).map (fun s : Fin w => g s.val r.val)) =
      (List.range h).flatMap (fun r => (List.range w).map (fun s => g s r)) := by
  rw [← fin_flatMap]
  congr 1; funext r; exact fin_map w (fun s => g s r.val)

theorem nodup_fin (m : ℕ) : (List.finRange m).Nodup :=
  List.Nodup.of_map (fun i : Fin m => i.val) (by rw [fin_val]; exact List.nodup_range)

/-! ## The listing of the pieces -/

variable {S : Sys} {n : ℕ}

/-- The cell in column `s` and row `r`. -/
def mkCell (s : Fin (W S)) (r : Fin (H n)) : Cell (tmpl S n).D :=
  fun i => ⟨if (i : ℕ) = 0 then s else r, by
    fin_cases i
    · exact s.2
    · exact r.2⟩

theorem mkCell_inj {s s' : Fin (W S)} {r r' : Fin (H n)} (h : mkCell (n := n) s r = mkCell s' r') :
    s = s' ∧ r = r' := by
  have h0 := congrArg (fun k => ((k 0 : Fin _) : ℕ)) h
  have h1 := congrArg (fun k => ((k 1 : Fin _) : ℕ)) h
  exact ⟨Fin.ext h0, Fin.ext h1⟩

theorem mkCell_eta (k : Cell (tmpl S n).D) : mkCell (k 0) (k 1) = k := by
  funext i; fin_cases i <;> rfl

variable (S n) in
/-- **The pieces in order.** -/
noncomputable def pcs : List (Pc (tmpl S n)) :=
  [.base, .wl, .wr] ++
  ((List.finRange (H n)).flatMap fun r => (List.finRange (W S)).map fun s => .cell (mkCell s r)) ++
  (List.finRange n).map (fun i : Fin n => Pc.ancL (τ := tmpl S n) i) ++
  (List.finRange n).map (fun i : Fin n => Pc.ancR (τ := tmpl S n) i) ++
  (List.finRange (nT S)).map (fun j : Fin (nT S) => Pc.top (τ := tmpl S n) j)

theorem mem_pcs (p : Pc (tmpl S n)) : p ∈ pcs S n := by
  cases p with
  | cell k =>
    rw [← mkCell_eta k]
    simp only [pcs, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨k 1, List.mem_finRange _, k 0, List.mem_finRange _, rfl⟩)))
  | base | wl | wr => simp [pcs]
  | ancL i | ancR i | top i => simp [pcs]

theorem pcs_nodup : (pcs S n).Nodup := by
  have hc : ((List.finRange (H n)).flatMap fun r =>
      (List.finRange (W S)).map fun s => (Pc.cell (mkCell s r) : Pc (tmpl S n))).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun r _ => (nodup_fin _).map (fun s s' h => (mkCell_inj (Pc.cell.inj h)).1), ?_⟩
    refine (nodup_fin _).imp (fun {r r'} hne => ?_)
    rw [Function.onFun, List.disjoint_left]
    intro a ha ha'
    simp only [List.mem_map] at ha ha'
    obtain ⟨s, _, rfl⟩ := ha
    obtain ⟨s', _, he⟩ := ha'
    exact hne (mkCell_inj (Pc.cell.inj he)).2.symm
  have hm : ∀ {m : ℕ} {f : Fin m → Pc (tmpl S n)}, Function.Injective f → ((List.finRange m).map f).Nodup :=
    fun hf => (nodup_fin _).map hf
  simp only [pcs, List.nodup_append]
  refine ⟨⟨⟨⟨by simp, hc, ?_⟩, hm (fun _ _ h => Pc.ancL.inj h), ?_⟩, hm (fun _ _ h => Pc.ancR.inj h), ?_⟩,
    hm (fun _ _ h => Pc.top.inj h), ?_⟩
  · intro a ha b hb heq
    subst heq
    obtain ⟨_, _, hb⟩ := List.mem_flatMap.1 hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb
    simp at ha
  all_goals
    intro a ha b hb heq
    subst heq
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb
    simp [List.mem_flatMap] at ha

variable (S n) in
/-- **The listing of the pieces.** -/
noncomputable def eOf : Fin (pcs S n).length ≃ Pc (tmpl S n) :=
  List.Nodup.getEquivOfForallMemList _ pcs_nodup mem_pcs

theorem eOf_apply (i : Fin (pcs S n).length) : eOf S n i = (pcs S n).get i := rfl

theorem one_le_pcs : 1 ≤ (pcs S n).length := by simp [pcs]

/-! ## The vertices of the output pieces from the context -/

def TbC (c : Ctx) : ℚ := 10 ^ 9 * ((c.W + 1) * (c.H + 1)) ^ 2

def baseC (c : Ctx) : List (ℚ × ℚ) :=
  [(-7, -TbC c), ((c.W : ℚ) / 2, -TbC c - ((c.W : ℚ) / 2 + 7) / 5), (c.W + 7, -TbC c), (c.W + 7, 0),
    (-7, 0)]

def wlC (c : Ctx) : List (ℚ × ℚ) := [(-7, 0), (0, 0), (0, c.H), (-7, c.H - 1)]

def wrC (c : Ctx) : List (ℚ × ℚ) := [(c.W, 0), (c.W + 7, 0), (c.W + 7, c.H - 1), (c.W, c.H)]

def ancLC (c : Ctx) (i : ℕ) : List (ℚ × ℚ) :=
  [(0, YtC c (3 * i + 3) 0 - 1 / 5), (aLC c i / 5, YtC c (3 * i + 3) 0),
    (0, YtC c (3 * i + 3) 0 + 1 / 5)]

def ancRC (c : Ctx) (i : ℕ) : List (ℚ × ℚ) :=
  [(c.W - aRC c i / 5, YtC c (3 * i + 3) (c.W - 1)), (c.W, YtC c (3 * i + 3) (c.W - 1) - 1 / 5),
    (c.W, YtC c (3 * i + 3) (c.W - 1) + 1 / 5)]

def triSeamC (c : Ctx) (j : ℕ) : ℕ := 12 * (c.lL + 2 * (j / 2)) + (if j % 2 = 0 then 4 else 8)

def fqC (c : Ctx) (x : ℚ) : ℚ := c.τ * x * (c.W - x)

def tipTC (c : Ctx) (j : ℕ) : ℚ × ℚ :=
  if j % 2 = 0 then
    (post (c.lL + 2 * (j / 2)) + dd,
      fqC c (post (c.lL + 2 * (j / 2))) + c.τ * (c.W - 2 * post (c.lL + 2 * (j / 2)) - DD) * dd)
  else (post (c.lL + 2 * (j / 2)) + DD, fqC c (post (c.lL + 2 * (j / 2)) + DD))

def topLC (c : Ctx) (j : ℕ) : List (ℚ × ℚ) :=
  [(XqC c (c.H - 1) (triSeamC c j) - (1 / 5 - c.τ) / gOfC c j, c.H - c.τ),
    (XqC c (c.H - 1) (triSeamC c j), c.H - 1 / 5),
    (XqC c (c.H - 1) (triSeamC c j) + (1 / 5 - c.τ) / gOfC c j, c.H - c.τ),
    ((tipTC c j).1, c.H + (tipTC c j).2)]

def cellsC (c : Ctx) : List (List (ℚ × ℚ)) :=
  (List.range (cap c c.H)).flatMap fun r =>
    (List.range (cap c c.W)).map fun s => (cgC c s r).verts.map Prod.fst

/-- **The vertices of all output pieces, in the order of `pcs`.** -/
def ptsAll (c : Ctx) : List (List (ℚ × ℚ)) :=
  [baseC c, wlC c, wrC c] ++ cellsC c ++ (List.range (cap c c.n)).map (ancLC c) ++
    (List.range (cap c c.n)).map (ancRC c) ++ (List.range (cap c c.nT)).map (topLC c)

theorem n_le_K (cs : List InvConstraint) : nOf cs ≤ (W (Sof cs) + 1) * (H (nOf cs) + 1) := by
  have : nOf cs ≤ H (nOf cs) := by unfold H; omega
  exact this.trans (H_le_K cs)

theorem nT_le_K (cs : List InvConstraint) : nT (Sof cs) ≤ (W (Sof cs) + 1) * (H (nOf cs) + 1) := by
  have : nT (Sof cs) ≤ W (Sof cs) := by unfold W nT; rw [nB_eq]; omega
  exact this.trans (W_le_K cs)

theorem pcs_pts (cs : List InvConstraint) (hW : WF (Sof cs) (nOf cs)) :
    (pcs (Sof cs) (nOf cs)).map (fun p =>
      (outV hW (τo_Sm (n := nOf cs)) τo_pos p).L.map Prod.fst) = ptsAll (ctxOf cs) := by
  have hcell : ∀ (r : Fin (H (nOf cs))) (s : Fin (W (Sof cs))),
      (outV hW (τo_Sm (n := nOf cs)) τo_pos (Pc.cell (mkCell s r))).L.map Prod.fst =
        (cgC (ctxOf cs) s r).verts.map Prod.fst := by
    intro r s; rw [cgC_eq]; rfl
  have hL : ∀ i : Fin (nOf cs),
      (outV hW (τo_Sm (n := nOf cs)) τo_pos (Pc.ancL (τ := tmpl (Sof cs) (nOf cs)) i)).L.map Prod.fst =
        ancLC (ctxOf cs) i := by
    intro i; simp only [ancLC, YtC_eq, aLC_eq]; rfl
  have hR : ∀ i : Fin (nOf cs),
      (outV hW (τo_Sm (n := nOf cs)) τo_pos (Pc.ancR (τ := tmpl (Sof cs) (nOf cs)) i)).L.map Prod.fst =
        ancRC (ctxOf cs) i := by
    intro i; simp only [ancRC, YtC_eq, aRC_eq]; rfl
  have hT : ∀ j : Fin (nT (Sof cs)),
      (outV hW (τo_Sm (n := nOf cs)) τo_pos (Pc.top (τ := tmpl (Sof cs) (nOf cs)) j)).L.map Prod.fst =
        topLC (ctxOf cs) j := by
    intro j; simp only [topLC, XqC_eq, gOfC_eq]; rfl
  unfold pcs ptsAll cellsC
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_flatMap, List.map_map,
    Function.comp_def, hcell, hL, hR, hT]
  rw [fin_map (nOf cs) (ancLC (ctxOf cs)), fin_map (nOf cs) (ancRC (ctxOf cs)),
    fin_map (nT (Sof cs)) (topLC (ctxOf cs)),
    fin_grid (H (nOf cs)) (W (Sof cs)) (fun s r => (cgC (ctxOf cs) s r).verts.map Prod.fst)]
  rw [cap_eq cs (m := (ctxOf cs).H) (H_le_K cs), cap_eq cs (m := (ctxOf cs).W) (W_le_K cs),
    cap_eq cs (m := (ctxOf cs).n) (n_le_K cs), cap_eq cs (m := (ctxOf cs).nT) (nT_le_K cs)]
  rfl

end Hull.Cham.TM
