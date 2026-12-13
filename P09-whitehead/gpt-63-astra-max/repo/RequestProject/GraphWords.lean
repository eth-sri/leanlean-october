module

public import RequestProject.AttachingHomotopy
public import RequestProject.Cellularization
public import RequestProject.UniversalChains

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical

namespace FiniteChains.ClassicalGraphModel

open RelativeAttachment
open scoped unitInterval Topology

/-! The literal one-dimensional disk attachment and its oriented graph.
The interval parametrization uses the original sup-norm characteristic disks. -/

theorem finOne_norm (x : Fin 1 → ℝ) : ‖x‖ = |x 0| := by
  have hx := funext fun i => congrArg x (Subsingleton.elim i 0)
  calc
    ‖x‖ = ‖fun _ : Fin 1 => x 0‖ := congrArg norm hx
    _ = |x 0| := by rw [pi_norm_const, Real.norm_eq_abs]

def graphBoundaryNeg : UnitBoundary (Fin 1 → ℝ) :=
  ⟨fun _ => -1, by simp [pi_norm_const]⟩

def graphBoundaryPos : UnitBoundary (Fin 1 → ℝ) :=
  ⟨fun _ => 1, by simp [pi_norm_const]⟩

theorem graphBoundary_cases a :
    a = graphBoundaryNeg ∨ a = graphBoundaryPos := by
  have ha := (finOne_norm a.val).symm.trans a.property
  by_cases h : 0 ≤ a.val 0
  · right
    apply Subtype.ext
    funext i
    rw [show i = 0 from Subsingleton.elim ..]
    simpa [graphBoundaryNeg, graphBoundaryPos,abs_of_nonneg h] using ha
  · left
    have hn : a.val 0 = -1 := by
      rw [abs_of_neg (lt_of_not_ge h)] at ha
      linarith
    apply Subtype.ext
    funext i
    rw [show i = 0 from Subsingleton.elim ..]
    exact hn

def graphDiskHomeomorph : I ≃ₜ ClosedUnitBall (Fin 1 → ℝ) where
  toFun s := ⟨fun _ => 2 * s - 1, by
    rw [pi_norm_const, Real.norm_eq_abs]
    grind⟩
  invFun d := ⟨(d.val 0 + 1) / 2, by
    grind [finOne_norm]⟩
  left_inv s := by
    ring
  right_inv d := by
    apply Subtype.ext
    funext i
    have hi : i = 0 := Subsingleton.elim ..
    subst i
    dsimp
    ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (((continuous_apply 0).comp continuous_subtype_val).add continuous_const).div_const 2

@[simp] theorem graphDiskHomeomorph_zero :
    graphDiskHomeomorph 0 = unitBoundaryInclusion (Fin 1 → ℝ) graphBoundaryNeg := by
  simp [graphDiskHomeomorph, graphBoundaryNeg, unitBoundaryInclusion]

@[simp] theorem graphDiskHomeomorph_one :
    graphDiskHomeomorph 1 = unitBoundaryInclusion (Fin 1 → ℝ) graphBoundaryPos := by
  apply Subtype.ext <;> norm_num [graphDiskHomeomorph, graphBoundaryPos, unitBoundaryInclusion]

@[simp] theorem graphDiskHomeomorph_symm_neg :
    graphDiskHomeomorph.symm (unitBoundaryInclusion (Fin 1 → ℝ) graphBoundaryNeg) = 0 := by
  rw [← graphDiskHomeomorph_zero, graphDiskHomeomorph.symm_apply_apply]

@[simp] theorem graphDiskHomeomorph_symm_pos :
    graphDiskHomeomorph.symm (unitBoundaryInclusion (Fin 1 → ℝ) graphBoundaryPos) = 1 := by
  rw [← graphDiskHomeomorph_one, graphDiskHomeomorph.symm_apply_apply]

variable {V J : Type} [TopologicalSpace V] (r : BoundaryFamily J (Fin 1 → ℝ) → V)

def graphSrc j := r ⟨j, graphBoundaryNeg⟩

def graphTgt j := r ⟨j, graphBoundaryPos⟩

def graphCx : Comb.Complex2 where
  V := V
  E := J
  F := Empty
  src := graphSrc r
  tgt := graphTgt r
  base := Empty.elim
  att := Empty.elim
  att_isLoop f := Empty.elim f

def graphEdgePath j :
    Path (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)) (graphSrc r j))
      (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)) (graphTgt r j)) where
  toFun s := cell r (boundaryFamilyInclusion J (Fin 1 → ℝ)) ⟨j, graphDiskHomeomorph s⟩
  continuous_toFun := (cell_continuous r _).comp
    (continuous_sigmaMk.comp graphDiskHomeomorph.continuous)
  source' := by
    rw [graphDiskHomeomorph_zero]
    exact cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J _).injective
      ⟨j, graphBoundaryNeg⟩
  target' := by
    rw [graphDiskHomeomorph_one]
    exact cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J _).injective
      ⟨j, graphBoundaryPos⟩

def graphGermPath g :
    Path (old r (boundaryFamilyInclusion J (Fin 1 → ℝ))
      (Comb.germSrc (graphSrc r) (graphTgt r) g))
      (old r (boundaryFamilyInclusion J (Fin 1 → ℝ))
        (Comb.germTgt (graphSrc r) (graphTgt r) g)) := by
  rcases g with ⟨j, b⟩
  cases b
  · exact (graphEdgePath r j).symm
  · exact graphEdgePath r j

end FiniteChains.ClassicalGraphModel

namespace FiniteChains.ContinuousEdgeWords

open scoped unitInterval
open Set
variable {V E X : Type} [TopologicalSpace X] (src tgt : E → V) (v : V → X)
  (edge : ∀ e, Path (v (src e)) (v (tgt e)))

/-! Actual continuous realizations of finite oriented edge words. -/

def germPath g : Path (v (Comb.germSrc src tgt g))
    (v (Comb.germTgt src tgt g)) :=
  match g with
  | (e, true) => edge e
  | (e, false) => (edge e).symm

/-- Read a genuinely composable finite list as a continuous path. -/
def realize : (l : List (E × Bool)) → {a b : V} →
    Comb.IsPath src tgt l a b → Path (v a) (v b)
  | [], a, _, h => (Path.refl (v a)).cast rfl (congrArg v h.symm)
  | g :: l, _, _, h =>
      ((germPath src tgt v edge g).cast (congrArg v h.1) rfl).trans
        (realize l h.2)

theorem realize_append l m {a b c : V}
    (hl : Comb.IsPath src tgt l a b) (hm : Comb.IsPath src tgt m b c) :
    Path.Homotopic
      ((realize src tgt v edge l hl).trans (realize src tgt v edge m hm))
      (realize src tgt v edge (l ++ m) (hl.append hm)) := by
  induction l generalizing a with
  | nil =>
    have hab : a = b := hl
    subst b
    exact Path.Homotopic.refl_trans _
  | cons g l ih =>
    exact (Path.Homotopic.trans_assoc _ _ _).trans ((Path.Homotopic.refl _).hcomp (ih hl.2))

def IsWord {a b : V} p :=
  ∃ l : List (E × Bool), ∃ hl : Comb.IsPath src tgt l a b,
    Path.Homotopic p (realize src tgt v edge l hl)

theorem isWord_refl a : IsWord src tgt v edge (Path.refl (v a)) :=
  ⟨[], rfl, Path.Homotopic.refl _⟩

section
variable {src tgt v edge}

theorem IsWord.trans {a b c : V} {p : Path (v a) (v b)} {q : Path (v b) (v c)}
    (hp : IsWord src tgt v edge p) (hq : IsWord src tgt v edge q) :
    IsWord src tgt v edge (p.trans q) := by
  obtain ⟨l, hl, hpl⟩ := hp
  obtain ⟨m, hm, hqm⟩ := hq
  exact ⟨l ++ m, hl.append hm,
    (hpl.hcomp hqm).trans (realize_append src tgt v edge l m hl hm)⟩

theorem IsWord.of_homotopic {a b : V} {p q : Path (v a) (v b)}
    (hq : IsWord src tgt v edge q) (hpq : Path.Homotopic p q) :
    IsWord src tgt v edge p := by
  obtain ⟨l, hl, hq⟩ := hq
  exact ⟨l, hl, hpq.trans hq⟩

theorem IsWord.pathCast {a b a' b' : V} {p : Path (v a) (v b)}
    (hp : IsWord src tgt v edge p) (ha : a' = a) (hb : b' = b) :
    IsWord src tgt v edge (p.cast (congrArg v ha) (congrArg v hb)) := by
  subst a'
  subst b'
  exact hp

end

theorem isWord_concat {n : ℕ} (a : Fin (n + 1) → V)
    G
    (hG : ∀ i, IsWord src tgt v edge (G i)) :
    IsWord src tgt v edge (Path.concat (v ∘ a) G) := by
  induction n with
  | zero =>
    rw [Path.concat_zero]
    exact isWord_refl src tgt v edge (a 0)
  | succ n ih =>
    rw [Path.concat_succ]
    exact (ih (a ∘ Fin.castSucc) (fun i => G i.castSucc)
      fun i => hG i.castSucc).trans (hG (Fin.last n))

/-- An open-cover subdivision yields a finite edge word. Local connectors
may move subdivision points to vertices; no finiteness of the graph is used. -/
theorem isWord_of_open_cover {ι : Type} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : Set.univ ⊆ ⋃ i, U i)
    (a : X → V) (C : ∀ x, Path x (v (a x)))
    (hlocal : ∀ i {x y : X} (p : Path x y), Set.range p ⊆ U i →
      IsWord src tgt v edge (((C x).symm.trans p).trans (C y)))
    {x y : X} p :
    IsWord src tgt v edge (((C x).symm.trans p).trans (C y)) := by
  obtain ⟨t, ht0, htm, ⟨n, htn⟩, htU⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (fun i => (hU i).preimage p.continuous)
      (by intro s _; obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover (Set.mem_univ (p s)))
          exact Set.mem_iUnion.mpr ⟨i, hi⟩)
  let ts : Fin (n + 1) → I := fun i => t i.val
  let points := p ∘ ts
  let F : ∀ i : Fin n, Path (points i.castSucc) (points i.succ) :=
    fun i => p.subpath (ts i.castSucc) (ts i.succ)
  let G :=
    fun i => ((C (points i.castSucc)).symm.trans (F i)).trans (C (points i.succ))
  have hG i : IsWord src tgt v edge (G i) := by
    obtain ⟨j, hj⟩ := htU i.val
    apply hlocal j (F i)
    rw [show Set.range (F i) = p '' Set.Icc (t i.val) (t (i.val + 1)) from
      p.range_subpath_of_le _ _ (htm (Nat.le_succ i.val))]
    rintro _ ⟨s, hs, rfl⟩
    exact hj hs
  have hcat := PathReplacement.concat_conjugate points (v ∘ a ∘ points)
    (fun i => C (points i)) F G fun _ => Path.Homotopic.refl _
  have hsub := Path.Homotopic.concat_subpath p ts
  have hcat' :=
    (((Path.Homotopic.refl _).hcomp hsub.symm).hcomp (Path.Homotopic.refl _)).trans hcat
  have hp0 : points 0 = x := by change p (t 0) = x; rw [ht0, p.source]
  have hp1 : points (Fin.last n) = y := by
    change p (t n) = y
    rw [htn n le_rfl, p.target]
  have hw := (isWord_concat src tgt v edge (a ∘ points) G hG).pathCast
    (congrArg a hp0.symm) (congrArg a hp1.symm)
  have hc := hcat'.pathCast (congrArg (v ∘ a) hp0.symm) (congrArg (v ∘ a) hp1.symm)
  have hc0 : (C (points 0)).cast hp0.symm (congrArg (v ∘ a) hp0.symm) = C x := by
    apply Path.ext
    funext s
    change C (points 0) s = C x s
    rw [hp0]
  have hc1 : (C (points (Fin.last n))).cast hp1.symm (congrArg (v ∘ a) hp1.symm) = C y := by
    apply Path.ext
    funext s
    change C (points (Fin.last n)) s = C y s
    rw [hp1]
  have hps : (p.subpath (ts 0) (ts (Fin.last n))).cast hp0.symm hp1.symm = p := by
    apply Path.ext
    funext s
    change p (Path.subpathAux (ts 0) (ts (Fin.last n)) s) = p s
    have ht0' : ts 0 = 0 := ht0
    have ht1' : ts (Fin.last n) = 1 := htn n le_rfl
    rw [ht0', ht1']
    congr 1
    apply Subtype.ext
    simp [Path.subpathAux]
  rw [Path.cast_trans _ _ (congrArg (v ∘ a) hp0.symm) hp1.symm (congrArg (v ∘ a) hp1.symm),
    Path.cast_trans _ _ (congrArg (v ∘ a) hp0.symm) hp0.symm hp1.symm,
    Path.cast_symm, hc0, hps, hc1] at hc
  exact hw.of_homotopic hc

end FiniteChains.ContinuousEdgeWords

namespace FiniteChains.ClassicalGraphModel

open scoped unitInterval
open Set Topology

section

open RelativeAttachment ContinuousEdgeWords PathReplacement

/-! Every continuous path between vertices of the literal graph attachment
is homotopic relative endpoints to a finite word in its original edges. -/

abbrev GraphBall := ClosedUnitBall (Fin 1 → ℝ)

def graphBallSegment (x y : GraphBall) : Path x y where
  toFun t := ⟨Path.segment x.val y.val t, by
    have h := (convex_closedBall 0 1).segment_subset
      (by simpa using x.property)
      (by simpa using y.property)
      (show Path.segment x.val y.val t ∈ segment ℝ x.val y.val by
        rw [← Path.range_segment]; exact ⟨t, rfl⟩)
    simp_all⟩
  continuous_toFun := (Path.segment x.val y.val).continuous.subtype_mk _
  source' := Subtype.ext (Path.segment x.val y.val).source
  target' := Subtype.ext (Path.segment x.val y.val).target

theorem graphBall_simplyConnected : SimplyConnectedSpace GraphBall := by
  letI := Metric.contractibleSpace_closedBall (E := Fin 1 → ℝ) (x := 0) zero_le_one
  let e : Metric.closedBall (0 : Fin 1 → ℝ) 1 ≃ₜ GraphBall := Homeomorph.setCongr (by
    aesop)
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace

def graphSnapBoundary x :=
  if h : 0 < ‖x.val‖ then annulusBoundary 0 le_rfl ⟨x, h⟩ else graphBoundaryNeg

variable {V J : Type} [TopologicalSpace V] (r : BoundaryFamily J (Fin 1 → ℝ) → V)

def graphCellMap (j : J) : C(GraphBall, DiskAttachment r) :=
  ⟨fun x => cell r (boundaryFamilyInclusion J (Fin 1 → ℝ)) ⟨j, x⟩,
    (cell_continuous r _).comp continuous_sigmaMk⟩

theorem graphCellMap_interior j x :
    graphCellMap r j ⟨x.val, x.property.le⟩ = openDiskMap r j x := by
  exact cell_of_not_mem r _ ⟨j, ⟨x.val, x.property.le⟩⟩
    (fun h => (ne_of_lt x.property)
      ((boundaryFamilyInclusion_range J (Fin 1 → ℝ) _).mp h))

def graphOpenPath j (x y : OpenNormBall (Fin 1 → ℝ))
    (P : Path (⟨x.val, x.property.le⟩ : GraphBall) ⟨y.val, y.property.le⟩) :=
  (P.map (graphCellMap r j).continuous).cast (graphCellMap_interior r j x).symm
    (graphCellMap_interior r j y).symm

def graphSnap : DiskAttachment r → V
  | Sum.inl v => v
  | Sum.inr d => r ⟨d.val.1, graphSnapBoundary d.val.2⟩

def graphConnector z :
    Path z (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)) (graphSnap r z)) :=
  match z with
  | Sum.inl _ => Path.refl _
  | Sum.inr d =>
      ((graphBallSegment d.val.2 (unitBoundaryInclusion _ (graphSnapBoundary d.val.2))).map
        (graphCellMap r d.val.1).continuous).cast
          (cell_of_not_mem r _ d.val d.property).symm
          (cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J _).injective
            ⟨d.val.1, graphSnapBoundary d.val.2⟩).symm

omit [TopologicalSpace V] in
theorem graphSnap_of_mem_vertexStar {v : V} {z : DiskAttachment r}
    (hz : z ∈ vertexStar r v) : graphSnap r z = v := by
  cases z with
  | inl w => exact hz
  | inr d =>
    obtain ⟨hx, hv⟩ := hz
    simp_all [graphSnap, graphSnapBoundary]

theorem graphConnector_eq_radial hr
    z :
    ∀ t : I, graphConnector r z.val t = radialCoreHomotopy r hr (t, z) := by
  rcases z with ⟨v | d, hz⟩
  · intro t
    rfl
  · obtain ⟨hx, _⟩ := hz
    intro t
    change cell r (boundaryFamilyInclusion J (Fin 1 → ℝ))
        ⟨d.val.1, graphBallSegment d.val.2
          (unitBoundaryInclusion _ (graphSnapBoundary d.val.2)) t⟩ =
      cell r (boundaryFamilyInclusion J (Fin 1 → ℝ))
        ⟨d.val.1, ⟨((1 - t) + t / ‖d.val.2.val‖) • d.val.2.val, _⟩⟩
    apply congrArg (cell r (boundaryFamilyInclusion J (Fin 1 → ℝ)))
    apply congrArg (Sigma.mk d.val.1)
    apply Subtype.ext
    change Path.segment d.val.2.val (graphSnapBoundary d.val.2).val t =
      ((1 - t) + t / ‖d.val.2.val‖) • d.val.2.val
    rw [Path.segment_apply, AffineMap.lineMap_apply_module]
    rw [graphSnapBoundary, dif_pos hx]
    change (1 - (t : ℝ)) • d.val.2.val +
      (t : ℝ) • (‖d.val.2.val‖⁻¹ • d.val.2.val) = _
    rw [smul_smul, add_smul, div_eq_mul_inv]

theorem graphConnector_range_vertexStar (hr : Continuous r) {v : V}
    {z : DiskAttachment r} (hz : z ∈ vertexStar r v) :
    Set.range (graphConnector r z) ⊆ vertexStar r v := by
  rintro _ ⟨t, rfl⟩
  rw [graphConnector_eq_radial r hr ⟨z, vertexStar_subset_core r v hz⟩ t]
  exact radialCoreHomotopy_mem_oldCollar r hr t _ {v} hz

def graphBoundaryPath j (a b : UnitBoundary (Fin 1 → ℝ))
    (p : Path (unitBoundaryInclusion _ a) (unitBoundaryInclusion _ b)) :=
  (p.map (graphCellMap r j).continuous).cast
    (cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J _).injective ⟨j, a⟩).symm
    (cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J _).injective ⟨j, b⟩).symm

def graphClosedEdgePath :
    Path (unitBoundaryInclusion _ graphBoundaryNeg) (unitBoundaryInclusion _ graphBoundaryPos) where
  toFun := graphDiskHomeomorph
  continuous_toFun := graphDiskHomeomorph.continuous
  source' := graphDiskHomeomorph_zero
  target' := graphDiskHomeomorph_one

theorem graphBoundaryPath_refl j a :
    graphBoundaryPath r j a a (Path.refl _) =
      Path.refl (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)) (r ⟨j, a⟩)) := by
  apply Path.ext
  funext t
  exact cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J _).injective ⟨j, a⟩

theorem graphBoundaryPath_isWord j a b
    p :
    IsWord (graphSrc r) (graphTgt r) (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)))
      (graphEdgePath r) (graphBoundaryPath r j a b p) := by
  letI := graphBall_simplyConnected
  rcases graphBoundary_cases a with rfl | rfl <;>
    rcases graphBoundary_cases b with rfl | rfl
  · refine ⟨[], rfl, ?_⟩
    have h := (SimplyConnectedSpace.paths_homotopic p (Path.refl _)).map (graphCellMap r j)
    have h' : Path.Homotopic (graphBoundaryPath r j graphBoundaryNeg graphBoundaryNeg p)
        (graphBoundaryPath r j graphBoundaryNeg graphBoundaryNeg (Path.refl _)) := h.pathCast ..
    rw [graphBoundaryPath_refl] at h'
    exact h'
  · refine ⟨[(j, true)], ⟨rfl, rfl⟩, ?_⟩
    have h := (SimplyConnectedSpace.paths_homotopic p graphClosedEdgePath).map (graphCellMap r j)
    have h' : Path.Homotopic (graphBoundaryPath r j graphBoundaryNeg graphBoundaryPos p)
        (graphEdgePath r j) := h.pathCast ..
    exact h'.trans (Path.Homotopic.trans_refl (graphEdgePath r j)).symm
  · refine ⟨[(j, false)], ⟨rfl, rfl⟩, ?_⟩
    have h := (SimplyConnectedSpace.paths_homotopic p graphClosedEdgePath.symm).map (graphCellMap r j)
    have h' : Path.Homotopic (graphBoundaryPath r j graphBoundaryPos graphBoundaryNeg p)
        (graphEdgePath r j).symm := h.pathCast ..
    exact h'.trans (Path.Homotopic.trans_refl (graphEdgePath r j).symm).symm
  · refine ⟨[], rfl, ?_⟩
    have h := (SimplyConnectedSpace.paths_homotopic p (Path.refl _)).map (graphCellMap r j)
    have h' : Path.Homotopic (graphBoundaryPath r j graphBoundaryPos graphBoundaryPos p)
        (graphBoundaryPath r j graphBoundaryPos graphBoundaryPos (Path.refl _)) := h.pathCast ..
    rw [graphBoundaryPath_refl] at h'
    exact h'

theorem lift_openDisk_path j x y
    (p : Path (openDiskMap r j x) (openDiskMap r j y))
    (hp : Set.range p ⊆ openDisk r j) :
    ∃ P : Path (⟨x.val, x.property.le⟩ : GraphBall) ⟨y.val, y.property.le⟩,
      graphOpenPath r j x y P = p := by
  let e := (openDiskMap_isOpenEmbedding r j).isEmbedding.toHomeomorph
  let Q : Path (e x) (e y) := {
    toFun := fun t => ⟨p t, hp ⟨t, rfl⟩⟩
    continuous_toFun := p.continuous.subtype_mk _
    source' := Subtype.ext p.source
    target' := Subtype.ext p.target }
  let incl : C(OpenNormBall (Fin 1 → ℝ), GraphBall) :=
    ⟨fun x => ⟨x.val, x.property.le⟩, continuous_subtype_val.subtype_mk _⟩
  let P := ((Q.map e.symm.continuous).cast (e.symm_apply_apply x).symm
    (e.symm_apply_apply y).symm).map incl.continuous
  refine ⟨P, ?_⟩
  apply Path.ext
  funext t
  erw [graphCellMap_interior]
  exact congrArg Subtype.val (e.apply_symm_apply (Q t))

theorem graph_isWord_local_edge j {x y : DiskAttachment r}
    (p : Path x y) (hp : Set.range p ⊆ openDisk r j) :
    IsWord (graphSrc r) (graphTgt r) (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)))
      (graphEdgePath r) (((graphConnector r x).symm.trans p).trans (graphConnector r y)) := by
  obtain ⟨x, rfl⟩ := hp p.source_mem_range
  obtain ⟨y, rfl⟩ := hp p.target_mem_range
  obtain ⟨P, rfl⟩ := lift_openDisk_path r j x y p hp
  let a : GraphBall := ⟨x.val, x.property.le⟩
  let b : GraphBall := ⟨y.val, y.property.le⟩
  let A := graphSnapBoundary a
  let B := graphSnapBoundary b
  let Q := ((graphBallSegment a (unitBoundaryInclusion _ A)).symm.trans P).trans
    (graphBallSegment b (unitBoundaryInclusion _ B))
  have h := graphBoundaryPath_isWord r j A B Q
  have he : graphBoundaryPath r j A B Q =
      (((graphConnector r (openDiskMap r j x)).symm.trans (graphOpenPath r j x y P)).trans
        (graphConnector r (openDiskMap r j y))) := by
    apply Path.ext
    funext t
    simp only [graphBoundaryPath, Q, graphOpenPath, Path.cast_coe,
      Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply]
    split_ifs <;> rfl
  rwa [he] at h

theorem graph_isWord_local_vertex (hr : Continuous r) v {x y : DiskAttachment r}
    (p : Path x y) (hp : Set.range p ⊆ vertexStar r v) :
    IsWord (graphSrc r) (graphTgt r) (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)))
      (graphEdgePath r) (((graphConnector r x).symm.trans p).trans (graphConnector r y)) := by
  have hx := hp p.source_mem_range
  have hy := hp p.target_mem_range
  have hxy := (graphSnap_of_mem_vertexStar r hx).trans (graphSnap_of_mem_vertexStar r hy).symm
  refine ⟨[], hxy, ?_⟩
  apply homotopic_of_within_simplyConnected (vertexStar r v) (vertexStar_simplyConnected r hr v)
  · exact range_trans_subset _ _
      (range_trans_subset _ _ (range_symm_subset _ (graphConnector_range_vertexStar r hr hx)) hp)
      (graphConnector_range_vertexStar r hr hy)
  · rintro _ ⟨t, rfl⟩ <;> exact graphSnap_of_mem_vertexStar r hx

/-- Every path between actual vertices is represented by a finite list of
the actual original oriented edges. -/
theorem graph_path_isWord [DiscreteTopology V] (hr : Continuous r) v w
    (p : Path (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)) v)
      (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)) w)) :
    IsWord (graphSrc r) (graphTgt r) (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)))
      (graphEdgePath r) p := by
  let U := Sum.elim (vertexStar r) (openDisk r)
  have hU : ∀ i, IsOpen (U i) := by
    rintro (v | j)
    · exact vertexStar_isOpen r hr v
    · exact openDisk_isOpen r j
  have hcover : Set.univ ⊆ ⋃ i, U i := by
    rintro (v | d) _
    · exact Set.mem_iUnion.mpr ⟨Sum.inl v, rfl⟩
    · have hd := lt_of_le_of_ne d.val.2.property
        fun h => d.property ((boundaryFamilyInclusion_range J ..).mpr h)
      exact Set.mem_iUnion.mpr ⟨Sum.inr d.val.1, ⟨⟨d.val.2.val, hd⟩, rfl⟩⟩
  have hlocal : ∀ i {x y : DiskAttachment r} (p : Path x y), Set.range p ⊆ U i →
      IsWord (graphSrc r) (graphTgt r) (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)))
        (graphEdgePath r) (((graphConnector r x).symm.trans p).trans (graphConnector r y)) := by
    rintro (v | j) x y p hp
    · exact graph_isWord_local_vertex r hr v p hp
    · exact graph_isWord_local_edge r j p hp
  have h := isWord_of_open_cover (graphSrc r) (graphTgt r)
    (old r (boundaryFamilyInclusion J (Fin 1 → ℝ))) (graphEdgePath r)
    U hU hcover (graphSnap r) (graphConnector r) hlocal p
  apply h.of_homotopic
  exact ((Path.Homotopic.refl_trans p).hcomp (Path.Homotopic.refl _)
    |>.trans (Path.Homotopic.trans_refl p)).symm

theorem graphCx_isConnected [DiscreteTopology V] (hr : Continuous r)
    [PathConnectedSpace (DiskAttachment r)] : Comb.IsConnected (graphCx r) := by
  intro v w
  obtain ⟨p⟩ := PathConnectedSpace.joined
    (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)) v)
    (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)) w)
  obtain ⟨l, hl, _⟩ := graph_path_isWord r hr v w p
  exact ⟨l, hl⟩

end

open RelativeAttachment ContinuousEdgeWords
variable {V J : Type} [TopologicalSpace V] (r : BoundaryFamily J (Fin 1 → ℝ) → V)

/-! Genuine attaching-circle maps into a graph can be replaced by finite
words in its actual edges, through homotopies entirely in that graph. -/

/-- Finite words on the four sides, with their exact corner incidences. -/
structure BoundaryWords where
  vertex : SquareBoundary → V
  word : SquareSide → List (J × Bool)
  isPath : ∀ s, Comb.IsPath (graphSrc r) (graphTgt r) (word s)
    (vertex (squareSideMap s 0)) (vertex (squareSideMap s 1))

namespace BoundaryWords

variable {r} (W : BoundaryWords r)

def sidePath s :=
  realize (graphSrc r) (graphTgt r) (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)))
    (graphEdgePath r) (W.word s) (W.isPath s)

theorem sidePath_endpoint s t (ht : t = 0 ∨ t = 1) :
    W.sidePath s t = old r (boundaryFamilyInclusion J (Fin 1 → ℝ))
      (W.vertex (squareSideMap s t)) := by
  rcases ht with rfl | rfl
  · exact (W.sidePath s).source
  · simp

def squareMap :=
  squareBoundaryPasting (fun s => (W.sidePath s).toContinuousMap)
    (fun z => old r (boundaryFamilyInclusion J (Fin 1 → ℝ)) (W.vertex z))
    W.sidePath_endpoint

@[simp] theorem squareMap_side s t :
    W.squareMap (squareSideMap s t) = W.sidePath s t :=
  squareBoundaryPasting_side _ _ _ s t

def boundaryMap :=
  W.squareMap.comp unitBoundarySquareHomeomorph.toContinuousMap

/-- The based combinatorial word obtained by travelling around the four
sides, reversing the two sides whose coordinate direction opposes travel. -/
def loopWord :=
  List.append
    (List.append
      (List.append (W.word (0, false)) (W.word (1, true)))
      (Comb.revPath (X := graphCx r) (W.word (0, true))))
    (Comb.revPath (X := graphCx r) (W.word (1, false)))

theorem corner01 : squareSideMap (0, false) 1 = squareSideMap (1, true) 0 := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

theorem corner11 : squareSideMap (1, true) 1 = squareSideMap (0, true) 1 := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

theorem corner10 : squareSideMap (0, true) 0 = squareSideMap (1, false) 1 := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

theorem corner00 : squareSideMap (1, false) 0 = squareSideMap (0, false) 0 := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

omit [TopologicalSpace V] in
theorem loopWord_isPath : Comb.IsPath (graphSrc r) (graphTgt r) W.loopWord
    (W.vertex (squareSideMap (0, false) 0)) (W.vertex (squareSideMap (0, false) 0)) := by
  have h₀ := W.isPath (0, false)
  have h₁ := W.isPath (1, true)
  have h₂ := Comb.isPath_revPath (X := graphCx r) (W.isPath (0, true))
  have h₃ := Comb.isPath_revPath (X := graphCx r) (W.isPath (1, false))
  rw [← corner01] at h₁
  rw [← corner11] at h₂
  rw [← corner10, corner00] at h₃
  exact ((h₀.append h₁).append h₂).append h₃

end BoundaryWords

/-- The endpoint motions and edge-word homotopies descend through the
actual four-side quotient. No cellular approximation premise is assumed. -/
theorem squareMap_homotopic_boundaryWords [DiscreteTopology V] (hr : Continuous r)
    (f : C(SquareBoundary, DiskAttachment r)) :
    ∃ W : BoundaryWords r, f.Homotopic W.squareMap := by
  let v := fun z => graphSnap r (f z)
  let p z := graphConnector r (f z)
  let E s := intervalEndpointExtension (f.comp (squareSideMap s))
    (p (squareSideMap s 0)) (p (squareSideMap s 1))
  have hE : ∀ s τ t, t = 0 ∨ t = 1 →
      (E s).map (τ, t) = p (squareSideMap s t) τ := by
    intro s τ t ht
    rcases ht with rfl | rfl
    · exact (E s).side_zero τ
    · exact (E s).side_one τ
  let G := squareBoundaryHomotopyPasting (fun s => (E s).map) (fun τ z => p z τ) hE
  let f₁ :=
    G.comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩
  let H₀ : f.Homotopy f₁ := {
    toContinuousMap := G
    map_zero_left := by
      intro z
      obtain ⟨⟨s, t⟩, rfl⟩ := squareSideQuotient_surjective z
      change G (0, squareSideMap s t) = f (squareSideMap s t)
      rw [squareBoundaryHomotopyPasting_side]
      exact (E s).zero t
    map_one_left := fun _ => rfl }
  let l s :
      Path (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)) (v (squareSideMap s 0)))
        (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)) (v (squareSideMap s 1))) := {
    toFun := fun t => (E s).map (1, t)
    continuous_toFun := (E s).map.continuous.comp (continuous_const.prodMk continuous_id)
    source' := ((E s).side_zero 1).trans (p (squareSideMap s 0)).target
    target' := ((E s).side_one 1).trans (p (squareSideMap s 1)).target }
  have hwords := fun s => graph_path_isWord r hr _ _ (l s)
  choose w hw Hwords using hwords
  let W : BoundaryWords r := ⟨v, w, hw⟩
  let H s := Classical.choice (Hwords s)
  have hHV : ∀ s τ t, t = 0 ∨ t = 1 →
      H s (τ, t) = old r (boundaryFamilyInclusion J (Fin 1 → ℝ))
        (v (squareSideMap s t)) := by
    intro s τ t ht
    rcases ht with rfl | rfl
    · exact (H s).source τ
    · exact (H s).target τ
  let G₁ := squareBoundaryHomotopyPasting (fun s => (H s).toHomotopy.toContinuousMap)
    (fun _ z => old r (boundaryFamilyInclusion J (Fin 1 → ℝ)) (v z)) hHV
  let H₁ : f₁.Homotopy W.squareMap := {
    toContinuousMap := G₁
    map_zero_left := by
      intro z
      obtain ⟨⟨s, t⟩, rfl⟩ := squareSideQuotient_surjective z
      change G₁ (0, squareSideMap s t) = G (1, squareSideMap s t)
      rw [squareBoundaryHomotopyPasting_side, squareBoundaryHomotopyPasting_side]
      exact (H s).apply_zero t
    map_one_left := by
      intro z
      obtain ⟨⟨s, t⟩, rfl⟩ := squareSideQuotient_surjective z
      change G₁ (1, squareSideMap s t) = W.squareMap (squareSideMap s t)
      rw [squareBoundaryHomotopyPasting_side, BoundaryWords.squareMap_side]
      exact (H s).apply_one t }
  exact ⟨W, ⟨H₀.trans H₁⟩⟩

theorem boundaryMap_homotopic_boundaryWords [DiscreteTopology V] (hr : Continuous r)
    (f : C(UnitBoundary (Fin 2 → ℝ), DiskAttachment r)) :
    ∃ W : BoundaryWords r, f.Homotopic W.boundaryMap := by
  let e := unitBoundarySquareHomeomorph
  obtain ⟨W, hW⟩ := squareMap_homotopic_boundaryWords r hr (f.comp e.symm.toContinuousMap)
  refine ⟨W, ?_⟩
  have H := hW.comp (ContinuousMap.Homotopic.refl e.toContinuousMap)
  have he : (f.comp e.symm.toContinuousMap).comp e.toContinuousMap = f := by
    simp
  rwa [he] at H

end FiniteChains.ClassicalGraphModel

namespace FiniteChains.ContinuousEdgeWords

/-! Finite boundary words map naturally under actual graph maps, including
their four-side parametrizations. -/

open scoped unitInterval in
variable {G H : Comb.Complex2} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (h : Comb.Hom G H) (f : C(X, Y)) (v : G.V → X) (w : H.V → Y)
  (edge : ∀ e, Path (v (G.src e)) (v (G.tgt e))) (edge' : ∀ e, Path (w (H.src e)) (w (H.tgt e)))
  (hv : ∀ a, f (v a) = w (h.onV a)) (he : ∀ e t, f (edge e t) = edge' (h.onE e) t) in
include hv he in
theorem realize_map_apply l {a b : G.V}
    (hl : Comb.IsPath G.src G.tgt l a b) t :
    f (realize G.src G.tgt v edge l hl t) =
      realize H.src H.tgt w edge' (Comb.mapPath h l) (Comb.isPath_mapPath h hl) t := by
  have same_start {a a' b : H.V} m (ha : a = a')
      (h₁ : Comb.IsPath H.src H.tgt m a b) (h₂ : Comb.IsPath H.src H.tgt m a' b) s :
      realize H.src H.tgt w edge' m h₁ s = realize H.src H.tgt w edge' m h₂ s := by
    subst a'
    rfl
  induction l generalizing a t with
  | nil => exact hv a
  | cons g l ih =>
    change f (((germPath G.src G.tgt v edge g).cast ..).trans
      (realize G.src G.tgt v edge l hl.2) t) =
      (((germPath H.src H.tgt w edge' (h.onE g.1, g.2)).cast ..).trans
        (realize H.src H.tgt w edge' (Comb.mapPath h l) _) t)
    simp only [Path.trans_apply, Path.cast_coe]
    split_ifs
    · cases g with
      | mk e o => cases o <;> exact he e _
    · apply (ih hl.2 _).trans
      exact same_start (Comb.mapPath h l) (Comb.germTgt_onE h g).symm
        (Comb.isPath_mapPath h hl.2) (Comb.isPath_mapPath h hl).2 _

end FiniteChains.ContinuousEdgeWords

namespace FiniteChains.ClassicalGraphModel.BoundaryWords

open scoped unitInterval
open RelativeAttachment
variable {V W J K : Type} [TopologicalSpace V] [TopologicalSpace W]
  {r : BoundaryFamily J (Fin 1 → ℝ) → V} {s : BoundaryFamily K (Fin 1 → ℝ) → W}

def map (h : Comb.Hom (graphCx r) (graphCx s)) (b : BoundaryWords r) : BoundaryWords s where
  vertex := h.onV ∘ b.vertex
  word i := Comb.mapPath h (b.word i)
  isPath i := Comb.isPath_mapPath h (b.isPath i)

section

omit [TopologicalSpace V] [TopologicalSpace W]

theorem map_comp {Z L : Type} [TopologicalSpace Z]
    {t : BoundaryFamily L (Fin 1 → ℝ) → Z}
    h
    (k : Comb.Hom (graphCx s) (graphCx t)) (b : BoundaryWords r) :
    (b.map h).map k = b.map (k.comp h) := by
  cases b
  simp only [map, Comb.mapPath, List.map_map, Comb.Hom.comp]
  rfl

theorem loopWord_map (h : Comb.Hom (graphCx r) (graphCx s)) (b : BoundaryWords r) :
    (b.map h).loopWord = Comb.mapPath h b.loopWord := by
  simp only [loopWord, map, Comb.mapPath, Comb.revPath,
    List.append_eq, List.map_append, List.map_reverse, List.map_map]
  rfl

end

theorem boundaryMap_map h
    (f : C(DiskAttachment r, DiskAttachment s))
    (hv : ∀ a, f (old r _ a) = old s _ (h.onV a))
    (he : ∀ e t, f (graphEdgePath r e t) = graphEdgePath s (h.onE e) t)
    (b : BoundaryWords r) :
    f.comp b.boundaryMap = (b.map h).boundaryMap := by
  ext x
  obtain ⟨⟨i, t⟩, hi⟩ := squareSideQuotient_surjective (unitBoundarySquareHomeomorph x)
  change f (b.squareMap (unitBoundarySquareHomeomorph x)) =
    (b.map h).squareMap (unitBoundarySquareHomeomorph x)
  erw [← hi, squareMap_side, squareMap_side]
  exact ContinuousEdgeWords.realize_map_apply h f (old r _) (old s _)
    (graphEdgePath r) (graphEdgePath s) hv he (b.word i) (b.isPath i) t

end FiniteChains.ClassicalGraphModel.BoundaryWords

namespace FiniteChains.ClassicalCW

section

open Set Topology
open ClassicalSkeletonAttachment RelativeAttachment ClassicalGraphModel ContinuousEdgeWords
variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]

/-! The actual graph underlying the original CW one-skeleton. -/

theorem isClosed_of_closedCell_constant S
    (hS : ∀ n (j : RelCWComplex.cell (Set.univ : Set X) n),
      CWComplex.closedCell n j ⊆ S ∨ Disjoint (CWComplex.closedCell n j) S) : IsClosed S := by
  apply (CWComplex.closed Set.univ S (Set.subset_univ _)).mpr
  intro n j
  rcases hS n j with h | h
  · rw [Set.inter_eq_right.mpr h]
    exact CWComplex.isClosed_closedCell
  · rw [Set.disjoint_iff_inter_eq_empty.mp h.symm]
    exact isClosed_empty

theorem cw_pathComponent_isClopen (x : X) : IsClopen (pathComponent x) := by
  have hcell n (j : RelCWComplex.cell (Set.univ : Set X) n) :
      CWComplex.closedCell n j ⊆ pathComponent x ∨
        Disjoint (CWComplex.closedCell n j) (pathComponent x) := by
    by_cases h : (CWComplex.closedCell n j ∩ pathComponent x).Nonempty
    · obtain ⟨y, hy, hxy⟩ := h
      left
      intro z hz
      exact hxy.trans (closedCell_joined n j hy hz).joined
    · exact Or.inr (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h))
  refine ⟨isClosed_of_closedCell_constant (pathComponent x) hcell, ?_⟩
  apply isClosed_compl_iff.mp
  apply isClosed_of_closedCell_constant <;> grind

/-- Connected classical CW complexes are actually path connected. -/
theorem cw_pathConnectedSpace [ConnectedSpace X] : PathConnectedSpace X where
  nonempty := inferInstance
  joined x y := by
    have h := (cw_pathComponent_isClopen x).eq_univ (pathComponent.nonempty x)
    exact show y ∈ pathComponent x from by simp_all

theorem zeroSkeleton_cellSeparated :
    CellSeparated (CWComplex.skeletonLT (Set.univ : Set X) (1 : ℕ∞) : Set X) := by
  intro n j
  by_cases hn : n = 0
  · subst n
    exact (Set.subsingleton_singleton (a := RelCWComplex.map 0 j ![])).anti (by
      simp [CWComplex.openCell_zero_eq_singleton])
  · intro x hx y hy
    exact False.elim (Set.disjoint_left.mp
      (CWComplex.disjoint_skeletonLT_openCell
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)) hx.1 hx.2)

theorem zeroSkeleton_discrete :
    DiscreteTopology (SkeletonCarrier (Set.univ : Set X) 1) :=
  zeroSkeleton_cellSeparated.isDiscrete.to_subtype

def zeroCellPoint (j : RelCWComplex.cell (Set.univ : Set X) 0) :
    SkeletonCarrier (Set.univ : Set X) 1 :=
  ⟨vertexPoint j, CWComplex.closedCell_subset_skeletonLT 0 j
    (by rw [CWComplex.closedCell_zero_eq_singleton]; rfl)⟩

theorem zeroCellPoint_bijective : Function.Bijective (zeroCellPoint (X := X)) := by
  constructor
  · intro i j h
    have hi : vertexPoint i ∈ CWComplex.openCell 0 i := by
      rw [CWComplex.openCell_zero_eq_singleton]
      rfl
    have hj : vertexPoint i ∈ CWComplex.openCell 0 j := by
      have hv : vertexPoint i = vertexPoint j := congrArg Subtype.val h
      rw [hv, CWComplex.openCell_zero_eq_singleton]
      rfl
    have hlabel := RelCWComplex.eq_of_not_disjoint_openCell
      fun hd => Set.disjoint_left.mp hd hi hj
    exact eq_of_heq (Sigma.mk.inj_iff.mp hlabel).2
  · intro x
    have hx := x.property
    change x.val ∈ (CWComplex.skeletonLT (Set.univ : Set X) (1 : ℕ∞) : Set X) at hx
    rw [← CWComplex.iUnion_openCell_eq_skeletonLT] at hx
    obtain ⟨n, hn, j, hj⟩ := by simpa only [Set.mem_iUnion] using hx
    have hn' : n < 1 := by exact_mod_cast hn
    have hn0 : n = 0 := by omega
    subst n
    refine ⟨j, Subtype.ext ?_⟩
    exact (show x.val = vertexPoint j from by
      simpa only [CWComplex.openCell_zero_eq_singleton, Set.mem_singleton_iff, vertexPoint] using hj).symm

/-- The literal original zero-cells label the vertices bijectively. -/
def zeroCellEquiv : RelCWComplex.cell (Set.univ : Set X) 0 ≃
    SkeletonCarrier (Set.univ : Set X) 1 :=
  Equiv.ofBijective zeroCellPoint zeroCellPoint_bijective

variable (K : Whitehead.TwoComplex)

theorem oneSkeleton_nonempty : Nonempty (OneSkeleton K) := by
  let x : K := Classical.choice inferInstance
  let j := pointVertex x
  exact ⟨skeletonInclusion Set.univ 1 (zeroCellPoint j)⟩

theorem oneSkeleton_pathConnectedSpace : PathConnectedSpace (OneSkeleton K) where
  nonempty := oneSkeleton_nonempty K
  joined x y := by
    letI := cw_pathConnectedSpace (X := K)
    obtain ⟨p⟩ := PathConnectedSpace.joined x.val y.val
    obtain ⟨q, _⟩ := path_into_oneSkeleton K x y p
    exact ⟨q⟩

abbrev originalGraphAttaching := skeletonAttachingMap (Set.univ : Set K) 1

def originalGraph := graphCx (originalGraphAttaching K)

theorem originalGraph_isConnected : Comb.IsConnected (originalGraph K) := by
  letI := zeroSkeleton_discrete (X := K)
  letI : PathConnectedSpace (SkeletonCarrier (Set.univ : Set K) 2) :=
    oneSkeleton_pathConnectedSpace K
  let e := skeletonAsDiskAttachment (Set.univ : Set K) 1
  letI :=
    e.surjective.pathConnectedSpace e.continuous
  exact graphCx_isConnected (originalGraphAttaching K) (originalGraphAttaching K).continuous

/-- The original graph admits a spanning tree, including for arbitrary
infinite cell families. Its existence uses actual continuous connectedness. -/
theorem originalGraph_exists_spanningTree v :
    ∃ T : Comb.SpanningTree (originalGraph K), T.root = v :=
  Comb.SpanningTree.exists_of_isConnected (originalGraph_isConnected K) v

end

open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment
open Set Topology

section

open scoped unitInterval
variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  {C D E : CWComplex.Subcomplex (Set.univ : Set X)}

/-! Original subcomplex inclusions induce compatible graph inclusions and
actual maps of disk models, retaining every original vertex and edge. -/

theorem subcomplex_cell_mono (h : (C : Set X) ⊆ D) n : C.I n ⊆ D.I n := by
  intro j hj
  have hx := CWComplex.map_zero_mem_openCell n j
  have hxD := h (C.openCell_subset_of_mem hj hx)
  by_contra hn
  exact Set.disjoint_left.mp (D.disjoint_openCell_subcomplex_of_not_mem hn) hx hxD

def subcomplexCellInclusion (h : (C : Set X) ⊆ D) n :
    RelCWComplex.cell (C : Set X) n ↪ RelCWComplex.cell (D : Set X) n :=
  ⟨fun j => ⟨j.val, subcomplex_cell_mono h n j.property⟩,
    fun _ _ he => Subtype.ext (congrArg (fun z : RelCWComplex.cell (D : Set X) n => z.val) he)⟩

theorem subcomplex_skeleton_mono (h : (C : Set X) ⊆ D) (n : ℕ) :
    (CWComplex.skeletonLT (C : Set X) (n : ℕ∞) : Set X) ⊆
      CWComplex.skeletonLT (D : Set X) n := by
  intro x hx
  rw [← CWComplex.iUnion_openCell_eq_skeletonLT] at hx ⊢
  obtain ⟨m, hm, j, hxj⟩ := by simpa only [Set.mem_iUnion] using hx
  exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hm,
    Set.mem_iUnion.mpr ⟨subcomplexCellInclusion h m j, hxj⟩⟩⟩

def subcomplexSkeletonInclusion (h : (C : Set X) ⊆ D) n :
    C(SkeletonCarrier (C : Set X) n, SkeletonCarrier (D : Set X) n) :=
  ⟨fun x => ⟨x.val, subcomplex_skeleton_mono h n x.property⟩,
    continuous_subtype_val.subtype_mk _⟩

theorem subcomplexSkeletonInclusion_injective (h : (C : Set X) ⊆ D) n :
    Function.Injective (subcomplexSkeletonInclusion h n) :=
  fun _ _ he => Subtype.ext (congrArg (fun z : SkeletonCarrier (D : Set X) n => z.val) he)

def subcomplexGraph (C : CWComplex.Subcomplex (Set.univ : Set X)) :=
  graphCx (skeletonAttachingMap (C : Set X) 1)

def subcomplexGraphInclusion (h : (C : Set X) ⊆ D) :
    Comb.Hom (subcomplexGraph C) (subcomplexGraph D) where
  onV := subcomplexSkeletonInclusion h 1
  onE := subcomplexCellInclusion h 1
  onF := Empty.elim
  src_onE _ := Subtype.ext rfl
  tgt_onE _ := Subtype.ext rfl
  base_onF f := Empty.elim f
  att_onF f := Empty.elim f

theorem subcomplexGraphInclusion_injective_V (h : (C : Set X) ⊆ D) :
    Function.Injective (subcomplexGraphInclusion h).onV :=
  subcomplexSkeletonInclusion_injective h 1

theorem subcomplexGraphInclusion_injective_E (h : (C : Set X) ⊆ D) :
    Function.Injective (subcomplexGraphInclusion h).onE :=
  (subcomplexCellInclusion h 1).injective

theorem subcomplexGraphInclusion_comp (h : (C : Set X) ⊆ D)
    (k : (D : Set X) ⊆ E) :
    (subcomplexGraphInclusion k).comp (subcomplexGraphInclusion h) =
      subcomplexGraphInclusion (h.trans k) := by
  refine Comb.Hom.ext' ?_ ?_ ?_
  · rfl
  · rfl
  · funext f
    exact Empty.elim f

theorem subcomplexZeroSkeleton_discrete (C : CWComplex.Subcomplex (Set.univ : Set X)) :
    DiscreteTopology (SkeletonCarrier (C : Set X) 1) := by
  have hs : (CWComplex.skeletonLT (C : Set X) (1 : ℕ∞) : Set X) ⊆
      (CWComplex.skeletonLT (Set.univ : Set X) (1 : ℕ∞)) := by
    intro x hx
    rw [← CWComplex.iUnion_openCell_eq_skeletonLT] at hx ⊢
    obtain ⟨n, hn, j, hj⟩ := by simpa only [Set.mem_iUnion] using hx
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hn,
      Set.mem_iUnion.mpr ⟨j.val, hj⟩⟩⟩
  exact (zeroSkeleton_cellSeparated.mono hs).isDiscrete.to_subtype

def subcomplexDiskMap h n :=
  (⟨_, (skeletonAsDiskAttachment (D : Set X) n).continuous⟩ :
      C(SkeletonCarrier (D : Set X) (n + 1), _)).comp
    ((subcomplexSkeletonInclusion h (n + 1)).comp
      ⟨_, (skeletonAttachmentHomeomorph (C : Set X) n).continuous⟩)

theorem subcomplexDiskMap_skeleton h n
    z :
    skeletonAttachmentHomeomorph (D : Set X) n (subcomplexDiskMap h n z) =
      subcomplexSkeletonInclusion h (n + 1) (skeletonAttachmentHomeomorph (C : Set X) n z) :=
  (skeletonAttachmentHomeomorph (D : Set X) n).apply_symm_apply _

theorem subcomplexDiskMap_old h n
    x :
    subcomplexDiskMap h n (old (skeletonAttachingMap (C : Set X) n) _ x) =
      old (skeletonAttachingMap (D : Set X) n) _ (subcomplexSkeletonInclusion h n x) := by
  apply (skeletonAttachmentHomeomorph (D : Set X) n).injective
  rw [subcomplexDiskMap_skeleton]
  apply Subtype.ext
  rfl

theorem subcomplexDiskMap_cell h n
    j x :
    subcomplexDiskMap h n (cell (skeletonAttachingMap (C : Set X) n) _ ⟨j, x⟩) =
      cell (skeletonAttachingMap (D : Set X) n) _ ⟨subcomplexCellInclusion h n j, x⟩ := by
  apply (skeletonAttachmentHomeomorph (D : Set X) n).injective
  rw [subcomplexDiskMap_skeleton]
  apply Subtype.ext
  erw [skeletonAttachmentHomeomorph_cell, skeletonAttachmentHomeomorph_cell]
  rfl

def subcomplexGraphDiskMap (h : (C : Set X) ⊆ D) := subcomplexDiskMap h 1

theorem subcomplexGraphDiskMap_skeleton h
    z :
    skeletonAttachmentHomeomorph (D : Set X) 1 (subcomplexGraphDiskMap h z) =
      subcomplexSkeletonInclusion h 2 (skeletonAttachmentHomeomorph (C : Set X) 1 z) :=
  (skeletonAttachmentHomeomorph (D : Set X) 1).apply_symm_apply _

theorem subcomplexGraphDiskMap_old h
    v :
    subcomplexGraphDiskMap h
      (old (skeletonAttachingMap (C : Set X) 1) _ v) =
      old (skeletonAttachingMap (D : Set X) 1) _ ((subcomplexGraphInclusion h).onV v) := by
  apply (skeletonAttachmentHomeomorph (D : Set X) 1).injective
  rw [subcomplexGraphDiskMap_skeleton]
  apply Subtype.ext
  rfl

theorem subcomplexGraphDiskMap_edge h
    j t :
    subcomplexGraphDiskMap h (graphEdgePath (skeletonAttachingMap (C : Set X) 1) j t) =
      graphEdgePath (skeletonAttachingMap (D : Set X) 1)
        ((subcomplexGraphInclusion h).onE j) t := by
  apply (skeletonAttachmentHomeomorph (D : Set X) 1).injective
  rw [subcomplexGraphDiskMap_skeleton]
  apply Subtype.ext
  erw [skeletonAttachmentHomeomorph_cell, skeletonAttachmentHomeomorph_cell]
  rfl

theorem subcomplexGraphDiskMap_comp (h : (C : Set X) ⊆ D)
    (k : (D : Set X) ⊆ E) :
    (subcomplexGraphDiskMap k).comp (subcomplexGraphDiskMap h) =
      subcomplexGraphDiskMap (h.trans k) := by
  ext z
  apply (skeletonAttachmentHomeomorph (E : Set X) 1).injective
  erw [subcomplexGraphDiskMap_skeleton, subcomplexGraphDiskMap_skeleton,
    subcomplexGraphDiskMap_skeleton]
  rfl

end

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  {C D : CWComplex.Subcomplex (Set.univ : Set X)}

/-! Every original two-cell has a boundary word in the exact graph of
its subcomplex. -/

def subcomplexCellBoundary (C : CWComplex.Subcomplex (Set.univ : Set X))
    (j : RelCWComplex.cell (C : Set X) 2) :
    C(UnitBoundary (Fin 2 → ℝ), DiskAttachment (skeletonAttachingMap (C : Set X) 1)) := by
  let a : C(UnitBoundary (Fin 2 → ℝ),
      BoundaryFamily (RelCWComplex.cell (C : Set X) 2) (Fin 2 → ℝ)) :=
    ⟨fun x => ⟨j, x⟩, continuous_sigmaMk
      (σ := fun _ : RelCWComplex.cell (C : Set X) 2 => UnitBoundary (Fin 2 → ℝ))⟩
  exact (skeletonAsDiskAttachment (C : Set X) 1).toContinuousMap.comp
    ((skeletonAttachingMap (C : Set X) 2).comp a)

theorem subcomplexCellBoundary_natural h
    j :
    (subcomplexGraphDiskMap h).comp (subcomplexCellBoundary C j) =
      subcomplexCellBoundary D (subcomplexCellInclusion h 2 j) := by
  ext a
  apply (skeletonAttachmentHomeomorph (D : Set X) 1).injective
  change skeletonAttachmentHomeomorph (D : Set X) 1
    (subcomplexGraphDiskMap h (subcomplexCellBoundary C j a)) =
    skeletonAttachmentHomeomorph (D : Set X) 1
      (subcomplexCellBoundary D (subcomplexCellInclusion h 2 j) a)
  rw [subcomplexGraphDiskMap_skeleton]
  change subcomplexSkeletonInclusion h 2
      ((skeletonAttachmentHomeomorph (C : Set X) 1)
        ((skeletonAttachmentHomeomorph (C : Set X) 1).symm _)) =
    (skeletonAttachmentHomeomorph (D : Set X) 1)
      ((skeletonAttachmentHomeomorph (D : Set X) 1).symm _)
  rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  apply Subtype.ext
  rfl

theorem subcomplexCellBoundary_word_exists
    (C : CWComplex.Subcomplex (Set.univ : Set X))
    (j : RelCWComplex.cell (C : Set X) 2) :
    ∃ W : BoundaryWords (skeletonAttachingMap (C : Set X) 1),
      (subcomplexCellBoundary C j).Homotopic W.boundaryMap := by
  letI := subcomplexZeroSkeleton_discrete C
  exact boundaryMap_homotopic_boundaryWords (skeletonAttachingMap (C : Set X) 1)
    (skeletonAttachingMap (C : Set X) 1).continuous (subcomplexCellBoundary C j)

theorem subcomplexBoundaryWord_map (h : (C : Set X) ⊆ D)
    (W : BoundaryWords (skeletonAttachingMap (C : Set X) 1)) :
    (subcomplexGraphDiskMap h).comp W.boundaryMap =
      (W.map (subcomplexGraphInclusion h)).boundaryMap :=
  W.boundaryMap_map (subcomplexGraphInclusion h) (subcomplexGraphDiskMap h)
    (subcomplexGraphDiskMap_old h) (subcomplexGraphDiskMap_edge h)

end FiniteChains.ClassicalCW

namespace FiniteChains.ClassicalCW.ChainWords

open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment
open Set Topology

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)] {n : ℕ}
  (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set X)) (hC : Monotone C)

/-! Simultaneous original-cell words for a finite filtration. -/

/-- Actual circle words and their homotopies. A seeded relative construction
may prescribe these on C0; the default is supplied by graph cellularization. -/
class Choices where
  cellWord : ∀ (i : Fin (n + 1)) (_j : RelCWComplex.cell (C i : Set X) 2),
    BoundaryWords (skeletonAttachingMap (C i : Set X) 1)
  cellWord_spec : ∀ i j,
    (subcomplexCellBoundary (C i) j).Homotopic (cellWord i j).boundaryMap

abbrev TopCell := RelCWComplex.cell (C (Fin.last n) : Set X) 2

def topCell i j :=
  subcomplexCellInclusion (hC (Fin.le_last i)) 2 j

def birthSet (j : TopCell C) :=
  Finset.univ.filter fun i => j.val ∈ (C i).I 2

theorem birthSet_nonempty j : (birthSet C j).Nonempty :=
  ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩⟩

def birth j := (birthSet C j).min' (birthSet_nonempty C j)

theorem birth_mem j : j.val ∈ (C (birth C j)).I 2 :=
  (Finset.mem_filter.mp (Finset.min'_mem (birthSet C j) (birthSet_nonempty C j))).2

theorem birth_le j i (hj : j.val ∈ (C i).I 2) :
    birth C j ≤ i :=
  Finset.min'_le (birthSet C j) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

def birthCell j : RelCWComplex.cell (C (birth C j) : Set X) 2 :=
  ⟨j.val, birth_mem C j⟩

variable [Choices C]

def birthWord j :=
  Choices.cellWord (birth C j) (birthCell C j)

theorem birthWord_spec j :
    (subcomplexCellBoundary (C (birth C j)) (birthCell C j)).Homotopic
      (birthWord C j).boundaryMap :=
  Choices.cellWord_spec (birth C j) (birthCell C j)

def word i j :=
  (birthWord C (topCell C hC i j)).map
    (subcomplexGraphInclusion (hC (birth_le C (topCell C hC i j) i j.property)))

theorem word_natural {i k : Fin (n + 1)} hik
    j :
    word C hC k (subcomplexCellInclusion (hC hik) 2 j) =
      (word C hC i j).map (subcomplexGraphInclusion (hC hik)) := by
  unfold word
  rw [BoundaryWords.map_comp, subcomplexGraphInclusion_comp]
  rfl

end

open scoped unitInterval ContinuousMap
variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)] {n : ℕ}
  (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set X)) (hC : Monotone C) [Choices C]

/-! The actual attaching homotopies are chosen at birth as well. -/

def birthHomotopy j := Classical.choice (birthWord_spec C j)

def wordHomotopy i j :
    (subcomplexCellBoundary (C i) j).Homotopy (word C hC i j).boundaryMap where
  toContinuousMap := (subcomplexGraphDiskMap
    (hC (birth_le C (topCell C hC i j) i j.property))).comp
      (birthHomotopy C (topCell C hC i j)).toContinuousMap
  map_zero_left a := by
    change subcomplexGraphDiskMap _ (birthHomotopy C _ (0, a)) = _
    rw [(birthHomotopy C _).apply_zero]
    exact congrArg (fun f => f a) (subcomplexCellBoundary_natural
      (hC (birth_le C (topCell C hC i j) i j.property))
      (birthCell C (topCell C hC i j)))
  map_one_left a := by
    change subcomplexGraphDiskMap _ (birthHomotopy C _ (1, a)) = _
    rw [(birthHomotopy C _).apply_one]
    exact congrArg (fun f => f a) (subcomplexBoundaryWord_map
      (hC (birth_le C (topCell C hC i j) i j.property))
      (birthWord C (topCell C hC i j)))

theorem wordHomotopy_natural {i k : Fin (n + 1)} hik
    j t a :
    wordHomotopy C hC k (subcomplexCellInclusion (hC hik) 2 j) (t, a) =
      subcomplexGraphDiskMap (hC hik) (wordHomotopy C hC i j (t, a)) := by
  change subcomplexGraphDiskMap _
      (birthHomotopy C (topCell C hC k (subcomplexCellInclusion (hC hik) 2 j)) (t, a)) =
    subcomplexGraphDiskMap (hC hik)
      (subcomplexGraphDiskMap _ (birthHomotopy C (topCell C hC i j) (t, a)))
  exact (congrArg (fun f => f (birthHomotopy C (topCell C hC i j) (t, a)))
    (subcomplexGraphDiskMap_comp
      (hC (birth_le C (topCell C hC i j) i j.property)) (hC hik))).symm

def rawAttaching i :
    C(BoundaryFamily (RelCWComplex.cell (C i : Set X) 2) (Fin 2 → ℝ),
      DiskAttachment (skeletonAttachingMap (C i : Set X) 1)) :=
  ⟨fun a => subcomplexCellBoundary (C i) a.1 a.2,
    continuous_sigma fun j => (subcomplexCellBoundary (C i) j).continuous⟩

def wordAttaching i :
    C(BoundaryFamily (RelCWComplex.cell (C i : Set X) 2) (Fin 2 → ℝ),
      DiskAttachment (skeletonAttachingMap (C i : Set X) 1)) :=
  ⟨fun a => (word C hC i a.1).boundaryMap a.2,
    continuous_sigma fun j => (word C hC i j).boundaryMap.continuous⟩

def attachingHomotopy i : (rawAttaching C i).Homotopy (wordAttaching C hC i) := by
  let H j := wordHomotopy C hC i j
  let F : C(BoundaryFamily (RelCWComplex.cell (C i : Set X) 2) (Fin 2 → ℝ),
      C(I, DiskAttachment (skeletonAttachingMap (C i : Set X) 1))) :=
    ⟨fun a => ((H a.1).toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry a.2,
      continuous_sigma (fun j =>
        ((H j).toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry.continuous)⟩
  exact {
    toContinuousMap := F.uncurry.comp ⟨Prod.swap, continuous_swap⟩
    map_zero_left := fun a => (H a.1).apply_zero a.2
    map_one_left := fun a => (H a.1).apply_one a.2 }

theorem attachingHomotopy_natural {i k : Fin (n + 1)} hik
    j t a :
    attachingHomotopy C hC k (t, ⟨subcomplexCellInclusion (hC hik) 2 j, a⟩) =
      subcomplexGraphDiskMap (hC hik) (attachingHomotopy C hC i (t, ⟨j, a⟩)) :=
  wordHomotopy_natural C hC hik j t a

def wordDiskChange i :=
  naturalDiskAttachingEquiv (rawAttaching C i) (wordAttaching C hC i)
    (attachingHomotopy C hC i)

end FiniteChains.ClassicalCW.ChainWords

namespace FiniteChains.ClassicalCW

open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment
open Set Topology
open scoped ContinuousMap
variable (K : Whitehead.TwoComplex)

/-! Actual graph-and-word-disk models for all stages of an original CW
chain. -/

theorem subcomplex_mem_skeleton_three (C : CWComplex.Subcomplex Set.univ)
    (x : C) : x.val ∈ CWComplex.skeletonLT (C : Set K) 3 := by
  have hx := x.property
  have hx' := (CWComplex.iUnion_openCell_eq_complex (C := (C : Set K))).symm
  have hmem := congrArg (fun S : Set K => x.val ∈ S) hx'
  have hx := Eq.mp hmem hx
  obtain ⟨n, j, hj⟩ := by simpa only [Set.mem_iUnion] using hx
  have hn : n < 3 := by
    by_contra h
    have hn2 : 2 < n := by omega
    letI := K.dimension n hn2
    exact isEmptyElim j.val
  change x.val ∈ (CWComplex.skeletonLT (C : Set K) (3 : ℕ∞) : Set K)
  rw [← CWComplex.iUnion_openCell_eq_skeletonLT]
  exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨by exact_mod_cast hn,
    Set.mem_iUnion.mpr ⟨j, hj⟩⟩⟩

def subcomplexTopSkeletonHomeomorph (C : CWComplex.Subcomplex (Set.univ : Set K)) :
    C ≃ₜ SkeletonCarrier (C : Set K) 3 where
  toFun x := ⟨x.val, subcomplex_mem_skeleton_three K C x⟩
  invFun x := ⟨x.val, (CWComplex.skeletonLT (C : Set K) 3).subset_complex x.property⟩
  left_inv _x := Subtype.ext rfl
  right_inv _x := Subtype.ext rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

def subcomplexAsDiskAttachment C :=
  (subcomplexTopSkeletonHomeomorph K C).trans (skeletonAsDiskAttachment (C : Set K) 2)

namespace ChainWords

variable {n : ℕ} (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set K)) (hC : Monotone C)
  [Choices C]

def rawDiskEquiv i :=
  (subcomplexAsDiskAttachment K (C i)).toHomotopyEquiv.trans
    (diskAttachmentBaseChangeHomotopyEquiv (skeletonAttachingMap (C i : Set K) 2)
      (skeletonAsDiskAttachment (C i : Set K) 1).toHomotopyEquiv)

def wordDiskEquiv i :=
  (rawDiskEquiv K C i).trans (wordDiskChange C hC i)

end ChainWords

end FiniteChains.ClassicalCW

namespace FiniteChains.ClassicalGraphModel

open RelativeAttachment
open scoped unitInterval Topology
variable {V J M : Type} [TopologicalSpace V] [DiscreteTopology V]
  (r : BoundaryFamily J (Fin 1 → ℝ) → V)

/-! Attaching word disks cannot connect distinct graph components. -/

def graphComponentSetoid : Setoid V where
  r := Comb.Reach (graphCx r)
  iseqv := {
    refl := Comb.reach_self (graphCx r)
    symm := by
      rintro a b ⟨l, hl⟩
      exact ⟨Comb.revPath l, Comb.isPath_revPath hl⟩
    trans := by
      rintro a b c ⟨l, hl⟩ ⟨m, hm⟩
      exact ⟨l ++ m, hl.append hm⟩ }

abbrev GraphComponents := Quotient (graphComponentSetoid r)

local instance : TopologicalSpace (GraphComponents r) := ⊥
local instance : DiscreteTopology (GraphComponents r) := ⟨rfl⟩

def graphComponentMap :=
  desc r (boundaryFamilyInclusion J (Fin 1 → ℝ))
    ⟨Quotient.mk _, continuous_of_discreteTopology⟩
    ⟨fun d => Quotient.mk _ (graphSrc r d.1),
      continuous_sigma fun j =>
        (continuous_const : Continuous fun _ : ClosedUnitBall (Fin 1 → ℝ) =>
          Quotient.mk (graphComponentSetoid r) (graphSrc r j))⟩
    fun a => by
      rcases a with ⟨j, a⟩
      rcases graphBoundary_cases a with rfl | rfl
      · rfl
      · apply Eq.symm
        exact Quotient.sound (show Comb.Reach (graphCx r) (graphSrc r j) (graphTgt r j)
          from ⟨[(j, true)], rfl, rfl⟩)

theorem graphComponentMap_path {x y : V}
    (p : Path (old r (boundaryFamilyInclusion J _) x)
      (old r (boundaryFamilyInclusion J _) y)) t :
    graphComponentMap r (p t) = Quotient.mk (graphComponentSetoid r) x := by
  have h := TotallyDisconnectedSpace.eq_of_continuous
    (fun t => graphComponentMap r (p t)) ((graphComponentMap r).continuous.comp p.continuous) t 0
  simp_all [p.source, graphComponentMap]

theorem graphComponentMap_boundaryWord (W : BoundaryWords r)
    a :
    graphComponentMap r (W.boundaryMap a) =
      Quotient.mk (graphComponentSetoid r) (W.vertex (squareSideMap (0, false) 0)) := by
  have hedge s :
      Quotient.mk (graphComponentSetoid r) (W.vertex (squareSideMap s 0)) =
        Quotient.mk (graphComponentSetoid r) (W.vertex (squareSideMap s 1)) := by
    exact Quotient.sound ⟨W.word s, W.isPath s⟩
  have hcorner s :
      Quotient.mk (graphComponentSetoid r) (W.vertex (squareSideMap s 0)) =
        Quotient.mk (graphComponentSetoid r) (W.vertex (squareSideMap (0, false) 0)) := by
    rcases s with ⟨i, b⟩
    fin_cases i <;> cases b
    · rfl
    · have h₁ : squareSideMap (0, true) 0 = squareSideMap (1, false) 1 := by
        apply Subtype.ext
        funext i
        fin_cases i <;> rfl
      have h₀ : squareSideMap (1, false) 0 = squareSideMap (0, false) 0 := by
        apply Subtype.ext
        funext i
        fin_cases i <;> rfl
      exact (congrArg (fun z => Quotient.mk (graphComponentSetoid r) (W.vertex z)) h₁).trans
        ((hedge (1, false)).symm.trans
          (congrArg (fun z => Quotient.mk (graphComponentSetoid r) (W.vertex z)) h₀))
    · have h₀ : squareSideMap (1, false) 0 = squareSideMap (0, false) 0 := by
        apply Subtype.ext
        funext i
        fin_cases i <;> rfl
      exact congrArg (fun z => Quotient.mk (graphComponentSetoid r) (W.vertex z)) h₀
    · have h₀ : squareSideMap (1, true) 0 = squareSideMap (0, false) 1 := by
        apply Subtype.ext
        funext i
        fin_cases i <;> rfl
      exact (congrArg (fun z => Quotient.mk (graphComponentSetoid r) (W.vertex z)) h₀).trans
        (hedge (0, false)).symm
  obtain ⟨⟨s, t⟩, hs⟩ := squareSideQuotient_surjective (unitBoundarySquareHomeomorph a)
  change squareSideMap s t = unitBoundarySquareHomeomorph a at hs
  change graphComponentMap r (W.squareMap (unitBoundarySquareHomeomorph a)) = _
  rw [← hs, W.squareMap_side, graphComponentMap_path]
  exact hcorner s

variable (W : M → BoundaryWords r)

def boundaryWordsAttaching : C(BoundaryFamily M (Fin 2 → ℝ), DiskAttachment r) :=
  ⟨fun a => (W a.1).boundaryMap a.2, continuous_sigma fun m => (W m).boundaryMap.continuous⟩

def wordDiskComponentMap :=
  desc (boundaryWordsAttaching r W) (boundaryFamilyInclusion M (Fin 2 → ℝ))
    (graphComponentMap r)
    ⟨fun d => Quotient.mk _ ((W d.1).vertex (squareSideMap (0, false) 0)),
      continuous_sigma fun j =>
        (continuous_const : Continuous (fun _ : ClosedUnitBall (Fin 2 → ℝ) =>
          Quotient.mk (graphComponentSetoid r) ((W j).vertex (squareSideMap (0, false) 0))))⟩
    fun a => graphComponentMap_boundaryWord r (W a.1) a.2

theorem graphCx_isConnected_of_wordDisks
    [PreconnectedSpace (DiskAttachment (boundaryWordsAttaching r W))] :
    Comb.IsConnected (graphCx r) := by
  intro a b
  apply Quotient.exact (s := graphComponentSetoid r)
  exact TotallyDisconnectedSpace.eq_of_continuous (wordDiskComponentMap r W)
    (wordDiskComponentMap r W).continuous
    (old _ _ (old r _ a)) (old _ _ (old r _ b))

omit [DiscreteTopology V] in
theorem graph_vertices_nonempty_of_wordDisks
    [Nonempty (DiskAttachment (boundaryWordsAttaching r W))] : Nonempty V := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (DiskAttachment (boundaryWordsAttaching r W)))
  obtain ⟨z, rfl⟩ := quotientMap_surjective (boundaryWordsAttaching r W)
    (boundaryFamilyInclusion M (Fin 2 → ℝ)) x
  cases z with
  | inr d => exact ⟨(W d.1).vertex (squareSideMap (0, false) 0)⟩
  | inl x =>
    obtain ⟨z, rfl⟩ := quotientMap_surjective r (boundaryFamilyInclusion J (Fin 1 → ℝ)) x
    cases z with
    | inl v => exact ⟨v⟩
    | inr d => exact ⟨graphSrc r d.1⟩

end FiniteChains.ClassicalGraphModel

namespace FiniteChains.ContinuousEdgeWords

open scoped unitInterval Topology

/-! Endpoint-preserving reversal and naturality for actual finite edge-word
paths. -/

theorem realize_congr_list {V E X : Type} [TopologicalSpace X]
    src tgt (v : V → X) edge
    {l m : List (E × Bool)} {a b : V}
    hl (hm : Comb.IsPath src tgt m a b) (he : l = m) :
    realize src tgt v edge l hl = realize src tgt v edge m hm := by
  subst m
  rfl

variable {K : Comb.Complex2} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (v : K.V → X)
  (edge : ∀ e, Path (v (K.src e)) (v (K.tgt e)))

theorem reversed_single g :
    (germPath K.src K.tgt v edge g).symm.Homotopic
      (realize K.src K.tgt v edge [Comb.revGerm g]
        (by simp [Comb.IsPath])) := by
  rcases g with ⟨e, b⟩
  cases b
  · simpa [Comb.germSrc, Comb.germTgt, germPath, Comb.revGerm, Bool.not, Bool.not_false, realize, Path.cast_rfl_rfl,
      Path.symm_symm] using (Path.Homotopic.trans_refl (edge e)).symm
  · exact (Path.Homotopic.trans_refl (edge e).symm).symm

theorem realize_revPath l {a b : K.V}
    (hl : Comb.IsPath K.src K.tgt l a b) :
    (realize K.src K.tgt v edge l hl).symm.Homotopic
      (realize K.src K.tgt v edge (Comb.revPath l) (Comb.isPath_revPath hl)) := by
  induction l generalizing a with
  | nil =>
    cases hl <;> rfl
  | cons g l ih =>
    obtain ⟨rfl, ht⟩ := hl
    rw [realize_congr_list K.src K.tgt v edge
      (Comb.isPath_revPath (p := g :: l) ⟨rfl, ht⟩)
      ((Comb.isPath_revPath ht).append (by simp [Comb.IsPath])) (Comb.revPath_cons g l)]
    erw [Path.trans_symm]
    exact ((ih ht).hcomp (reversed_single v edge g)).trans
      (realize_append K.src K.tgt v edge (Comb.revPath l) [Comb.revGerm g]
        (Comb.isPath_revPath ht) (by simp [Comb.IsPath]))

end FiniteChains.ContinuousEdgeWords

namespace FiniteChains.Comb

open scoped unitInterval Topology in
theorem isPath_ofFn {V E : Type} (src tgt : E → V) n
    (a : Fin (n + 1) → V) g
    (hs : ∀ i, a i.castSucc = germSrc src tgt (g i))
    (ht : ∀ i, germTgt src tgt (g i) = a i.succ) :
    IsPath src tgt (List.ofFn g) (a 0) (a (Fin.last n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append]
    exact (ih (a ∘ Fin.castSucc) (fun i => g i.castSucc)
      (fun i => hs i.castSucc) fun i => ht i.castSucc).append
      ⟨hs (Fin.last n), ht (Fin.last n)⟩

end FiniteChains.Comb

namespace FiniteChains.ContinuousEdgeWords

open scoped unitInterval Topology in
variable {V E X : Type} [TopologicalSpace X] (src tgt : E → V) (v : V → X)
  (edge : ∀ e, Path (v (src e)) (v (tgt e))) in
theorem concat_homotopic_realize_ofFn n
    a g
    hs
    ht
    F
    (hF : ∀ i, (F i).Homotopic
      (realize src tgt v edge [g i] ⟨hs i, ht i⟩)) :
    (Path.concat (v ∘ a) F).Homotopic
      (realize src tgt v edge (List.ofFn g) (Comb.isPath_ofFn src tgt n a g hs ht)) := by
  induction n with
  | zero =>
    rw [Path.concat_zero]
    have he : List.ofFn g = [] := by simp only [List.ofFn_zero]
    rw [realize_congr_list src tgt v edge (Comb.isPath_ofFn src tgt 0 a g hs ht)
      (show Comb.IsPath src tgt [] (a 0) (a (Fin.last 0)) from rfl) he]
    exact Path.Homotopic.refl _
  | succ n ih =>
    rw [Path.concat_succ]
    have he : List.ofFn g = List.ofFn (fun i : Fin n => g i.castSucc) ++ [g (Fin.last n)] := by
      rw [List.ofFn_succ', List.concat_eq_append]
    rw [realize_congr_list src tgt v edge (Comb.isPath_ofFn src tgt (n + 1) a g hs ht)
      ((Comb.isPath_ofFn src tgt n (a ∘ Fin.castSucc) (fun i => g i.castSucc)
        (fun i => hs i.castSucc) fun i => ht i.castSucc).append
          (show Comb.IsPath src tgt [g (Fin.last n)]
            ((a ∘ Fin.castSucc) (Fin.last n)) (a (Fin.last (n + 1))) from
              ⟨hs (Fin.last n), ht (Fin.last n)⟩)) he]
    exact ((ih (a ∘ Fin.castSucc) (fun i => g i.castSucc)
      (fun i => hs i.castSucc) (fun i => ht i.castSucc)
      (fun i => F i.castSucc) fun i => hF i.castSucc).hcomp (hF (Fin.last n))).trans
      (realize_append src tgt v edge
        (List.ofFn fun i : Fin n => g i.castSucc) [g (Fin.last n)]
        (Comb.isPath_ofFn src tgt n (a ∘ Fin.castSucc) (fun i => g i.castSucc)
          (fun i => hs i.castSucc) fun i => ht i.castSucc)
        ⟨hs (Fin.last n), ht (Fin.last n)⟩)

end FiniteChains.ContinuousEdgeWords

namespace FiniteChains.ClassicalGraphModel.BoundaryWords

open RelativeAttachment ContinuousEdgeWords
open scoped unitInterval
variable {V J : Type} [TopologicalSpace V] {r : BoundaryFamily J (Fin 1 → ℝ) → V}
  (W : BoundaryWords r)

/-! The actual four-side attaching map is homotopic to the descended
continuous realization of its based edge word. This retains a homotopy
of circle maps, not merely equality in the fundamental group. -/

theorem corner01Eq : squareSideMap (0, false) 1 = squareSideMap (1, true) 0 := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

theorem corner11Eq : squareSideMap (1, true) 1 = squareSideMap (0, true) 1 := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

theorem corner10Eq : squareSideMap (0, true) 0 = squareSideMap (1, false) 1 := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

theorem corner00Eq : squareSideMap (1, false) 0 = squareSideMap (0, false) 0 := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

theorem realize_cast_eq {V E X : Type} [TopologicalSpace X]
    (src tgt : E → V) (v : V → X) edge
    l {a b a' b' : V}
    hl hl'
    (ha : a' = a) (hb : b' = b) :
    (realize src tgt v edge l hl).cast (congrArg v ha) (congrArg v hb) =
      realize src tgt v edge l hl' := by
  cases ha
  cases hb
  rfl

def loopRealization :=
  realize (graphSrc r) (graphTgt r) (old r (boundaryFamilyInclusion J _))
    (graphEdgePath r) W.loopWord W.loopWord_isPath

theorem corner_value s t (ht : t = 0 ∨ t = 1) :
    W.squareMap (squareSideMap s t) =
      old r (boundaryFamilyInclusion J _) (W.vertex (squareSideMap s t)) :=
  (W.squareMap_side s t).trans (W.sidePath_endpoint s t ht)

def baseEquality := (corner_value W (0, false) 0 (Or.inl rfl)).symm

def basedTraversal :=
  (squareBoundaryTraversal.map W.squareMap.continuous).cast W.baseEquality W.baseEquality

theorem basedTraversal_homotopic_loopRealization : W.basedTraversal.Homotopic W.loopRealization := by
  let vG := old r (boundaryFamilyInclusion J (Fin 1 → ℝ))
  let a₀ := W.vertex squareCorner00
  let a₁ := W.vertex squareCorner01
  let a₂ := W.vertex squareCorner11
  let a₃ := W.vertex squareCorner10
  have e₀ := W.baseEquality
  have e₁ :=
    (corner_value W (0, false) 1 (Or.inr rfl)).symm
  have e₂ :=
    (corner_value W (0, true) 1 (Or.inr rfl)).symm
  have e₃ :=
    (corner_value W (0, true) 0 (Or.inl rfl)).symm
  let D₀ := (squareTraversalLeft.map W.squareMap.continuous).cast e₀ e₁
  let D₁ := (squareTraversalTop.map W.squareMap.continuous).cast e₁ e₂
  let D₂ := (squareTraversalRight.map W.squareMap.continuous).cast e₂ e₃
  let D₃ := (squareTraversalBottom.map W.squareMap.continuous).cast e₃ e₀
  have ht : W.basedTraversal = (D₀.trans D₁).trans (D₂.trans D₃) := by
    unfold basedTraversal squareBoundaryTraversal
    rw [Path.map_trans, Path.map_trans, Path.map_trans]
    rfl
  let l₀ := W.word (0, false)
  let l₁ := W.word (1, true)
  let l₂ := Comb.revPath (X := graphCx r) (W.word (0, true))
  let l₃ := Comb.revPath (X := graphCx r) (W.word (1, false))
  have hw₀ := W.isPath (0, false)
  have hw₁ : Comb.IsPath (graphSrc r) (graphTgt r) l₁ a₁ a₂ := by
    have hh := W.isPath (1, true)
    rw [← corner01Eq, corner11Eq] at hh
    exact hh
  have hw₂ :=
    Comb.isPath_revPath (X := graphCx r) (W.isPath (0, true))
  have hw₃ : Comb.IsPath (graphSrc r) (graphTgt r) l₃ a₃ a₀ := by
    have hh := Comb.isPath_revPath (X := graphCx r) (W.isPath (1, false))
    rw [← corner10Eq, corner00Eq] at hh
    exact hh
  let R₀ := realize (graphSrc r) (graphTgt r) vG (graphEdgePath r) l₀ hw₀
  let R₁ := realize (graphSrc r) (graphTgt r) vG (graphEdgePath r) l₁ hw₁
  let R₂ := realize (graphSrc r) (graphTgt r) vG (graphEdgePath r) l₂ hw₂
  let R₃ := realize (graphSrc r) (graphTgt r) vG (graphEdgePath r) l₃ hw₃
  have H₀ : D₀.Homotopic R₀ := by
    have he : D₀ = R₀ := by
      apply Path.ext
      funext t
      exact W.squareMap_side (0, false) t
    simpa only [he] using Path.Homotopic.refl R₀
  have H₁ : D₁.Homotopic R₁ := by
    have ha := congrArg W.vertex corner01Eq
    have hb := congrArg W.vertex corner11Eq.symm
    have hd : D₁ = (W.sidePath (1, true)).cast (congrArg vG ha) (congrArg vG hb) := by
      apply Path.ext
      funext t
      exact W.squareMap_side (1, true) t
    have he := hd.trans (realize_cast_eq (graphSrc r) (graphTgt r) vG
      (graphEdgePath r) l₁ (W.isPath (1, true)) hw₁ ha hb)
    simpa only [he] using Path.Homotopic.refl R₁
  have H₂ : D₂.Homotopic R₂ := by
    have hd : D₂ = (W.sidePath (0, true)).symm := by
      apply Path.ext
      funext t
      exact W.squareMap_side (0, true) (unitInterval.symm t)
    rw [hd]
    exact realize_revPath (K := graphCx r) vG (graphEdgePath r)
      (W.word (0, true)) (W.isPath (0, true))
  have H₃ : D₃.Homotopic R₃ := by
    have ha := congrArg W.vertex corner10Eq
    have hb := congrArg W.vertex corner00Eq.symm
    have hd : (W.sidePath (1, false)).symm.cast (congrArg vG ha) (congrArg vG hb) = D₃ := by
      apply Path.ext
      funext t
      exact (W.squareMap_side (1, false) (unitInterval.symm t)).symm
    have HH := (realize_revPath (K := graphCx r) vG (graphEdgePath r)
      (W.word (1, false)) (W.isPath (1, false))).pathCast (congrArg vG ha) (congrArg vG hb)
    have hr : (realize (graphSrc r) (graphTgt r) vG (graphEdgePath r) l₃
        (Comb.isPath_revPath (X := graphCx r) (W.isPath (1, false)))).cast
          (congrArg vG ha) (congrArg vG hb) = R₃ :=
      realize_cast_eq (graphSrc r) (graphTgt r) vG (graphEdgePath r) l₃ _ hw₃ ha hb
    erw [hd, hr] at HH
    exact HH
  have Hs : W.basedTraversal.Homotopic ((R₀.trans R₁).trans (R₂.trans R₃)) := by
    rw [ht]
    exact (H₀.hcomp H₁).hcomp (H₂.hcomp H₃)
  have Hleft := realize_append (graphSrc r) (graphTgt r) vG (graphEdgePath r) l₀ l₁ hw₀ hw₁
  have Hright := realize_append (graphSrc r) (graphTgt r) vG (graphEdgePath r) l₂ l₃ hw₂ hw₃
  have Happend := realize_append (graphSrc r) (graphTgt r) vG (graphEdgePath r)
    (l₀ ++ l₁) (l₂ ++ l₃) (hw₀.append hw₁) (hw₂.append hw₃)
  have Hall := Hs.trans ((Hleft.hcomp Hright).trans Happend)
  simpa only [loopRealization, loopWord, l₀, l₁, l₂, l₃, List.append_eq, List.append_assoc] using Hall

theorem squareLoopDesc_basedTraversal : squareLoopDesc W.basedTraversal = W.squareMap := by
  have hc : squareLoopDesc W.basedTraversal =
      squareLoopDesc (squareBoundaryTraversal.map W.squareMap.continuous) := rfl
  exact hc.trans (squareLoopDesc_map W.squareMap)

def loopBoundaryMap :=
  (squareLoopDesc W.loopRealization).comp unitBoundarySquareHomeomorph.toContinuousMap

theorem boundaryMap_homotopic_loopBoundaryMap : W.boundaryMap.Homotopic W.loopBoundaryMap := by
  have H := squareLoopDesc_homotopic W.basedTraversal_homotopic_loopRealization
  rw [W.squareLoopDesc_basedTraversal] at H
  exact H.comp (ContinuousMap.Homotopic.refl unitBoundarySquareHomeomorph.toContinuousMap)

theorem boundaryMap_homotopic_word : W.boundaryMap.Homotopic
    ((squareLoopDesc (realize (graphSrc r) (graphTgt r)
      (old r (boundaryFamilyInclusion J _)) (graphEdgePath r)
      W.loopWord W.loopWord_isPath)).comp unitBoundarySquareHomeomorph.toContinuousMap) :=
  W.boundaryMap_homotopic_loopBoundaryMap

end FiniteChains.ClassicalGraphModel.BoundaryWords
