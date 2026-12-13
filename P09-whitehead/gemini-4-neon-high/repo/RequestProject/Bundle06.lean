module

public import RequestProject.Bundle05
public import RequestProject.Bundle03
public import Mathlib.Topology.Path
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Topology.Homeomorph.Lemmas
public import RequestProject.Bundle00
public import Mathlib
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.TopologicalSimplex
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.CategoryTheory.Whiskering

@[expose] public section
noncomputable section
open scoped Classical
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
universe u v w

namespace FiniteChains.ClassicalGraphModel
section
open RelativeAttachment
open scoped unitInterval Topology
theorem finOne_norm (x : Fin 1 → ℝ) : ‖x‖ = |x 0| := by
  have hx := funext fun i => congrArg x (Subsingleton.elim i 0)
  calc
    ‖x‖ = ‖fun _ => x 0‖ := congrArg norm hx
    _ = |x 0| := by rw [pi_norm_const, Real.norm_eq_abs]

def graphBoundaryNeg : UnitBoundary (Fin 1 → ℝ) :=
  ⟨fun _ => -1, by simp [pi_norm_const]⟩

def graphBoundaryPos : UnitBoundary (Fin 1 → ℝ) :=
  ⟨fun _ => 1, by simp [pi_norm_const]⟩

theorem graphBoundary_cases (a : UnitBoundary (Fin 1 → ℝ)) :
    a = graphBoundaryNeg ∨ a = graphBoundaryPos := by
  have ha := (finOne_norm a.val).symm.trans a.property
  by_cases h : 0 ≤ a.val 0
  · right
    apply Subtype.ext
    funext i
    rw [show i = 0 from Subsingleton.elim _ _]
    simpa [graphBoundaryNeg, graphBoundaryPos,abs_of_nonneg h] using ha
  · left
    have hn : a.val 0 = -1 := by grind
    apply Subtype.ext
    funext i
    rw [show i = 0 from Subsingleton.elim _ _]
    exact hn

def graphDiskHomeomorph : I ≃ₜ ClosedUnitBall (Fin 1 → ℝ) where
  toFun s := ⟨fun _ => 2 * (s : ℝ) - 1, by
    rw [pi_norm_const, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [s.property.1], by linarith [s.property.2]⟩⟩
  invFun d := ⟨(d.val 0 + 1) / 2, by
    have hd : |d.val 0| ≤ 1 := by simpa only [finOne_norm] using d.property
    obtain ⟨hl, hu⟩ := abs_le.mp hd
    constructor <;> linarith⟩
  left_inv s := by
    apply Subtype.ext
    dsimp
    ring
  right_inv d := by
    apply Subtype.ext
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    dsimp
    ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun _ =>
      (continuous_const.mul continuous_subtype_val).sub continuous_const
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (((continuous_apply 0).comp continuous_subtype_val).add continuous_const).div_const 2

@[simp] theorem graphDiskHomeomorph_zero :
    graphDiskHomeomorph 0 = unitBoundaryInclusion (Fin 1 → ℝ) graphBoundaryNeg := by
  apply Subtype.ext
  funext i
  norm_num [graphDiskHomeomorph, graphBoundaryNeg, unitBoundaryInclusion]

@[simp] theorem graphDiskHomeomorph_one :
    graphDiskHomeomorph 1 = unitBoundaryInclusion (Fin 1 → ℝ) graphBoundaryPos := by
  apply Subtype.ext
  funext i
  norm_num [graphDiskHomeomorph, graphBoundaryPos, unitBoundaryInclusion]

@[simp] theorem graphDiskHomeomorph_symm_neg :
    graphDiskHomeomorph.symm (unitBoundaryInclusion (Fin 1 → ℝ) graphBoundaryNeg) = 0 := by
  rw [← graphDiskHomeomorph_zero, graphDiskHomeomorph.symm_apply_apply]

@[simp] theorem graphDiskHomeomorph_symm_pos :
    graphDiskHomeomorph.symm (unitBoundaryInclusion (Fin 1 → ℝ) graphBoundaryPos) = 1 := by
  rw [← graphDiskHomeomorph_one, graphDiskHomeomorph.symm_apply_apply]

variable {V J : Type} [TopologicalSpace V]
  (r : BoundaryFamily J (Fin 1 → ℝ) → V)

def graphSrc (j : J) : V := r ⟨j, graphBoundaryNeg⟩
def graphTgt (j : J) : V := r ⟨j, graphBoundaryPos⟩

def graphCx : Comb.Complex2 where
  V := V
  E := J
  F := Empty
  src := graphSrc r
  tgt := graphTgt r
  base := Empty.elim
  att := Empty.elim
  att_isLoop f := Empty.elim f

def graphEdgePath (j : J) :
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
end

end FiniteChains.ClassicalGraphModel

section
/-! Every continuous path between vertices of the literal graph attachment
is homotopic relative endpoints to a finite word in its original edges.
No finiteness or local finiteness of the graph is assumed.
Pending Lean verification. -/

open scoped unitInterval
open Set Topology


namespace FiniteChains.ClassicalGraphModel
open RelativeAttachment ContinuousEdgeWords PathReplacement

abbrev GraphBall := ClosedUnitBall (Fin 1 → ℝ)

def graphBallSegment (x y : GraphBall) : Path x y where
  toFun t := ⟨Path.segment x.val y.val t, by
    have h := (convex_closedBall (0 : Fin 1 → ℝ) 1).segment_subset
      (by simpa using x.property)
      (by simpa using y.property)
      (show Path.segment x.val y.val t ∈ segment ℝ x.val y.val by
        rw [← Path.range_segment]; exact ⟨t, rfl⟩)
    simpa using h⟩
  continuous_toFun := (Path.segment x.val y.val).continuous.subtype_mk _
  source' := Subtype.ext (Path.segment x.val y.val).source
  target' := Subtype.ext (Path.segment x.val y.val).target

theorem graphBall_simplyConnected : SimplyConnectedSpace GraphBall := by
  letI := Metric.contractibleSpace_closedBall (E := Fin 1 → ℝ) (x := 0) zero_le_one
  let e : Metric.closedBall (0 : Fin 1 → ℝ) 1 ≃ₜ GraphBall := Homeomorph.setCongr (by
    ext x
    change dist x 0 ≤ 1 ↔ ‖x‖ ≤ 1
    rw [dist_zero_right])
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace

def graphSnapBoundary (x : GraphBall) : UnitBoundary (Fin 1 → ℝ) :=
  if h : 0 < ‖x.val‖ then annulusBoundary 0 le_rfl ⟨x, h⟩ else graphBoundaryNeg

variable {V J : Type} [TopologicalSpace V]
  (r : BoundaryFamily J (Fin 1 → ℝ) → V)

def graphCellMap (j : J) : C(GraphBall, DiskAttachment r) :=
  ⟨fun x => cell r (boundaryFamilyInclusion J (Fin 1 → ℝ)) ⟨j, x⟩,
    (cell_continuous r _).comp continuous_sigmaMk⟩

theorem graphCellMap_interior j x :
    graphCellMap r j ⟨x.val, x.property.le⟩ = openDiskMap r j x := by
  exact cell_of_not_mem r _ ⟨j, ⟨x.val, x.property.le⟩⟩
    (fun h => (ne_of_lt x.property)
      ((boundaryFamilyInclusion_range J (Fin 1 → ℝ) _).mp h))

def graphOpenPath j x y
    (P : Path (⟨x.val, x.property.le⟩ : GraphBall) ⟨y.val, y.property.le⟩) :
    Path (openDiskMap r j x) (openDiskMap r j y) :=
  (P.map (graphCellMap r j).continuous).cast (graphCellMap_interior r j x).symm
    (graphCellMap_interior r j y).symm

def graphSnap : DiskAttachment r → V
  | Sum.inl v => v
  | Sum.inr d => r ⟨d.val.1, graphSnapBoundary d.val.2⟩

def graphConnector (z : DiskAttachment r) :
    Path z (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)) (graphSnap r z)) :=
  match z with
  | Sum.inl _ => Path.refl _
  | Sum.inr d =>
      ((graphBallSegment d.val.2 (unitBoundaryInclusion _ (graphSnapBoundary d.val.2))).map
        (graphCellMap r d.val.1).continuous).cast
          (cell_of_not_mem r _ d.val d.property).symm
          (cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J _).injective
            ⟨d.val.1, graphSnapBoundary d.val.2⟩).symm

theorem graphSnap_of_mem_vertexStar {v} {z}
    (hz : z ∈ vertexStar r v) : graphSnap r z = v := by
  cases z with
  | inl w => exact hz
  | inr d =>
    obtain ⟨hx, hv⟩ := hz
    simpa only [graphSnap, graphSnapBoundary, dif_pos hx] using (Set.mem_singleton_iff.mp hv)

theorem graphConnector_eq_radial hr
    z :
    ∀ t, graphConnector r z.val t = radialCoreHomotopy r hr (t, z) := by
  rcases z with ⟨v | d, hz⟩
  · aesop
  · obtain ⟨hx, _⟩ := hz
    intro t
    apply congrArg (cell r (boundaryFamilyInclusion J (Fin 1 → ℝ)))
    apply congrArg (Sigma.mk d.val.1)
    apply Subtype.ext
    change Path.segment d.val.2.val (graphSnapBoundary d.val.2).val t =
      ((1 - (t : ℝ)) + (t : ℝ) / ‖d.val.2.val‖) • d.val.2.val
    rw [Path.segment_apply, AffineMap.lineMap_apply_module, graphSnapBoundary, dif_pos hx]
    change (1 - (t : ℝ)) • d.val.2.val +
      (t : ℝ) • (‖d.val.2.val‖⁻¹ • d.val.2.val) = _
    rw [smul_smul, add_smul, div_eq_mul_inv]

theorem graphConnector_range_vertexStar (hr : Continuous r) {v}
    {z} (hz : z ∈ vertexStar r v) :
    Set.range (graphConnector r z) ⊆ vertexStar r v := by
  rintro _ ⟨t, rfl⟩
  rw [graphConnector_eq_radial r hr ⟨z, vertexStar_subset_core r v hz⟩ t]
  exact radialCoreHomotopy_mem_oldCollar r hr t _ {v} hz

def graphBoundaryPath (j : J) (a b : UnitBoundary (Fin 1 → ℝ))
    (p : Path (unitBoundaryInclusion _ a) (unitBoundaryInclusion _ b)) :
    Path (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)) (r ⟨j, a⟩))
      (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)) (r ⟨j, b⟩)) :=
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
        (graphBoundaryPath r j graphBoundaryNeg graphBoundaryNeg (Path.refl _)) := h.pathCast _ _
    rw [graphBoundaryPath_refl] at h'
    exact h'
  · refine ⟨[(j, true)], ⟨rfl, rfl⟩, ?_⟩
    have h := (SimplyConnectedSpace.paths_homotopic p graphClosedEdgePath).map (graphCellMap r j)
    have h' : Path.Homotopic (graphBoundaryPath r j graphBoundaryNeg graphBoundaryPos p)
        (graphEdgePath r j) := h.pathCast _ _
    exact h'.trans (Path.Homotopic.trans_refl (graphEdgePath r j)).symm
  · refine ⟨[(j, false)], ⟨rfl, rfl⟩, ?_⟩
    have h := (SimplyConnectedSpace.paths_homotopic p graphClosedEdgePath.symm).map (graphCellMap r j)
    have h' : Path.Homotopic (graphBoundaryPath r j graphBoundaryPos graphBoundaryNeg p)
        (graphEdgePath r j).symm := h.pathCast _ _
    exact h'.trans (Path.Homotopic.trans_refl (graphEdgePath r j).symm).symm
  · refine ⟨[], rfl, ?_⟩
    have h := (SimplyConnectedSpace.paths_homotopic p (Path.refl _)).map (graphCellMap r j)
    have h' : Path.Homotopic (graphBoundaryPath r j graphBoundaryPos graphBoundaryPos p)
        (graphBoundaryPath r j graphBoundaryPos graphBoundaryPos (Path.refl _)) := h.pathCast _ _
    rw [graphBoundaryPath_refl] at h'
    exact h'

theorem lift_openDisk_path (j : J) (x y : OpenNormBall (Fin 1 → ℝ))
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

theorem graph_isWord_local_edge (j : J) {x y : DiskAttachment r}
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
    simp [graphBoundaryPath, Q, graphOpenPath, Path.cast_coe,
      Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply]
    split_ifs <;> rfl
  rwa [he] at h

theorem graph_isWord_local_vertex (hr : Continuous r) (v : V) {x y : DiskAttachment r}
    (p : Path x y) (hp : Set.range p ⊆ vertexStar r v) :
    IsWord (graphSrc r) (graphTgt r) (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)))
      (graphEdgePath r) (((graphConnector r x).symm.trans p).trans (graphConnector r y)) := by
  have hx := hp p.source_mem_range
  have hy := hp p.target_mem_range
  have hxy := (graphSnap_of_mem_vertexStar r hx).trans (graphSnap_of_mem_vertexStar r hy).symm
  refine ⟨[], hxy, ?_⟩
  apply homotopic_of_within_simplyConnected (vertexStar r v) (vertexStar_simplyConnected r hr v)
  · grind [range_trans_subset, range_symm_subset, graphConnector_range_vertexStar]
  · rintro _ ⟨t, rfl⟩
    exact graphSnap_of_mem_vertexStar r hx

/-- Every path between actual vertices is represented by a finite list of
the actual original oriented edges. -/
theorem graph_path_isWord [DiscreteTopology V] (hr : Continuous r) (v w : V)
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
    · aesop
    · have hd := lt_of_le_of_ne d.val.2.property
        (fun h => d.property ((boundaryFamilyInclusion_range J _ _).mpr h))
      exact Set.mem_iUnion.mpr ⟨Sum.inr d.val.1, ⟨⟨d.val.2.val, hd⟩, rfl⟩⟩
  have hlocal : ∀ i {x y : DiskAttachment r} (p : Path x y), Set.range p ⊆ U i →
      IsWord (graphSrc r) (graphTgt r) (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)))
        (graphEdgePath r) (((graphConnector r x).symm.trans p).trans (graphConnector r y)) := by
    rintro (v | j) x y p hp
    · grind [graph_isWord_local_vertex]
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

end FiniteChains.ClassicalGraphModel
end

section
/-! The actual graph underlying the original CW one-skeleton. Its vertices
are the literal zero-skeleton points and its edges the original one-cell
indices. Connectedness and finite edge-word representatives are proved from
the original CW axioms. Pending Lean verification. -/

open Set Topology

namespace FiniteChains.ClassicalCW
open ClassicalSkeletonAttachment RelativeAttachment ClassicalGraphModel

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]

theorem isClosed_of_closedCell_constant S
    (hS : ∀ n (j : RelCWComplex.cell (Set.univ : Set X) n),
      CWComplex.closedCell n j ⊆ S ∨ Disjoint (CWComplex.closedCell n j) S) : IsClosed S := by
  apply (CWComplex.closed (Set.univ : Set X) S (Set.subset_univ _)).mpr
  intro n j
  rcases hS n j with h | h
  · rw [Set.inter_eq_right.mpr h]
    exact CWComplex.isClosed_closedCell
  · grind [Set.disjoint_iff_inter_eq_empty.mp]

theorem cw_pathComponent_isClopen (x : X) : IsClopen (pathComponent x) := by
  have hcell (n : ℕ) (j : RelCWComplex.cell (Set.univ : Set X) n) :
      CWComplex.closedCell n j ⊆ pathComponent x ∨
        Disjoint (CWComplex.closedCell n j) (pathComponent x) := by
    by_cases h : (CWComplex.closedCell n j ∩ pathComponent x).Nonempty
    · obtain ⟨y, hy, hxy⟩ := h
      left
      intro z hz
      exact hxy.trans ((closedCell_joined n j hy hz).joined)
    · simp_all [Set.disjoint_iff_inter_eq_empty.mpr, Set.not_nonempty_iff_eq_empty.mp]
  refine ⟨isClosed_of_closedCell_constant (pathComponent x) hcell, ?_⟩
  apply isClosed_compl_iff.mp
  apply isClosed_of_closedCell_constant
  grind

/-- Connected classical CW complexes are actually path connected. -/
theorem cw_pathConnectedSpace [ConnectedSpace X] : PathConnectedSpace X where
  nonempty := inferInstance
  joined x y := by
    have h := (cw_pathComponent_isClopen x).eq_univ (pathComponent.nonempty x)
    exact (show y ∈ pathComponent x from by rw [h]; trivial)

theorem zeroSkeleton_cellSeparated :
    CellSeparated (CWComplex.skeletonLT (Set.univ : Set X) (1 : ℕ∞) : Set X) := by
  intro n j
  by_cases hn : n = 0
  · subst n
    exact (Set.subsingleton_singleton (a := RelCWComplex.map 0 j ![])).anti (by
      intro x hx
      simpa [CWComplex.openCell_zero_eq_singleton] using hx.2)
  · intro x hx y hy
    exact False.elim (Set.disjoint_left.mp
      (CWComplex.disjoint_skeletonLT_openCell (C := (Set.univ : Set X)) (j := j)
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)) hx.1 hx.2)

theorem zeroSkeleton_discrete :
    DiscreteTopology (SkeletonCarrier (Set.univ : Set X) 1) :=
  (zeroSkeleton_cellSeparated (X := X)).isDiscrete.to_subtype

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
      (fun hd => Set.disjoint_left.mp hd hi hj)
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
  exact ⟨skeletonInclusion (Set.univ : Set K) 1 (zeroCellPoint j)⟩

theorem oneSkeleton_pathConnectedSpace : PathConnectedSpace (OneSkeleton K) where
  nonempty := oneSkeleton_nonempty K
  joined x y := by
    letI := cw_pathConnectedSpace (X := K)
    obtain ⟨p⟩ := PathConnectedSpace.joined x.val y.val
    obtain ⟨q, _⟩ := path_into_oneSkeleton K x y p
    exact ⟨q⟩

abbrev originalGraphAttaching := skeletonAttachingMap (Set.univ : Set K) 1

def originalGraph : Comb.Complex2 := graphCx (originalGraphAttaching K)

theorem originalGraph_isConnected : Comb.IsConnected (originalGraph K) := by
  letI := zeroSkeleton_discrete (X := K)
  letI : PathConnectedSpace (SkeletonCarrier (Set.univ : Set K) 2) :=
    oneSkeleton_pathConnectedSpace K
  let e := skeletonAsDiskAttachment (Set.univ : Set K) 1
  letI : PathConnectedSpace (DiskAttachment (originalGraphAttaching K)) :=
    e.surjective.pathConnectedSpace e.continuous
  exact graphCx_isConnected (originalGraphAttaching K) (originalGraphAttaching K).continuous

/-- The original graph admits a spanning tree, including for arbitrary
infinite cell families. Its existence uses actual continuous connectedness. -/
theorem originalGraph_exists_spanningTree v :
    ∃ T : Comb.SpanningTree (originalGraph K), T.root = v :=
  Comb.SpanningTree.exists_of_isConnected (originalGraph_isConnected K) v

end FiniteChains.ClassicalCW
end

namespace FiniteChains.RelativeAttachment
section
variable {X J E : Type} [TopologicalSpace X]
  [NormedAddCommGroup E]
  (r : BoundaryFamily J E → X) (p : J → Prop)
def partitionFirstAttaching : BoundaryFamily {j : J // p j} E → X :=
  fun a => r ⟨a.1.val, a.2⟩

def partitionRestAttaching : BoundaryFamily {j : J // ¬p j} E →
    DiskAttachment (partitionFirstAttaching r p) :=
  fun a => old (partitionFirstAttaching r p) (boundaryFamilyInclusion {j // p j} E)
    (r ⟨a.1.val, a.2⟩)

abbrev PartitionAttachment := DiskAttachment (partitionRestAttaching r p)

def partitionDiskForget (s : J → Prop) :
    C(DiskFamily {j : J // s j} E, DiskFamily J E) where
  toFun d := ⟨d.1.val, d.2⟩
  continuous_toFun := continuous_sigma (fun j =>
    continuous_sigmaMk (σ := fun _ => ClosedUnitBall E) (i := j.val))

def partitionFirstInto :
    C(DiskAttachment (partitionFirstAttaching r p), DiskAttachment r) :=
  desc (partitionFirstAttaching r p) (boundaryFamilyInclusion {j // p j} E)
    ⟨old r (boundaryFamilyInclusion J E), old_continuous _ _⟩
    ((⟨cell r (boundaryFamilyInclusion J E), cell_continuous _ _⟩ : C(DiskFamily J E, _)).comp
      (partitionDiskForget p))
    (fun a => (cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J E).injective
      ⟨a.1.val, a.2⟩).symm)

def partitionFlatten : C(PartitionAttachment r p, DiskAttachment r) :=
  desc (partitionRestAttaching r p) (boundaryFamilyInclusion {j // ¬p j} E)
    (partitionFirstInto r p)
    ((⟨cell r (boundaryFamilyInclusion J E), cell_continuous _ _⟩ : C(DiskFamily J E, _)).comp
      (partitionDiskForget (fun j => ¬p j)))
    (fun a => (cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J E).injective
      ⟨a.1.val, a.2⟩).symm)


@[simp] theorem partitionFlatten_firstCell d :
    partitionFlatten r p
      (old (partitionRestAttaching r p) (boundaryFamilyInclusion {j // ¬p j} E)
        (cell (partitionFirstAttaching r p) (boundaryFamilyInclusion {j // p j} E) d)) =
      cell r (boundaryFamilyInclusion J E) ⟨d.1.val, d.2⟩ := by
  change partitionFirstInto r p
    (cell (partitionFirstAttaching r p) (boundaryFamilyInclusion {j // p j} E) d) = _
  unfold partitionFirstInto
  rw [desc_cell]
  rfl

@[simp] theorem partitionFlatten_restCell d :
    partitionFlatten r p
      (cell (partitionRestAttaching r p) (boundaryFamilyInclusion {j // ¬p j} E) d) =
      cell r (boundaryFamilyInclusion J E) ⟨d.1.val, d.2⟩ := by
  unfold partitionFlatten
  rw [desc_cell]
  rfl

def partitionCellMap : C(DiskFamily J E, PartitionAttachment r p) where
  toFun d := if h : p d.1 then
    old (partitionRestAttaching r p) (boundaryFamilyInclusion {j // ¬p j} E)
      (cell (partitionFirstAttaching r p) (boundaryFamilyInclusion {j // p j} E)
        ⟨⟨d.1, h⟩, d.2⟩)
    else cell (partitionRestAttaching r p) (boundaryFamilyInclusion {j // ¬p j} E)
      ⟨⟨d.1, h⟩, d.2⟩
  continuous_toFun := by
    apply continuous_sigma
    intro j
    by_cases hj : p j
    · simp only [dif_pos hj]
      exact (old_continuous _ _).comp ((cell_continuous _ _).comp
        (continuous_sigmaMk (σ := fun _ : {j : J // p j} => ClosedUnitBall E) (i := ⟨j, hj⟩)))
    · simp only [dif_neg hj]
      exact (cell_continuous _ _).comp
        (continuous_sigmaMk (σ := fun _ : {j : J // ¬p j} => ClosedUnitBall E) (i := ⟨j, hj⟩))

theorem partitionCellMap_boundary a :
    old (partitionRestAttaching r p) (boundaryFamilyInclusion {j // ¬p j} E)
      (old (partitionFirstAttaching r p) (boundaryFamilyInclusion {j // p j} E) (r a)) =
      partitionCellMap r p (boundaryFamilyInclusion J E a) := by
  rcases a with ⟨j, a⟩
  by_cases hj : p j
  · simp [partitionCellMap, ContinuousMap.coe_mk, boundaryFamilyInclusion, dif_pos hj]
    exact congrArg (old (partitionRestAttaching r p) (boundaryFamilyInclusion {j // ¬p j} E))
      (cell_boundary (partitionFirstAttaching r p) _
        (boundaryFamilyInclusion_isClosedEmbedding {j // p j} E).injective
        ⟨⟨j, hj⟩, a⟩).symm
  · simp [partitionCellMap, ContinuousMap.coe_mk, boundaryFamilyInclusion, dif_neg hj]
    exact (cell_boundary (partitionRestAttaching r p) _
      (boundaryFamilyInclusion_isClosedEmbedding {j // ¬p j} E).injective
      ⟨⟨j, hj⟩, a⟩).symm

def partitionRegroup : C(DiskAttachment r, PartitionAttachment r p) :=
  desc r (boundaryFamilyInclusion J E)
    ((⟨old (partitionRestAttaching r p) (boundaryFamilyInclusion {j // ¬p j} E),
      old_continuous _ _⟩ : C(DiskAttachment (partitionFirstAttaching r p), _)).comp
        ⟨old (partitionFirstAttaching r p) (boundaryFamilyInclusion {j // p j} E),
          old_continuous _ _⟩)
    (partitionCellMap r p) (partitionCellMap_boundary r p)


@[simp] theorem partitionRegroup_firstCell d :
    partitionRegroup r p (cell r (boundaryFamilyInclusion J E) ⟨d.1.val, d.2⟩) =
      old (partitionRestAttaching r p) (boundaryFamilyInclusion {j // ¬p j} E)
        (cell (partitionFirstAttaching r p) (boundaryFamilyInclusion {j // p j} E) d) := by
  erw [desc_cell]
  simp [partitionCellMap, ContinuousMap.coe_mk, dif_pos d.1.property]

@[simp] theorem partitionRegroup_restCell d :
    partitionRegroup r p (cell r (boundaryFamilyInclusion J E) ⟨d.1.val, d.2⟩) =
      cell (partitionRestAttaching r p) (boundaryFamilyInclusion {j // ¬p j} E) d := by
  erw [desc_cell]
  simp [partitionCellMap, ContinuousMap.coe_mk, dif_neg d.1.property]

/-- Regrouping preserves each disk point and every old point, with the
original quotient topologies on both sides. -/
def diskAttachmentPartitionHomeomorph : DiskAttachment r ≃ₜ PartitionAttachment r p where
  toFun := partitionRegroup r p
  invFun := partitionFlatten r p
  left_inv z := by
    obtain ⟨w, rfl⟩ := quotientMap_surjective r (boundaryFamilyInclusion J E) z
    cases w with
    | inl x => rfl
    | inr d =>
        by_cases hd : p d.1
        · exact (congrArg (partitionFlatten r p)
            (partitionRegroup_firstCell r p ⟨⟨d.1, hd⟩, d.2⟩)).trans
            (partitionFlatten_firstCell r p ⟨⟨d.1, hd⟩, d.2⟩)
        · exact (congrArg (partitionFlatten r p)
            (partitionRegroup_restCell r p ⟨⟨d.1, hd⟩, d.2⟩)).trans
            (partitionFlatten_restCell r p ⟨⟨d.1, hd⟩, d.2⟩)
  right_inv z := by
    obtain ⟨w, rfl⟩ := quotientMap_surjective (partitionRestAttaching r p)
      (boundaryFamilyInclusion {j // ¬p j} E) z
    cases w with
    | inl y =>
        obtain ⟨w, rfl⟩ := quotientMap_surjective (partitionFirstAttaching r p)
          (boundaryFamilyInclusion {j // p j} E) y
        cases w with
        | inl x => rfl
        | inr d => exact (congrArg (partitionRegroup r p)
            (partitionFlatten_firstCell r p d)).trans (partitionRegroup_firstCell r p d)
    | inr d => exact (congrArg (partitionRegroup r p)
        (partitionFlatten_restCell r p d)).trans (partitionRegroup_restCell r p d)
  continuous_toFun := (partitionRegroup r p).continuous
  continuous_invFun := (partitionFlatten r p).continuous

theorem partitionRestAttaching_continuous (hr : Continuous r) :
    Continuous (partitionRestAttaching r p) := by
  apply (old_continuous _ _).comp
  apply hr.comp
  exact continuous_sigma (fun j =>
    continuous_sigmaMk (σ := fun _ => UnitBoundary E) (i := j.val))
end

section
variable {J K E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [TopologicalSpace Y]
  (r : C(BoundaryFamily J E, X)) (s : C(BoundaryFamily K E, Y))
  (f : C(X, Y)) (i : J → K)
  (h : ∀ j a, f (r ⟨j, a⟩) = s ⟨i j, a⟩)
def diskFamilyMap : C(DiskAttachment r, DiskAttachment s) :=
  desc r (boundaryFamilyInclusion J E)
    ((⟨old s (boundaryFamilyInclusion K E), old_continuous _ _⟩ : C(Y, DiskAttachment s)).comp f)
    ⟨fun d => cell s (boundaryFamilyInclusion K E) ⟨i d.1, d.2⟩,
      (cell_continuous _ _).comp (continuous_sigma (fun j =>
        continuous_sigmaMk (σ := fun _ => ClosedUnitBall E) (i := i j)))⟩
    (fun a => by
      change old s (boundaryFamilyInclusion K E) (f (r a)) =
        cell s (boundaryFamilyInclusion K E) ⟨i a.1, unitBoundaryInclusion E a.2⟩
      rw [h]
      exact (cell_boundary s _ (boundaryFamilyInclusion_isClosedEmbedding K E).injective
        ⟨i a.1, a.2⟩).symm)

@[simp] theorem diskFamilyMap_old x :
    diskFamilyMap r s f i h (old r (boundaryFamilyInclusion J E) x) =
      old s (boundaryFamilyInclusion K E) (f x) := rfl

@[simp] theorem diskFamilyMap_cell j x :
    diskFamilyMap r s f i h (cell r (boundaryFamilyInclusion J E) ⟨j, x⟩) =
      cell s (boundaryFamilyInclusion K E) ⟨i j, x⟩ := by
  unfold diskFamilyMap
  rw [desc_cell]
  rfl
end

end FiniteChains.RelativeAttachment

namespace FiniteChains.TopologicalSingular
section
open CategoryTheory
theorem shortComplex_homologyMap_injective_of_reflects_boundaries
    {S T : ShortComplex (ModuleCat ℤ)} (φ : S ⟶ T)
    (h : ∀ c, S.g c = 0 →
      (∃ b, T.f b = φ.τ₂ c) → ∃ a, S.f a = c) :
    Function.Injective (ShortComplex.homologyMap φ) := by
  have hzero : ∀ q, (ShortComplex.homologyMap φ) q = 0 → q = 0 := by
    intro q hq
    obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance q
    have hy := congrArg (fun f => f y) S.iCycles_g
    have ht : T.pOpcycles (φ.τ₂ (S.iCycles y)) = 0 := by
      have he := congrArg (fun f => f y) (ShortComplex.π_homologyMap_ι φ)
      change T.homologyι ((ShortComplex.homologyMap φ) (S.homologyπ y)) =
        T.pOpcycles (φ.τ₂ (S.iCycles y)) at he
      rw [hq, map_zero] at he
      exact he.symm
    obtain ⟨a, ha⟩ := h (S.iCycles y) hy ((T.moduleCat_pOpcycles_eq_zero_iff _).mp ht)
    apply (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
    rw [map_zero]
    have he := congrArg (fun f => f y) S.homology_π_ι
    erw [he]
    exact (S.moduleCat_pOpcycles_eq_zero_iff _).mpr ⟨a, ha⟩
  intro a b hab
  apply sub_eq_zero.mp
  simp_all

theorem shortComplex_homologyMap_mono_of_reflects_boundaries
    {S T : ShortComplex (ModuleCat ℤ)} (φ : S ⟶ T)
    (h : ∀ c, S.g c = 0 →
      (∃ b, T.f b = φ.τ₂ c) → ∃ a, S.f a = c) :
    Mono (ShortComplex.homologyMap φ) :=
  (ModuleCat.mono_iff_injective _).mpr (shortComplex_homologyMap_injective_of_reflects_boundaries φ h)
theorem shortComplex_homologyMap_surjective_of_representatives
    {S T : ShortComplex (ModuleCat ℤ)} (φ : S ⟶ T)
    (h : ∀ c, T.g c = 0 →
      ∃ z, S.g z = 0 ∧ ∃ b, T.f b = c - φ.τ₂ z) :
    Function.Surjective (ShortComplex.homologyMap φ) := by
  intro q
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective T.homologyπ).mp inferInstance q
  have hyz : T.g (T.iCycles y) = 0 := by
    exact congrArg (fun f => f y) T.iCycles_g
  obtain ⟨z, hz, b, hb⟩ := h (T.iCycles y) hyz
  let z' := S.moduleCatCyclesIso.inv ⟨z, hz⟩
  have hzi : S.iCycles z' = z := by
    exact congrArg (fun f => f ⟨z, hz⟩) S.moduleCatCyclesIso_inv_iCycles
  refine ⟨S.homologyπ z', ?_⟩
  apply (ModuleCat.mono_iff_injective T.homologyι).mp inferInstance
  rw [← hy]
  have hmap := congrArg (fun f => f z') (ShortComplex.π_homologyMap_ι φ)
  change T.homologyι ((ShortComplex.homologyMap φ) (S.homologyπ z')) =
    T.pOpcycles (φ.τ₂ (S.iCycles z')) at hmap
  have hπ := congrArg (fun f => f y) T.homology_π_ι
  change T.homologyι (T.homologyπ y) = T.pOpcycles (T.iCycles y) at hπ
  rw [hmap, hπ, hzi]
  apply (T.moduleCat_pOpcycles_eq_iff _ _).mpr
  refine ⟨-b, ?_⟩
  simp_all

theorem shortComplex_homologyMap_epi_of_representatives
    {S T : ShortComplex (ModuleCat ℤ)} (φ : S ⟶ T)
    (h : ∀ c, T.g c = 0 →
      ∃ z, S.g z = 0 ∧ ∃ b, T.f b = c - φ.τ₂ z) :
    Epi (ShortComplex.homologyMap φ) :=
  (ModuleCat.epi_iff_surjective _).mpr (shortComplex_homologyMap_surjective_of_representatives φ h)

end

def simplexCoordinates n :
    Convexity.StdSimplex ℝ (Fin (n + 1)) ≃ₜ stdSimplex ℝ (Fin (n + 1)) :=
  (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).toHomeomorph.trans
    (Homeomorph.setCongr (by
      rw [Convexity.StdSimplex.range_toFun_comp_weights]
      ext x
      simp [stdSimplex]))


/-- Barycentric coordinates commute with maps of vertex sets. -/
theorem simplexCoordinates_map {n m} f
    z :
    simplexCoordinates m (Convexity.StdSimplex.map f z) =
      stdSimplex.map f (simplexCoordinates n z) := by
  apply Subtype.ext
  funext i
  change (Finsupp.mapDomain f z.weights) i = (FunOnFinite.linearMap ℝ ℝ f z.weights) i
  simp [FunOnFinite.linearMap_apply_apply, Finsupp.mapDomain_apply,
    Finsupp.sum_fintype, Finsupp.single_apply, Finset.sum_filter, eq_comm]

@[simp] theorem simplexCoordinates_symm_weights_apply n
    z i :
    ((simplexCoordinates n).symm z).weights i = z.val i :=
  congrArg (fun w => w.val i)
    ((simplexCoordinates n).apply_symm_apply z)

section
variable {j : ℕ}
theorem faceMap_injective i : Function.Injective (faceMap (j := j) i) := by
  intro x y h
  refine Subtype.ext (funext fun k => ?_)
  have := congrArg (fun z => z.1 (i.succAbove k)) h
  simpa using this

/-- The inverse of the `i`-th face inclusion, deleting the `i`-th coordinate. -/
def dropMap i {x : stdSimplex ℝ (Fin (j + 2))} (hx : x.1 i = 0) :
    stdSimplex ℝ (Fin (j + 1)) :=
  ⟨Fin.removeNth i x.1, fun k => x.2.1 _, by
    have h := x.2.2
    rw [Fin.sum_univ_succAbove _ i, hx, zero_add] at h
    exact h⟩

theorem faceMap_dropMap (i : Fin (j + 2)) {x : stdSimplex ℝ (Fin (j + 2))} (hx : x.1 i = 0) :
    faceMap i (dropMap i hx) = x := by
  refine Subtype.ext (funext fun k => ?_)
  refine Fin.succAboveCases i ?_ (fun k => ?_) k
  · rw [faceMap_coe_same, hx]
  · aesop
end

section
open Topology CategoryTheory AlgebraicTopology
open scoped Simplicial
abbrev Domain (n : ℕ) := stdSimplex ℝ (Fin (n + 1))

abbrev Simplex (X : Type u) [TopologicalSpace X] (n : ℕ) := C(Domain n, X)

abbrev Chain (X : Type u) [TopologicalSpace X] (n : ℕ) := Simplex X n →₀ ℤ

def simplices (X : Type u) [TopologicalSpace X] : SimplicialObject (Type u) where
  obj n := Simplex X n.unop.len
  map f := TypeCat.ofHom (fun σ => σ.comp ⟨stdSimplex.map f.unop, stdSimplex.continuous_map _⟩)
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro σ
    ext z
    exact congrArg σ (stdSimplex.map_id_apply z)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro σ
    ext z
    exact congrArg σ (stdSimplex.map_comp_apply g.unop f.unop z).symm

def freeZ : Type u ⥤ ModuleCat.{u} ℤ where
  obj A := ModuleCat.of ℤ (A →₀ ℤ)
  map f := ModuleCat.ofHom (Finsupp.lmapDomain ℤ ℤ f.hom)
  map_id A := by
    apply ModuleCat.hom_ext
    exact Finsupp.lmapDomain_id ℤ ℤ
  map_comp f g := by
    apply ModuleCat.hom_ext
    exact Finsupp.lmapDomain_comp ℤ ℤ f.hom g.hom

def modules (X : Type u) [TopologicalSpace X] : SimplicialObject (ModuleCat.{u} ℤ) :=
  simplices X ⋙ freeZ

def complex (X : Type u) [TopologicalSpace X] : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  AlternatingFaceMapComplex.obj (modules X)

variable {X : Type u} [TopologicalSpace X]

def face {n : ℕ} (i : Fin (n + 2)) (σ : Simplex X (n + 1)) : Simplex X n :=
  (simplices X).δ i σ

theorem face_apply {n} i (σ : Simplex X (n + 1)) z :
    face i σ z = σ (stdSimplex.map (SimplexCategory.δ i) z) := rfl

def boundary (n : ℕ) : Chain X (n + 1) →ₗ[ℤ] Chain X n :=
  (AlternatingFaceMapComplex.objD (modules X) n).hom

theorem boundary_eq_sum n :
    boundary (X := X) n = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.lmapDomain ℤ ℤ (face i) := by
  simp [boundary, AlternatingFaceMapComplex.objD, ModuleCat.hom_sum]
  rfl

theorem boundary_single n (σ : Simplex X (n + 1)) a :
    boundary n (Finsupp.single σ a) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (face i σ) a := by simp [boundary_eq_sum, LinearMap.sum_apply, LinearMap.smul_apply]

theorem boundary_squared n :
    (boundary (X := X) n).comp (boundary (n + 1)) = 0 :=
  congrArg ModuleCat.Hom.hom (AlternatingFaceMapComplex.d_squared (modules X) n)

theorem boundary_boundary (n : ℕ) (c : Chain X (n + 2)) : boundary n (boundary (n + 1) c) = 0 :=
  DFunLike.congr_fun (boundary_squared n) c

theorem complex_d (n : ℕ) : (complex X).d (n + 1) n = ModuleCat.ofHom (boundary n) :=
  AlternatingFaceMapComplex.obj_d_eq (modules X) n

def augmentation : Chain X 0 →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ (fun _ : Simplex X 0 => (1 : ℤ))

@[simp] theorem augmentation_single (σ : Simplex X 0) a :
    augmentation (Finsupp.single σ a) = a := by
  simp [augmentation]

theorem augmentation_boundary (c : Chain X 1) : augmentation (boundary 0 c) = 0 := by
  have he : augmentation.comp (boundary (X := X) 0) = 0 := by
    apply Finsupp.lhom_ext
    intro σ a
    change augmentation (boundary 0 (Finsupp.single σ a)) = 0
    rw [boundary_single, Fin.sum_univ_two]
    change augmentation ((1 : ℤ) • Finsupp.single (face 0 σ) a +
      (-1 : ℤ) • Finsupp.single (face 1 σ) a) = 0
    rw [one_smul, neg_smul, one_smul, map_add, map_neg,
      augmentation_single, augmentation_single, add_neg_cancel]
  exact DFunLike.congr_fun he c

def zeroSimplexEquiv : Simplex X 0 ≃ X where
  toFun σ := σ (stdSimplex.vertex 0)
  invFun x := ContinuousMap.const _ x
  left_inv σ := by
    letI : Subsingleton (Domain 0) := inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
    ext z
    exact congrArg σ (Subsingleton.elim _ _)
  right_inv x := rfl
end

section
open scoped unitInterval Topology
variable {Y : Type u} [TopologicalSpace Y] {n : ℕ}
def simplexLinearHomotopy (f g : C(Y, Domain n)) : f.Homotopy g where
  toFun w := ⟨fun i => (1 - (w.1 : ℝ)) * (f w.2).val i + (w.1 : ℝ) * (g w.2).val i, by
    constructor
    · intro i
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr w.1.property.2) ((f w.2).property.1 i))
        (mul_nonneg w.1.property.1 ((g w.2).property.1 i))
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        (f w.2).property.2, (g w.2).property.2]
      ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact ((continuous_const.sub continuous_fst.subtype_val).mul
      ((continuous_apply i).comp (f.continuous.comp continuous_snd).subtype_val)).add
      (continuous_fst.subtype_val.mul
        ((continuous_apply i).comp (g.continuous.comp continuous_snd).subtype_val))
  map_zero_left z := by
    apply Subtype.ext
    funext i
    simp
  map_one_left z := by
    apply Subtype.ext
    funext i
    simp

theorem simplexLinearHomotopy_fixed (f g : C(Y, Domain n)) (z : Y)
    (h : f z = g z) (t : I) : simplexLinearHomotopy f g (t, z) = f z := by
  apply Subtype.ext
  funext i
  change (1 - (t : ℝ)) * (f z).val i + (t : ℝ) * (g z).val i = (f z).val i
  rw [h]
  ring

def simplexLinearHomotopyRel (f g : C(Y, Domain n)) (S : Set Y)
    (h : ∀ z ∈ S, f z = g z) : ContinuousMap.HomotopyRel f g S where
  toHomotopy := simplexLinearHomotopy f g
  prop' t z hz := simplexLinearHomotopy_fixed f g z (h z hz) t
end

section
open scoped unitInterval Topology
def simplexMin {n} (z : Domain n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty z.val

theorem simplexMin_nonneg {n : ℕ} (z : Domain n) : 0 ≤ simplexMin z :=
  Finset.le_inf' _ _ (fun i _ => z.property.1 i)

theorem simplexMin_le {n : ℕ} (z : Domain n) (i : Fin (n + 1)) : simplexMin z ≤ z.val i :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem simplexMin_attained {n : ℕ} (z : Domain n) : ∃ i, simplexMin z = z.val i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty z.val
  exact ⟨i, hi⟩

theorem simplexMin_continuous n : Continuous (simplexMin (n := n)) :=
  Continuous.finset_inf'_apply Finset.univ_nonempty
    (fun i _ => (continuous_apply i).comp continuous_subtype_val)

def simplexBoundary (n : ℕ) : Set (Domain n) := {z | ∃ i, z.val i = 0}

theorem simplexMin_eq_zero_iff {n : ℕ} (z : Domain n) :
    simplexMin z = 0 ↔ z ∈ simplexBoundary n := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := simplexMin_attained z
    exact ⟨i, hi.symm.trans h⟩
  · rintro ⟨i, hi⟩
    exact le_antisymm (hi ▸ simplexMin_le z i) (simplexMin_nonneg z)

theorem simplexBoundary_isClosed n : IsClosed (simplexBoundary n) := by
  have he : simplexBoundary n = {z | simplexMin z = 0} := by simp [simplexMin_eq_zero_iff]
  simp_all [isClosed_eq, simplexMin_continuous, continuous_const]

def prismDenom {n} (w : I × Domain n) : ℝ :=
  max (1 - (w.1 : ℝ) / 2) (1 - (n + 1 : ℝ) * simplexMin w.2)

theorem prismDenom_pos {n : ℕ} (w : I × Domain n) : 0 < prismDenom w := by
  have h := le_max_left (1 - (w.1 : ℝ) / 2) (1 - (n + 1 : ℝ) * simplexMin w.2)
  have ht := w.1.property.2
  change 1 - (w.1 : ℝ) / 2 ≤ prismDenom w at h
  linarith

theorem prismDenom_le_one {n : ℕ} (w : I × Domain n) : prismDenom w ≤ 1 := by
  apply max_le
  · grind
  · have hp : 0 ≤ (n + 1 : ℝ) * simplexMin w.2 := mul_nonneg (by positivity) (simplexMin_nonneg _)
    linarith

theorem prismDenom_continuous n : Continuous (prismDenom (n := n)) :=
  (continuous_const.sub (continuous_fst.subtype_val.div_const 2)).max
    (continuous_const.sub (continuous_const.mul ((simplexMin_continuous n).comp continuous_snd)))


def prismRetractTime {n} (w : I × Domain n) : I :=
  ⟨2 + ((w.1 : ℝ) - 2) / prismDenom w, by
    have hd := prismDenom_pos w
    have htime : 1 - (w.1 : ℝ) / 2 ≤ prismDenom w := le_max_left _ _
    have hu := prismDenom_le_one w
    constructor
    · have he : (-2) ≤ ((w.1 : ℝ) - 2) / prismDenom w :=
        (le_div_iff₀ hd).mpr (by linarith)
      linarith
    · have he : ((w.1 : ℝ) - 2) / prismDenom w ≤ -1 :=
        (div_le_iff₀ hd).mpr (by linarith [w.1.property.2])
      linarith⟩

def prismRetractPoint {n} (w : I × Domain n) : Domain n :=
  ⟨fun i => (w.2.val i - (1 - prismDenom w) / (n + 1 : ℝ)) / prismDenom w, by
    have hd := prismDenom_pos w
    have hk : 0 < (n + 1 : ℝ) := by positivity
    constructor
    · intro i
      apply div_nonneg _ hd.le
      apply sub_nonneg.mpr
      apply (div_le_iff₀ hk).mpr
      have hspace : 1 - (n + 1 : ℝ) * simplexMin w.2 ≤ prismDenom w := le_max_right _ _
      have hm := simplexMin_le w.2 i
      nlinarith
    · rw [← Finset.sum_div, Finset.sum_sub_distrib, w.2.property.2]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]
      field_simp [ne_of_gt hd, ne_of_gt hk]
      ring⟩

theorem prismRetractTime_continuous n : Continuous (prismRetractTime (n := n)) := by
  apply Continuous.subtype_mk
  exact continuous_const.add ((continuous_fst.subtype_val.sub continuous_const).div
    (prismDenom_continuous n) (fun w => ne_of_gt (prismDenom_pos w)))

theorem prismRetractPoint_continuous n : Continuous (prismRetractPoint (n := n)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact (((continuous_apply i).comp continuous_snd.subtype_val).sub
    ((continuous_const.sub (prismDenom_continuous n)).div_const _)).div
      (prismDenom_continuous n) (fun w => ne_of_gt (prismDenom_pos w))

def simplexPrismSide n : Set (I × Domain n) :=
  {w | w.1 = 0 ∨ w.2 ∈ simplexBoundary n}

theorem prismRetract_mem {n : ℕ} (w : I × Domain n) :
    (prismRetractTime w, prismRetractPoint w) ∈ simplexPrismSide n := by
  have hd := prismDenom_pos w
  have hk : (n + 1 : ℝ) ≠ 0 := by positivity
  rcases le_total (1 - (w.1 : ℝ) / 2) (1 - (n + 1 : ℝ) * simplexMin w.2) with h | h
  · right
    obtain ⟨i, hi⟩ := simplexMin_attained w.2
    refine ⟨i, ?_⟩
    change (w.2.val i - (1 - prismDenom w) / (n + 1 : ℝ)) / prismDenom w = 0
    rw [prismDenom, max_eq_right h, ← hi]
    field_simp [hk]
    ring
  · left
    ext
    change 2 + ((w.1 : ℝ) - 2) / prismDenom w = 0
    have he : prismDenom w = 1 - (w.1 : ℝ) / 2 := max_eq_left h
    have hq : ((w.1 : ℝ) - 2) / prismDenom w = -2 := by grind
    rw [hq]
    ring

/-- Radial retraction onto the bottom and all boundary faces of a prism. -/
def simplexPrismRetraction (n : ℕ) : C(I × Domain n, simplexPrismSide n) where
  toFun w := ⟨(prismRetractTime w, prismRetractPoint w), prismRetract_mem w⟩
  continuous_toFun := (prismRetractTime_continuous n).prodMk
    (prismRetractPoint_continuous n) |>.subtype_mk _

theorem simplexPrismRetraction_fixes {n} w (hw : w ∈ simplexPrismSide n) :
    (simplexPrismRetraction n w).val = w := by
  have hd := (fun w h => by
      apply le_antisymm (prismDenom_le_one w)
      rcases h with h | h
      · have he : 1 - (w.1 : ℝ) / 2 = 1 := by rw [h]; norm_num
        exact he ▸ le_max_left _ _
      · have hm := (simplexMin_eq_zero_iff w.2).mpr h
        have he : 1 - (n + 1 : ℝ) * simplexMin w.2 = 1 := by rw [hm]; ring
        exact he ▸ le_max_right _ _) w hw
  apply Prod.ext
  · apply Subtype.ext
    change 2 + ((w.1 : ℝ) - 2) / prismDenom w = (w.1 : ℝ)
    rw [hd]
    ring
  · apply Subtype.ext
    funext i
    change (w.2.val i - (1 - prismDenom w) / (n + 1 : ℝ)) / prismDenom w = w.2.val i
    rw [hd]
    simp
end

section
open scoped unitInterval Topology
variable {X : Type u} [TopologicalSpace X] {n : ℕ}
def simplexPrismBoundaryValue (f : C(Domain n, X))
    (H : C(I × simplexBoundary n, X)) (w : simplexPrismSide n) : X := by
  classical
  exact if h : w.val.2 ∈ simplexBoundary n then H (w.val.1, ⟨w.val.2, h⟩) else f w.val.2

theorem simplexPrismBoundaryValue_bottom (f : C(Domain n, X))
    (H : C(I × simplexBoundary n, X)) (hH : ∀ z, H (0, z) = f z)
    (w : simplexPrismSide n) (hw : w.val.1 = 0) : simplexPrismBoundaryValue f H w = f w.val.2 := by
  unfold simplexPrismBoundaryValue
  simp_all

theorem simplexPrismBoundaryValue_side (f : C(Domain n, X))
    (H : C(I × simplexBoundary n, X)) (w : simplexPrismSide n)
    (hw : w.val.2 ∈ simplexBoundary n) :
    simplexPrismBoundaryValue f H w = H (w.val.1, ⟨w.val.2, hw⟩) := by simp_all [simplexPrismBoundaryValue]

theorem simplexPrismBoundaryValue_continuous (f : C(Domain n, X))
    (H : C(I × simplexBoundary n, X)) (hH : ∀ z : simplexBoundary n, H (0, z) = f z) :
    Continuous (simplexPrismBoundaryValue f H) := by
  let S : Set (simplexPrismSide n) := {w | w.val.1 = 0}
  let T : Set (simplexPrismSide n) := {w | w.val.2 ∈ simplexBoundary n}
  have hS : IsClosed S := isClosed_eq continuous_subtype_val.fst continuous_const
  have hT : IsClosed T := (simplexBoundary_isClosed n).preimage continuous_subtype_val.snd
  have hu : S ∪ T = Set.univ := by aesop
  have hcS : ContinuousOn (simplexPrismBoundaryValue f H) S := by
    apply (f.continuous.comp continuous_subtype_val.snd).continuousOn.congr
    intro w hw
    exact simplexPrismBoundaryValue_bottom f H hH w hw
  have hcT : ContinuousOn (simplexPrismBoundaryValue f H) T := by
    rw [continuousOn_iff_continuous_restrict]
    have hc : Continuous (fun w : T => H (w.val.val.1, ⟨w.val.val.2, w.property⟩)) := by fun_prop
    convert hc using 1
    funext w
    exact simplexPrismBoundaryValue_side f H w.val w.property
  rw [← continuousOn_univ, ← hu]
  exact hcS.union_of_isClosed hcT hS hT

/-- Glue the prescribed initial map and the prescribed boundary homotopy. -/
def simplexPrismBoundaryMap (f : C(Domain n, X))
    (H : C(I × simplexBoundary n, X)) (hH : ∀ z : simplexBoundary n, H (0, z) = f z) :
    C(simplexPrismSide n, X) :=
  ⟨simplexPrismBoundaryValue f H, simplexPrismBoundaryValue_continuous f H hH⟩

/-- Extension over the entire simplex prism. -/
def simplexHomotopyExtension (f : C(Domain n, X))
    (H : C(I × simplexBoundary n, X)) (hH : ∀ z : simplexBoundary n, H (0, z) = f z) :
    C(I × Domain n, X) :=
  (simplexPrismBoundaryMap f H hH).comp (simplexPrismRetraction n)

theorem simplexHomotopyExtension_zero (f : C(Domain n, X))
    (H : C(I × simplexBoundary n, X)) (hH : ∀ z, H (0, z) = f z)
    (z : Domain n) : simplexHomotopyExtension f H hH (0, z) = f z := by
  have he := simplexPrismRetraction_fixes (0, z) (Or.inl rfl)
  change simplexPrismBoundaryValue f H (simplexPrismRetraction n (0, z)) = _
  rw [simplexPrismBoundaryValue_bottom f H hH _ (congrArg Prod.fst he), congrArg Prod.snd he]

theorem simplexHomotopyExtension_boundary (f : C(Domain n, X))
    (H : C(I × simplexBoundary n, X)) (hH : ∀ z, H (0, z) = f z)
    (t : I) (z : simplexBoundary n) : simplexHomotopyExtension f H hH (t, z.val) = H (t, z) := by
  have he := simplexPrismRetraction_fixes (t, z.val) (Or.inr z.property)
  have hz : (simplexPrismRetraction n (t, z.val)).val.2 ∈ simplexBoundary n := by simp_all
  change simplexPrismBoundaryValue f H (simplexPrismRetraction n (t, z.val)) = _
  rw [simplexPrismBoundaryValue_side f H _ hz]
  simp_all

/-- The standard topological simplex has the homotopy extension property
relative to its entire boundary, with no restriction on the target space. -/
theorem simplex_homotopy_extension (f : C(Domain n, X))
    (H : C(I × simplexBoundary n, X)) (hH : ∀ z : simplexBoundary n, H (0, z) = f z) :
    ∃ g : C(Domain n, X), ∃ F : f.Homotopy g,
      ∀ (t : I) (z : simplexBoundary n), F (t, z.val) = H (t, z) := by
  let E := simplexHomotopyExtension f H hH
  let g : C(Domain n, X) := ⟨fun z => E (1, z), E.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨g, {
    toContinuousMap := E
    map_zero_left := simplexHomotopyExtension_zero f H hH
    map_one_left := fun _ => rfl }, ?_⟩
  exact simplexHomotopyExtension_boundary f H hH
end

section
open Topology
variable {X : Type u} {Y : Type v} {Z : Type w}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
def simplexMap (f : C(X, Y)) n (σ : Simplex X n) : Simplex Y n := f.comp σ


theorem face_simplexMap (f : C(X, Y)) {n : ℕ} (i : Fin (n + 2)) (σ : Simplex X (n + 1)) :
    face i (simplexMap f (n + 1) σ) = simplexMap f n (face i σ) := rfl

def map (f : C(X, Y)) (n : ℕ) : Chain X n →ₗ[ℤ] Chain Y n :=
  Finsupp.lmapDomain ℤ ℤ (simplexMap f n)

@[simp] theorem map_single (f : C(X, Y)) (n : ℕ) (σ : Simplex X n) (a : ℤ) :
    map f n (Finsupp.single σ a) = Finsupp.single (simplexMap f n σ) a :=
  Finsupp.mapDomain_single

theorem map_id (n : ℕ) : map (ContinuousMap.id X) n = LinearMap.id := by aesop

theorem map_comp (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ) :
    map (g.comp f) n = (map g n).comp (map f n) := by aesop

theorem map_boundary (f : C(X, Y)) (n : ℕ) (c : Chain X (n + 1)) :
    map f n (boundary n c) = boundary n (map f (n + 1) c) := by
  have he : (map f n).comp (boundary n) = (boundary n).comp (map f (n + 1)) := by
    apply Finsupp.lhom_ext
    intro σ a
    simp only [LinearMap.comp_apply, boundary_single, map_single, map_sum, map_smul,
      face_simplexMap]
  exact DFunLike.congr_fun he c

theorem augmentation_map (f : C(X, Y)) (c : Chain X 0) : augmentation (map f 0 c) = augmentation c := by
  have he : augmentation.comp (map f 0) = augmentation := by aesop
  exact DFunLike.congr_fun he c
end

section
variable {X : Type u} [TopologicalSpace X]
def inclusion (A : Set X) : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩


theorem map_inclusion_injective (A : Set X) (n : ℕ) : Function.Injective (map (inclusion A) n) :=
  Finsupp.mapDomain_injective ((fun A n => by
      intro σ τ he
      apply ContinuousMap.ext
      intro z
      apply Subtype.ext
      exact DFunLike.congr_fun he z) A n)

def subChains (A : Set X) (n : ℕ) : Submodule ℤ (Chain X n) :=
  LinearMap.range (map (inclusion A) n)

theorem boundary_mem_subChains (A : Set X) (n : ℕ) {c : Chain X (n + 1)}
    (hc : c ∈ subChains A (n + 1)) : boundary n c ∈ subChains A n := by
  obtain ⟨b, rfl⟩ := hc
  exact ⟨boundary n b, map_boundary (inclusion A) n b⟩

theorem subChains_mono {A B : Set X} (h : A ⊆ B) (n : ℕ) : subChains A n ≤ subChains B n := by
  let j : C(A, B) := ⟨fun x => ⟨x.val, h x.property⟩, continuous_subtype_val.subtype_mk _⟩
  rintro _ ⟨c, rfl⟩
  refine ⟨map j n c, ?_⟩
  have he : (inclusion B).comp j = inclusion A := rfl
  have hm := DFunLike.congr_fun (map_comp j (inclusion B) n) c
  tauto
end

section
variable {X : Type u} {Y : Type v} {Z : Type w}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
theorem single_mem_subChains (A : Set X) (n : ℕ) (σ : Simplex X n) (r : ℤ)
    (hσ : ∀ z, σ z ∈ A) : Finsupp.single σ r ∈ subChains A n := by
  let τ : Simplex A n := ⟨fun z => ⟨σ z, hσ z⟩, σ.continuous.subtype_mk _⟩
  refine ⟨Finsupp.single τ r, ?_⟩
  rw [map_single]
  rfl
end

section
variable {X : Type u} [TopologicalSpace X]
def pathSimplex {a b : X} (γ : Path a b) : Simplex X 1 :=
  ⟨fun z => γ (stdSimplexHomeomorphUnitInterval z),
    γ.continuous.comp stdSimplexHomeomorphUnitInterval.continuous⟩

@[simp] theorem face_pathSimplex_zero {a b : X} (γ : Path a b) :
    face (0 : Fin 2) (pathSimplex γ) = ContinuousMap.const _ b := by
  letI : Subsingleton (Domain 0) := inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
  ext z
  rw [show z = stdSimplex.vertex 0 from Subsingleton.elim _ _, face_apply, stdSimplex.map_vertex]
  exact γ.target

@[simp] theorem face_pathSimplex_one {a b : X} (γ : Path a b) :
    face (1 : Fin 2) (pathSimplex γ) = ContinuousMap.const _ a := by
  letI : Subsingleton (Domain 0) := inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
  ext z
  rw [show z = stdSimplex.vertex 0 from Subsingleton.elim _ _, face_apply, stdSimplex.map_vertex]
  exact γ.source

theorem boundary_pathSimplex {a b : X} (γ : Path a b) (r : ℤ) :
    boundary 0 (Finsupp.single (pathSimplex γ) r) =
      Finsupp.single (ContinuousMap.const _ b) r - Finsupp.single (ContinuousMap.const _ a) r := by
  rw [boundary_single, Fin.sum_univ_two]
  change (1 : ℤ) • Finsupp.single (face 0 (pathSimplex γ)) r +
    (-1 : ℤ) • Finsupp.single (face 1 (pathSimplex γ)) r = _
  rw [one_smul, neg_smul, one_smul, face_pathSimplex_zero, face_pathSimplex_one, sub_eq_add_neg]

def pathCone [PathConnectedSpace X] (root : X) : Chain X 0 →ₗ[ℤ] Chain X 1 :=
  Finsupp.linearCombination ℤ (fun σ : Simplex X 0 =>
    Finsupp.single (pathSimplex (PathConnectedSpace.somePath root (zeroSimplexEquiv σ))) 1)

theorem pathCone_single [PathConnectedSpace X] root (σ : Simplex X 0) a :
    pathCone root (Finsupp.single σ a) =
      Finsupp.single (pathSimplex (PathConnectedSpace.somePath root (zeroSimplexEquiv σ))) a := by
  rw [pathCone, Finsupp.linearCombination_single, Finsupp.smul_single]
  simp

theorem boundary_pathCone [PathConnectedSpace X] (root : X) (c : Chain X 0) :
    boundary 0 (pathCone root c) = c - augmentation c • Finsupp.single (ContinuousMap.const _ root) 1 := by
  have he : (boundary 0).comp (pathCone root) = LinearMap.id -
      augmentation.smulRight (Finsupp.single (ContinuousMap.const _ root) 1) := by
    apply Finsupp.lhom_ext
    intro σ a
    simp [LinearMap.comp_apply, pathCone_single, boundary_pathSimplex, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply, augmentation_single, Finsupp.smul_single, mul_one]
    rw [show ContinuousMap.const (Domain 0) (zeroSimplexEquiv σ) = σ from zeroSimplexEquiv.symm_apply_apply σ]
  exact DFunLike.congr_fun he c

theorem ker_augmentation_eq_range_boundary [PathConnectedSpace X] :
    LinearMap.ker (augmentation (X := X)) = LinearMap.range (boundary 0) := by
  apply le_antisymm
  · intro c hc
    let root := Classical.arbitrary X
    refine ⟨pathCone root c, ?_⟩
    rw [boundary_pathCone, show augmentation c = 0 from hc, zero_smul, sub_zero]
  · rintro c ⟨d, rfl⟩
    exact augmentation_boundary d
end

section
def coordinate n (i : Fin (n + 1)) : C(Domain n, unitInterval) :=
  ⟨fun z => ⟨z.val i, mem_Icc_of_mem_stdSimplex z.property i⟩,
    ((continuous_apply i).comp continuous_subtype_val).subtype_mk _⟩

theorem triangle_face_zero (z : Domain 1) :
    (stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) z).val = ![0, z.val 0, z.val 1] := by
  funext j
  simp [stdSimplex.map, FunOnFinite.linearMap_apply_apply]
  change (∑ k : Fin 2 with (0 : Fin 3).succAbove k = j, z.val k) = _
  rw [Finset.sum_filter, Fin.sum_univ_two]
  fin_cases j <;> norm_num [Fin.succAbove, Fin.ext_iff, Fin.lt_def, Fin.le_def]

theorem triangle_face_one (z : Domain 1) :
    (stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) z).val = ![z.val 0, 0, z.val 1] := by
  funext j
  simp [stdSimplex.map, FunOnFinite.linearMap_apply_apply]
  change (∑ k : Fin 2 with (1 : Fin 3).succAbove k = j, z.val k) = _
  rw [Finset.sum_filter, Fin.sum_univ_two]
  fin_cases j <;> norm_num [Fin.succAbove, Fin.ext_iff, Fin.lt_def, Fin.le_def]

theorem triangle_face_two (z : Domain 1) :
    (stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) z).val = ![z.val 0, z.val 1, 0] := by
  funext j
  simp [stdSimplex.map, FunOnFinite.linearMap_apply_apply]
  change (∑ k : Fin 2 with (2 : Fin 3).succAbove k = j, z.val k) = _
  rw [Finset.sum_filter, Fin.sum_univ_two]
  fin_cases j <;> norm_num [Fin.succAbove, Fin.ext_iff, Fin.lt_def, Fin.le_def]

def squareTriangle0 : C(Domain 2, unitInterval × unitInterval) :=
  ⟨fun z => (coordinate 2 2 z, unitInterval.symm (coordinate 2 0 z)),
    (coordinate 2 2).continuous.prodMk (unitInterval.continuous_symm.comp (coordinate 2 0).continuous)⟩

def squareTriangle1 : C(Domain 2, unitInterval × unitInterval) :=
  ⟨fun z => (unitInterval.symm (coordinate 2 0 z), coordinate 2 2 z),
    (unitInterval.continuous_symm.comp (coordinate 2 0).continuous).prodMk (coordinate 2 2).continuous⟩

theorem squareTriangle0_faces (z : Domain 1) :
    squareTriangle0 (stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) z) =
        (stdSimplexHomeomorphUnitInterval z, 1) ∧
    squareTriangle0 (stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) z) =
        (stdSimplexHomeomorphUnitInterval z, stdSimplexHomeomorphUnitInterval z) ∧
    squareTriangle0 (stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) z) =
        (0, stdSimplexHomeomorphUnitInterval z) := by
  have hz := z.property.2
  rw [Fin.sum_univ_two] at hz
  refine ⟨?_, ?_, ?_⟩ <;>
    (apply Prod.ext <;> apply Subtype.ext <;>
      simp only [squareTriangle0, ContinuousMap.coe_mk, coordinate, unitInterval.coe_symm_eq,
        triangle_face_zero, triangle_face_one, triangle_face_two,
        stdSimplexHomeomorphUnitInterval] <;>
      (dsimp [Matrix.vecHead, Matrix.vecTail]; all_goals linarith))

theorem squareTriangle1_faces (z : Domain 1) :
    squareTriangle1 (stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) z) =
        (1, stdSimplexHomeomorphUnitInterval z) ∧
    squareTriangle1 (stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) z) =
        (stdSimplexHomeomorphUnitInterval z, stdSimplexHomeomorphUnitInterval z) ∧
    squareTriangle1 (stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) z) =
        (stdSimplexHomeomorphUnitInterval z, 0) := by
  have hz := z.property.2
  rw [Fin.sum_univ_two] at hz
  refine ⟨?_, ?_, ?_⟩ <;>
    (apply Prod.ext <;> apply Subtype.ext <;>
      simp only [squareTriangle1, ContinuousMap.coe_mk, coordinate, unitInterval.coe_symm_eq,
        triangle_face_zero, triangle_face_one, triangle_face_two,
        stdSimplexHomeomorphUnitInterval] <;>
      (dsimp [Matrix.vecHead, Matrix.vecTail]; all_goals linarith))
end

section
open Topology
variable {X : Type u} [TopologicalSpace X]
theorem boundary_two_single (σ : Simplex X 2) r :
    boundary 1 (Finsupp.single σ r) =
      Finsupp.single (face 0 σ) r - Finsupp.single (face 1 σ) r + Finsupp.single (face 2 σ) r := by
  rw [boundary_single, Fin.sum_univ_three]
  change (1 : ℤ) • _ + (-1 : ℤ) • _ + (1 : ℤ) • _ = _
  grind

theorem boundary_constant_two (x : X) (r : ℤ) :
    boundary 1 (Finsupp.single (ContinuousMap.const (Domain 2) x) r) =
      Finsupp.single (ContinuousMap.const (Domain 1) x) r := by
  rw [boundary_two_single]
  exact sub_add_cancel _ _

variable {a b : X} {p q : Path a b}
end

section
variable {X : Type u} [TopologicalSpace X]
theorem simplexOne_boundary_endpoints z (hz : z ∈ simplexBoundary 1) :
    stdSimplexHomeomorphUnitInterval z = 0 ∨ stdSimplexHomeomorphUnitInterval z = 1 := by
  have hs := (Fin.sum_univ_two z.val).symm.trans z.property.2
  obtain ⟨i, hi⟩ := hz
  fin_cases i
  · aesop
  · aesop

/-- In a simply connected space, a singular edge whose two vertices are at
the basepoint contracts to the constant edge while fixing both vertices. -/
theorem singularEdge_nullhomotopic [SimplyConnectedSpace X] (x : X) (tau : Simplex X 1)
    (h0 : tau (stdSimplex.vertex 0) = x) (h1 : tau (stdSimplex.vertex 1) = x) :
    Nonempty (ContinuousMap.HomotopyRel tau (ContinuousMap.const (Domain 1) x) (simplexBoundary 1)) := by
  let p : Path x x := {
    toFun := fun t => tau (stdSimplexHomeomorphUnitInterval.symm t)
    continuous_toFun := tau.continuous.comp stdSimplexHomeomorphUnitInterval.symm.continuous
    source' := (congrArg tau (stdSimplexHomeomorphUnitInterval.symm_apply_eq.mpr
      stdSimplexHomeomorphUnitInterval_zero.symm)).trans h0
    target' := (congrArg tau (stdSimplexHomeomorphUnitInterval.symm_apply_eq.mpr
      stdSimplexHomeomorphUnitInterval_one.symm)).trans h1 }
  obtain ⟨G⟩ := SimplyConnectedSpace.paths_homotopic p (Path.refl x)
  refine ⟨{
    toFun := fun w => G (w.1, stdSimplexHomeomorphUnitInterval w.2)
    continuous_toFun := G.continuous.comp (continuous_fst.prodMk
      (stdSimplexHomeomorphUnitInterval.continuous.comp continuous_snd))
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · aesop
  · simp
  · intro t z hz
    change G (t, stdSimplexHomeomorphUnitInterval z) = tau z
    rcases simplexOne_boundary_endpoints z hz with he | he
    · have hv := stdSimplexHomeomorphUnitInterval.injective
        (he.trans stdSimplexHomeomorphUnitInterval_zero.symm)
      rw [he, G.source, hv, h0]
    · have hv := stdSimplexHomeomorphUnitInterval.injective
        (he.trans stdSimplexHomeomorphUnitInterval_one.symm)
      rw [he, G.target, hv, h1]
end

section
open scoped unitInterval Topology
def squareCoordinates : C(I × I, Fin 2 → I) where
  toFun z := ![z.1, z.2]
  continuous_toFun := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd

def cubeTriangle0 : Simplex (Fin 2 → I) 2 := squareCoordinates.comp squareTriangle0
def cubeTriangle1 : Simplex (Fin 2 → I) 2 := squareCoordinates.comp squareTriangle1

def cubeEdge (i : Fin 2) (v : I) : Simplex (Fin 2 → I) 1 :=
  ⟨fun z => Whitehead.squareEdge i v (stdSimplexHomeomorphUnitInterval z),
    (Whitehead.squareEdge_continuous i v).comp stdSimplexHomeomorphUnitInterval.continuous⟩

theorem cubeEdge_boundary i v (hv : v = 0 ∨ v = 1) z :
    cubeEdge i v z ∈ Cube.boundary (Fin 2) := by
  refine ⟨i, ?_⟩
  simpa [cubeEdge, Whitehead.squareEdge] using hv

theorem cubeTriangle_faces :
    face 0 cubeTriangle0 = cubeEdge 1 1 ∧ face 2 cubeTriangle0 = cubeEdge 0 0 ∧
    face 0 cubeTriangle1 = cubeEdge 0 1 ∧ face 2 cubeTriangle1 = cubeEdge 1 0 ∧
    face 1 cubeTriangle0 = face 1 cubeTriangle1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply ContinuousMap.ext
    intro z
    change squareCoordinates (squareTriangle0 (stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) z)) = _
    rw [(squareTriangle0_faces z).1]
    funext i
    fin_cases i <;> simp [squareCoordinates, cubeEdge, Whitehead.squareEdge]
  · apply ContinuousMap.ext
    intro z
    change squareCoordinates (squareTriangle0 (stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) z)) = _
    rw [(squareTriangle0_faces z).2.2]
    funext i
    fin_cases i <;> simp [squareCoordinates, cubeEdge, Whitehead.squareEdge]
  · apply ContinuousMap.ext
    intro z
    change squareCoordinates (squareTriangle1 (stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) z)) = _
    rw [(squareTriangle1_faces z).1]
    funext i
    fin_cases i <;> simp [squareCoordinates, cubeEdge, Whitehead.squareEdge]
  · apply ContinuousMap.ext
    intro z
    change squareCoordinates (squareTriangle1 (stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) z)) = _
    rw [(squareTriangle1_faces z).2.2]
    funext i
    fin_cases i <;> simp [squareCoordinates, cubeEdge, Whitehead.squareEdge]
  · apply ContinuousMap.ext
    intro z
    change squareCoordinates (squareTriangle0 (stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) z)) =
      squareCoordinates (squareTriangle1 (stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) z))
    rw [(squareTriangle0_faces z).2.1, (squareTriangle1_faces z).2.1]

/-- The two oriented triangles making up the parameter square. -/
def squareFundamentalChain : Chain (Fin 2 → I) 2 :=
  Finsupp.single cubeTriangle1 1 - Finsupp.single cubeTriangle0 1

theorem squareFundamentalChain_boundary : boundary 1 squareFundamentalChain =
    Finsupp.single (cubeEdge 0 1) 1 + Finsupp.single (cubeEdge 1 0) 1 -
      Finsupp.single (cubeEdge 1 1) 1 - Finsupp.single (cubeEdge 0 0) 1 := by
  simp [squareFundamentalChain, map_sub, boundary_two_single,
    cubeTriangle_faces.1, cubeTriangle_faces.2.1, cubeTriangle_faces.2.2.1,
    cubeTriangle_faces.2.2.2.1, cubeTriangle_faces.2.2.2.2]
  abel

theorem squareFundamentalChain_boundary_supported :
    boundary 1 squareFundamentalChain ∈ subChains (Cube.boundary (Fin 2)) 1 := by
  rw [squareFundamentalChain_boundary]
  apply Submodule.sub_mem
  · apply Submodule.sub_mem
    · apply Submodule.add_mem
      · simp [single_mem_subChains, cubeEdge_boundary]
      · simp [single_mem_subChains, cubeEdge_boundary]
    · simp [single_mem_subChains, cubeEdge_boundary]
  · simp [single_mem_subChains, cubeEdge_boundary]

variable {X : Type u} [TopologicalSpace X] {x : X}

def squareCycle (p : GenLoop (Fin 2) X x) : Chain X 2 :=
  map p.val 2 squareFundamentalChain

theorem squareCycle_boundary (p : GenLoop (Fin 2) X x) : boundary 1 (squareCycle p) = 0 := by
  have he (i : Fin 2) (v : I) (hv : v = 0 ∨ v = 1) :
      simplexMap p.val 1 (cubeEdge i v) = ContinuousMap.const (Domain 1) x := by
    apply ContinuousMap.ext
    intro z
    exact GenLoop.boundary p _ (cubeEdge_boundary i v hv z)
  rw [squareCycle, ← map_boundary, squareFundamentalChain_boundary, map_sub, map_sub, map_add,
    map_single, map_single, map_single, map_single,
    he 0 1 (Or.inr rfl), he 1 0 (Or.inl rfl), he 1 1 (Or.inr rfl), he 0 0 (Or.inl rfl)]
  abel

theorem squareCycle_const : squareCycle (GenLoop.const (N := Fin 2) (x := x)) = 0 := by
  rw [squareCycle, squareFundamentalChain, map_sub, map_single, map_single]
  exact sub_self _
end

section
open scoped unitInterval Topology
theorem domain_zero_coordinate_face {n} z i
    (hi : z.val i = 0) : ∃ w : Domain n, stdSimplex.map (SimplexCategory.δ i) w = z := by
  let w : Domain n := ⟨fun j => z.val (i.succAbove j), fun j => z.property.1 _, by
    have hs := z.property.2
    rw [Fin.sum_univ_succAbove (fun j => z.val j) i, hi, zero_add] at hs
    exact hs⟩
  refine ⟨w, ?_⟩
  apply Subtype.ext
  funext k
  change (FunOnFinite.linearMap ℝ ℝ i.succAbove w.val) k = z.val k
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases hk : k = i
  · simp_all
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    simp [w, Finset.sum_filter]

/-- Collapse the upper triangle of the square onto an edge of the standard
triangle. On the lower triangle this map is exactly the identity simplex. -/
def squareToTriangle : C((Fin 2 → I), Domain 2) where
  toFun z := ⟨![1 - (z 0 : ℝ), max ((z 0 : ℝ) - z 1) 0, min (z 0 : ℝ) (z 1 : ℝ)], by
    constructor
    · intro i
      fin_cases i
      · exact sub_nonneg.mpr (z 0).property.2
      · exact le_max_right _ _
      · exact le_min (z 0).property.1 (z 1).property.1
    · rw [Fin.sum_univ_three]
      change 1 - (z 0 : ℝ) + max ((z 0 : ℝ) - z 1) 0 + min (z 0 : ℝ) (z 1 : ℝ) = 1
      rcases le_total (z 0 : ℝ) (z 1 : ℝ) with h | h
      · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h]
        ring
      · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h]
        ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const.sub ((continuous_apply 0).subtype_val)
    · exact (((continuous_apply 0).subtype_val).sub ((continuous_apply 1).subtype_val)).max continuous_const
    · exact ((continuous_apply 0).subtype_val).min ((continuous_apply 1).subtype_val)

theorem squareToTriangle_triangle1 z : squareToTriangle (cubeTriangle1 z) = z := by
  have hs := (Fin.sum_univ_three z.val).symm.trans z.property.2
  have h : z.val 2 ≤ 1 - z.val 0 := by linarith [z.property.1 1]
  apply Subtype.ext
  funext i
  fin_cases i
  · change 1 - (1 - z.val 0) = z.val 0
    ring
  · change max ((1 - z.val 0) - z.val 2) 0 = z.val 1
    rw [max_eq_left (sub_nonneg.mpr h)]
    linarith
  · exact min_eq_right h

theorem squareToTriangle_triangle0_zero z :
    (squareToTriangle (cubeTriangle0 z)).val 1 = 0 := by
  have hs : z.val 0 + z.val 1 + z.val 2 = 1 := by
    exact (Fin.sum_univ_three z.val).symm.trans z.property.2
  change max (z.val 2 - (1 - z.val 0)) 0 = 0
  apply max_eq_right
  linarith [z.property.1 1]

theorem squareToTriangle_boundary z (hz : z ∈ Cube.boundary (Fin 2)) :
    ∃ i, (squareToTriangle z).val i = 0 := by
  obtain ⟨i, hi⟩ := hz
  fin_cases i
  · rcases hi with hi | hi
    · refine ⟨2, ?_⟩
      change z 0 = 0 at hi
      change min (z 0 : ℝ) (z 1 : ℝ) = 0
      rw [hi]
      exact min_eq_left (z 1).property.1
    · refine ⟨0, ?_⟩
      change z 0 = 1 at hi
      change 1 - (z 0 : ℝ) = 0
      rw [hi]
      exact sub_self _
  · rcases hi with hi | hi
    · refine ⟨2, ?_⟩
      change z 1 = 0 at hi
      change min (z 0 : ℝ) (z 1 : ℝ) = 0
      rw [hi]
      exact min_eq_right (z 0).property.1
    · refine ⟨1, ?_⟩
      change z 1 = 1 at hi
      change max ((z 0 : ℝ) - z 1) 0 = 0
      rw [hi]
      exact max_eq_right (sub_nonpos.mpr (z 0).property.2)
end

section
open scoped unitInterval Topology
variable {X : Type u} [TopologicalSpace X] {n : ℕ}
theorem simplex_face_coordinate_zero (i : Fin (n + 2)) (z : Domain n) :
    (stdSimplex.map (SimplexCategory.δ i) z).val i = 0 := by
  change (FunOnFinite.linearMap ℝ ℝ i.succAbove z.val) i = 0
  rw [FunOnFinite.linearMap_apply_apply]
  simp_all

def simplexFaceBoundary (i : Fin (n + 2)) : C(Domain n, simplexBoundary (n + 1)) where
  toFun z := ⟨stdSimplex.map (SimplexCategory.δ i) z, ⟨i, simplex_face_coordinate_zero i z⟩⟩
  continuous_toFun := (stdSimplex.continuous_map _).subtype_mk _

def simplexBoundaryPrismCover n :
    C((Σ _ : Fin (n + 2), I × Domain n), I × simplexBoundary (n + 1)) where
  toFun w := (w.2.1, simplexFaceBoundary w.1 w.2.2)
  continuous_toFun := continuous_sigma fun i =>
    continuous_fst.prodMk ((simplexFaceBoundary i).continuous.comp continuous_snd)

theorem simplexBoundaryPrismCover_surjective n :
    Function.Surjective (simplexBoundaryPrismCover n) := by
  rintro ⟨t, z⟩
  obtain ⟨i, hi⟩ := z.property
  obtain ⟨w, hw⟩ := domain_zero_coordinate_face z.val i hi
  refine ⟨⟨i, t, w⟩, ?_⟩
  apply Prod.ext
  · rfl
  · exact Subtype.ext hw

/-- A coherent family of homotopies on the faces glues continuously over
the entire boundary. The target need not be Hausdorff. -/
theorem simplex_boundary_glue (H : Fin (n + 2) → C(I × Domain n, X))
    (hH : ∀ (i j : Fin (n + 2)) (t : I) (z w : Domain n),
      stdSimplex.map (SimplexCategory.δ i) z = stdSimplex.map (SimplexCategory.δ j) w →
        H i (t, z) = H j (t, w)) :
    ∃ F : C(I × simplexBoundary (n + 1), X),
      ∀ (i : Fin (n + 2)) (t : I) (z : Domain n), F (t, simplexFaceBoundary i z) = H i (t, z) := by
  classical
  let q := simplexBoundaryPrismCover n
  have hq := simplexBoundaryPrismCover_surjective n
  obtain ⟨r, hr⟩ := hq.hasRightInverse
  let F := fun w => H (r w).1 (r w).2
  have he : ∀ w : (Σ _ : Fin (n + 2), I × Domain n), F (q w) = H w.1 w.2 := by
    intro w
    have htime := congrArg Prod.fst (hr (q w))
    have hpoint := congrArg (fun v : I × simplexBoundary (n + 1) => v.2.val) (hr (q w))
    change (r (q w)).2.1 = w.2.1 at htime
    change H (r (q w)).1 ((r (q w)).2.1, (r (q w)).2.2) = H w.1 (w.2.1, w.2.2)
    rw [htime]
    exact hH _ _ _ _ _ hpoint
  have hc : Continuous F := by
    apply (Topology.IsQuotientMap.of_surjective_continuous hq q.continuous).continuous_iff.mpr
    have h : Continuous (fun w : (Σ _ : Fin (n + 2), I × Domain n) => H w.1 w.2) :=
      continuous_sigma (fun i : Fin (n + 2) => (H i).continuous)
    convert h using 1
    funext w
    exact he w
  exact ⟨⟨F, hc⟩, fun i t z => he ⟨i, t, z⟩⟩

/-- Simultaneously extend prescribed homotopies on all faces of a simplex. -/
theorem simplex_face_homotopy_extension (f : C(Domain (n + 1), X))
    (H : Fin (n + 2) → C(I × Domain n, X))
    (hH : ∀ (i j : Fin (n + 2)) (t : I) (z w : Domain n),
      stdSimplex.map (SimplexCategory.δ i) z = stdSimplex.map (SimplexCategory.δ j) w →
        H i (t, z) = H j (t, w))
    (h0 : ∀ (i : Fin (n + 2)) (z : Domain n), H i (0, z) = face i f z) :
    ∃ g : C(Domain (n + 1), X), ∃ F : f.Homotopy g,
      ∀ (i : Fin (n + 2)) (t : I) (z : Domain n),
        F (t, stdSimplex.map (SimplexCategory.δ i) z) = H i (t, z) := by
  obtain ⟨B, hB⟩ := simplex_boundary_glue H hH
  have hz : ∀ z : simplexBoundary (n + 1), B (0, z) = f z := by
    intro z
    obtain ⟨i, hi⟩ := z.property
    obtain ⟨w, hw⟩ := domain_zero_coordinate_face z.val i hi
    have he : simplexFaceBoundary i w = z := Subtype.ext hw
    rw [← he, hB, h0]
    rfl
  obtain ⟨g, F, hF⟩ := simplex_homotopy_extension f B hz
  refine ⟨g, F, ?_⟩
  intro i t z
  exact (hF t (simplexFaceBoundary i z)).trans (hB i t z)
theorem simplex_face_coordinate_succAbove (i : Fin (n + 2)) (z : Domain n) (j : Fin (n + 1)) :
    (stdSimplex.map (SimplexCategory.δ i) z).val (i.succAbove j) = z.val j := by
  change (FunOnFinite.linearMap ℝ ℝ i.succAbove z.val) (i.succAbove j) = z.val j
  rw [FunOnFinite.linearMap_apply_apply]
  simp [Finset.sum_filter]

theorem simplex_face_injective (i : Fin (n + 2)) :
    Function.Injective (stdSimplex.map (SimplexCategory.δ i) : Domain n → Domain (n + 1)) := by
  intro z w h
  apply Subtype.ext
  funext j
  simpa [simplex_face_coordinate_succAbove] using congrArg (fun v : Domain (n + 1) => v.val (i.succAbove j)) h

/-- A point common to two different faces is on the boundary of each face. -/
theorem simplex_face_intersection_boundary (i j : Fin (n + 2)) (hij : i ≠ j)
    (z w : Domain n)
    (h : stdSimplex.map (SimplexCategory.δ i) z = stdSimplex.map (SimplexCategory.δ j) w) :
    z ∈ simplexBoundary n ∧ w ∈ simplexBoundary n := by
  have one (i j : Fin (n + 2)) (hij : i ≠ j) (z w : Domain n)
      (h : stdSimplex.map (SimplexCategory.δ i) z = stdSimplex.map (SimplexCategory.δ j) w) :
      z ∈ simplexBoundary n := by
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
    refine ⟨k, ?_⟩
    rw [← simplex_face_coordinate_succAbove i z k, hk, h]
    exact simplex_face_coordinate_zero j w
  tauto

theorem simplex_double_face_swap (i : Fin (n + 3)) (k : Fin (n + 2)) (q : Domain n) :
    stdSimplex.map (SimplexCategory.δ i) (stdSimplex.map (SimplexCategory.δ k) q) =
      stdSimplex.map (SimplexCategory.δ (i.succAbove k))
        (stdSimplex.map (SimplexCategory.δ (k.predAbove i)) q) := by
  change stdSimplex.map i.succAbove (stdSimplex.map k.succAbove q) =
    stdSimplex.map (i.succAbove k).succAbove (stdSimplex.map (k.predAbove i).succAbove q)
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
  have he : i.succAbove ∘ k.succAbove =
      (i.succAbove k).succAbove ∘ (k.predAbove i).succAbove := by
    funext a
    exact (Fin.succAbove_succAbove_succAbove_predAbove i k a).symm
  rw [he]

theorem singular_double_face_swap (tau : Simplex X (n + 2))
    (i : Fin (n + 3)) (k : Fin (n + 2)) :
    face k (face i tau) = face (k.predAbove i) (face (i.succAbove k) tau) := by
  apply ContinuousMap.ext
  intro q
  simp [face_apply, simplex_double_face_swap i k q]

/-- A point in two different faces comes from one common codimension-two face,
with a single parameter in the lower-dimensional simplex. -/
theorem simplex_face_intersection_factor (i j : Fin (n + 3)) (hij : i ≠ j)
    (z w : Domain (n + 1))
    (h : stdSimplex.map (SimplexCategory.δ i) z = stdSimplex.map (SimplexCategory.δ j) w) :
    ∃ (k l : Fin (n + 2)) (q : Domain n),
      z = stdSimplex.map (SimplexCategory.δ k) q ∧
      w = stdSimplex.map (SimplexCategory.δ l) q ∧
      ∀ a : Domain n,
        stdSimplex.map (SimplexCategory.δ i) (stdSimplex.map (SimplexCategory.δ k) a) =
          stdSimplex.map (SimplexCategory.δ j) (stdSimplex.map (SimplexCategory.δ l) a) := by
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
  have hz : z.val k = 0 := by grind [simplex_face_coordinate_succAbove, simplex_face_coordinate_zero]
  obtain ⟨q, hq⟩ := domain_zero_coordinate_face z k hz
  have he (a : Domain n) := simplex_double_face_swap i k a
  rw [hk] at he
  refine ⟨k, k.predAbove i, q, hq.symm, ?_, he⟩
  apply simplex_face_injective j
  grind

end

section
variable {X : Type u} [TopologicalSpace X] {x : X}
theorem basedTetrahedron_eq_of_two_zero_coordinates (tau : Simplex X 3)
    (hedge : ∀ (i : Fin 4) (j : Fin 3),
      face j (face i tau) = ContinuousMap.const (Domain 1) x)
    (z : Domain 3) (i j : Fin 4) (hij : i ≠ j) (hi : z.val i = 0) (hj : z.val j = 0) :
    tau z = x := by
  obtain ⟨w, hw⟩ := domain_zero_coordinate_face z i hi
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
  have hz : w.val k = 0 := by grind [simplex_face_coordinate_succAbove]
  obtain ⟨q, hq⟩ := domain_zero_coordinate_face w k hz
  simpa [face_apply, hq, hw, ContinuousMap.const_apply] using congrArg (fun f : Simplex X 1 => f q) (hedge i k)
end

section
open scoped unitInterval Topology
variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
def vertexNormalizationHomotopy x (tau : Simplex X 0) :
    tau.Homotopy (ContinuousMap.const (Domain 0) x) where
  toFun w := PathConnectedSpace.somePath (tau (stdSimplex.vertex 0)) x w.1
  continuous_toFun := (PathConnectedSpace.somePath _ _).continuous.comp continuous_fst
  map_zero_left z := by
    rw [Path.source]
    apply congrArg tau
    apply Subtype.ext
    funext i
    have hz := z.property.2
    simpa [stdSimplex.vertex, show i = 0 by omega] using hz.symm
  map_one_left _ := Path.target _

theorem vertexNormalizationHomotopy_apply (x : X) (tau : Simplex X 0) (t : I) (z : Domain 0) :
    vertexNormalizationHomotopy x tau (t, z) = PathConnectedSpace.somePath (tau z) x t := by
  have hz : stdSimplex.vertex 0 = z :=
    by
      apply Subtype.ext
      funext i
      have hz := z.property.2
      simpa [stdSimplex.vertex, show i = 0 by omega] using hz.symm
  aesop

/-- Endpoint motion for every edge is chosen from the original endpoint
itself, so different edges incident at that endpoint move it identically. -/
theorem edgeVertexNormalization_exists (x : X) (tau : Simplex X 1) :
    ∃ g : Simplex X 1, ∃ F : tau.Homotopy g,
      ∀ (t : I) (z : Domain 1), z ∈ simplexBoundary 1 →
        F (t, z) = PathConnectedSpace.somePath (tau z) x t := by
  obtain ⟨g, F, hF⟩ := simplex_face_homotopy_extension tau
    (fun i => (vertexNormalizationHomotopy x (face i tau)).toContinuousMap)
    (by
      intro i j t z w h
      simp [vertexNormalizationHomotopy_apply, face_apply]
      exact congrArg (fun a : X => PathConnectedSpace.somePath a x t) (congrArg tau h))
    (fun i z => (vertexNormalizationHomotopy x (face i tau)).apply_zero z)
  refine ⟨g, F, ?_⟩
  intro t z hz
  obtain ⟨i, hi⟩ := hz
  obtain ⟨w, hw⟩ := domain_zero_coordinate_face z i hi
  rw [← hw, hF]
  exact vertexNormalizationHomotopy_apply x (face i tau) t w

def edgeVertexNormalized (x : X) (tau : Simplex X 1) : Simplex X 1 :=
  (edgeVertexNormalization_exists x tau).choose

def edgeVertexHomotopy (x : X) (tau : Simplex X 1) :
    tau.Homotopy (edgeVertexNormalized x tau) :=
  (edgeVertexNormalization_exists x tau).choose_spec.choose

theorem edgeVertexHomotopy_boundary (x : X) (tau : Simplex X 1) (t : I)
    (z : Domain 1) (hz : z ∈ simplexBoundary 1) :
    edgeVertexHomotopy x tau (t, z) = PathConnectedSpace.somePath (tau z) x t :=
  (edgeVertexNormalization_exists x tau).choose_spec.choose_spec t z hz

theorem simplexOne_vertex_mem_boundary i :
    stdSimplex.vertex i ∈ simplexBoundary 1 := by
  fin_cases i
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩

theorem edgeVertexNormalized_vertex (x : X) (tau : Simplex X 1) (i : Fin 2) :
    edgeVertexNormalized x tau (stdSimplex.vertex i) = x := by
  have he := edgeVertexHomotopy_boundary x tau 1 (stdSimplex.vertex i) (simplexOne_vertex_mem_boundary i)
  simp_all
end

section
open scoped unitInterval Topology
variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]
def edgeVertexNullHomotopy (x : X) (tau : Simplex X 1) :
    ContinuousMap.HomotopyRel (edgeVertexNormalized x tau)
      (ContinuousMap.const (Domain 1) x) (simplexBoundary 1) :=
  Classical.choice (singularEdge_nullhomotopic x (edgeVertexNormalized x tau)
    (edgeVertexNormalized_vertex x tau 0) (edgeVertexNormalized_vertex x tau 1))

def normalizedEdgeHomotopy (x : X) (tau : Simplex X 1) :
    tau.Homotopy (ContinuousMap.const (Domain 1) x) :=
  (edgeVertexHomotopy x tau).trans (edgeVertexNullHomotopy x tau).toHomotopy

def normalizationVertexPath (x a : X) : Path a x :=
  (PathConnectedSpace.somePath a x).trans (Path.refl x)

/-- Endpoint motion depends only on the original point, for all singular
edges simultaneously; this is the coherence needed for triangle boundaries. -/
theorem normalizedEdgeHomotopy_boundary (x : X) (tau : Simplex X 1) (t : I)
    (z : Domain 1) (hz : z ∈ simplexBoundary 1) :
    normalizedEdgeHomotopy x tau (t, z) = normalizationVertexPath x (tau z) t := by
  rw [normalizedEdgeHomotopy, ContinuousMap.Homotopy.trans_apply,
    normalizationVertexPath, Path.trans_apply]
  split_ifs
  · simp_all [edgeVertexHomotopy_boundary]
  · exact (edgeVertexNullHomotopy x tau).eq_snd _ hz
theorem normalizedEdgeHomotopies_coherent (x : X) (tau : Simplex X 2)
    (i j : Fin 3) (t : I) (z w : Domain 1)
    (h : stdSimplex.map (SimplexCategory.δ i) z = stdSimplex.map (SimplexCategory.δ j) w) :
    normalizedEdgeHomotopy x (face i tau) (t, z) = normalizedEdgeHomotopy x (face j tau) (t, w) := by
  by_cases hij : i = j
  · subst j
    rw [simplex_face_injective i h]
  · grind [simplex_face_intersection_boundary, normalizedEdgeHomotopy_boundary, face_apply]

theorem normalizedTriangle_exists (x : X) (tau : Simplex X 2) :
    ∃ g : Simplex X 2, ∃ F : tau.Homotopy g,
      ∀ (i : Fin 3) (t : I) (z : Domain 1),
        F (t, stdSimplex.map (SimplexCategory.δ i) z) = normalizedEdgeHomotopy x (face i tau) (t, z) :=
  simplex_face_homotopy_extension tau
    (fun i => (normalizedEdgeHomotopy x (face i tau)).toContinuousMap)
    (normalizedEdgeHomotopies_coherent x tau)
    (fun i z => (normalizedEdgeHomotopy x (face i tau)).apply_zero z)

def normalizedTriangle (x : X) (tau : Simplex X 2) : Simplex X 2 :=
  (normalizedTriangle_exists x tau).choose

def normalizedTriangleHomotopy (x : X) (tau : Simplex X 2) :
    tau.Homotopy (normalizedTriangle x tau) :=
  (normalizedTriangle_exists x tau).choose_spec.choose

theorem normalizedTriangleHomotopy_face (x : X) (tau : Simplex X 2)
    (i : Fin 3) (t : I) (z : Domain 1) :
    normalizedTriangleHomotopy x tau (t, stdSimplex.map (SimplexCategory.δ i) z) =
      normalizedEdgeHomotopy x (face i tau) (t, z) :=
  (normalizedTriangle_exists x tau).choose_spec.choose_spec i t z

theorem normalizedTriangle_face (x : X) (tau : Simplex X 2) (i : Fin 3) :
    face i (normalizedTriangle x tau) = ContinuousMap.const (Domain 1) x := by
  apply ContinuousMap.ext
  intro z
  have he := normalizedTriangleHomotopy_face x tau i 1 z
  aesop

end

section
open scoped unitInterval Topology
variable {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
def stationaryPath (x a : X) : Path a x := by
  classical
  exact if h : a = x then h.symm ▸ Path.refl x else PathConnectedSpace.somePath a x

@[simp] theorem stationaryPath_self (x : X) : stationaryPath x x = Path.refl x := by
  simp [stationaryPath]

def stationaryVertexPath (x a : X) : Path a x :=
  (stationaryPath x a).trans (Path.refl x)

@[simp] theorem stationaryVertexPath_self (x : X) (t : I) :
    stationaryVertexPath x x t = x := by simp [stationaryVertexPath, stationaryPath_self]

def stationaryVertexHomotopy (x : X) (tau : Simplex X 0) :
    tau.Homotopy (ContinuousMap.const (Domain 0) x) where
  toFun w := stationaryPath x (tau (stdSimplex.vertex 0)) w.1
  continuous_toFun := (stationaryPath _ _).continuous.comp continuous_fst
  map_zero_left z := by
    rw [Path.source]
    apply congrArg tau
    apply Subtype.ext
    funext i
    have hz := z.property.2
    simpa [stdSimplex.vertex, show i = 0 by omega] using hz.symm
  map_one_left _ := Path.target _

theorem stationaryVertexHomotopy_apply (x : X) (tau : Simplex X 0) (t : I) (z : Domain 0) :
    stationaryVertexHomotopy x tau (t, z) = stationaryPath x (tau z) t := by
  have hz : stdSimplex.vertex 0 = z :=
    by
      apply Subtype.ext
      funext i
      have hz := z.property.2
      simpa [stdSimplex.vertex, show i = 0 by omega] using hz.symm
  aesop

theorem stationaryEdgeVertexHomotopy_exists (x : X) (tau : Simplex X 1) :
    ∃ g : Simplex X 1, ∃ F : tau.Homotopy g,
      ∀ (t : I) (z : Domain 1), z ∈ simplexBoundary 1 →
        F (t, z) = stationaryPath x (tau z) t := by
  obtain ⟨g, F, hF⟩ := simplex_face_homotopy_extension tau
    (fun i => (stationaryVertexHomotopy x (face i tau)).toContinuousMap)
    (by
      intro i j t z w h
      simp [stationaryVertexHomotopy_apply, face_apply]
      exact congrArg (fun a : X => stationaryPath x a t) (congrArg tau h))
    (fun i z => (stationaryVertexHomotopy x (face i tau)).apply_zero z)
  refine ⟨g, F, ?_⟩
  intro t z hz
  obtain ⟨i, hi⟩ := hz
  obtain ⟨w, hw⟩ := domain_zero_coordinate_face z i hi
  rw [← hw, hF]
  exact stationaryVertexHomotopy_apply x (face i tau) t w

/-- Coherent edge contractions can be chosen stationary on the constant edge. -/
theorem stationaryEdgeHomotopy_exists (x : X) (tau : Simplex X 1) :
    ∃ F : tau.Homotopy (ContinuousMap.const (Domain 1) x),
      (∀ (t : I) (z : Domain 1), z ∈ simplexBoundary 1 →
        F (t, z) = stationaryVertexPath x (tau z) t) ∧
      (tau = ContinuousMap.const (Domain 1) x → ∀ (t : I) (z : Domain 1), F (t, z) = x) := by
  by_cases htau : tau = ContinuousMap.const (Domain 1) x
  · subst tau
    refine ⟨ContinuousMap.Homotopy.refl _, ?_, ?_⟩
    · simp
    · intro _ t z
      rfl
  obtain ⟨g, F, hF⟩ := stationaryEdgeVertexHomotopy_exists x tau
  have hg (i : Fin 2) :=  by
    have h := hF 1 (stdSimplex.vertex i) (simplexOne_vertex_mem_boundary i)
    rw [F.apply_one, Path.target] at h
    exact h
  obtain ⟨G⟩ := singularEdge_nullhomotopic x g (hg 0) (hg 1)
  refine ⟨F.trans G.toHomotopy, ?_, ?_⟩
  · intro t z hz
    rw [ContinuousMap.Homotopy.trans_apply, stationaryVertexPath, Path.trans_apply]
    split_ifs
    · exact hF _ z hz
    · exact G.eq_snd _ hz
  · tauto

def stationaryEdgeHomotopy (x : X) (tau : Simplex X 1) :
    tau.Homotopy (ContinuousMap.const (Domain 1) x) :=
  (stationaryEdgeHomotopy_exists x tau).choose

theorem stationaryEdgeHomotopy_boundary (x : X) (tau : Simplex X 1) (t : I)
    (z : Domain 1) (hz : z ∈ simplexBoundary 1) :
    stationaryEdgeHomotopy x tau (t, z) = stationaryVertexPath x (tau z) t :=
  (stationaryEdgeHomotopy_exists x tau).choose_spec.1 t z hz

@[simp] theorem stationaryEdgeHomotopy_constant (x : X) (t : I) (z : Domain 1) :
    stationaryEdgeHomotopy x (ContinuousMap.const (Domain 1) x) (t, z) = x :=
  (stationaryEdgeHomotopy_exists x (ContinuousMap.const (Domain 1) x)).choose_spec.2 rfl t z
end

end FiniteChains.TopologicalSingular

section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license.
Adapted from Vilin97/homotopy-groups-lean, commit
c66523531ff172d7f41913d94e56921e790a1b47; isolated geometry for Lean 4.28.0.
-/


/-!
# Retraction of a simplex onto a horn

For a chosen face `i` of a simplex, subtract the least barycentric coordinate away from `i`
from every coordinate away from `i`, and transfer the removed mass to coordinate `i`.  The
result lies in the horn obtained by deleting face `i`: at least one of the other coordinates is
zero.  This gives an explicit continuous retraction of the simplex onto that horn.

The straight-line homotopy to this retraction fixes the horn pointwise.  In particular, on the
missing face it fixes the whole boundary.  This is the geometric reduction used to replace one
face of a normalized simplex boundary by its attaching map through all the other faces.
-/



namespace FiniteChains.TopologicalSingular

variable {d : ℕ}

/-- The least barycentric coordinate away from `i`. -/
def simplexHornMin (i : Fin (d + 2)) (z : stdSimplex ℝ (Fin (d + 2))) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j : Fin (d + 1) ↦ z.1 (i.succAbove j)

theorem simplexHornMin_nonneg (i : Fin (d + 2))
    (z : stdSimplex ℝ (Fin (d + 2))) : 0 ≤ simplexHornMin i z := by
  apply Finset.le_inf' Finset.univ_nonempty
  intro j hj
  exact z.2.1 _

theorem simplexHornMin_le (i : Fin (d + 2))
    (z : stdSimplex ℝ (Fin (d + 2))) (j : Fin (d + 1)) :
    simplexHornMin i z ≤ z.1 (i.succAbove j) :=
  Finset.inf'_le _ (Finset.mem_univ j)

theorem exists_simplexHornMin_eq i
    z :
    ∃ j : Fin (d + 1), simplexHornMin i z = z.1 (i.succAbove j) := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf'
    (s := (Finset.univ : Finset (Fin (d + 1)))) Finset.univ_nonempty
    (fun j ↦ z.1 (i.succAbove j))
  exact ⟨j, hj⟩

/-- The least coordinate away from the chosen face varies continuously. -/
theorem continuous_simplexHornMin (i : Fin (d + 2)) :
    Continuous (simplexHornMin i) :=
  Continuous.finset_inf'_apply Finset.univ_nonempty
    (fun j _ ↦ (continuous_apply (i.succAbove j)).comp continuous_subtype_val)

/-- Barycentric coordinates of the retraction onto the horn opposite face `i`. -/
def simplexHornRetractCoords (i : Fin (d + 2))
    (z : stdSimplex ℝ (Fin (d + 2))) : Fin (d + 2) → ℝ :=
  i.insertNth (z.1 i + (d + 1 : ℝ) * simplexHornMin i z)
    (fun j ↦ z.1 (i.succAbove j) - simplexHornMin i z)

@[simp]
theorem simplexHornRetractCoords_same (i : Fin (d + 2))
    (z : stdSimplex ℝ (Fin (d + 2))) :
    simplexHornRetractCoords i z i = z.1 i + (d + 1 : ℝ) * simplexHornMin i z := by
  simp [simplexHornRetractCoords]

@[simp]
theorem simplexHornRetractCoords_succAbove (i : Fin (d + 2))
    (z : stdSimplex ℝ (Fin (d + 2))) (j : Fin (d + 1)) :
    simplexHornRetractCoords i z (i.succAbove j) =
      z.1 (i.succAbove j) - simplexHornMin i z := by
  simp [simplexHornRetractCoords]

theorem simplexHornRetractCoords_nonneg (i : Fin (d + 2))
    (z : stdSimplex ℝ (Fin (d + 2))) (k : Fin (d + 2)) :
    0 ≤ simplexHornRetractCoords i z k := by
  refine Fin.succAboveCases i ?_ (fun j ↦ ?_) k
  · rw [simplexHornRetractCoords_same]
    have hd : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
    exact add_nonneg (z.2.1 i)
      (mul_nonneg hd (simplexHornMin_nonneg i z))
  · simp [simplexHornRetractCoords_succAbove, sub_nonneg.mpr, simplexHornMin_le]

theorem sum_simplexHornRetractCoords (i : Fin (d + 2))
    (z : stdSimplex ℝ (Fin (d + 2))) :
    ∑ k, simplexHornRetractCoords i z k = 1 := by
  rw [Fin.sum_univ_succAbove _ i]
  simp [simplexHornRetractCoords_same, simplexHornRetractCoords_succAbove,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hz := z.2.2
  rw [Fin.sum_univ_succAbove _ i] at hz
  simp_all

/-- The explicit retraction of a simplex onto the horn obtained by deleting face `i`. -/
def simplexHornRetract (i : Fin (d + 2)) :
    C(stdSimplex ℝ (Fin (d + 2)), stdSimplex ℝ (Fin (d + 2))) where
  toFun z := ⟨simplexHornRetractCoords i z,
    simplexHornRetractCoords_nonneg i z, sum_simplexHornRetractCoords i z⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    refine Fin.succAboveCases i ?_ (fun j ↦ ?_) k
    · simp only [simplexHornRetractCoords_same]
      apply Continuous.add
      · exact (continuous_apply i).comp continuous_subtype_val
      · exact continuous_const.mul (continuous_simplexHornMin i)
    · simp only [simplexHornRetractCoords_succAbove]
      exact ((continuous_apply (i.succAbove j)).comp continuous_subtype_val).sub
        (continuous_simplexHornMin i)

@[simp]
theorem simplexHornRetract_apply_coe (i : Fin (d + 2))
    (z : stdSimplex ℝ (Fin (d + 2))) (k : Fin (d + 2)) :
    (simplexHornRetract i z).1 k = simplexHornRetractCoords i z k :=
  rfl

/-- The horn opposite `i`, described as the points having a zero coordinate away from `i`. -/
def simplexHorn (i : Fin (d + 2)) : Set (stdSimplex ℝ (Fin (d + 2))) :=
  {z | ∃ j : Fin (d + 1), z.1 (i.succAbove j) = 0}

theorem simplexHornMin_eq_zero_of_mem (i : Fin (d + 2))
    {z : stdSimplex ℝ (Fin (d + 2))} (hz : z ∈ simplexHorn i) :
    simplexHornMin i z = 0 := by
  obtain ⟨j, hj⟩ := hz
  apply le_antisymm
  · grind [simplexHornMin_le]
  · exact simplexHornMin_nonneg i z

theorem simplexHornRetract_eq_self_of_mem (i : Fin (d + 2))
    {z : stdSimplex ℝ (Fin (d + 2))} (hz : z ∈ simplexHorn i) :
    simplexHornRetract i z = z := by
  apply Subtype.ext
  funext k
  refine Fin.succAboveCases i ?_ (fun j ↦ ?_) k
  · simp [simplexHornRetractCoords, simplexHornMin_eq_zero_of_mem i hz]
  · simp [simplexHornRetractCoords, simplexHornMin_eq_zero_of_mem i hz]

end FiniteChains.TopologicalSingular
end

section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license.
Adapted from Vilin97/homotopy-groups-lean, commit
c66523531ff172d7f41913d94e56921e790a1b47; isolated geometry for Lean 4.28.0.
-/






namespace FiniteChains.TopologicalSingular

variable {d : ℕ} {X : Type} [TopologicalSpace X]

/-- The closed region of the ambient simplex on which coordinate `j`, away from the missing
face `i`, realizes the least such coordinate. -/
def simplexHornFillRegion (i : Fin (d + 2)) (j : Fin (d + 1)) :
    Set (stdSimplex ℝ (Fin (d + 2))) :=
  {z | simplexHornMin i z = z.1 (i.succAbove j)}

theorem isClosed_simplexHornFillRegion (i : Fin (d + 2)) (j : Fin (d + 1)) :
    IsClosed (simplexHornFillRegion i j) := by
  apply isClosed_eq
  · exact continuous_simplexHornMin i
  · exact (continuous_apply (i.succAbove j)).comp continuous_subtype_val

/-- The minimum regions cover the entire ambient simplex. -/
theorem exists_mem_simplexHornFillRegion i
    z :
    ∃ j : Fin (d + 1), z ∈ simplexHornFillRegion i j :=
  exists_simplexHornMin_eq i z

/-- On fill region `j`, the horn retraction lands on face `i.succAbove j`. -/
theorem simplexHornRetract_coord_eq_zero_of_mem_fillRegion
    (i : Fin (d + 2)) (j : Fin (d + 1))
    (z : stdSimplex ℝ (Fin (d + 2))) (hz : z ∈ simplexHornFillRegion i j) :
    (simplexHornRetract i z).1 (i.succAbove j) = 0 := by
  rw [simplexHornRetract_apply_coe, simplexHornRetractCoords_succAbove]
  exact sub_eq_zero.mpr hz.symm

/-- Coordinates on the remaining face obtained after applying the horn retraction. -/
def simplexHornFillFaceMap (i : Fin (d + 2)) (j : Fin (d + 1)) :
    C({z // z ∈ simplexHornFillRegion i j}, stdSimplex ℝ (Fin (d + 1))) where
  toFun z := dropMap (i.succAbove j)
    (simplexHornRetract_coord_eq_zero_of_mem_fillRegion i j z.1 z.2)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    exact ((continuous_apply ((i.succAbove j).succAbove k)).comp continuous_subtype_val).comp
      ((simplexHornRetract i).continuous.comp continuous_subtype_val)

/-- The local face coordinates reconstruct the horn retraction. -/
theorem faceMap_simplexHornFillFaceMap (i : Fin (d + 2)) (j : Fin (d + 1))
    (z : {z // z ∈ simplexHornFillRegion i j}) :
    faceMap (i.succAbove j) (simplexHornFillFaceMap i j z) = simplexHornRetract i z.1 :=
  faceMap_dropMap (i.succAbove j)
    (simplexHornRetract_coord_eq_zero_of_mem_fillRegion i j z.1 z.2)

/-- A canonical index of a minimum region containing an ambient simplex point. -/
def simplexHornFillIdx (i : Fin (d + 2))
    (z : stdSimplex ℝ (Fin (d + 2))) : Fin (d + 1) :=
  (exists_mem_simplexHornFillRegion i z).choose


/-- The pointwise horn filler obtained by selecting a minimum-coordinate face. -/
def simplexHornFillFun (i : Fin (d + 2))
    (g : Fin (d + 1) → C(stdSimplex ℝ (Fin (d + 1)), X))
    (z : stdSimplex ℝ (Fin (d + 2))) : X :=
  g (simplexHornFillIdx i z)
    (simplexHornFillFaceMap i (simplexHornFillIdx i z)
      ⟨z, (fun i z => (exists_mem_simplexHornFillRegion i z).choose_spec) i z⟩)

/-- Compatibility of maps prescribed on all faces other than `i`. -/
def SimplexHornFaceCompatible (i : Fin (d + 2))
    (g : Fin (d + 1) → C(stdSimplex ℝ (Fin (d + 1)), X)) : Prop :=
  ∀ (j k : Fin (d + 1)) (y z : stdSimplex ℝ (Fin (d + 1))),
    faceMap (i.succAbove j) y = faceMap (i.succAbove k) z → g j y = g k z

/-- The selected-index definition of the filler agrees with any minimum region containing the
point. -/
theorem simplexHornFillFun_eq i
    (g : Fin (d + 1) → C(stdSimplex ℝ (Fin (d + 1)), X))
    (hg : SimplexHornFaceCompatible i g) z
    j (hj : z ∈ simplexHornFillRegion i j) :
    simplexHornFillFun i g z = g j (simplexHornFillFaceMap i j ⟨z, hj⟩) := by
  apply hg
  rw [faceMap_simplexHornFillFaceMap, faceMap_simplexHornFillFaceMap]

/-- Compatible maps on the faces of a topological horn extend continuously over the full
simplex. -/
def simplexHornFiller (i : Fin (d + 2))
    (g : Fin (d + 1) → C(stdSimplex ℝ (Fin (d + 1)), X))
    (hg : SimplexHornFaceCompatible i g) :
    C(stdSimplex ℝ (Fin (d + 2)), X) where
  toFun := simplexHornFillFun i g
  continuous_toFun := by
    let S : Fin (d + 1) → Set (stdSimplex ℝ (Fin (d + 2))) :=
      fun j ↦ simplexHornFillRegion i j
    refine (locallyFinite_of_finite S).continuous ?_ (fun j ↦ ?_) (fun j ↦ ?_)
    · refine Set.eq_univ_of_forall fun z ↦ ?_
      obtain ⟨j, hj⟩ := exists_mem_simplexHornFillRegion i z
      exact Set.mem_iUnion.2 ⟨j, hj⟩
    · exact isClosed_simplexHornFillRegion i j
    · rw [continuousOn_iff_continuous_restrict]
      have heq : (S j).domRestrict (simplexHornFillFun i g) =
          fun z : S j ↦ g j (simplexHornFillFaceMap i j z) := by
        funext z
        exact simplexHornFillFun_eq i g hg z.1 j z.2
      rw [heq]
      exact (g j).continuous.comp (simplexHornFillFaceMap i j).continuous

/-- On every prescribed face, the topological horn filler recovers the given map. -/
theorem simplexHornFiller_face i
    (g : Fin (d + 1) → C(stdSimplex ℝ (Fin (d + 1)), X))
    hg j
    y :
    simplexHornFiller i g hg (faceMap (i.succAbove j) y) = g j y := by
  have hmem : faceMap (i.succAbove j) y ∈ simplexHorn i :=
    ⟨j, faceMap_coe_same (i.succAbove j) y⟩
  have hregion : faceMap (i.succAbove j) y ∈ simplexHornFillRegion i j := by
    change simplexHornMin i (faceMap (i.succAbove j) y) =
      (faceMap (i.succAbove j) y).1 (i.succAbove j)
    rw [simplexHornMin_eq_zero_of_mem i hmem, faceMap_coe_same]
  rw [show simplexHornFiller i g hg (faceMap (i.succAbove j) y) =
      simplexHornFillFun i g (faceMap (i.succAbove j) y) from rfl,
    simplexHornFillFun_eq i g hg _ j hregion]
  apply congrArg (g j)
  apply faceMap_injective (i.succAbove j)
  rw [faceMap_simplexHornFillFaceMap,
    simplexHornRetract_eq_self_of_mem i hmem]


end FiniteChains.TopologicalSingular
end

namespace FiniteChains.SingularPrism
section
variable {V : Type*} [AddCommGroup V]
def altSum {n} (f : Fin n → V) : V := ∑ i, (-1 : ℤ) ^ i.val • f i

theorem altSum_sub {n} (f g : Fin n → V) :
    altSum (fun i => f i - g i) = altSum f - altSum g := by
  simp [altSum, smul_sub, Finset.sum_sub_distrib]

theorem altSum_succ {n} (f : Fin (n + 1) → V) :
    altSum f = f 0 - altSum (fun i => f i.succ) := by
  rw [altSum, Fin.sum_univ_succ]
  simp [pow_zero, one_smul, Fin.val_succ, pow_succ, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg, altSum]

theorem altSum_comm {m n} (f : Fin m → Fin n → V) :
    altSum (fun i => altSum (f i)) = altSum (fun j => altSum (fun i => f i j)) := by
  simp [altSum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  congr 1
  funext j
  congr 1
  funext i
  rw [mul_comm]

def side {n} (A : Fin (n + 1) → Fin (n + 2) → V) (i : Fin n) (j : Fin (n + 1)) : V :=
  if j ≤ i.castSucc then A i.succ j.castSucc else A i.castSucc j.succ

theorem side_zero_zero {n} (A : Fin (n + 2) → Fin (n + 3) → V) :
    side A 0 0 = A 1 0 := by simp [side]

theorem side_zero_succ {n} (A : Fin (n + 2) → Fin (n + 3) → V) (j : Fin (n + 1)) :
    side A 0 j.succ = A 0 j.succ.succ := rfl

theorem side_succ_zero {n} (A : Fin (n + 2) → Fin (n + 3) → V) (i : Fin n) :
    side A i.succ 0 = A i.succ.succ 0 := by simp [side]

theorem side_succ_succ {n} (A : Fin (n + 2) → Fin (n + 3) → V)
    i j :
    side A i.succ j.succ = side (fun i j => A i.succ j.succ) i j := by simp [side, Fin.le_def, Fin.val_succ]

theorem prism_cancellation n (A : Fin (n + 1) → Fin (n + 2) → V)
    (hd : ∀ i : Fin n, A i.castSucc i.succ.castSucc = A i.succ i.succ.castSucc) :
    altSum (fun i => altSum (A i)) + altSum (fun i => altSum (side A i)) =
      A 0 0 - A (Fin.last n) (Fin.last (n + 1)) := by
  induction n with
  | zero => simp [altSum, Fin.sum_univ_two, sub_eq_add_neg]
  | succ n ih =>
    let D : Fin (n + 1) → Fin (n + 2) → V := fun i j => A i.succ j.succ
    have hA : altSum (fun i => altSum (A i)) = A 0 0 - A 0 1 +
        altSum (fun j : Fin (n + 1) => A 0 j.succ.succ) -
        altSum (fun i : Fin (n + 1) => A i.succ 0) + altSum (fun i => altSum (D i)) := by
      rw [altSum_succ, altSum_succ (A 0), altSum_succ]
      simp_rw [altSum_succ (A _)]; rw [altSum_sub]; simp [Fin.succ_zero_eq_one, D]; abel
    have hB : altSum (fun i => altSum (side A i)) =
        altSum (fun i : Fin (n + 1) => A i.succ 0) -
        altSum (fun j : Fin (n + 1) => A 0 j.succ.succ) + altSum (fun i => altSum (side D i)) := by
      rw [altSum_succ, altSum_succ (side A 0), side_zero_zero]
      simp_rw [side_zero_succ, altSum_succ (side A (Fin.succ _)), side_succ_zero, side_succ_succ]
      rw [altSum_sub, altSum_succ (fun i : Fin (n + 1) => A i.succ 0)]
      simp [Fin.succ_zero_eq_one, D]; abel
    have hi := ih D fun i => hd i.succ
    rw [hA, hB, show A 0 1 = A 1 1 from hd 0]
    have : altSum (fun i => altSum (D i)) + altSum (fun i => altSum (side D i)) =
        A 1 1 - A (Fin.last (n + 1)) (Fin.last (n + 2)) := hi
    abel_nf at this ⊢; grind
end

section
def cut (i : ℕ) {m} (j : Fin m) : Fin 2 := if j.val ≤ i then 0 else 1

theorem cut_left {n} (i : Fin (n + 1)) j (h : j ≤ i.castSucc) :
    cut i.succ.val ∘ j.castSucc.succAbove = (cut i.val : Fin (n + 2) → Fin 2) := by
  funext k
  have hh := h
  simp only [Function.comp_apply, cut, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
    Fin.val_succ]
  grind

theorem cut_right {n} (i : Fin (n + 1)) j (h : i.castSucc < j) :
    cut i.castSucc.val ∘ j.succ.succAbove = (cut i.val : Fin (n + 2) → Fin 2) := by
  funext k
  have hh := h
  have hv : (j.succ.succAbove k).val = if k.val < j.val + 1 then k.val else k.val + 1 := by
    by_cases hk : k.val < j.val + 1
    · simp_all [Fin.succAbove_of_castSucc_lt]
    · simp_all [Fin.succAbove_of_le_castSucc, if_neg]
  have he : (j.succ.succAbove k).val ≤ i.val ↔ k.val ≤ i.val := by grind
  simp_all [Function.comp_apply, cut, Fin.val_castSucc]

theorem cut_middle {n} (i : Fin n) :
    cut i.succ.val ∘ i.succ.castSucc.succAbove =
      (cut i.castSucc.val ∘ i.succ.castSucc.succAbove : Fin (n + 1) → Fin 2) := by
  funext k
  simp only [Function.comp_apply, cut, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
    Fin.val_succ]
  grind

theorem cut_first n :
    cut 0 ∘ (0 : Fin (n + 2)).succAbove = (fun _ => (1 : Fin 2)) := rfl

theorem cut_last n :
    cut n ∘ (Fin.last (n + 1)).succAbove = (fun _ => (0 : Fin 2)) := by
  funext k
  simp
  exact if_pos (Nat.le_of_lt_succ k.isLt)

theorem base_left {n} (i : Fin (n + 1)) j (h : j ≤ i.castSucc) :
    i.succ.predAbove ∘ j.castSucc.succAbove = j.succAbove ∘ i.predAbove := by
  funext k
  exact congrArg (fun f => f k)
    (SimplexCategory.δ_comp_σ_of_le h)

theorem base_right {n} (i : Fin (n + 1)) j (h : i.castSucc < j) :
    i.castSucc.predAbove ∘ j.succ.succAbove = j.succAbove ∘ i.predAbove := by
  funext k
  exact congrArg (fun f => f k)
    (SimplexCategory.δ_comp_σ_of_gt h)

theorem base_same {n} (i : Fin (n + 1)) :
    i.predAbove ∘ i.castSucc.succAbove = id := by aesop

theorem base_next {n} (i : Fin (n + 1)) :
    i.predAbove ∘ i.succ.succAbove = id := by
  funext k
  exact congrArg (fun f => f k)
    (SimplexCategory.δ_comp_σ_succ (i := i))
end

section
open Topology TopologicalSingular
theorem stdMap_const {m n : ℕ} (b : Fin n) (z : stdSimplex ℝ (Fin m)) :
    stdSimplex.map (fun _ => b) z = stdSimplex.vertex b := by
  apply Subtype.ext
  funext j
  simp [stdSimplex.map, FunOnFinite.linearMap_apply_apply]
  by_cases h : b = j
  · simp_all
  · simp [h]

def prismMap {n} (i : Fin (n + 1)) : C(Domain (n + 1), unitInterval × Domain n) :=
  ⟨fun z => (stdSimplexHomeomorphUnitInterval (stdSimplex.map (cut i.val) z),
      stdSimplex.map i.predAbove z),
    (stdSimplexHomeomorphUnitInterval.continuous.comp (stdSimplex.continuous_map _)).prodMk
      (stdSimplex.continuous_map _)⟩

theorem prismMap_left {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2)) (h : j ≤ i.castSucc)
    (z : Domain (n + 1)) :
    prismMap i.succ (stdSimplex.map j.castSucc.succAbove z) =
      ((prismMap i z).1, stdSimplex.map j.succAbove (prismMap i z).2) := by grind [prismMap, ContinuousMap.coe_mk, stdSimplex.map_comp_apply, cut_left, base_left]

theorem prismMap_right {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2)) (h : i.castSucc < j)
    (z : Domain (n + 1)) :
    prismMap i.castSucc (stdSimplex.map j.succ.succAbove z) =
      ((prismMap i z).1, stdSimplex.map j.succAbove (prismMap i z).2) := by grind [prismMap, ContinuousMap.coe_mk, stdSimplex.map_comp_apply, cut_right, base_right]

theorem prismMap_middle {n} (i : Fin n) z :
    prismMap i.castSucc (stdSimplex.map i.succ.castSucc.succAbove z) =
      prismMap i.succ (stdSimplex.map i.succ.castSucc.succAbove z) := by
  apply Prod.ext
  · grind [prismMap, ContinuousMap.coe_mk, stdSimplex.map_comp_apply, cut_middle]
  · change stdSimplex.map i.castSucc.predAbove (stdSimplex.map i.succ.castSucc.succAbove z) =
      stdSimplex.map i.succ.predAbove (stdSimplex.map i.succ.castSucc.succAbove z)
    rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
    erw [base_next, base_same]

theorem prismMap_first (n : ℕ) (z : Domain n) :
    prismMap (0 : Fin (n + 1)) (stdSimplex.map (0 : Fin (n + 2)).succAbove z) = (1, z) := by
  apply Prod.ext
  · change stdSimplexHomeomorphUnitInterval
      (stdSimplex.map (cut 0) (stdSimplex.map (0 : Fin (n + 2)).succAbove z)) = 1
    rw [stdSimplex.map_comp_apply, cut_first, stdMap_const]
    exact stdSimplexHomeomorphUnitInterval_one
  · change stdSimplex.map (0 : Fin (n + 1)).predAbove
      (stdSimplex.map (0 : Fin (n + 2)).succAbove z) = z
    rw [stdSimplex.map_comp_apply]
    erw [base_same, stdSimplex.map_id_apply]

theorem prismMap_last (n : ℕ) (z : Domain n) :
    prismMap (Fin.last n) (stdSimplex.map (Fin.last (n + 1)).succAbove z) = (0, z) := by
  apply Prod.ext
  · change stdSimplexHomeomorphUnitInterval
      (stdSimplex.map (cut n) (stdSimplex.map (Fin.last (n + 1)).succAbove z)) = 0
    rw [stdSimplex.map_comp_apply, cut_last, stdMap_const]
    exact stdSimplexHomeomorphUnitInterval_zero
  · change stdSimplex.map (Fin.last n).predAbove
      (stdSimplex.map (Fin.last (n + 1)).succAbove z) = z
    rw [stdSimplex.map_comp_apply]
    erw [base_next, stdSimplex.map_id_apply]

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
variable {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g)

def simplex {n : ℕ} (σ : Simplex X n) (i : Fin (n + 1)) : Simplex Y (n + 1) :=
  H.toContinuousMap.comp ⟨fun z => ((prismMap i z).1, σ (prismMap i z).2),
    (prismMap i).continuous.fst.prodMk (σ.continuous.comp (prismMap i).continuous.snd)⟩

theorem simplex_left {n : ℕ} (σ : Simplex X (n + 1)) (i : Fin (n + 1)) (j : Fin (n + 2))
    (h : j ≤ i.castSucc) :
    face j.castSucc (simplex H σ i.succ) = simplex H (face j σ) i := by
  apply ContinuousMap.ext
  intro z
  change H ((prismMap i.succ (stdSimplex.map j.castSucc.succAbove z)).1,
      σ (prismMap i.succ (stdSimplex.map j.castSucc.succAbove z)).2) = _
  rw [prismMap_left i j h]
  rfl

theorem simplex_right {n : ℕ} (σ : Simplex X (n + 1)) (i : Fin (n + 1)) (j : Fin (n + 2))
    (h : i.castSucc < j) :
    face j.succ (simplex H σ i.castSucc) = simplex H (face j σ) i := by
  apply ContinuousMap.ext
  intro z
  change H ((prismMap i.castSucc (stdSimplex.map j.succ.succAbove z)).1,
      σ (prismMap i.castSucc (stdSimplex.map j.succ.succAbove z)).2) = _
  rw [prismMap_right i j h]
  rfl

theorem simplex_middle {n} (σ : Simplex X n) (i : Fin n) :
    face i.succ.castSucc (simplex H σ i.castSucc) = face i.succ.castSucc (simplex H σ i.succ) := by
  apply ContinuousMap.ext
  intro z
  change H ((prismMap i.castSucc (stdSimplex.map i.succ.castSucc.succAbove z)).1,
      σ (prismMap i.castSucc (stdSimplex.map i.succ.castSucc.succAbove z)).2) = _
  rw [prismMap_middle]
  rfl

theorem simplex_first n (σ : Simplex X n) :
    face 0 (simplex H σ 0) = simplexMap g n σ := by
  apply ContinuousMap.ext
  intro z
  change H ((prismMap (0 : Fin (n + 1)) (stdSimplex.map (0 : Fin (n + 2)).succAbove z)).1,
      σ (prismMap (0 : Fin (n + 1)) (stdSimplex.map (0 : Fin (n + 2)).succAbove z)).2) = _
  rw [prismMap_first]
  exact H.apply_one _

theorem simplex_last n (σ : Simplex X n) :
    face (Fin.last (n + 1)) (simplex H σ (Fin.last n)) = simplexMap f n σ := by
  apply ContinuousMap.ext
  intro z
  change H ((prismMap (Fin.last n) (stdSimplex.map (Fin.last (n + 1)).succAbove z)).1,
      σ (prismMap (Fin.last n) (stdSimplex.map (Fin.last (n + 1)).succAbove z)).2) = _
  rw [prismMap_last]
  exact H.apply_zero _
end

section
open Topology TopologicalSingular
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
variable {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g)
def prism (n : ℕ) : Chain X n →ₗ[ℤ] Chain Y (n + 1) :=
  ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • Finsupp.lmapDomain ℤ ℤ (fun σ => simplex H σ i)

theorem prism_single n (σ : Simplex X n) r :
    prism H n (Finsupp.single σ r) = altSum (fun i => Finsupp.single (simplex H σ i) r) := by
  simp [prism, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, altSum]

theorem boundary_prism_single n (σ : Simplex X n) r :
    boundary n (prism H n (Finsupp.single σ r)) =
      altSum (fun i => altSum (fun j => Finsupp.single (face j (simplex H σ i)) r)) := by
  simp only [prism_single, altSum, map_sum, map_zsmul, boundary_single]

theorem prism_boundary_single n (σ : Simplex X (n + 1)) r :
    prism H n (boundary n (Finsupp.single σ r)) =
      altSum (fun j => altSum (fun i => Finsupp.single (simplex H (face j σ) i) r)) := by
  simp only [boundary_single, map_sum, map_zsmul, prism_single, altSum]

theorem prism_identity_zero_single (σ : Simplex X 0) r :
    boundary 0 (prism H 0 (Finsupp.single σ r)) =
      TopologicalSingular.map g 0 (Finsupp.single σ r) - TopologicalSingular.map f 0 (Finsupp.single σ r) := by
  let A := fun i j => Finsupp.single (face j (simplex H σ i)) r
  have hh := prism_cancellation 0 A (fun i => Fin.elim0 i)
  have hz : altSum (fun i : Fin 0 => altSum (side A i)) = 0 := by simp [altSum]
  rw [hz, add_zero] at hh
  rw [boundary_prism_single, TopologicalSingular.map_single, TopologicalSingular.map_single]
  simpa only [A, simplex_first, simplex_last] using hh

theorem prism_identity_succ_single n (σ : Simplex X (n + 1)) r :
    boundary (n + 1) (prism H (n + 1) (Finsupp.single σ r)) +
      prism H n (boundary n (Finsupp.single σ r)) =
      TopologicalSingular.map g (n + 1) (Finsupp.single σ r) -
        TopologicalSingular.map f (n + 1) (Finsupp.single σ r) := by
  let A :=
    fun i j => Finsupp.single (face j (simplex H σ i)) r
  have hd : ∀ i : Fin (n + 1), A i.castSucc i.succ.castSucc = A i.succ i.succ.castSucc := by
    intro i
    exact congrArg (fun τ => Finsupp.single τ r) (simplex_middle H σ i)
  have hh := prism_cancellation (n + 1) A hd
  have hs : side A = fun i j => Finsupp.single (simplex H (face j σ) i) r := by
    funext i j
    unfold side
    split_ifs with hij
    · exact congrArg (fun τ => Finsupp.single τ r) (simplex_left H σ i j hij)
    · exact congrArg (fun τ => Finsupp.single τ r) (simplex_right H σ i j (lt_of_not_ge hij))
  rw [hs, altSum_comm (fun i j => Finsupp.single (simplex H (face j σ) i) r)] at hh
  rw [boundary_prism_single, prism_boundary_single, TopologicalSingular.map_single, TopologicalSingular.map_single]
  simpa [A, simplex_first, simplex_last] using hh

theorem prism_identity_zero (c : Chain X 0) :
    boundary 0 (prism H 0 c) = TopologicalSingular.map g 0 c - TopologicalSingular.map f 0 c := by
  have he : (boundary 0).comp (prism H 0) = TopologicalSingular.map g 0 - TopologicalSingular.map f 0 := by
    apply Finsupp.lhom_ext
    exact prism_identity_zero_single H
  exact DFunLike.congr_fun he c

theorem prism_identity_succ n c :
    boundary (n + 1) (prism H (n + 1) c) + prism H n (boundary n c) =
      TopologicalSingular.map g (n + 1) c - TopologicalSingular.map f (n + 1) c := by
  have he : (boundary (n + 1)).comp (prism H (n + 1)) + (prism H n).comp (boundary n) =
      TopologicalSingular.map g (n + 1) - TopologicalSingular.map f (n + 1) := by
    apply Finsupp.lhom_ext
    exact prism_identity_succ_single H n
  exact DFunLike.congr_fun he c

include H in
theorem homotopic_maps_difference_bounds n c (hc : boundary n c = 0) :
    TopologicalSingular.map g (n + 1) c - TopologicalSingular.map f (n + 1) c ∈
      LinearMap.range (boundary (n + 1)) := by
  refine ⟨prism H (n + 1) c, ?_⟩
  simpa [hc, map_zero, add_zero] using prism_identity_succ H n c
end

section
open TopologicalSingular
open scoped unitInterval
variable {A : Type u} {B : Type v} {X : Type w}
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
  {f g : C(A, X)} {f' g' : C(B, X)}
theorem prism_single_congr (H : f.Homotopy g) (K : f'.Homotopy g')
    {n : ℕ} (tau : Simplex A n) (eta : Simplex B n)
    (h : ∀ (t : I) (z : Domain n), H (t, tau z) = K (t, eta z)) (r : ℤ) :
    prism H n (Finsupp.single tau r) = prism K n (Finsupp.single eta r) := by
  have he (i : Fin (n + 1)) : simplex H tau i = simplex K eta i := by
    apply ContinuousMap.ext
    intro z
    exact h (prismMap i z).1 (prismMap i z).2
  simp_all [prism_single]
end

end FiniteChains.SingularPrism

namespace FiniteChains.TopologicalSingular
section
open scoped unitInterval
variable {X : Type u} [TopologicalSpace X]
def simplexHomotopyPrism {n : ℕ} {f g : Simplex X n} (H : f.Homotopy g) :
    Chain X (n + 1) :=
  SingularPrism.prism H n (Finsupp.single (ContinuousMap.id (Domain n)) 1)

def homotopyFamilyPrism (n : ℕ) (g : Simplex X n → Simplex X n)
    (H : ∀ tau : Simplex X n, tau.Homotopy (g tau)) : Chain X n →ₗ[ℤ] Chain X (n + 1) :=
  Finsupp.linearCombination ℤ (fun tau => simplexHomotopyPrism (H tau))

theorem homotopyFamilyPrism_single n (g : Simplex X n → Simplex X n)
    (H : ∀ tau, tau.Homotopy (g tau)) tau r :
    homotopyFamilyPrism n g H (Finsupp.single tau r) = r • simplexHomotopyPrism (H tau) :=
  Finsupp.linearCombination_single ℤ r tau

def simplexFamilyMap (n : ℕ) (g : Simplex X n → Simplex X n) :
    Chain X n →ₗ[ℤ] Chain X n := Finsupp.lmapDomain ℤ ℤ g

theorem simplexFamilyMap_single n (g : Simplex X n → Simplex X n)
    tau r : simplexFamilyMap n g (Finsupp.single tau r) =
      Finsupp.single (g tau) r := Finsupp.mapDomain_single

variable (n : ℕ) (lo : Simplex X n → Simplex X n)
  (hi : Simplex X (n + 1) → Simplex X (n + 1))
  (L : ∀ tau : Simplex X n, tau.Homotopy (lo tau))
  (H : ∀ tau : Simplex X (n + 1), tau.Homotopy (hi tau))
  (compat : ∀ (tau : Simplex X (n + 1)) (i : Fin (n + 2)) (t : I) (z : Domain n),
    H tau (t, stdSimplex.map (SimplexCategory.δ i) z) = L (face i tau) (t, z))

include compat

theorem coherentPrism_boundary_single (tau : Simplex X (n + 1)) :
    SingularPrism.prism (H tau) n
      (boundary n (Finsupp.single (ContinuousMap.id (Domain (n + 1))) 1)) =
        homotopyFamilyPrism n lo L (boundary n (Finsupp.single tau 1)) := by
  simp only [boundary_single, map_sum, map_zsmul, homotopyFamilyPrism_single, one_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun c => (-1 : ℤ) ^ i.val • c)
  exact SingularPrism.prism_single_congr (H tau) (L (face i tau))
    (face i (ContinuousMap.id (Domain (n + 1)))) (ContinuousMap.id (Domain n))
    (compat tau i) 1

theorem coherentPrism_identity_single tau :
    boundary (n + 1) (simplexHomotopyPrism (H tau)) +
      homotopyFamilyPrism n lo L (boundary n (Finsupp.single tau 1)) =
        Finsupp.single (hi tau) 1 - Finsupp.single tau 1 := by
  have he := SingularPrism.prism_identity_succ_single (H tau) n
    (ContinuousMap.id (Domain (n + 1))) 1
  rw [coherentPrism_boundary_single n lo hi L H compat] at he
  simpa [simplexHomotopyPrism, map_single, simplexMap, ContinuousMap.comp_id] using he

/-- The prism formula remains valid when each singular simplex has its own
homotopy, provided those homotopies agree on every face. -/
theorem coherentPrism_identity c :
    boundary (n + 1) (homotopyFamilyPrism (n + 1) hi H c) +
      homotopyFamilyPrism n lo L (boundary n c) = simplexFamilyMap (n + 1) hi c - c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp
    linear_combination (norm := abel) ha + hb
  | single tau r =>
    have hr : Finsupp.single tau r = r • Finsupp.single tau 1 := by simp
    rw [hr]
    simpa only [map_smul, homotopyFamilyPrism_single, one_smul, simplexFamilyMap_single,
      smul_add, smul_sub] using
      congrArg (fun b => r • b) (coherentPrism_identity_single n lo hi L H compat tau)

theorem coherentPrism_cycle_difference_bounds c (hc : boundary n c = 0) :
    simplexFamilyMap (n + 1) hi c - c ∈ LinearMap.range (boundary (n + 1)) := by
  refine ⟨homotopyFamilyPrism (n + 1) hi H c, ?_⟩
  simpa [hc, map_zero, add_zero] using coherentPrism_identity n lo hi L H compat c

theorem coherentPrism_preserves_cycles c (hc : boundary n c = 0) :
    boundary n (simplexFamilyMap (n + 1) hi c) = 0 := by
  obtain ⟨b, hb⟩ := coherentPrism_cycle_difference_bounds n lo hi L H compat c hc
  have he := boundary_boundary n b
  simp_all
end

section
open scoped unitInterval Topology
variable {X : Type u} [TopologicalSpace X] {n : ℕ}
variable (lo : Simplex X n → Simplex X n)
  (hi : Simplex X (n + 1) → Simplex X (n + 1))
  (L : ∀ tau : Simplex X n, tau.Homotopy (lo tau))
  (H : ∀ tau : Simplex X (n + 1), tau.Homotopy (hi tau))
  (compat : ∀ (tau : Simplex X (n + 1)) (i : Fin (n + 2)) (t : I) (z : Domain n),
    H tau (t, stdSimplex.map (SimplexCategory.δ i) z) = L (face i tau) (t, z))
include compat

/-- Facewise homotopies that agree with one fixed lower-dimensional family
agree on all intersections, including higher-codimension intersections. -/
theorem compatibleFaceHomotopies_coherent tau
    i j t z w
    (h : stdSimplex.map (SimplexCategory.δ i) z = stdSimplex.map (SimplexCategory.δ j) w) :
    H (face i tau) (t, z) = H (face j tau) (t, w) := by
  by_cases hij : i = j
  · subst j
    rw [simplex_face_injective i h]
  · obtain ⟨k, l, q, hz, hw, he⟩ := simplex_face_intersection_factor i j hij z w h
    have hf : face k (face i tau) = face l (face j tau) := by
      apply ContinuousMap.ext
      intro a
      simp [face_apply, he a]
    rw [hz, hw, compat, compat, hf]

/-- A coherent family through dimension `n+1` extends over every simplex of
dimension `n+2`, while preserving the chosen homotopies on its faces exactly. -/
theorem compatibleSimplexHomotopyExtension_exists tau :
    ∃ g : Simplex X (n + 2), ∃ F : tau.Homotopy g,
      ∀ (i : Fin (n + 3)) (t : I) (z : Domain (n + 1)),
        F (t, stdSimplex.map (SimplexCategory.δ i) z) = H (face i tau) (t, z) :=
  simplex_face_homotopy_extension tau (fun i => (H (face i tau)).toContinuousMap)
    (compatibleFaceHomotopies_coherent lo hi L H compat tau)
    (fun i z => (H (face i tau)).apply_zero z)
end

section
open Topology SingularPrism
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
def constantCone (y : Y) n : Chain X n →ₗ[ℤ] Chain Y (n + 1) :=
  Finsupp.lmapDomain ℤ ℤ (fun _ => ContinuousMap.const (Domain (n + 1)) y)

theorem constantCone_single (y : Y) (n : ℕ) (σ : Simplex X n) (r : ℤ) :
    constantCone y n (Finsupp.single σ r) = Finsupp.single (ContinuousMap.const (Domain (n + 1)) y) r :=
  Finsupp.mapDomain_single

theorem face_constant {n : ℕ} (y : Y) (i : Fin (n + 2)) :
    face i (ContinuousMap.const (Domain (n + 1)) y) = ContinuousMap.const (Domain n) y := rfl

theorem constantCone_identity_single (y : Y) (n : ℕ) (σ : Simplex X (n + 1)) (r : ℤ) :
    boundary (n + 1) (constantCone y (n + 1) (Finsupp.single σ r)) +
      constantCone y n (boundary n (Finsupp.single σ r)) =
        map (ContinuousMap.const X y) (n + 1) (Finsupp.single σ r) := by
  simp only [constantCone_single, boundary_single, face_constant, map_sum, map_zsmul, map_single]
  change altSum (fun _ => Finsupp.single (ContinuousMap.const (Domain (n + 1)) y) r) +
    altSum (fun _ => Finsupp.single (ContinuousMap.const (Domain (n + 1)) y) r) =
      Finsupp.single (ContinuousMap.const (Domain (n + 1)) y) r
  rw [altSum_succ]
  simp_all

theorem constantCone_identity (y : Y) (n : ℕ) (c : Chain X (n + 1)) :
    boundary (n + 1) (constantCone y (n + 1) c) + constantCone y n (boundary n c) =
      map (ContinuousMap.const X y) (n + 1) c := by
  have he : (boundary (n + 1)).comp (constantCone y (n + 1)) +
      (constantCone y n).comp (boundary n) = map (ContinuousMap.const X y) (n + 1) := by
    apply Finsupp.lhom_ext
    exact constantCone_identity_single y n
  exact DFunLike.congr_fun he c

theorem constantMap_cycle_bounds (y : Y) (n : ℕ) (c : Chain X (n + 1)) (hc : boundary n c = 0) :
    map (ContinuousMap.const X y) (n + 1) c ∈ LinearMap.range (boundary (n + 1)) := by
  refine ⟨constantCone y (n + 1) c, ?_⟩
  simpa [hc, map_zero, add_zero] using constantCone_identity y n c

theorem nullhomotopic_cycle_bounds (f : C(X, Y)) (hf : f.Nullhomotopic)
    (n : ℕ) (c : Chain X (n + 1)) (hc : boundary n c = 0) :
    map f (n + 1) c ∈ LinearMap.range (boundary (n + 1)) := by
  obtain ⟨y, ⟨H⟩⟩ := hf
  have h₁ := homotopic_maps_difference_bounds H n c hc
  have h₂ := constantMap_cycle_bounds y n c hc
  have hm := (LinearMap.range (boundary (X := Y) (n + 1))).sub_mem h₂ h₁
  simp_all

theorem contractible_ker_boundary_eq_range [ContractibleSpace X] (n : ℕ) :
    LinearMap.ker (boundary (X := X) n) = LinearMap.range (boundary (n + 1)) := by
  apply le_antisymm
  · intro c hc
    simpa [map_id, LinearMap.id_apply] using nullhomotopic_cycle_bounds (ContinuousMap.id X) (id_nullhomotopic X) n c hc
  · rintro c ⟨b, rfl⟩
    exact boundary_boundary n b

theorem contractible_cycle_bounds [ContractibleSpace X] n c
    (hc : boundary n c = 0) : ∃ b : Chain X (n + 2), boundary (n + 1) b = c := by
  have hm : c ∈ LinearMap.ker (boundary (X := X) n) := hc
  rw [contractible_ker_boundary_eq_range] at hm
  exact hm
end

section
open CategoryTheory AlgebraicTopology
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
def simplicesMap (f : C(X, Y)) : simplices X ⟶ simplices Y where
  app n := TypeCat.ofHom (simplexMap f n.unop.len)
  naturality _ _ _ := rfl

def chainMap (f : C(X, Y)) : complex X ⟶ complex Y :=
  AlternatingFaceMapComplex.map (Functor.whiskerRight (simplicesMap f) freeZ)

theorem chainMap_f (f : C(X, Y)) (n : ℕ) :
    (chainMap f).f n = ModuleCat.ofHom (map f n) := rfl

theorem chainMap_id : chainMap (ContinuousMap.id X) = 𝟙 (complex X) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  exact map_id n

theorem chainMap_comp (f : C(X, Y)) (g : C(Y, Z)) :
    chainMap (g.comp f) = chainMap f ≫ chainMap g := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  exact map_comp f g n

def prismComponent {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g)
    (i j : ℕ) : (complex X).X i ⟶ (complex Y).X j :=
  if h : j = i + 1 then h ▸ ModuleCat.ofHom (SingularPrism.prism H i) else 0

theorem prismComponent_succ {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g) (i : ℕ) :
    prismComponent H i (i + 1) = ModuleCat.ofHom (SingularPrism.prism H i) := by
  simp [prismComponent]

def chainHomotopy {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g) :
    _root_.Homotopy (chainMap g) (chainMap f) where
  hom := prismComponent H
  zero i j hij := by
    have hne : j ≠ i + 1 := by
      intro he
      apply hij
      subst j
      exact rfl
    simp only [prismComponent, dif_neg hne]
  comm i := by
    cases i with
    | zero =>
      rw [_root_.Homotopy.dNext_zero_chainComplex, zero_add,
        _root_.Homotopy.prevD_chainComplex, prismComponent_succ, complex_d, chainMap_f, chainMap_f]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      change map g 0 c = boundary 0 (SingularPrism.prism H 0 c) + map f 0 c
      rw [SingularPrism.prism_identity_zero]
      abel
    | succ i =>
      rw [_root_.Homotopy.dNext_succ_chainComplex, _root_.Homotopy.prevD_chainComplex,
        prismComponent_succ, prismComponent_succ, complex_d, complex_d, chainMap_f, chainMap_f]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      change map g (i + 1) c = SingularPrism.prism H i (boundary i c) +
        boundary (i + 1) (SingularPrism.prism H (i + 1) c) + map f (i + 1) c
      have hh := SingularPrism.prism_identity_succ H i c
      rw [add_comm (SingularPrism.prism H i (boundary i c)), hh]
      abel

def chainHomotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) :
    _root_.HomotopyEquiv (complex X) (complex Y) where
  hom := chainMap e.toFun
  inv := chainMap e.invFun
  homotopyHomInvId := by
    rw [← chainMap_comp, ← chainMap_id]
    exact (chainHomotopy e.left_inv.some).symm
  homotopyInvHomId := by
    rw [← chainMap_comp, ← chainMap_id]
    exact (chainHomotopy e.right_inv.some).symm

def homologyIsoOfHomotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    (complex X).homology n ≅ (complex Y).homology n :=
  (chainHomotopyEquiv e).toHomologyIso n
end

section
open CategoryTheory
def shortComplexCycleClass (S : ShortComplex (ModuleCat.{u} ℤ))
    (c : S.X₂) (hc : S.g c = 0) : S.homology :=
  S.homologyπ (S.moduleCatCyclesIso.inv ⟨c, hc⟩)

theorem shortComplexCycleClass_i (S : ShortComplex (ModuleCat.{u} ℤ))
    c hc :
    S.homologyι (shortComplexCycleClass S c hc) = S.pOpcycles c := by
  have he := congrArg (fun f => f (S.moduleCatCyclesIso.inv ⟨c, hc⟩)) S.homology_π_ι
  change S.homologyι (shortComplexCycleClass S c hc) =
    S.pOpcycles (S.iCycles (S.moduleCatCyclesIso.inv ⟨c, hc⟩)) at he
  have hi : S.iCycles (S.moduleCatCyclesIso.inv ⟨c, hc⟩) = c :=
    congrArg (fun f => f ⟨c, hc⟩) S.moduleCatCyclesIso_inv_iCycles
  rwa [hi] at he

theorem shortComplexCycleClass_eq_iff (S : ShortComplex (ModuleCat.{u} ℤ))
    c d hc hd :
    shortComplexCycleClass S c hc = shortComplexCycleClass S d hd ↔
      c - d ∈ LinearMap.range S.f.hom := by
  constructor
  · intro h
    apply (S.moduleCat_pOpcycles_eq_iff c d).mp
    simpa [shortComplexCycleClass_i] using congrArg S.homologyι h
  · intro h
    apply (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
    rw [shortComplexCycleClass_i, shortComplexCycleClass_i]
    exact (S.moduleCat_pOpcycles_eq_iff c d).mpr h

theorem shortComplexCycleClass_zero (S : ShortComplex (ModuleCat.{u} ℤ)) :
    shortComplexCycleClass S 0 (map_zero S.g.hom) = 0 := by
  apply (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
  rw [shortComplexCycleClass_i, map_zero, map_zero]

theorem shortComplexCycleClass_add (S : ShortComplex (ModuleCat.{u} ℤ))
    c d hc hd :
    shortComplexCycleClass S (c + d) (by rw [map_add, hc, hd, add_zero]) =
      shortComplexCycleClass S c hc + shortComplexCycleClass S d hd := by
  apply (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
  simp [map_add, shortComplexCycleClass_i]

theorem shortComplexCycleClass_natural {S T : ShortComplex (ModuleCat.{u} ℤ)}
    (φ : S ⟶ T) c hc ht :
    (ShortComplex.homologyMap φ) (shortComplexCycleClass S c hc) =
      shortComplexCycleClass T (φ.τ₂ c) ht := by
  apply (ModuleCat.mono_iff_injective T.homologyι).mp inferInstance
  rw [shortComplexCycleClass_i]
  have he := congrArg (fun f => f (S.moduleCatCyclesIso.inv ⟨c, hc⟩))
    (ShortComplex.π_homologyMap_ι φ)
  change T.homologyι ((ShortComplex.homologyMap φ) (shortComplexCycleClass S c hc)) =
    T.pOpcycles (φ.τ₂ (S.iCycles (S.moduleCatCyclesIso.inv ⟨c, hc⟩))) at he
  have hi : S.iCycles (S.moduleCatCyclesIso.inv ⟨c, hc⟩) = c :=
    congrArg (fun f => f ⟨c, hc⟩) S.moduleCatCyclesIso_inv_iCycles
  rwa [hi] at he

variable {X : Type u} [TopologicalSpace X]

theorem singularCycle_condition n {c} (hc : boundary n c = 0) :
    ((complex X).sc (n + 1)).g c = 0 := by
  change (complex X).d (n + 1) ((ComplexShape.down ℕ).next (n + 1)) c = 0
  rw [ChainComplex.next_nat_succ, complex_d]
  exact hc

/-- The actual Mathlib homology class of an explicit positive-degree cycle. -/
def singularCycleClass (n : ℕ) (c : Chain X (n + 1)) (hc : boundary n c = 0) :
    (complex X).homology (n + 1) :=
  shortComplexCycleClass ((complex X).sc (n + 1)) c (singularCycle_condition n hc)

theorem singularCycleClass_eq_iff (n : ℕ) (c d : Chain X (n + 1))
    (hc : boundary n c = 0) (hd : boundary n d = 0) :
    singularCycleClass n c hc = singularCycleClass n d hd ↔
      c - d ∈ LinearMap.range (boundary (n + 1)) := by
  rw [singularCycleClass, singularCycleClass, shortComplexCycleClass_eq_iff]
  change c - d ∈ LinearMap.range
    ((complex X).d ((ComplexShape.down ℕ).prev (n + 1)) (n + 1)).hom ↔ _
  rw [ChainComplex.prev, complex_d]
  rfl

theorem singularCycleClass_zero n : singularCycleClass (X := X) n 0 (map_zero _) = 0 :=
  shortComplexCycleClass_zero _

theorem singularCycleClass_add (n : ℕ) (c d : Chain X (n + 1))
    (hc : boundary n c = 0) (hd : boundary n d = 0) :
    singularCycleClass n (c + d) (by rw [map_add, hc, hd, add_zero]) =
      singularCycleClass n c hc + singularCycleClass n d hd :=
  shortComplexCycleClass_add _ _ _ _ _

theorem singularCycleClass_natural {Y : Type u} [TopologicalSpace Y] (f : C(X, Y))
    (n : ℕ) (c : Chain X (n + 1)) (hc : boundary n c = 0) :
    (HomologicalComplex.homologyMap (chainMap f) (n + 1)) (singularCycleClass n c hc) =
      singularCycleClass n (map f (n + 1) c) (by rw [← map_boundary, hc, map_zero]) :=
  shortComplexCycleClass_natural
    ((HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) (n + 1)).map
      (chainMap f)) c (singularCycle_condition n hc) _
end

section
open CategoryTheory
theorem shortComplexCycleClass_smul (S : ShortComplex (ModuleCat.{u} ℤ))
    (r : ℤ) (c : S.X₂) (hc : S.g c = 0) :
    shortComplexCycleClass S (r • c) (by rw [map_zsmul, hc, zsmul_zero]) =
      r • shortComplexCycleClass S c hc := by
  apply (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
  simp [map_zsmul, shortComplexCycleClass_i]

theorem shortComplexCycleClass_surjective (S : ShortComplex (ModuleCat.{u} ℤ))
    q : ∃ (c : S.X₂) (hc : S.g c = 0), shortComplexCycleClass S c hc = q := by
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance q
  have hc := congrArg (fun f => f y) S.iCycles_g
  refine ⟨S.iCycles y, hc, ?_⟩
  apply (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
  rw [shortComplexCycleClass_i, ← hy]
  exact (congrArg (fun f => f y) S.homology_π_ι).symm

variable {X : Type u} [TopologicalSpace X]

theorem singularCycleClass_smul (n : ℕ) (r : ℤ) (c : Chain X (n + 1)) (hc : boundary n c = 0) :
    singularCycleClass n (r • c) (by rw [map_smul, hc, smul_zero]) =
      r • singularCycleClass n c hc := by
  simpa [singularCycleClass, int_smul_eq_zsmul] using
    (shortComplexCycleClass_smul ((complex X).sc (n + 1)) r c (singularCycle_condition n hc))

/-- Taking a homology class is linear on the actual kernel of the boundary. -/
def singularCycleClassLinear n :
    LinearMap.ker (boundary (X := X) n) →ₗ[ℤ] (complex X).homology (n + 1) where
  toFun c := singularCycleClass n c.val c.property
  map_add' c d := singularCycleClass_add n c.val d.val c.property d.property
  map_smul' r c := by
    exact (singularCycleClass_smul n r c.val c.property).trans
      (int_smul_eq_zsmul (inferInstance : Module ℤ ((complex X).homology (n + 1))) r _).symm

theorem singularCycleClass_representative (n : ℕ) (q : (complex X).homology (n + 1)) :
    ∃ (c : Chain X (n + 1)) (hc : boundary n c = 0), singularCycleClass n c hc = q := by
  obtain ⟨c, hc, hq⟩ := shortComplexCycleClass_surjective ((complex X).sc (n + 1)) q
  have hz : boundary n c = 0 := by
    change (complex X).d (n + 1) ((ComplexShape.down ℕ).next (n + 1)) c = 0 at hc
    rw [ChainComplex.next_nat_succ, complex_d] at hc
    exact hc
  exact ⟨c, hz, hq⟩
end

section
open scoped unitInterval Topology
variable {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
theorem stationaryEdgeHomotopies_coherent (x : X) (tau : Simplex X 2)
    (i j : Fin 3) (t : I) (z w : Domain 1)
    (h : stdSimplex.map (SimplexCategory.δ i) z = stdSimplex.map (SimplexCategory.δ j) w) :
    stationaryEdgeHomotopy x (face i tau) (t, z) =
      stationaryEdgeHomotopy x (face j tau) (t, w) := by
  by_cases hij : i = j
  · subst j
    rw [simplex_face_injective i h]
  · grind [simplex_face_intersection_boundary, stationaryEdgeHomotopy_boundary, face_apply]

/-- Normalize coherently, choosing the identity homotopy whenever the input
triangle already has constant edges. -/
theorem stationaryTriangle_exists (x : X) (tau : Simplex X 2) :
    ∃ g : Simplex X 2, ∃ F : tau.Homotopy g,
      (∀ (i : Fin 3) (t : I) (z : Domain 1),
        F (t, stdSimplex.map (SimplexCategory.δ i) z) =
          stationaryEdgeHomotopy x (face i tau) (t, z)) ∧
      ((∀ i : Fin 3, face i tau = ContinuousMap.const (Domain 1) x) → g = tau) := by
  by_cases htau : ∀ i : Fin 3, face i tau = ContinuousMap.const (Domain 1) x
  · refine ⟨tau, ContinuousMap.Homotopy.refl tau, ?_, fun _ => rfl⟩
    intro i t z
    rw [htau i, stationaryEdgeHomotopy_constant]
    exact congrArg (fun f : Simplex X 1 => f z) (htau i)
  · obtain ⟨g, F, hF⟩ := simplex_face_homotopy_extension tau
      (fun i => (stationaryEdgeHomotopy x (face i tau)).toContinuousMap)
      (stationaryEdgeHomotopies_coherent x tau)
      (fun i z => (stationaryEdgeHomotopy x (face i tau)).apply_zero z)
    exact ⟨g, F, hF, fun h => (htau h).elim⟩

def stationaryTriangle (x : X) (tau : Simplex X 2) : Simplex X 2 :=
  (stationaryTriangle_exists x tau).choose

def stationaryTriangleHomotopy (x : X) (tau : Simplex X 2) :
    tau.Homotopy (stationaryTriangle x tau) :=
  (stationaryTriangle_exists x tau).choose_spec.choose

theorem stationaryTriangleHomotopy_face (x : X) (tau : Simplex X 2)
    (i : Fin 3) (t : I) (z : Domain 1) :
    stationaryTriangleHomotopy x tau (t, stdSimplex.map (SimplexCategory.δ i) z) =
      stationaryEdgeHomotopy x (face i tau) (t, z) :=
  (stationaryTriangle_exists x tau).choose_spec.choose_spec.1 i t z

theorem stationaryTriangle_face (x : X) (tau : Simplex X 2) (i : Fin 3) :
    face i (stationaryTriangle x tau) = ContinuousMap.const (Domain 1) x := by
  apply ContinuousMap.ext
  intro z
  have h := stationaryTriangleHomotopy_face x tau i 1 z
  aesop

theorem stationaryTriangle_eq_of_based (x : X) (tau : Simplex X 2)
    (h : ∀ i : Fin 3, face i tau = ContinuousMap.const (Domain 1) x) :
    stationaryTriangle x tau = tau :=
  (stationaryTriangle_exists x tau).choose_spec.choose_spec.2 h

/-- The stationary normalization remains coherent on all four faces of every
singular tetrahedron, by the relative homotopy extension property. -/
theorem stationaryTetrahedron_exists (x : X) (tau : Simplex X 3) :
    ∃ T : Simplex X 3, ∀ i : Fin 4, face i T = stationaryTriangle x (face i tau) := by
  obtain ⟨T, F, hF⟩ := compatibleSimplexHomotopyExtension_exists
    (fun _ => ContinuousMap.const (Domain 1) x) (stationaryTriangle x)
    (stationaryEdgeHomotopy x) (stationaryTriangleHomotopy x)
    (stationaryTriangleHomotopy_face x) tau
  refine ⟨T, ?_⟩
  intro i
  apply ContinuousMap.ext
  intro z
  have h := hF i 1 z
  rw [F.apply_one, (stationaryTriangleHomotopy x (face i tau)).apply_one] at h
  exact h
end

section
variable {X : Type u} [TopologicalSpace X]
theorem contractible_supported_cycle_bounds (A : Set X) [ContractibleSpace A]
    (n : ℕ) (c : Chain X (n + 1)) (hc : c ∈ subChains A (n + 1))
    (hz : boundary n c = 0) :
    ∃ b, b ∈ subChains A (n + 2) ∧ boundary (n + 1) b = c := by
  obtain ⟨a, rfl⟩ := hc
  have ha : boundary n a = 0 := by
    apply map_inclusion_injective A n
    rw [map_boundary, hz, map_zero]
  obtain ⟨b, hb⟩ := contractible_cycle_bounds n a ha
  refine ⟨map (inclusion A) (n + 2) b, ⟨b, rfl⟩, ?_⟩
  rw [← map_boundary, hb]

/-- The same support control holds in augmented degree zero. -/
theorem connected_supported_zero_bounds (A : Set X) [PathConnectedSpace A]
    (c : Chain X 0) (hc : c ∈ subChains A 0) (hz : augmentation c = 0) :
    ∃ b, b ∈ subChains A 1 ∧ boundary 0 b = c := by
  obtain ⟨a, rfl⟩ := hc
  have ha : a ∈ LinearMap.ker augmentation := by simp_all [augmentation_map]
  rw [ker_augmentation_eq_range_boundary] at ha
  obtain ⟨b, hb⟩ := ha
  refine ⟨map (inclusion A) 1 b, ⟨b, rfl⟩, ?_⟩
  rw [← map_boundary, hb]
end

end FiniteChains.TopologicalSingular

