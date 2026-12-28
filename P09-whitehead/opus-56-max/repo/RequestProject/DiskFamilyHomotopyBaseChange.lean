module

public import RequestProject.SupportedLabelChains

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
section
/-! Homotopy invariance for arbitrary families of actual disk attachments.
All extension inputs are discharged by the explicit ball/cylinder maps.
The forward map retains the disk labels and is the given map on old points. -/

noncomputable section
namespace FiniteChains.RelativeAttachment
open scoped unitInterval Topology Classical

variable (J E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]

def diskFamilyBoundarySet : Set (DiskFamily J E) :=
  SigmaSubspace fun _ : J => {d : ClosedUnitBall E | ‖d.val‖ = 1}

omit [NormedSpace ℝ E] in
theorem diskFamilyBoundarySet_isClosed : IsClosed (diskFamilyBoundarySet J E) :=
  sigmaSubspace_isClosed _ fun _ =>
    isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const

def diskFamilyBoundaryHomeomorph : BoundaryFamily J E ≃ₜ diskFamilyBoundarySet J E :=
  (boundaryFamilyInclusion_isClosedEmbedding J E).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (by
      ext d
      exact boundaryFamilyInclusion_range J E d))

omit [NormedSpace ℝ E] in
@[simp] theorem diskFamilyBoundaryHomeomorph_val a :
    (diskFamilyBoundaryHomeomorph J E a).val = boundaryFamilyInclusion J E a := rfl

variable {J E}
variable {P K : Type u} [TopologicalSpace P] [TopologicalSpace K]

/-- The actual homotopy equivalence after attaching an arbitrary family
of disks along a homotopy equivalence of the old spaces. -/
def diskAttachmentBaseChangeHomotopyEquiv (r : C(BoundaryFamily J E, P))
    (e : ContinuousMap.HomotopyEquiv P K) :
    ContinuousMap.HomotopyEquiv (DiskAttachment r) (DiskAttachment (e.toFun ∘ r)) := by
  let S := diskFamilyBoundarySet J E
  let b := diskFamilyBoundaryHomeomorph J E
  have hb : ∀ a, (b a).val = boundaryFamilyInclusion J E a := fun _ => rfl
  have hi := (boundaryFamilyInclusion_isClosedEmbedding J E).injective
  let R₀ := attachmentBoundaryReparam r (boundaryFamilyInclusion J E) hi S b hb
  let R₁ := attachmentBoundaryReparam (e.toFun ∘ r) (boundaryFamilyInclusion J E) hi S b hb
  let a : C(S, P) := r.comp b.symm.toContinuousMap
  let H := attachmentBaseChangeHomotopyEquiv S (diskFamilyBoundarySet_isClosed J E)
    (diskFamilySubspace_hasHomotopyExtension E J)
    (diskFamilyFullCylinder_hasHomotopyExtension E J) a e
  exact (R₀.toHomotopyEquiv.trans H).trans R₁.symm.toHomotopyEquiv

@[simp] theorem diskAttachmentBaseChangeHomotopyEquiv_old
    r (e : ContinuousMap.HomotopyEquiv P K) p :
    diskAttachmentBaseChangeHomotopyEquiv r e (old r _ p) =
      old _ (boundaryFamilyInclusion J E) (e p) := rfl

@[simp] theorem diskAttachmentBaseChangeHomotopyEquiv_cell
    r (e : ContinuousMap.HomotopyEquiv P K)
    d :
    diskAttachmentBaseChangeHomotopyEquiv r e (cell r _ d) =
      cell _ (boundaryFamilyInclusion J E) d := by
  simp only [diskAttachmentBaseChangeHomotopyEquiv, ContinuousMap.HomotopyEquiv.trans,
    ContinuousMap.comp_apply, ContinuousMap.coe_coe,
    Homeomorph.toHomotopyEquiv, attachmentBoundaryReparam_cell]
  let R := attachmentBoundaryReparam (e.toFun ∘ r) _
    (boundaryFamilyInclusion_isClosedEmbedding J E).injective
    _ (diskFamilyBoundaryHomeomorph J E) fun _ => rfl
  exact (congrArg R.symm
    (attachmentBaseMap_cell _
      Subtype.val Subtype.val_injective e.toFun d)).trans
    (attachmentBoundaryReparam_symm_cell _ _
      _
      _ _ _ d)

/-- Moving all attaching maps through specified homotopies gives an actual
equivalence which is the identity on the old space. This permits cellular
representatives to be chosen after changing the base. -/
def diskAttachingHomotopyEquiv (r₀ r₁ : C(BoundaryFamily J E, P))
    (H : r₀.Homotopy r₁) :
    ContinuousMap.HomotopyEquiv (DiskAttachment r₀) (DiskAttachment r₁) := by
  let S := diskFamilyBoundarySet J E
  let b := diskFamilyBoundaryHomeomorph J E
  have hb : ∀ a, (b a).val = boundaryFamilyInclusion J E a := fun _ => rfl
  have hi := (boundaryFamilyInclusion_isClosedEmbedding J E).injective
  let R₀ := attachmentBoundaryReparam r₀ (boundaryFamilyInclusion J E) hi S b hb
  let R₁ := attachmentBoundaryReparam r₁ (boundaryFamilyInclusion J E) hi S b hb
  let E' := attachingHomotopyEquiv S (diskFamilyBoundarySet_isClosed J E)
    (diskFamilySubspace_hasHomotopyExtension E J)
    (diskFamilyFullCylinder_hasHomotopyExtension E J)
    (r₀.comp b.symm.toContinuousMap) (r₁.comp b.symm.toContinuousMap)
    (H.compContinuousMap b.symm.toContinuousMap)
  exact (R₀.toHomotopyEquiv.trans E').trans R₁.symm.toHomotopyEquiv

@[simp] theorem diskAttachingHomotopyEquiv_old r₀ r₁
    H (p : P) :
    diskAttachingHomotopyEquiv r₀ r₁ H (old r₀ _ p) =
      old r₁ (boundaryFamilyInclusion J E) p := rfl

end FiniteChains.RelativeAttachment

namespace Whitehead
open FiniteChains.RelativeAttachment

end Whitehead

end
end
namespace FiniteChains.RelativeAttachment
open scoped Classical Topology unitInterval
section
/-! Explicit disk extensions, natural in the base map and disk labels.
The extension on a disk is the fixed ball-cylinder retraction, independent
of other cells or the stage containing it. Unverified source. -/

variable {J K E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [TopologicalSpace Y]

theorem ballHomotopyExtension_natural
    (f : C(X, Y)) d d'
    H H'
    h₀
    h₀'
    (hd : ∀ x, f (d x) = d' x) (hH : ∀ t a, f (H (t, a)) = H' (t, a))
    t (x : ClosedUnitBall E) :
    f (ballHomotopyExtension d H h₀ (t, x)) =
      ballHomotopyExtension d' H' h₀' (t, x) := by
  let z := ballCylinderRetraction (t, x)
  change f (if hz : z.val.1 = 0 then d z.val.2 else
      _) =
    if hz : z.val.1 = 0 then d' z.val.2 else
      _
  all_goals grind

variable (r₀ r₁ : C(BoundaryFamily J E, X)) (H : r₀.Homotopy r₁)

omit [NormedSpace ℝ E] in
theorem naturalDiskBoundaryStart j a :
    old r₀ _ (H (0, ⟨j, a⟩)) =
      cell r₀ (boundaryFamilyInclusion J E) ⟨j, unitBoundaryInclusion E a⟩ := by
  rw [H.apply_zero]
  exact (cell_boundary r₀ _ (boundaryFamilyInclusion_isClosedEmbedding J E).injective
    ⟨j, a⟩).symm

def naturalDiskExtensionAt (j : J) : C(I × ClosedUnitBall E, DiskAttachment r₀) :=
  ballHomotopyExtension
    ⟨fun x => cell r₀ _ ⟨j, x⟩,
      (cell_continuous _ _).comp
        (continuous_sigmaMk  )⟩
    ⟨fun ta => old r₀ _ (H (ta.1, ⟨j, ta.2⟩)),
      (old_continuous _ _).comp (H.continuous.comp
        (continuous_fst.prodMk
          (continuous_sigmaMk  (i := j).comp
            continuous_snd)))⟩
    (naturalDiskBoundaryStart r₀ r₁ H j)

def naturalDiskExtension : C(I × DiskFamily J E, DiskAttachment r₀) :=
  (⟨fun z : Σ _ : J, I × ClosedUnitBall E => naturalDiskExtensionAt r₀ r₁ H z.1 z.2,
    continuous_sigma fun j => (naturalDiskExtensionAt r₀ r₁ H j).continuous⟩ :
      C(Σ _ : J, I × ClosedUnitBall E, DiskAttachment r₀)).comp
    (sigmaCylinderHomeomorph ).symm.toContinuousMap

theorem naturalDiskExtension_zero d :
    naturalDiskExtension r₀ r₁ H (0, d) = cell r₀ _ d := by
  change naturalDiskExtensionAt r₀ r₁ H d.1 (0, d.2) = _
  simp [naturalDiskExtensionAt]

theorem naturalDiskExtension_boundary t a :
    naturalDiskExtension r₀ r₁ H (t, boundaryFamilyInclusion J E a) =
      old r₀ _ (H (t, a)) := by
  change naturalDiskExtensionAt r₀ r₁ H a.1 (t, unitBoundaryInclusion E a.2) = _
  simp [naturalDiskExtensionAt]

def naturalDiskBackward : C(DiskAttachment r₁, DiskAttachment r₀) :=
  desc r₁ _
    ⟨old r₀ _, old_continuous _ _⟩
    ((naturalDiskExtension r₀ r₁ H).comp
      ⟨fun d => (1, d), continuous_const.prodMk continuous_id⟩)
    fun a => by
      change old r₀ _ _ =
        naturalDiskExtension r₀ r₁ H (1, boundaryFamilyInclusion J E a)
      rw [naturalDiskExtension_boundary, H.apply_one]

@[simp] theorem naturalDiskBackward_old x :
    naturalDiskBackward r₀ r₁ H (old r₁ _ x) =
      old r₀ _ x := rfl

@[simp] theorem naturalDiskBackward_cell d :
    naturalDiskBackward r₀ r₁ H (cell r₁ _ d) =
      naturalDiskExtension r₀ r₁ H (1, d) := by
  simp [naturalDiskBackward]

variable (s₀ s₁ : C(BoundaryFamily K E, Y)) (G : s₀.Homotopy s₁)
  (f : C(X, Y)) (i : J → K)
  (h₀ : ∀ j a, f (r₀ ⟨j, a⟩) = s₀ ⟨i j, a⟩)
  (h₁ : ∀ j a, f (r₁ ⟨j, a⟩) = s₁ ⟨i j, a⟩)
  (hH : ∀ t j a, f (H (t, ⟨j, a⟩)) = G (t, ⟨i j, a⟩))

include hH in
theorem naturalDiskExtension_natural t j x :
    diskFamilyMap r₀ s₀ f i h₀ (naturalDiskExtension r₀ r₁ H (t, ⟨j, x⟩)) =
      naturalDiskExtension s₀ s₁ G (t, ⟨i j, x⟩) := by
  apply ballHomotopyExtension_natural _ _ _ _ _
    (naturalDiskBoundaryStart r₀ r₁ H j) (naturalDiskBoundaryStart s₀ s₁ G _)
  · apply diskFamilyMap_cell
  · intro τ a
    change diskFamilyMap r₀ s₀ f i h₀
      (old r₀ _ (H (τ, ⟨j, a⟩))) =
        old s₀ _ (G (τ, ⟨i j, a⟩))
    rw [diskFamilyMap_old, hH]

include hH in
theorem naturalDiskBackward_natural :
    (diskFamilyMap r₀ s₀ f i h₀).comp (naturalDiskBackward r₀ r₁ H) =
      (naturalDiskBackward s₀ s₁ G).comp (diskFamilyMap r₁ s₁ f i h₁) := by
  apply hom_ext r₁ _
  · simp
  · intro hh
    dsimp  
    rw [naturalDiskBackward_cell, naturalDiskExtension_natural r₀ r₁ H s₀ s₁ G f i h₀ hH,
      diskFamilyMap_cell, naturalDiskBackward_cell]

end
open scoped ContinuousMap
/-! Attaching-map change with natural forward map. The inverse proof uses
the established full-cylinder backtrack homotopy with the explicit ball
extensions supplied here. Unverified source. -/

variable {J E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]

def naturalDiskReparam (r : C(BoundaryFamily J E, X)) :=
  attachmentBoundaryReparam r _
    (boundaryFamilyInclusion_isClosedEmbedding J E).injective
    _ (diskFamilyBoundaryHomeomorph J E) fun _ => rfl

def naturalSubspaceExtension (r₀ r₁ : C(BoundaryFamily J E, X)) (H : r₀.Homotopy r₁) :
    C(I × DiskFamily J E,
      Space (r₀ ∘ (diskFamilyBoundaryHomeomorph J E).symm) Subtype.val) :=
  (naturalDiskReparam r₀).toContinuousMap.comp (naturalDiskExtension r₀ r₁ H)

theorem naturalSubspaceExtension_zero (r₀ r₁ : C(BoundaryFamily J E, X))
    H d :
    naturalSubspaceExtension r₀ r₁ H (0, d) =
      cell (r₀ ∘ (diskFamilyBoundaryHomeomorph J E).symm) Subtype.val d := by
  change naturalDiskReparam r₀ _ = _
  rw [naturalDiskExtension_zero]
  exact attachmentBoundaryReparam_cell ..

theorem naturalSubspaceExtension_side (r₀ r₁ : C(BoundaryFamily J E, X))
    H t a :
    naturalSubspaceExtension r₀ r₁ H (t, a.val) =
      old (r₀ ∘ (diskFamilyBoundaryHomeomorph J E).symm) Subtype.val
        ((H.compContinuousMap (diskFamilyBoundaryHomeomorph J E).symm.toContinuousMap) (t, a)) := by
  let b := diskFamilyBoundaryHomeomorph J E
  have ha : boundaryFamilyInclusion J E _ = a.val :=
    congrArg Subtype.val (b.apply_symm_apply a)
  change naturalDiskReparam r₀ _ = _
  rw [← ha, naturalDiskExtension_boundary]
  rfl

def naturalDiskAttachingEquiv (r₀ r₁ : C(BoundaryFamily J E, X))
    (H : r₀.Homotopy r₁) : DiskAttachment r₀ ≃ₕ DiskAttachment r₁ :=
  let b := diskFamilyBoundaryHomeomorph J E
  let e := attachingHomotopyEquivOfExtensions _
    _ _
    (H.compContinuousMap b.symm.toContinuousMap)
    _ _
    (naturalSubspaceExtension_zero r₀ r₁ H) (naturalSubspaceExtension_zero r₁ r₀ H.symm)
    (naturalSubspaceExtension_side r₀ r₁ H) (naturalSubspaceExtension_side r₁ r₀ H.symm)
    (diskFamilyBoundarySet_isClosed J E) (diskFamilyFullCylinder_hasHomotopyExtension E J)
  ((naturalDiskReparam r₀).toHomotopyEquiv.trans e).trans
    (naturalDiskReparam r₁).symm.toHomotopyEquiv

theorem naturalDiskAttachingEquiv_toFun (r₀ r₁ : C(BoundaryFamily J E, X))
    H :
    (naturalDiskAttachingEquiv r₀ r₁ H).toFun = naturalDiskBackward r₁ r₀ H.symm := by
  apply hom_ext r₀ _
  · intro x
    rfl
  · intro d
    let b := diskFamilyBoundaryHomeomorph J E
    change (naturalDiskReparam r₁).symm
      (chosenAttachingForward _
        _ _
        (H.compContinuousMap b.symm.toContinuousMap)
        _
        (naturalSubspaceExtension_side r₁ r₀ H.symm)
        (naturalDiskReparam r₀ _)) = _
    rw [show naturalDiskReparam r₀ _ =
      _
        from attachmentBoundaryReparam_cell ..]
    change (naturalDiskReparam r₁).symm (desc _ _ _ _ _ (cell _ _ d)) = _
    rw [desc_cell]
    change (naturalDiskReparam r₁).symm
      (naturalDiskReparam r₁ _) = _
    simp

@[simp] theorem naturalDiskAttachingEquiv_old r₀ r₁
    H (x : X) :
    naturalDiskAttachingEquiv r₀ r₁ H (old r₀ _ x) =
      old r₁ (boundaryFamilyInclusion J E) x := by
  rfl

theorem naturalDiskAttachingEquiv_natural
    {K Y} [TopologicalSpace Y]
    r₀ r₁ H
    (s₀ s₁ : C(BoundaryFamily K E, Y)) G
    (f : C(X, Y)) (i : J → K)
    h₀
    h₁
    (hH : ∀ t j a, f (H (t, ⟨j, a⟩)) = G (t, ⟨i j, a⟩)) :
    (diskFamilyMap r₁ s₁ f i h₁).comp (naturalDiskAttachingEquiv r₀ r₁ H).toFun =
      (naturalDiskAttachingEquiv s₀ s₁ G).toFun.comp (diskFamilyMap r₀ s₀ f i h₀) := by
  rw [naturalDiskAttachingEquiv_toFun, naturalDiskAttachingEquiv_toFun]
  exact naturalDiskBackward_natural r₁ r₀ H.symm s₁ s₀ G.symm f i h₁ h₀
    fun t j a => hH _ j a

end FiniteChains.RelativeAttachment
namespace Whitehead
open scoped Topology unitInterval
/-! Homotopy invariance of the acyclic regular covering condition in the
original statement. The covering is the concrete pullback, and its total
space is compared with the original total space by the actual projection. -/

theorem connectedSpace_of_homotopyEquiv 
    [TopologicalSpace X] [TopologicalSpace Y] [ConnectedSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) : ConnectedSpace X := by
  let y₀ : Y := Classical.choice inferInstance
  let H := Classical.choice e.left_inv
  apply connectedSpace_iff_connectedComponent.mpr
  refine ⟨e.invFun y₀, Set.eq_univ_of_forall fun x => ?_⟩
  have hx  :=
    (isConnected_range (H.continuous.comp (continuous_id.prodMk continuous_const))).subset_connectedComponent
      ⟨0, H.apply_zero x⟩ ⟨1, H.apply_one x⟩
  rwa [connectedComponent_eq ((isConnected_range e.invFun.continuous).subset_connectedComponent
      ⟨y₀, rfl⟩ ⟨e.toFun x, rfl⟩)]

/-- Pull an actual connected acyclic regular covering back along a homotopy
equivalence of the bases. No local connectedness or CW structure is needed
on the total space of the given covering. -/
theorem hasAcyclicRegularCover_of_homotopyEquiv (K L : TwoComplex)
    (e : ContinuousMap.HomotopyEquiv K L) (h : HasAcyclicRegularCover L) :
    HasAcyclicRegularCover K := by
  obtain ⟨D, tD, p, hp, hsurj, hconn, hreg, hac⟩ := h
  let P := CoverPullback e.toFun p
  let E := coverPullbackMapHomotopyEquiv e p hp
  refine ⟨P, inferInstance, coverPullbackProjection e.toFun p,
    coverPullbackProjection_isCoveringMap e.toFun p hp,
    coverPullbackProjection_surjective e.toFun p hsurj, ?_,
    coverPullbackProjection_regular e.toFun p hreg, ?_⟩
  · exact connectedSpace_of_homotopyEquiv E
  · exact (acyclic_iff_of_homotopyEquiv E).mpr hac

end Whitehead
namespace FiniteChains.ClassicalGraphModel
open RelativeAttachment
open scoped unitInterval Topology Classical
/-! Collapse an actual arbitrary spanning tree in a disk graph. The forward
map collapses all vertices and tree disks, and retains every other disk
with its original interval parameter. -/

def roseAttaching A : C(BoundaryFamily A (Fin 1 → ℝ), PUnit) :=
  ContinuousMap.const _ PUnit.unit

abbrev Rose A := DiskAttachment (roseAttaching A)

def roseVertex A : Rose A :=
  old _ _ PUnit.unit

variable {V J : Type} [TopologicalSpace V] [DiscreteTopology V]
  (r : BoundaryFamily J (Fin 1 → ℝ) → V) (hr : Continuous r)
  (T : Comb.SpanningTree (graphCx r))

def nonTreeAttaching : C(BoundaryFamily {j : J // ¬T.isTree j} (Fin 1 → ℝ), TreeSpace r T) :=
  ⟨partitionRestAttaching r T.isTree, partitionRestAttaching_continuous r T.isTree hr⟩

/-- The concrete graph-to-rose equivalence. Its only combinatorial input is
the genuine spanning tree, whose contraction is constructed above. -/
def graphRoseHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (DiskAttachment r) (Rose {j : J // ¬T.isTree j}) :=
  (diskAttachmentPartitionHomeomorph r T.isTree).toHomotopyEquiv.trans
    (diskAttachmentBaseChangeHomotopyEquiv (nonTreeAttaching r hr T) (treeHomotopyEquivPUnit r T))

@[simp] theorem graphRoseHomotopyEquiv_old v :
    graphRoseHomotopyEquiv r hr T (old r _ v) =
      roseVertex {j : J // ¬T.isTree j} := rfl

@[simp] theorem graphRoseHomotopyEquiv_treeCell
    (d : DiskFamily {j : J // T.isTree j} _) :
    graphRoseHomotopyEquiv r hr T
      (cell r _ ⟨d.1.val, d.2⟩) =
      roseVertex {j : J // ¬T.isTree j} := by
  change diskAttachmentBaseChangeHomotopyEquiv _
      _
      (partitionRegroup r T.isTree _) = _
  rw [partitionRegroup_firstCell r T.isTree d]
  rfl

@[simp] theorem graphRoseHomotopyEquiv_nonTreeCell
    d :
    graphRoseHomotopyEquiv r hr T
      (cell r _ ⟨d.1.val, d.2⟩) =
      cell _
        _ d := by
  change diskAttachmentBaseChangeHomotopyEquiv _
      _
      (partitionRegroup r T.isTree _) = _
  rw [partitionRegroup_restCell r T.isTree d]
  exact diskAttachmentBaseChangeHomotopyEquiv_cell _
    _ d

theorem graphRoseHomotopyEquiv_treePath (j : {j : J // T.isTree j}) t :
    graphRoseHomotopyEquiv r hr T (graphEdgePath r j.val t) =
      roseVertex {j : J // ¬T.isTree j} :=
  graphRoseHomotopyEquiv_treeCell r hr T ⟨j, graphDiskHomeomorph t⟩

end FiniteChains.ClassicalGraphModel
namespace FiniteChains.ClassicalGraphModel
open RelativeAttachment
open scoped Classical
/-! Compatible spanning trees give an actual commuting graph-to-rose
square. The forward collapse is canonical on every characteristic
interval even though its homotopy inverse uses tree paths. Unverified. -/

variable {V W J K : Type} [TopologicalSpace V] [TopologicalSpace W]
  [DiscreteTopology V] [DiscreteTopology W]
  (r : BoundaryFamily J (Fin 1 → ℝ) → V) (hr : Continuous r)
  (s : BoundaryFamily K (Fin 1 → ℝ) → W) (hs : Continuous s)
  (T : Comb.SpanningTree (graphCx r)) (U : Comb.SpanningTree (graphCx s))
  (h : Comb.Hom (graphCx r) (graphCx s))
  (ht : ∀ j, U.isTree (h.onE j) ↔ T.isTree j)

def graphNonTreeMap : {j : J // ¬T.isTree j} → {k : K // ¬U.isTree k} :=
  fun j => ⟨h.onE j.val, fun hu => j.property ((ht j.val).mp hu)⟩

def graphRoseCombinatorialMap :
    Comb.Hom (graphCx (roseAttaching {j : J // ¬T.isTree j}))
      (graphCx (roseAttaching {k : K // ¬U.isTree k})) where
  onV := id
  onE := graphNonTreeMap r s T U h ht
  onF := Empty.elim
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF f := Empty.elim f
  att_onF f := Empty.elim f

def graphRoseMap : C(Rose {j : J // ¬T.isTree j}, Rose {k : K // ¬U.isTree k}) :=
  diskFamilyMap _ _ (ContinuousMap.id PUnit)
    (graphNonTreeMap r s T U h ht) fun _ _ => rfl

theorem graphRoseHomotopyEquiv_natural (f : C(DiskAttachment r, DiskAttachment s))
    (hv : ∀ v, f (old r _ v) =
      old s _ (h.onV v))
    (he : ∀ j x, f (cell r _ ⟨j, x⟩) =
      cell s _ ⟨h.onE j, x⟩) :
    (graphRoseMap r s T U h ht).comp (graphRoseHomotopyEquiv r hr T).toFun =
      (graphRoseHomotopyEquiv s hs U).toFun.comp f := by
  apply hom_ext r _
  · intro v
    change _ =
      graphRoseHomotopyEquiv s hs U _
    rw [hv]
    rfl
  · intro hh
    change graphRoseMap r s T U h ht _ =
      graphRoseHomotopyEquiv s hs U _
    rw [he]
    by_cases hj : T.isTree hh.1
    · rw [graphRoseHomotopyEquiv_treeCell r hr T ⟨⟨hh.1, hj⟩, hh.2⟩,
        graphRoseHomotopyEquiv_treeCell s hs U ⟨⟨h.onE hh.1, (ht hh.1).mpr hj⟩, hh.2⟩]
      rfl
    · rw [graphRoseHomotopyEquiv_nonTreeCell r hr T ⟨⟨hh.1, hj⟩, hh.2⟩,
        graphRoseHomotopyEquiv_nonTreeCell s hs U ⟨⟨h.onE hh.1, _⟩, hh.2⟩]
      exact diskFamilyMap_cell _ _ _
        (graphNonTreeMap r s T U h ht) _ ⟨hh.1, hj⟩ hh.2

end FiniteChains.ClassicalGraphModel
namespace FiniteChains.Comb.LocalSystem
open CategoryTheory
/-! An actual set-valued local system on a poset gives a poset covering.
The construction retains the whole fibre; no choice of group coordinates
or covering classification theorem is needed. Unverified source. -/

variable {P : Type u} [PartialOrder P] (F : P ⥤ Type u)

def Cover := Σ p : P, F.obj p

instance coverPartialOrder : PartialOrder (Cover F) where
  le x y := ∃ h : x.1 ≤ y.1, F.map (homOfLE h) x.2 = y.2
  le_refl x := ⟨le_rfl, by simp⟩
  le_trans x y z hxy hyz := by
    obtain ⟨hxy, hfx⟩ := hxy
    obtain ⟨hyz, hfy⟩ := hyz
    refine ⟨hxy.trans hyz, ?_⟩
    have hh := ConcreteCategory.congr_hom (F.map_comp (homOfLE hxy) (homOfLE hyz)) x.2
    simp_all
  le_antisymm x y hxy hyx := by
    rcases x with ⟨p, x⟩
    rcases y with ⟨q, y⟩
    obtain rfl := le_antisymm hxy.1 hyx.1 <;> simp_all

def projection : Cover F → P := Sigma.fst

theorem projection_monotone : Monotone (projection F) := fun _ _ h => h.choose

theorem projection_isPosetCover
    (hF : ∀ {p q} (h : p ≤ q), Function.Bijective (F.map (homOfLE h)))
    (hne : ∀ p, Nonempty (F.obj p)) : IsPosetCover (projection F) := by
  classical
  refine ⟨projection_monotone F, fun p => ⟨⟨p, Classical.choice (hne p)⟩, rfl⟩, ?_, ?_⟩
  · intro x q hxq
    refine ⟨⟨q, F.map (homOfLE hxq) x.2⟩, ⟨⟨hxq, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨r, y⟩ ⟨⟨hxy, hy⟩, hr⟩
    change r = q at hr
    subst r
    simp_all [projection]
  · intro x q hqx
    obtain ⟨v, hv⟩ := (hF hqx).2 x.2
    refine ⟨⟨q, v⟩, ⟨⟨hqx, hv⟩, rfl⟩, ?_⟩
    rintro ⟨r, y⟩ ⟨⟨hyx, hy⟩, hr⟩
    change r = q at hr
    subst r
    exact congrArg _ ((hF hqx).1 (hy.trans hv.symm))

end FiniteChains.Comb.LocalSystem
namespace FiniteChains
variable {α : Type*} [DecidableEq α]

/-- The actual Fox word boundary is its finite signed-prefix sum. -/
theorem foxWordPathBoundary_prefix_sum i g
    (l : List (α × Bool)) :
    foxWordPathBoundary i g l =
      ∑ k : Fin l.length, grp (g * FreeGroup.mk (l.take k.val)) *
        foxWordIncidence i l[k.val] := by
  induction l generalizing g with
  | nil => simp [foxWordPathBoundary]
  | cons p l ih =>
    rw [foxWordPathBoundary, ih]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.take_zero, ← FreeGroup.one_eq_mk, mul_one,
      List.getElem_cons_zero, Fin.val_succ, List.take_succ_cons, List.getElem_cons_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    have hm : FreeGroup.mk (p :: l.take k.val) =
        foxWordLetter p * FreeGroup.mk (l.take k.val) := by
      rw [← fox_mk_single_letter, FreeGroup.mul_mk]
      rfl
    rw [hm, mul_assoc]

/-- The actual Fox derivative is the finite signed-prefix sum at the identity. -/
theorem fox_mk_prefix_sum i (l : List (α × Bool)) :
    fox i (FreeGroup.mk l) =
      ∑ k : Fin l.length, grp (FreeGroup.mk (l.take k.val)) *
        foxWordIncidence i l[k.val] := by
  rw [← foxWordPathBoundary_one]
  simp [foxWordPathBoundary_prefix_sum]

end FiniteChains
namespace FiniteChains
variable {α : Type*} [DecidableEq α]
  (N : Subgroup (FreeGroup α)) [N.Normal]

/-- Projected Fox coefficients are the signed group-ring incidences at actual word prefixes. -/
theorem coverFox_mk_prefix_sum i l :
    proj N (fox i (FreeGroup.mk l)) =
      ∑ k : Fin l.length,
        if i = l[k.val].1 then
          MonoidAlgebra.single
            (QuotientGroup.mk (FreeGroup.mk (l.take k.val)) *
              if l[k.val].2 then 1 else
                (QuotientGroup.mk (FreeGroup.of l[k.val].1))⁻¹)
            (if l[k.val].2 then 1 else -1)
        else 0 := by
  classical
  rw [fox_mk_prefix_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hi : i = l[k.val].1
  · cases hb : l[k.val].2 <;>
      simp [foxWordIncidence, hi, hb, grp_eq_single]
  · simp [foxWordIncidence, hi]

/-- A translated projected Fox coefficient is the translated signed prefix-incidence sum. -/
theorem coverFox_translated_prefix_sum g
    i l :
    MonoidAlgebra.single g 1 * proj N (fox i (FreeGroup.mk l)) =
      ∑ k : Fin l.length,
        if i = l[k.val].1 then
          MonoidAlgebra.single
            (g * (QuotientGroup.mk (FreeGroup.mk (l.take k.val)) *
              if l[k.val].2 then 1 else
                (QuotientGroup.mk (FreeGroup.of l[k.val].1))⁻¹))
            (if l[k.val].2 then (1 : ℤ) else -1)
        else 0 := by
  classical
  rw [coverFox_mk_prefix_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : i = l[k.val].1 <;>
    simp 

end FiniteChains
namespace FiniteChains.TopologicalSingular
open scoped unitInterval Topology
variable {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]

theorem stationaryEdgeHomotopies_coherent x (tau : Simplex X 2)
    (i j : Fin 3) t (z w : Domain 1)
    (h : stdSimplex.map (SimplexCategory.δ i) z = stdSimplex.map (SimplexCategory.δ j) w) :
    stationaryEdgeHomotopy x (face i tau) (t, z) =
      stationaryEdgeHomotopy x (face j tau) (t, w) := by
  by_cases hij : i = j
  · subst j
    rw [simplex_face_injective i h]
  · obtain ⟨hz, hw⟩ := simplex_face_intersection_boundary i j hij z w h
    rw [stationaryEdgeHomotopy_boundary x _ _ _ hz,
      stationaryEdgeHomotopy_boundary x _ _ _ hw, face_apply, face_apply, h]

/-- Normalize coherently, choosing the identity homotopy whenever the input
triangle already has constant edges. -/
theorem stationaryTriangle_exists x (tau : Simplex X 2) :
    ∃ g : Simplex X 2, ∃ F : tau.Homotopy g,
      (∀ (i : Fin 3) t (z : Domain 1),
        F (t, stdSimplex.map (SimplexCategory.δ i) z) =
          stationaryEdgeHomotopy x (face i tau) (t, z)) ∧
      ((∀ i : Fin 3, face i tau = ContinuousMap.const _ x) → g = tau) := by
  classical
  by_cases htau : ∀ i : Fin 3, face i tau = ContinuousMap.const (Domain 1) x
  · refine ⟨tau, ContinuousMap.Homotopy.refl tau, ?_, fun _ => rfl⟩
    intro i t z
    change tau (stdSimplex.map (SimplexCategory.δ i) z) =
      stationaryEdgeHomotopy x (face i tau) (t, z)
    rw [htau i, stationaryEdgeHomotopy_constant]
    exact congrArg (fun f : Simplex X 1 => f z) (htau i)
  · obtain ⟨g, F, hF⟩ := simplex_face_homotopy_extension tau
      (fun i => (stationaryEdgeHomotopy x (face i tau)).toContinuousMap)
      (stationaryEdgeHomotopies_coherent x tau)
      fun i z => (stationaryEdgeHomotopy x (face i tau)).apply_zero z
    exact ⟨g, F, hF, fun h => (htau h).elim⟩

def stationaryTriangle (x : X) (tau : Simplex X 2) : Simplex X 2 :=
  (stationaryTriangle_exists x tau).choose

def stationaryTriangleHomotopy x (tau : Simplex X 2) :
    tau.Homotopy (stationaryTriangle x tau) :=
  (stationaryTriangle_exists x tau).choose_spec.choose

theorem stationaryTriangleHomotopy_face x (tau : Simplex X 2)
    (i : Fin 3) t (z : Domain 1) :
    stationaryTriangleHomotopy x tau (t, stdSimplex.map (SimplexCategory.δ i) z) =
      stationaryEdgeHomotopy x (face i tau) (t, z) :=
  (stationaryTriangle_exists x tau).choose_spec.choose_spec.1 i t z

theorem stationaryTriangle_face x (tau : Simplex X 2) (i : Fin 3) :
    face i (stationaryTriangle x tau) = ContinuousMap.const _ x := by
  ext z
  have h := stationaryTriangleHomotopy_face x tau i 1 z
  aesop

theorem stationaryTriangle_eq_of_based x (tau : Simplex X 2)
    (h : ∀ i : Fin 3, face i tau = ContinuousMap.const _ x) :
    stationaryTriangle x tau = tau :=
  (stationaryTriangle_exists x tau).choose_spec.choose_spec.2 h

/-- The stationary normalization remains coherent on all four faces of every
singular tetrahedron, by the relative homotopy extension property. -/
theorem stationaryTetrahedron_exists x (tau : Simplex X 3) :
    ∃ T : Simplex X 3, ∀ i : Fin 4, face i T = stationaryTriangle x (face i tau) := by
  obtain ⟨T, F, hF⟩ := compatibleSimplexHomotopyExtension_exists
    _ _
    _ _
    (stationaryTriangleHomotopy_face x) tau
  refine ⟨T, ?_⟩
  intro i
  ext z
  have h := hF i 1 z
  rw [F.apply_one, (stationaryTriangleHomotopy x _).apply_one] at h
  exact h

end FiniteChains.TopologicalSingular
namespace FiniteChains.SingularSubdivision
open CategoryTheory CategoryTheory.Limits TopologicalSingular Set
/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/

/-! # The small singular subcomplex and its quotient

All complexes are defined from the actual singular differential. The
short exact sequence is valid for an arbitrary family of subsets; no
openness or covering assumption is used in this file.
-/

variable {X : Type u} [TopologicalSpace X] {ι : Type v}

def smallBoundary (U : ι → Set X) n :
    smallChains U (n + 1) →ₗ[ℤ] smallChains U n :=
  ((boundary n).comp (smallChains U _).subtype).codRestrict _
    fun c => boundary_mem_small U n c.property

theorem smallBoundary_squared (U : ι → Set X) n :
    (smallBoundary U n).comp (smallBoundary U _) = 0 := by
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  exact boundary_boundary n c.val

end FiniteChains.SingularSubdivision
section
namespace FiniteChains.TopologicalSingular
variable {X : Type u} [TopologicalSpace X]

/-- Subspace chains are precisely chains whose basis simplices stay in the subspace. -/
theorem subChains_eq_supported A n :
    subChains A n = Finsupp.supported ℤ ℤ {σ : Simplex X n | ∀ z, σ z ∈ A} := by
  apply le_antisymm
  · rintro c ⟨b, rfl⟩
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add b c hb hc => aesop
    | single σ r =>
      rw [map_single]
      exact Finsupp.single_mem_supported ℤ r fun z => (σ z).property
  · intro c hc
    exact VertexChains.map_mem_of_supported
      {σ : Simplex X n | ∀ z, σ z ∈ A} _ LinearMap.id 
      (fun σ hσ => single_mem_subChains A n σ 1 hσ) hc

theorem single_mem_range_subChains  (σ : Simplex X n) r :
    Finsupp.single σ r ∈ subChains (Set.range σ) n :=
  single_mem_subChains _ _ _ _ fun z => ⟨z, rfl⟩

/-- A map carried by each basis simplex preserves every subspace chain module. -/
theorem carried_linearMap_mem_subChains  (f : Chain X n →ₗ[ℤ] Chain X k)
    (hf : ∀ σ : Simplex X n, f (Finsupp.single σ 1) ∈ subChains (Set.range σ) k)
    A {c} (hc : c ∈ subChains A n) : f c ∈ subChains A k := by
  rw [subChains_eq_supported] at hc
  apply VertexChains.map_mem_of_supported _ _ f ?_ hc
  intro σ hσ
  exact subChains_mono (by grind) k (hf σ)

end FiniteChains.TopologicalSingular

namespace FiniteChains.SingularSubdivision
open TopologicalSingular
variable {X : Type u} [TopologicalSpace X]

theorem fromModel_mem_subChains A {k l} m
    {c : Chain X k} (hc : c ∈ subChains A k) : fromModel m c ∈ subChains A l := by
  obtain ⟨b, rfl⟩ := hc
  exact ⟨fromModel m b, fromModel_naturality m _ b⟩

/-- A chain with small boundary is replaced by a small chain with the same boundary. Each step
subdivides and corrects the boundary with the subdivision homotopy. -/
theorem exists_small_replacement {ι : Type*} (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) (A : Set X) {n : ℕ} {c : Chain X (n + 1)}
    (hc : c ∈ subChains A (n + 1)) (hb : boundary n c ∈ smallChains U n) :
    ∃ d h, d ∈ smallChains U (n + 1) ∧ d ∈ subChains A (n + 1) ∧ h ∈ subChains A (n + 2) ∧
      boundary (n + 1) h = c - d := by
  have key k : ∃ d h, d ∈ subChains A (n + 1) ∧ h ∈ subChains A (n + 2) ∧
      boundary (n + 1) h = c - d ∧ d - ((subdivide (n + 1))^[k]) c ∈ smallChains U (n + 1) := by
    induction k with
    | zero => exact ⟨c, 0, hc, zero_mem _, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨d, h, hd, hh, e, s⟩ := ih
      have hb' : boundary n c = boundary n d := by
        have := congrArg (boundary n) e
        rwa [boundary_boundary, map_sub, eq_comm, sub_eq_zero] at this
      refine ⟨subdivide _ d - homotopy n (boundary n c), h - homotopy _ d,
        sub_mem (fromModel_mem_subChains A _ hd)
          (fromModel_mem_subChains A _ (boundary_mem_subChains _ n hc)),
        sub_mem hh (fromModel_mem_subChains A _ hd), ?_, ?_⟩
      · rw [map_sub, e, eq_sub_of_add_eq (homotopy_identity_succ n d), hb']
        abel
      · rw [Function.iterate_succ_apply', sub_right_comm, ← map_sub]
        exact sub_mem (fromModel_mem_small U _ s) (fromModel_mem_small U _ hb)
  obtain ⟨k, hk⟩ := exists_subdivision_small U hU hcover _ c
  obtain ⟨d, h, hd, hh, e, s⟩ := key k
  exact ⟨d, h, by simpa using add_mem s hk, hd, hh, e⟩

/-- Every cycle is homologous to a small cycle. -/
theorem exists_small_cycle_representative {ι : Type*} (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) (n : ℕ) (c : Chain X (n + 1)) (hc : boundary n c = 0) :
    ∃ d : Chain X (n + 1), d ∈ smallChains U (n + 1) ∧ boundary n d = 0 ∧
      d - c ∈ LinearMap.range (boundary (n + 1)) := by
  obtain ⟨d, h, hd, -, -, e⟩ := exists_small_replacement U hU hcover Set.univ
    (c := c) (by simp [subChains_eq_supported, Finsupp.mem_supported]) (by simp [hc])
  refine ⟨d, hd, ?_, -h, by rw [map_neg, e, neg_sub]⟩
  have := congrArg (boundary n) e
  rwa [boundary_boundary, map_sub, hc, zero_sub, eq_comm, neg_eq_zero] at this

end FiniteChains.SingularSubdivision

end
namespace FiniteChains.SingularSubdivision
open TopologicalSingular
variable {X : Type u} [TopologicalSpace X] {ι : Type v}

structure SmallRefinementStage (U : ι → Set X) n where
  smallMap : Chain X n →ₗ[ℤ] Chain X n
  homotopyMap : Chain X n →ₗ[ℤ] Chain X _
  small : ∀ c, smallMap c ∈ smallChains U n
  small_support : ∀ σ : Simplex X n,
    smallMap (Finsupp.single σ 1) ∈ subChains (Set.range σ) n
  homotopy_support : ∀ σ : Simplex X n,
    homotopyMap (Finsupp.single σ 1) ∈ subChains (Set.range σ) _
  on_boundary : ∀ c : Chain X _,
    boundary n (homotopyMap (boundary n c)) = boundary n c - smallMap (boundary n c)

def smallRefinementStageZero (U : ι → Set X) (hcover : ∀ x, ∃ i, x ∈ U i) :
    SmallRefinementStage U 0 where
  smallMap := LinearMap.id
  homotopyMap := 0
  small := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => aesop
    | single σ r =>
      obtain ⟨i, hi⟩ := hcover (σ (stdSimplex.vertex 0))
      apply single_mem_small U 0 σ r
      refine ⟨i, fun z => ?_⟩
      letI : Subsingleton (Domain 0) := inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
      rwa [show z = stdSimplex.vertex 0 from Subsingleton.elim _ _]
  small_support σ := single_mem_range_subChains σ 1
  homotopy_support _ := Submodule.zero_mem _
  on_boundary _ := by simp

/-- Correct the boundary first, then subdivide. The correction and homotopy stay
inside the image of the original simplex. -/
theorem smallRefinementStep_exists (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) {n : ℕ} (s : SmallRefinementStage U n)
    (σ : Simplex X (n + 1)) :
    ∃ d : Chain X (n + 1), ∃ h : Chain X (n + 2),
      d ∈ smallChains U (n + 1) ∧ d ∈ subChains (Set.range σ) (n + 1) ∧
      h ∈ subChains (Set.range σ) (n + 2) ∧
      boundary (n + 1) h = Finsupp.single σ 1 - d - s.homotopyMap (boundary n (Finsupp.single σ 1)) := by
  obtain ⟨d, h, hd, hd', hh, e⟩ := exists_small_replacement U hU hcover (Set.range σ)
    (c := Finsupp.single σ 1 - s.homotopyMap (boundary n (Finsupp.single σ 1)))
    (Submodule.sub_mem _ (single_mem_range_subChains σ 1)
      (carried_linearMap_mem_subChains s.homotopyMap s.homotopy_support _
        (boundary_mem_subChains _ n (single_mem_range_subChains σ 1)))) (by
      rw [map_sub, s.on_boundary, sub_sub_cancel]
      exact s.small _)
  exact ⟨d, h, hd, hd', hh, e.trans (sub_right_comm _ _ _)⟩

def smallRefinementNextMap (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) {n} (s : SmallRefinementStage U n) :
    Chain X (n + 1) →ₗ[ℤ] Chain X (n + 1) :=
  Finsupp.linearCombination ℤ fun σ => (smallRefinementStep_exists U hU hcover s σ).choose

def smallRefinementNextHomotopy (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) {n} (s : SmallRefinementStage U n) :
    Chain X (n + 1) →ₗ[ℤ] Chain X (n + 2) :=
  Finsupp.linearCombination ℤ
    fun σ => (smallRefinementStep_exists U hU hcover s σ).choose_spec.choose

theorem smallRefinementNextHomotopy_identity (U : ι → Set X) hU
    hcover {n} s
    c :
    boundary _ (smallRefinementNextHomotopy U hU hcover s c) =
      c - smallRefinementNextMap U hU hcover s c - s.homotopyMap (boundary n c) := DFunLike.congr_fun (by
    apply Finsupp.lhom_ext'
    intro σ
    apply LinearMap.ext_ring
    simp  [smallRefinementNextHomotopy, smallRefinementNextMap]
    grind : (boundary _).comp _ =
      LinearMap.id - _ -
        s.homotopyMap.comp _) c

def smallRefinementStageNext (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) {n} (s : SmallRefinementStage U n) :
    SmallRefinementStage U (n + 1) where
  smallMap := smallRefinementNextMap U hU hcover s
  homotopyMap := smallRefinementNextHomotopy U hU hcover s
  small c := by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => aesop
    | single σ r =>
      dsimp  [smallRefinementNextMap]
      rw [Finsupp.linearCombination_single]
      exact Submodule.smul_mem _ r
        (smallRefinementStep_exists U hU hcover s σ).choose_spec.choose_spec.1
  small_support σ := by
    dsimp  [smallRefinementNextMap]
    rw [Finsupp.linearCombination_single, one_smul]
    grind
  homotopy_support σ := by
    dsimp  [smallRefinementNextHomotopy]
    rw [Finsupp.linearCombination_single, one_smul]
    grind
  on_boundary c := by
    rw [smallRefinementNextHomotopy_identity, boundary_boundary, map_zero, sub_zero]

def smallRefinementStage (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) : (n : ℕ) → SmallRefinementStage U n
  | 0 => smallRefinementStageZero U hcover
  | n + 1 => smallRefinementStageNext U hU hcover (smallRefinementStage U hU hcover n)

def smallRefinement (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) n : Chain X n →ₗ[ℤ] Chain X n :=
  (smallRefinementStage U hU hcover n).smallMap

def smallRefinementHomotopy (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) n : Chain X n →ₗ[ℤ] Chain X (n + 1) :=
  (smallRefinementStage U hU hcover n).homotopyMap

theorem smallRefinement_boundary (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) (n : ℕ) (c : Chain X (n + 1)) :
    boundary n (smallRefinement U hU hcover (n + 1) c) =
      smallRefinement U hU hcover n (boundary n c) := by
  have he := congrArg (boundary n) (show boundary (n + 1) (smallRefinementHomotopy U hU hcover (n + 1) c) =
      c - smallRefinement U hU hcover (n + 1) c -
        smallRefinementHomotopy U hU hcover n (boundary n c) from smallRefinementNextHomotopy_identity U hU hcover _ c)
  rw [boundary_boundary, map_sub, map_sub, smallRefinementHomotopy,
    (smallRefinementStage U hU hcover n).on_boundary] at he
  change 0 = _ -
    (boundary n c - smallRefinement U hU hcover n _) at he
  linear_combination (norm := abel) he

theorem smallRefinement_mem_small (U : ι → Set X) hU
    hcover n c :
    smallRefinement U hU hcover n c ∈ smallChains U n :=
  (smallRefinementStage U hU hcover n).small c

/-- Refinement preserves every subspace, even though the subdivision count may
depend on the individual simplex. -/
theorem smallRefinement_support (U : ι → Set X) hU
    hcover n A {c}
    (hc : c ∈ subChains A n) : smallRefinement U hU hcover n c ∈ subChains A n :=
  carried_linearMap_mem_subChains _ (smallRefinementStage U hU hcover n).small_support A hc

end FiniteChains.SingularSubdivision
namespace FiniteChains.OrderTriangleDisk
open RelativeAttachment Topology
open scoped Classical unitInterval
/-! Explicit disk coordinates for strict order triangles. The bottom
edge of the square is collapsed to vertex 0, while its other three sides
read edges 01, 12, and 02. The map is a quotient on the closed disk and a
homeomorphism on interiors. No orientation of the previously chosen
convex-simplex homeomorphism is assumed. Pending final Lean verification. -/

abbrev Triangle := stdSimplex ℝ (Fin 3)
abbrev Square := Fin 2 → I

def parametrization : C(Square, Triangle) where
  toFun z := ⟨![1 - z 1, z 1 * (1 - z 0),
      z 1 * z 0], by
    constructor
    · intro i
      fin_cases i
      · exact sub_nonneg.mpr (z 1).property.2
      · exact mul_nonneg (z 1).property.1 (sub_nonneg.mpr (z 0).property.2)
      · exact mul_nonneg (z 1).property.1 (z 0).property.1
    · rw [Fin.sum_univ_three]
      dsimp
      ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop

theorem coordinate_sum (z : Triangle) : z.val 0 + z.val 1 + z.val 2 = 1 :=
  (Fin.sum_univ_three z.val).symm.trans z.property.2

theorem remaining_nonneg (z : Triangle) : 0 ≤ 1 - z.val 0 := by
  have hs := coordinate_sum z
  linarith [z.property.1 1, z.property.1 2]

def sectionPoint (z : Triangle) : Square :=
  ![⟨z.val 2 / (1 - z.val 0), by
      constructor
      · exact div_nonneg (z.property.1 2) (remaining_nonneg z)
      · by_cases h : 1 - z.val 0 = 0
        · simp_all
        · apply (div_le_one (lt_of_le_of_ne (remaining_nonneg z) (Ne.symm h))).mpr
          have hs := coordinate_sum z
          linarith [z.property.1 1]⟩,
    ⟨1 - z.val 0, remaining_nonneg z, by linarith [z.property.1 0]⟩]

def SquareInterior (z : Square) : Prop := ∀ i, 0 < (z i : ℝ) ∧ (z i : ℝ) < 1

theorem parametrization_positive_iff z :
    (∀ i, 0 < (parametrization z).val i) ↔ SquareInterior z := by
  constructor
  · intro h
    have h₀ : 0 < 1 - (z 1 : ℝ) := h 0
    have h₁ : 0 < z 1 * (1 - (z 0 : ℝ)) := h 1
    have hxy  :=
      (mul_pos_iff.mp (h 2)).resolve_right
        fun hneg => (not_lt_of_ge (z 1).property.1) hneg.1
    simp_all [SquareInterior]
  · intro h i
    fin_cases i
    · exact sub_pos.mpr (h 1).2
    · exact mul_pos (h 1).1 (sub_pos.mpr (h 0).2)
    · exact mul_pos (h 1).1 (h 0).1

theorem parametrization_injective_off_collapsed_side 
    (hz : (z 1 : ℝ) ≠ 0) (h : parametrization z = parametrization w) : z = w := by
  have hy : z 1 = (w 1 : ℝ) := by
    have he := congrArg (fun t  => t.val 0) h
    change 1 - z 1 = 1 - (w 1 : ℝ) at he
    linarith
  have hx : z 0 = (w 0 : ℝ) := by
    have he := congrArg (fun t  => t.val 2) h
    change z 1 * z 0 = w 1 * (w 0 : ℝ) at he
    grind
  funext i
  apply Subtype.ext
  fin_cases i
  all_goals grind

def squareBallHomeomorph : ClosedUnitBall (Fin 2 → ℝ) ≃ₜ Square where
  toFun x i := ⟨(x.val i + 1) / 2, by
    have hi : |x.val i| ≤ 1 := (norm_le_pi_norm x.val i).trans x.property
    grind⟩
  invFun z := ⟨fun i => 2 * z i - 1, by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Real.norm_eq_abs]
    grind⟩
  left_inv x := by
    ring
  right_inv z := by
    simp
  continuous_toFun := by
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    exact (((continuous_apply i).comp continuous_subtype_val).add continuous_const).div_const 2
  continuous_invFun := by fun_prop

theorem squareBallHomeomorph_interior x :
    SquareInterior (squareBallHomeomorph x) ↔ ‖x.val‖ < 1 := by
  rw [pi_norm_lt_iff zero_lt_one]
  constructor
  · intro h i
    have hi := h i
    apply abs_lt.mpr
    change 0 < _ / 2 ∧ _ / 2 < 1 at hi
    grind
  · intro h i
    have hi := abs_lt.mp (h i)
    change 0 < _ / 2 ∧ _ / 2 < 1
    grind

theorem squareBallHomeomorph_boundary z :
    squareBallHomeomorph (unitBoundaryInclusion _ z) =
      (unitBoundarySquareHomeomorph z).val := rfl

def disk : C(ClosedUnitBall (Fin 2 → ℝ), Triangle) :=
  parametrization.comp squareBallHomeomorph.toContinuousMap

theorem disk_positive_iff x :
    (∀ i, 0 < (disk x).val i) ↔ ‖x.val‖ < 1 :=
  (parametrization_positive_iff _).trans (squareBallHomeomorph_interior x)

theorem disk_isQuotientMap : IsQuotientMap disk :=
  (parametrization.continuous.isClosedMap.isQuotientMap
      parametrization.continuous fun z => ⟨sectionPoint z, by
          apply Subtype.ext
          funext i
          have hs := coordinate_sum z
          by_cases h : 1 - z.val 0 = 0
          · obtain ⟨h₁, h₂⟩ := (by
            have hs := coordinate_sum z
            constructor <;> linarith [z.property.1 1, z.property.1 2] : z.val 1 = 0 ∧ z.val 2 = 0)
            fin_cases i <;> simp [parametrization, sectionPoint, h₂]
            linarith
          · fin_cases i
            · simp [parametrization, sectionPoint]
            · change (1 - z.val 0) * (1 - z.val 2 / _) = z.val 1
              grind
            · change (1 - z.val 0) * (z.val 2 / _) = z.val 2
              grind⟩).comp squareBallHomeomorph.isQuotientMap

theorem disk_injOn_interior : Set.InjOn disk {x | ‖x.val‖ < 1} := by
  intro x hx y _ h
  apply squareBallHomeomorph.injective
  exact parametrization_injective_off_collapsed_side
    (ne_of_gt (((squareBallHomeomorph_interior x).mpr hx) 1).1) h

end FiniteChains.OrderTriangleDisk
