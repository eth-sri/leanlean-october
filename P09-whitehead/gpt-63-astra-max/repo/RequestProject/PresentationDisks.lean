module

public import RequestProject.CellTransfer
public import RequestProject.RoseTopology

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical

namespace FiniteChains.PresModel

open Comb RelativeAttachment
variable {α J : Type} (w : J → List (α × Bool)) (j : J) (hn : 0 < (w j).length)

/-! The actual closed lower ideal of a nonempty relator apex is a genuine
two-dimensional disk. Its strict lower interval is precisely the norm-one
boundary, with the fixed relator-circle parametrization. -/

instance relatorCircle_fintype : Fintype (RelatorCircle w j) :=
  Fintype.ofFinite _

def presConeBallHomeomorph :
    orderNerveRealization (Set.Iic (apexOf w j)) ≃ₜ ClosedUnitBall (Fin 2 → ℝ) := by
  letI := relatorCircle_nonempty w j (List.ne_nil_of_length_pos hn)
  exact lowerConeBallHomeomorph (apexOf w j) (relatorCircleOrderIso w j)
    (relatorCircleBoundaryHomeomorph w j hn)

end FiniteChains.PresModel

namespace FiniteChains.RelativeAttachment.DiskPresentationExtension

open ClassicalGraphModel
variable {A B J K : Type} (f : A ↪ B) (c : J ↪ K) (r : C(BoundaryFamily J (Fin 2 → ℝ), Rose A))
  (s : C(BoundaryFamily K (Fin 2 → ℝ), Rose B)) (h : ∀ z, diskRoseMap f (r z) = s ⟨c z.1, z.2⟩)

/-! A literal inclusion of disk presentations is a relative one-cell
attachment followed by a relative two-cell attachment. The cell sets are
the actual complements of the two injective label maps. All characteristic
disk parameters are preserved, including on the old presentation. -/

abbrev NewGenerators := {b : B // b ∉ Set.range f}

abbrev NewRelators := {k : K // k ∉ Set.range c}

def sourceMap :=
  desc r (boundaryFamilyInclusion J _)
    ((⟨old s (boundaryFamilyInclusion K _), old_continuous ..⟩ : C(Rose B, _)).comp
      (diskRoseMap f))
    ⟨fun d => cell s (boundaryFamilyInclusion K _) ⟨c d.1, d.2⟩,
      continuous_sigma fun j => (cell_continuous s _).comp
        (continuous_sigmaMk (σ := fun _ : K => ClosedUnitBall (Fin 2 → ℝ)) (i := c j))⟩
    fun z => by
      change old s (boundaryFamilyInclusion K (Fin 2 → ℝ)) (diskRoseMap f (r z)) =
        cell s (boundaryFamilyInclusion K (Fin 2 → ℝ)) ⟨c z.1, unitBoundaryInclusion _ z.2⟩
      rw [h]
      exact (cell_boundary s _ (boundaryFamilyInclusion_isClosedEmbedding K _).injective
        ⟨c z.1, z.2⟩).symm

@[simp] theorem sourceMap_old x :
    sourceMap f c r s h (old r (boundaryFamilyInclusion J _) x) =
      old s (boundaryFamilyInclusion K _) (diskRoseMap f x) := rfl

@[simp] theorem sourceMap_cell d :
    sourceMap f c r s h (cell r (boundaryFamilyInclusion J _) d) =
      cell s (boundaryFamilyInclusion K _) ⟨c d.1, d.2⟩ := desc_cell ..

def oneAttaching : C(BoundaryFamily (NewGenerators f) (Fin 1 → ℝ), DiskAttachment r) :=
  ContinuousMap.const _ (old r (boundaryFamilyInclusion J _) (roseVertex A))

def roseDiskIntoOne : C(DiskFamily B (Fin 1 → ℝ), DiskAttachment (oneAttaching f r)) where
  toFun d := if hb : d.1 ∈ Set.range f then
    old (oneAttaching f r) (boundaryFamilyInclusion (NewGenerators f) _)
      (old r (boundaryFamilyInclusion J _)
        (cell (roseAttaching A) (boundaryFamilyInclusion A _) ⟨Classical.choose hb, d.2⟩))
    else cell (oneAttaching f r) (boundaryFamilyInclusion (NewGenerators f) _) ⟨⟨d.1, hb⟩, d.2⟩
  continuous_toFun := by
    apply continuous_sigma
    intro b
    by_cases hb : b ∈ Set.range f
    · simp only [dif_pos hb]
      exact (old_continuous ..).comp ((old_continuous ..).comp
        ((cell_continuous ..).comp
          (continuous_sigmaMk (σ := fun _ : A => ClosedUnitBall (Fin 1 → ℝ))
            (i := Classical.choose hb))))
    · simp only [dif_neg hb]
      exact (cell_continuous ..).comp
        (continuous_sigmaMk (σ := fun _ : NewGenerators f => ClosedUnitBall (Fin 1 → ℝ))
          (i := ⟨b, hb⟩))

def roseIntoOne :=
  desc (roseAttaching B) (boundaryFamilyInclusion B _)
    (ContinuousMap.const _ (old (oneAttaching f r) (boundaryFamilyInclusion (NewGenerators f) _)
      (old r (boundaryFamilyInclusion J _) (roseVertex A))))
    (roseDiskIntoOne f r) (by
      rintro ⟨b, x⟩
      change _ = if hb : b ∈ Set.range f then _ else _
      split_ifs with hb
      · exact congrArg (fun y => old (oneAttaching f r) _ (old r _ y))
          (cell_boundary (roseAttaching A) _
            (boundaryFamilyInclusion_isClosedEmbedding A _).injective
            ⟨Classical.choose hb, x⟩).symm
      · exact (cell_boundary (oneAttaching f r) _
          (boundaryFamilyInclusion_isClosedEmbedding (NewGenerators f) _).injective
          ⟨⟨b, hb⟩, x⟩).symm)

@[simp] theorem roseIntoOne_vertex : roseIntoOne f r (roseVertex B) =
    old (oneAttaching f r) (boundaryFamilyInclusion (NewGenerators f) _)
      (old r (boundaryFamilyInclusion J _) (roseVertex A)) := rfl

theorem roseIntoOne_cell_image a d :
    roseIntoOne f r (cell (roseAttaching B) (boundaryFamilyInclusion B _) ⟨f a, d⟩) =
      old (oneAttaching f r) (boundaryFamilyInclusion (NewGenerators f) _)
        (old r (boundaryFamilyInclusion J _)
          (cell (roseAttaching A) (boundaryFamilyInclusion A _) ⟨a, d⟩)) := by
  erw [desc_cell]
  have hb : f a ∈ Set.range f := ⟨a, rfl⟩
  have ha := f.injective (Classical.choose_spec hb)
  simp only [roseDiskIntoOne, ContinuousMap.coe_mk, dif_pos hb, ha]

theorem roseIntoOne_cell_new b d :
    roseIntoOne f r (cell (roseAttaching B) (boundaryFamilyInclusion B _) ⟨b.val, d⟩) =
      cell (oneAttaching f r) (boundaryFamilyInclusion (NewGenerators f) _) ⟨b, d⟩ := by
  erw [desc_cell]
  simp only [roseDiskIntoOne, ContinuousMap.coe_mk, dif_neg b.property]

theorem roseIntoOne_map x : roseIntoOne f r (diskRoseMap f x) =
    old (oneAttaching f r) (boundaryFamilyInclusion (NewGenerators f) _)
      (old r (boundaryFamilyInclusion J _) x) := by
  obtain ⟨z, rfl⟩ := quotientMap_surjective (roseAttaching A) (boundaryFamilyInclusion A _) x
  cases z with
  | inl a => rfl
  | inr d =>
      erw [diskRoseMap_cell, roseIntoOne_cell_image]
      rfl

def twoAttaching : C(BoundaryFamily (NewRelators c) (Fin 2 → ℝ),
    DiskAttachment (oneAttaching f r)) :=
  (roseIntoOne f r).comp ⟨fun z => s ⟨z.1.val, z.2⟩,
    continuous_sigma fun k => s.continuous.comp
      (continuous_sigmaMk (σ := fun _ : K => UnitBoundary (Fin 2 → ℝ)) (i := k.val))⟩

def oneToTarget :=
  desc (oneAttaching f r) (boundaryFamilyInclusion (NewGenerators f) _)
    (sourceMap f c r s h)
    ⟨fun d => old s (boundaryFamilyInclusion K _)
      (cell (roseAttaching B) (boundaryFamilyInclusion B _) ⟨d.1.val, d.2⟩),
      continuous_sigma fun b => (old_continuous s _).comp
        ((cell_continuous _ _).comp
          (continuous_sigmaMk (σ := fun _ : B => ClosedUnitBall (Fin 1 → ℝ)) (i := b.val)))⟩
    fun z => congrArg (old s _) (cell_boundary (roseAttaching B) _ (boundaryFamilyInclusion_isClosedEmbedding B _).injective ⟨z.1.val, z.2⟩).symm

@[simp] theorem oneToTarget_old x :
    oneToTarget f c r s h (old (oneAttaching f r) (boundaryFamilyInclusion (NewGenerators f) _) x) =
      sourceMap f c r s h x := rfl

@[simp] theorem oneToTarget_cell d :
    oneToTarget f c r s h (cell (oneAttaching f r) (boundaryFamilyInclusion (NewGenerators f) _) d) =
      old s (boundaryFamilyInclusion K _)
        (cell (roseAttaching B) (boundaryFamilyInclusion B _) ⟨d.1.val, d.2⟩) := desc_cell ..

theorem oneToTarget_rose x :
    oneToTarget f c r s h (roseIntoOne f r x) = old s (boundaryFamilyInclusion K _) x := by
  obtain ⟨z, rfl⟩ := quotientMap_surjective (roseAttaching B) (boundaryFamilyInclusion B _) x
  cases z with
  | inl a =>
      rfl
  | inr d =>
      rcases d with ⟨b, d⟩
      by_cases hb : b ∈ Set.range f
      · obtain ⟨a, rfl⟩ := hb
        erw [roseIntoOne_cell_image, oneToTarget_old, sourceMap_old, diskRoseMap_cell]
        rfl
      · erw [roseIntoOne_cell_new f r ⟨b, hb⟩ d, oneToTarget_cell]
        rfl

def extensionToTarget :=
  desc (twoAttaching f c r s) (boundaryFamilyInclusion (NewRelators c) _)
    (oneToTarget f c r s h)
    ⟨fun d => cell s (boundaryFamilyInclusion K _) ⟨d.1.val, d.2⟩,
      continuous_sigma fun k => (cell_continuous s _).comp
        (continuous_sigmaMk (σ := fun _ : K => ClosedUnitBall (Fin 2 → ℝ)) (i := k.val))⟩
    fun z => (oneToTarget_rose f c r s h (s ⟨z.1.val, z.2⟩)).trans
      (cell_boundary s _ (boundaryFamilyInclusion_isClosedEmbedding K _).injective
        ⟨z.1.val, z.2⟩).symm

@[simp] theorem extensionToTarget_old x :
    extensionToTarget f c r s h (old (twoAttaching f c r s)
      (boundaryFamilyInclusion (NewRelators c) _) x) = oneToTarget f c r s h x := rfl

@[simp] theorem extensionToTarget_cell d :
    extensionToTarget f c r s h (cell (twoAttaching f c r s)
      (boundaryFamilyInclusion (NewRelators c) _) d) =
      cell s (boundaryFamilyInclusion K _) ⟨d.1.val, d.2⟩ := desc_cell ..

def sourceIntoExtension :=
  (⟨old (twoAttaching f c r s) (boundaryFamilyInclusion (NewRelators c) _),
    old_continuous ..⟩ : C(DiskAttachment (oneAttaching f r), _)).comp
      ⟨old (oneAttaching f r) (boundaryFamilyInclusion (NewGenerators f) _), old_continuous ..⟩

def relatorDiskIntoExtension :
    C(DiskFamily K (Fin 2 → ℝ), DiskAttachment (twoAttaching f c r s)) where
  toFun d := if hk : d.1 ∈ Set.range c then
    sourceIntoExtension f c r s (cell r (boundaryFamilyInclusion J _) ⟨Classical.choose hk, d.2⟩)
    else cell (twoAttaching f c r s) (boundaryFamilyInclusion (NewRelators c) _) ⟨⟨d.1, hk⟩, d.2⟩
  continuous_toFun := by
    apply continuous_sigma
    intro k
    by_cases hk : k ∈ Set.range c
    · simp only [dif_pos hk]
      exact (sourceIntoExtension f c r s).continuous.comp
        ((cell_continuous r _).comp
          (continuous_sigmaMk (σ := fun _ : J => ClosedUnitBall (Fin 2 → ℝ))
            (i := Classical.choose hk)))
    · simp only [dif_neg hk]
      exact (cell_continuous ..).comp
        (continuous_sigmaMk (σ := fun _ : NewRelators c => ClosedUnitBall (Fin 2 → ℝ))
          (i := ⟨k, hk⟩))

def targetToExtension :=
  desc s (boundaryFamilyInclusion K _)
    ((⟨old (twoAttaching f c r s) (boundaryFamilyInclusion (NewRelators c) _),
      old_continuous ..⟩ : C(DiskAttachment (oneAttaching f r), _)).comp (roseIntoOne f r))
    (relatorDiskIntoExtension f c r s) (by
      rintro ⟨k, a⟩
      change old (twoAttaching f c r s) _ (roseIntoOne f r (s ⟨k, a⟩)) =
        if hk : k ∈ Set.range c then _ else _
      split_ifs with hk
      · have hj := Classical.choose_spec hk
        have hs : s ⟨k, a⟩ = diskRoseMap f (r ⟨Classical.choose hk, a⟩) := by
          rw [h, hj]
        rw [hs, roseIntoOne_map]
        exact congrArg (sourceIntoExtension f c r s)
          (cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J _).injective
            ⟨Classical.choose hk, a⟩).symm
      · exact (cell_boundary (twoAttaching f c r s) _
          (boundaryFamilyInclusion_isClosedEmbedding (NewRelators c) _).injective
          ⟨⟨k, hk⟩, a⟩).symm)

@[simp] theorem targetToExtension_old x :
    targetToExtension f c r s h (old s (boundaryFamilyInclusion K _) x) =
      old (twoAttaching f c r s) (boundaryFamilyInclusion (NewRelators c) _)
        (roseIntoOne f r x) := rfl

theorem targetToExtension_cell_image j d :
    targetToExtension f c r s h (cell s (boundaryFamilyInclusion K _) ⟨c j, d⟩) =
      sourceIntoExtension f c r s (cell r (boundaryFamilyInclusion J _) ⟨j, d⟩) := by
  erw [desc_cell]
  have hk : c j ∈ Set.range c := ⟨j, rfl⟩
  have hj := c.injective (Classical.choose_spec hk)
  simp only [relatorDiskIntoExtension, ContinuousMap.coe_mk, dif_pos hk, hj]

theorem targetToExtension_cell_new k d :
    targetToExtension f c r s h (cell s (boundaryFamilyInclusion K _) ⟨k.val, d⟩) =
      cell (twoAttaching f c r s) (boundaryFamilyInclusion (NewRelators c) _) ⟨k, d⟩ := by
  erw [desc_cell]
  simp only [relatorDiskIntoExtension, ContinuousMap.coe_mk, dif_neg k.property]

theorem targetToExtension_source x :
    targetToExtension f c r s h (sourceMap f c r s h x) = sourceIntoExtension f c r s x := by
  obtain ⟨z, rfl⟩ := quotientMap_surjective r (boundaryFamilyInclusion J _) x
  cases z with
  | inl x =>
      erw [sourceMap_old, targetToExtension_old, roseIntoOne_map]
      rfl
  | inr d =>
      erw [sourceMap_cell, targetToExtension_cell_image]
      rfl

theorem extensionToTarget_source x :
    extensionToTarget f c r s h (sourceIntoExtension f c r s x) = sourceMap f c r s h x := rfl

theorem extensionToTarget_inverse x :
    extensionToTarget f c r s h (targetToExtension f c r s h x) = x := by
  obtain ⟨z, rfl⟩ := quotientMap_surjective s (boundaryFamilyInclusion K _) x
  cases z with
  | inl x =>
      erw [targetToExtension_old, extensionToTarget_old, oneToTarget_rose]
      rfl
  | inr d =>
      rcases d with ⟨k, d⟩
      by_cases hk : k ∈ Set.range c
      · obtain ⟨j, rfl⟩ := hk
        erw [targetToExtension_cell_image, extensionToTarget_source, sourceMap_cell]
        rfl
      · erw [targetToExtension_cell_new f c r s h ⟨k, hk⟩ d, extensionToTarget_cell]
        rfl

theorem targetToExtension_inverse x :
    targetToExtension f c r s h (extensionToTarget f c r s h x) = x := by
  obtain ⟨z, rfl⟩ := quotientMap_surjective (twoAttaching f c r s)
    (boundaryFamilyInclusion (NewRelators c) _) x
  cases z with
  | inl x =>
      obtain ⟨z, rfl⟩ := quotientMap_surjective (oneAttaching f r)
        (boundaryFamilyInclusion (NewGenerators f) _) x
      cases z with
      | inl x =>
          erw [extensionToTarget_source, targetToExtension_source]
          rfl
      | inr d =>
          erw [extensionToTarget_old, oneToTarget_cell, targetToExtension_old,
            roseIntoOne_cell_new]
          rfl
  | inr d =>
      erw [extensionToTarget_cell, targetToExtension_cell_new]
      rfl

def extensionHomeomorph : DiskAttachment (twoAttaching f c r s) ≃ₜ DiskAttachment s where
  toFun := extensionToTarget f c r s h
  invFun := targetToExtension f c r s h
  left_inv := targetToExtension_inverse f c r s h
  right_inv := extensionToTarget_inverse f c r s h
  continuous_toFun := (extensionToTarget f c r s h).continuous
  continuous_invFun := (targetToExtension f c r s h).continuous

def extensionModel : Whitehead.DiskExtensionModel (DiskAttachment r) (DiskAttachment s) where
  oneCells := NewGenerators f
  twoCells := NewRelators c
  oneAttaching := oneAttaching f r
  twoAttaching := twoAttaching f c r s
  comparison := (extensionHomeomorph f c r s h).toHomotopyEquiv

theorem extensionModel_map : (extensionModel f c r s h).map = sourceMap f c r s h := rfl

end FiniteChains.RelativeAttachment.DiskPresentationExtension

namespace FiniteChains.RelativeAttachment.StabilizedDiskPresentation

open ClassicalGraphModel DiskPresentationExtension
open scoped Topology
variable {A J : Type}

/-! Stabilize any literal rose-and-disks model by one fresh generator
and a disk killing exactly that generator. This gives a nonempty alphabet
even when the original graph has no non-tree edges. The homotopy
equivalence is constructed from the actual filled-loop contraction. -/

def oldGenerator : A ↪ A ⊕ PUnit := ⟨Sum.inl, Sum.inl_injective⟩

def oldRelator : J ↪ J ⊕ PUnit := ⟨Sum.inl, Sum.inl_injective⟩

def freshLabelEquiv (A : Type) : {a : A ⊕ PUnit // a ∉ Set.range Sum.inl} ≃ PUnit where
  toFun _ := PUnit.unit
  invFun _ := ⟨Sum.inr PUnit.unit, by simp⟩
  left_inv a := by
    rcases a with ⟨a | u, ha⟩
    · exact (ha ⟨a, rfl⟩).elim
    · rfl
  right_inv _ := Subsingleton.elim ..

variable (r : C(BoundaryFamily J (Fin 2 → ℝ), Rose A))

def attaching : C(BoundaryFamily (J ⊕ PUnit) (Fin 2 → ℝ), Rose (A ⊕ PUnit)) where
  toFun z := match z.1 with
    | Sum.inl j => diskRoseMap Sum.inl (r ⟨j, z.2⟩)
    | Sum.inr _ => diskRoseMap Sum.inr (dummyCircleBoundaryHomeomorph z.2)
  continuous_toFun := by
    apply continuous_sigma
    intro j
    cases j with
    | inl j => exact (diskRoseMap Sum.inl).continuous.comp (r.continuous.comp
        (continuous_sigmaMk (σ := fun _ : J => UnitBoundary (Fin 2 → ℝ))))
    | inr u => exact (diskRoseMap Sum.inr).continuous.comp dummyCircleBoundaryHomeomorph.continuous

abbrev Model := DiskAttachment (attaching r)

theorem attaching_old z :
    diskRoseMap oldGenerator (r z) = attaching r ⟨oldRelator z.1, z.2⟩ := rfl

def extension := DiskPresentationExtension.extensionModel oldGenerator oldRelator r (attaching r)
  (attaching_old r)

def basepoint := old r (boundaryFamilyInclusion J (Fin 2 → ℝ)) (roseVertex A)

def oneHomeomorph :=
  diskAttachmentReindexHomeomorph
    (DiskPresentationExtension.oneAttaching oldGenerator r) (freshLabelEquiv A)

@[simp] theorem oneHomeomorph_old x :
    oneHomeomorph r
      (old (extension r).oneAttaching (boundaryFamilyInclusion (extension r).oneCells (Fin 1 → ℝ)) x) =
        old (dummyOneAttaching (basepoint r)) (boundaryFamilyInclusion PUnit (Fin 1 → ℝ)) x :=
  diskAttachmentReindexHomeomorph_old ..

@[simp] theorem oneHomeomorph_cell d :
    oneHomeomorph r
      (cell (extension r).oneAttaching (boundaryFamilyInclusion (extension r).oneCells (Fin 1 → ℝ)) d) =
        cell (dummyOneAttaching (basepoint r)) (boundaryFamilyInclusion PUnit (Fin 1 → ℝ))
          ⟨PUnit.unit, d.2⟩ := diskAttachmentReindexHomeomorph_cell ..

theorem oneHomeomorph_dummyCircle y :
    oneHomeomorph r
      (DiskPresentationExtension.roseIntoOne oldGenerator r (diskRoseMap Sum.inr y)) =
        dummyLoopMap (basepoint r) y := by
  obtain ⟨z, rfl⟩ := quotientMap_surjective (roseAttaching PUnit)
    (boundaryFamilyInclusion PUnit (Fin 1 → ℝ)) y
  cases z with
  | inl u =>
      cases u
      change oneHomeomorph r (DiskPresentationExtension.roseIntoOne oldGenerator r
        (diskRoseMap Sum.inr (roseVertex PUnit))) = _
      rw [diskRoseMap_vertex, DiskPresentationExtension.roseIntoOne_vertex]
      exact oneHomeomorph_old r (basepoint r)
  | inr d =>
      rcases d with ⟨u, d⟩
      cases u
      change oneHomeomorph r (DiskPresentationExtension.roseIntoOne oldGenerator r
        (diskRoseMap Sum.inr (cell (roseAttaching PUnit) (boundaryFamilyInclusion PUnit _) ⟨PUnit.unit, d⟩))) = _
      rw [diskRoseMap_cell]
      let a : NewGenerators (oldGenerator (A := A)) :=
        ⟨Sum.inr PUnit.unit, by rintro ⟨a, ha⟩; exact Sum.inl_ne_inr ha⟩
      rw [DiskPresentationExtension.roseIntoOne_cell_new oldGenerator r a d]
      exact (oneHomeomorph_cell r ⟨a, d⟩).trans (singletonAttachmentInto_cell (basepoint r)
        (boundaryFamilyInclusion PUnit (Fin 1 → ℝ))
        (boundaryFamilyInclusion_isClosedEmbedding PUnit (Fin 1 → ℝ)).injective
        ⟨PUnit.unit, d⟩).symm

theorem twoAttaching_reindexed z :
    oneHomeomorph r ((extension r).twoAttaching z) =
      dummyTwoAttaching (basepoint r) ⟨PUnit.unit, z.2⟩ := by
  rcases z with ⟨⟨j | u, hj⟩, z⟩
  · exact (hj ⟨j, rfl⟩).elim
  · exact oneHomeomorph_dummyCircle r (dummyCircleBoundaryHomeomorph z)

def twoHomeomorph :=
  attachmentDiagramHomeomorph (extension r).twoAttaching
    (boundaryFamilyInclusion (extension r).twoCells (Fin 2 → ℝ))
    (dummyTwoAttaching (basepoint r)) (boundaryFamilyInclusion PUnit (Fin 2 → ℝ))
    (sigmaLabelHomeomorph (freshLabelEquiv J)).toEquiv
    (oneHomeomorph r)
    (sigmaLabelHomeomorph (freshLabelEquiv J))
    (twoAttaching_reindexed r) (fun _ => rfl)
    (boundaryFamilyInclusion_isClosedEmbedding PUnit (Fin 2 → ℝ)).injective
    (boundaryFamilyInclusion_isClosedEmbedding (extension r).twoCells (Fin 2 → ℝ)).injective

theorem twoHomeomorph_old x :
    twoHomeomorph r (Whitehead.oneTwoAttachmentMap (extension r).oneAttaching
      (extension r).twoAttaching x) = dummyLoopFillingOld (basepoint r) x := rfl

def homotopyEquiv :=
  ((dummyLoopFillingHomotopyEquiv (basepoint r)).trans (twoHomeomorph r).symm.toHomotopyEquiv).trans
    (DiskPresentationExtension.extensionHomeomorph oldGenerator oldRelator r (attaching r)
      (attaching_old r)).toHomotopyEquiv

theorem homotopyEquiv_toFun :
    (homotopyEquiv r).toFun =
      DiskPresentationExtension.sourceMap oldGenerator oldRelator r (attaching r) (attaching_old r) := rfl

end FiniteChains.RelativeAttachment.StabilizedDiskPresentation

namespace FiniteChains.PresModel

/-! The actual topological mapping cylinder in the presentation model
collapses to the subdivided rose. The outer attaching circles are sent
to the exact realization maps reading their prescribed words. -/

open Comb CategoryTheory in
open scoped Topology in
variable {A J : Type} (w : J → List (A × Bool)) in
def presCylinderRealizationHomotopyEquiv :=
  rankOneCylinderRealizationHomotopyEquiv (aHom w) (circleDimension w)
    (circleDimension_strictMono w) (circleDimension_le_one w)

end FiniteChains.PresModel

namespace FiniteChains.Comb

open scoped Topology
open RelativeAttachment
variable {P J : Type} [PartialOrder P] (S : J → P → Prop) (C : J → Type) [∀ j, PartialOrder (C j)]
  [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)]
  (e : ∀ j, C j ≃o StrictBelow (ConeAdj.apex (S := S) j)) {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [ProperSpace E] (b : ∀ j, orderNerveRealization (C j) ≃ₜ UnitBoundary E)

/-! Replace the actual cone pieces by disks and their actual strict
boundaries by spheres, preserving the old inclusion. Circle geometry is
provided separately, one finite link at a time; the collection of cones
need not be finite. -/

def coneAdjLinkOrderIso j :=
  (e j).trans (coneAdjBoundaryOrderIso S j).symm

def coneAdjLinkRealizationHomeomorph j :=
  orderNerveRealizationOrderIso (coneAdjLinkOrderIso S C e j)

def coneAdjSphereHomeomorph j :=
  (coneAdjLinkRealizationHomeomorph S C e j).symm.trans (b j)

def coneAdjBallHomeomorph j :=
  lowerConeBallHomeomorph (ConeAdj.apex j) (e j) (b j)

omit [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)] in
theorem coneAdjLinkRealization_boundary j x :
    orderNerveRealizationMap Subtype.val
        (fun _ _ h => h) (coneAdjLinkRealizationHomeomorph S C e j x) =
      orderNerveRealizationMap (lowerConeBoundary (ConeAdj.apex j) (e j))
        (lowerConeBoundary (ConeAdj.apex j) (e j)).monotone x := by
  change orderNerveRealizationMap Subtype.val (fun _ _ h => h)
      (orderNerveRealizationMap (coneAdjLinkOrderIso S C e j)
        (coneAdjLinkOrderIso S C e j).monotone x) = _
  erw [orderNerveRealizationMap_comp]
  rfl

theorem coneAdjBallHomeomorph_boundary j
    x :
    coneAdjBallHomeomorph S C e b j
        (orderNerveRealizationMap Subtype.val (fun _ _ h => h) x) =
      unitBoundaryInclusion E (coneAdjSphereHomeomorph S C e b j x) := by
  have h := lowerConeBallHomeomorph_boundary (ConeAdj.apex j) (e j) (b j)
    ((coneAdjLinkRealizationHomeomorph S C e j).symm x)
  erw [← coneAdjLinkRealization_boundary, Homeomorph.apply_symm_apply] at h
  exact h

def coneAdjSphereFamilyHomeomorph :=
  sigmaFiberHomeomorph (coneAdjSphereHomeomorph S C e b)

def coneAdjBallFamilyHomeomorph :=
  sigmaFiberHomeomorph (coneAdjBallHomeomorph S C e b)

def coneAdjDiskAttaching :=
  (coneAdjRealizationAttaching S).comp (coneAdjSphereFamilyHomeomorph S C e b).symm.toContinuousMap

omit [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)] [NormedSpace ℝ E] [ProperSpace E] in
theorem coneAdjDiskAttaching_link j x :
    coneAdjDiskAttaching S C e b ⟨j, b j x⟩ =
      coneAdjRealizationAttaching S ⟨j, coneAdjLinkRealizationHomeomorph S C e j x⟩ := by
  have hs : coneAdjSphereFamilyHomeomorph S C e b
      ⟨j, coneAdjLinkRealizationHomeomorph S C e j x⟩ = ⟨j, b j x⟩ := by
    change (⟨j, b j ((coneAdjLinkRealizationHomeomorph S C e j).symm
      (coneAdjLinkRealizationHomeomorph S C e j x))⟩ : BoundaryFamily J E) = _
    erw [Homeomorph.symm_apply_apply]
  change coneAdjRealizationAttaching S
    ((coneAdjSphereFamilyHomeomorph S C e b).symm ⟨j, b j x⟩) = _
  erw [← hs, Homeomorph.symm_apply_apply]

theorem coneAdjRealizationBoundary_injective : Function.Injective (coneAdjRealizationBoundary S) := by
  rintro ⟨j, x⟩ ⟨k, y⟩ h
  have hk : j = k := congrArg Sigma.fst h
  subst k
  exact congrArg (Sigma.mk j) (orderNerveRealizationMap_injective
    Subtype.val (fun _ _ h => h)
    Subtype.val_injective (eq_of_heq (Sigma.mk.inj h).2))

def coneAdjAttachmentDiskHomeomorph :=
  attachmentDiagramHomeomorph
    (coneAdjRealizationAttaching S) (coneAdjRealizationBoundary S)
    (coneAdjDiskAttaching S C e b) (boundaryFamilyInclusion J E)
    (coneAdjSphereFamilyHomeomorph S C e b).toEquiv (Homeomorph.refl _)
    (coneAdjBallFamilyHomeomorph S C e b)
    (fun a => by
      change coneAdjRealizationAttaching S a = coneAdjRealizationAttaching S
        ((coneAdjSphereFamilyHomeomorph S C e b).symm
          (coneAdjSphereFamilyHomeomorph S C e b a))
      erw [Homeomorph.symm_apply_apply])
    (fun a => by
      rcases a with ⟨j, x⟩
      exact congrArg (Sigma.mk j) (coneAdjBallHomeomorph_boundary S C e b j x))
    (boundaryFamilyInclusion_isClosedEmbedding J E).injective
    (coneAdjRealizationBoundary_injective S)

/-- The realization is a genuine family of disks attached to its old part. -/
def coneAdjRealizationDiskHomeomorph :=
  (coneAdjRealizationAttachmentHomeomorph S).symm.trans
    (coneAdjAttachmentDiskHomeomorph S C e b)

@[simp] theorem coneAdjRealizationDiskHomeomorph_old
    x :
    coneAdjRealizationDiskHomeomorph S C e b (coneAdjRealizationOld S x) =
      old (coneAdjDiskAttaching S C e b) (boundaryFamilyInclusion J E) x := by
  erw [← coneAdjRealizationAttachmentHomeomorph_old]
  change coneAdjAttachmentDiskHomeomorph S C e b
    ((coneAdjRealizationAttachmentHomeomorph S).symm
      (coneAdjRealizationAttachmentHomeomorph S _)) = _
  erw [Homeomorph.symm_apply_apply]
  exact attachmentDiagramHomeomorph_old ..

@[simp] theorem coneAdjRealizationDiskHomeomorph_cell
    z :
    coneAdjRealizationDiskHomeomorph S C e b (coneAdjRealizationCell S z) =
      cell (coneAdjDiskAttaching S C e b) (boundaryFamilyInclusion J E)
        (coneAdjBallFamilyHomeomorph S C e b z) := by
  erw [← coneAdjRealizationAttachmentHomeomorph_cell]
  change coneAdjAttachmentDiskHomeomorph S C e b
    ((coneAdjRealizationAttachmentHomeomorph S).symm
      (coneAdjRealizationAttachmentHomeomorph S _)) = _
  erw [Homeomorph.symm_apply_apply]
  exact attachmentDiagramHomeomorph_cell ..

end FiniteChains.Comb

namespace FiniteChains.PresModel

section

open Comb RelativeAttachment
open scoped Topology
variable {A J : Type} (w : J → List (A × Bool)) (hw : ∀ j, w j ≠ [])

section

local instance relatorCircleFintype j : Fintype (RelatorCircle w j) := Fintype.ofFinite _

def presOldCylinderHomeomorph :=
  orderNerveRealizationOrderIso (coneAdjBaseOrderIso (S := circSet w))

def presOldRoseHomotopyEquiv :=
  (presOldCylinderHomeomorph w).toHomotopyEquiv.trans (presCylinderRealizationHomotopyEquiv w)

def presCircleWordMap j :
    C(orderNerveRealization (RelatorCircle w j), orderNerveRealization (Rose A)) :=
  ⟨orderNerveRealizationMap (fun c : RelatorCircle w j => aFun w c.val)
      fun _ _ h => aFun_monotone w h,
    (orderNerveRealizationMap (fun c : RelatorCircle w j => aFun w c.val)
      fun _ _ h => aFun_monotone w h).hom.continuous⟩

theorem presOldRoseHomotopyEquiv_link j
    x :
    presOldRoseHomotopyEquiv w
      (coneAdjRealizationAttaching (circSet w)
        ⟨j, coneAdjLinkRealizationHomeomorph (circSet w)
          (RelatorCircle w) (relatorCircleOrderIso w) j x⟩) =
      presCircleWordMap w j x := by
  have hp c :
      coneAdjBaseOrderIso (coneAdjBoundaryToBase (circSet w) j
        (coneAdjLinkOrderIso (circSet w) (RelatorCircle w) (relatorCircleOrderIso w) j c)) =
      cylOuter (aHom w) c.val := by
    apply ConeAdj.inc_injective
    exact Classical.choose_spec
      (coneAdjBoundaryToBase (circSet w) j
        (coneAdjLinkOrderIso (circSet w) (RelatorCircle w)
          (relatorCircleOrderIso w) j c)).property
  change orderNerveRealizationMap (cylRetr (aHom w)) (cylRetr_monotone (aHom w))
      (orderNerveRealizationMap coneAdjBaseOrderIso
        (coneAdjBaseOrderIso (S := circSet w)).monotone
        (orderNerveRealizationMap (coneAdjBoundaryToBase (circSet w) j)
          (coneAdjBoundaryToBase_monotone (circSet w) j)
          (orderNerveRealizationMap
            (coneAdjLinkOrderIso (circSet w) (RelatorCircle w) (relatorCircleOrderIso w) j)
            (coneAdjLinkOrderIso (circSet w) (RelatorCircle w)
              (relatorCircleOrderIso w) j).monotone x))) = _
  erw [orderNerveRealizationMap_comp, orderNerveRealizationMap_comp,
    orderNerveRealizationMap_comp]
  have hf : (cylRetr (aHom w) ∘ coneAdjBaseOrderIso ∘ coneAdjBoundaryToBase (circSet w) j ∘
      coneAdjLinkOrderIso (circSet w) (RelatorCircle w) (relatorCircleOrderIso w) j) =
        (fun c : RelatorCircle w j => aFun w c.val) := by
    funext c
    simp only [Function.comp_apply, hp]
    rfl
  exact orderNerveRealizationMap_congr _ _ hf x

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  (b : ∀ j, orderNerveRealization (RelatorCircle w j) ≃ₜ UnitBoundary E)

def presCylinderDiskAttaching :=
  coneAdjDiskAttaching (circSet w) (RelatorCircle w) (relatorCircleOrderIso w) b

def presRoseDiskAttaching :=
  (presOldRoseHomotopyEquiv w).toFun.comp (presCylinderDiskAttaching w b)

section

omit [NormedSpace ℝ E] [ProperSpace E]

theorem presRoseDiskAttaching_link j x :
    presRoseDiskAttaching w b ⟨j, b j x⟩ = presCircleWordMap w j x := by
  change presOldRoseHomotopyEquiv w
    (coneAdjDiskAttaching (circSet w) (RelatorCircle w) (relatorCircleOrderIso w) b ⟨j, b j x⟩) = _
  erw [coneAdjDiskAttaching_link]
  exact presOldRoseHomotopyEquiv_link w j x

theorem presRoseDiskAttaching_apply z :
    presRoseDiskAttaching w b z = presCircleWordMap w z.1 ((b z.1).symm z.2) := by
  rcases z with ⟨j, y⟩
  simpa using presRoseDiskAttaching_link w b j ((b j).symm y)

end

/-- Both the cone attachment and the mapping-cylinder collapse are actual
maps; this equivalence has no unproved CW-model comparison as an input. -/
def presRealizationRoseDiskHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (orderNerveRealization (PresPos w))
      (DiskAttachment (presRoseDiskAttaching w b)) := by
  letI := fun j => relatorCircle_nonempty w j (hw j)
  exact (coneAdjRealizationDiskHomeomorph (circSet w) (RelatorCircle w)
    (relatorCircleOrderIso w) b).toHomotopyEquiv.trans
      (diskAttachmentBaseChangeHomotopyEquiv (presCylinderDiskAttaching w b)
        (presOldRoseHomotopyEquiv w))

@[simp] theorem presRealizationRoseDiskHomotopyEquiv_old
    x :
    presRealizationRoseDiskHomotopyEquiv w hw b (coneAdjRealizationOld (circSet w) x) =
      old (presRoseDiskAttaching w b) (boundaryFamilyInclusion J E)
        (presOldRoseHomotopyEquiv w x) := by
  letI := fun j => relatorCircle_nonempty w j (hw j)
  change diskAttachmentBaseChangeHomotopyEquiv _ _
    (coneAdjRealizationDiskHomeomorph _ _ _ _ (coneAdjRealizationOld _ x)) = _
  erw [coneAdjRealizationDiskHomeomorph_old, diskAttachmentBaseChangeHomotopyEquiv_old]
  rfl

end

/-! Specialize the actual cone/disk comparison to the explicit relator
circle geometry. No boundary-homeomorphism input remains in this API. -/

def presCircleBoundaryHomeomorph j :=
  relatorCircleBoundaryHomeomorph w j (List.length_pos_of_ne_nil (hw j))

def actualPresWordAttaching :=
  presRoseDiskAttaching w (presCircleBoundaryHomeomorph w hw)

abbrev ActualPresWordDisks := DiskAttachment (actualPresWordAttaching w hw)

def actualPresWordDiskComparison :=
  presRealizationRoseDiskHomotopyEquiv w hw (presCircleBoundaryHomeomorph w hw)

theorem actualPresWordAttaching_apply z :
    actualPresWordAttaching w hw z =
      presCircleWordMap w z.1 ((presCircleBoundaryHomeomorph w hw z.1).symm z.2) :=
  presRoseDiskAttaching_apply w (presCircleBoundaryHomeomorph w hw) z

theorem actualPresWordAttaching_link j x :
    actualPresWordAttaching w hw ⟨j, presCircleBoundaryHomeomorph w hw j x⟩ =
      presCircleWordMap w j x :=
  presRoseDiskAttaching_link w (presCircleBoundaryHomeomorph w hw) j x

@[simp] theorem actualPresWordDiskComparison_old
    x :
    actualPresWordDiskComparison w hw (coneAdjRealizationOld (circSet w) x) =
      old (actualPresWordAttaching w hw) (boundaryFamilyInclusion J (Fin 2 → ℝ))
        (presOldRoseHomotopyEquiv w x) :=
  presRealizationRoseDiskHomotopyEquiv_old w hw (presCircleBoundaryHomeomorph w hw) x

/-! A presentation realization and a literal bouquet of interval circles
with genuine two-disks have a constructed homotopy equivalence. All cone,
circle and bouquet identifications are instantiated by explicit maps. -/

def classicalPresWordAttaching :=
  (orderRoseRealizationHomeomorph A).toContinuousMap.comp (actualPresWordAttaching w hw)

abbrev ClassicalPresWordDisks := DiskAttachment (classicalPresWordAttaching w hw)

def presClassicalDiskComparison :=
  (actualPresWordDiskComparison w hw).trans
    (diskAttachmentBaseChangeHomotopyEquiv (actualPresWordAttaching w hw)
      (orderRoseRealizationHomeomorph A).toHomotopyEquiv)

theorem classicalPresWordAttaching_link j x :
    classicalPresWordAttaching w hw ⟨j, presCircleBoundaryHomeomorph w hw j x⟩ =
      orderRoseRealizationHomeomorph A (presCircleWordMap w j x) := by
  change orderRoseRealizationHomeomorph A
    (actualPresWordAttaching w hw ⟨j, presCircleBoundaryHomeomorph w hw j x⟩) = _
  rw [actualPresWordAttaching_link]

end

open scoped unitInterval Topology
open Comb RelativeAttachment ContinuousEdgeWords ClassicalGraphModel
variable {A J : Type} (w : J → List (A × Bool)) (j : J) (hn : 0 < (w j).length)

/-! Match the canonical relator-circle parametrization with the actual
finite edge-word attaching loop. -/

def presReadTraversal : Path (orderRoseBase A) (orderRoseBase A) where
  toFun t := presCircleWordMap w j (relatorCircleTraversal w j hn t)
  continuous_toFun := (presCircleWordMap w j).continuous.comp
    (relatorCircleTraversal w j hn).continuous
  source' := by
    erw [(relatorCircleTraversal w j hn).source]
    exact realizedMap_vertex (fun c : RelatorCircle w j => aFun w c.val)
      (fun _ _ h => aFun_monotone w h) (relatorCircleEnumeration w j hn 0)
  target' := by
    erw [(relatorCircleTraversal w j hn).target]
    exact realizedMap_vertex (fun c : RelatorCircle w j => aFun w c.val)
      (fun _ _ h => aFun_monotone w h) (relatorCircleEnumeration w j hn 0)

theorem presReadTraversal_homotopic_word :
    (presReadTraversal w j hn).Homotopic (orderRoseRead (w j)) := by
  let f :=
    (orderNerveRealizationMap (aFun w) (aFun_monotone w)).hom
  have hb :=
    (realizedMap_vertex (aFun w) (aFun_monotone w) (circleWordVertex w j hn 0)).symm
  have H := ((circleFullLoop_homotopic_word w j hn).map f).pathCast hb hb
  have hleft : ((circleFullLoop w j hn).map f.continuous).cast hb hb =
      presReadTraversal w j hn := by
    apply Path.ext
    funext t
    change orderNerveRealizationMap (aFun w) (aFun_monotone w) (circleFullLoop w j hn t) = _
    erw [← circleTraversal_to_full, orderNerveRealizationMap_comp]
    rfl
  have hright : ((affineOrderWordPath (circLoop w j) (circleWordValid w j hn)).map f.continuous).cast hb hb =
      affineOrderWordPath (roseWord (w j)) (roseWord_valid (w j)) := by
    apply Path.ext
    funext t
    change orderNerveRealizationMap (aFun w) (aFun_monotone w)
      (affineOrderWordPath (circLoop w j) (circleWordValid w j hn) t) = _
    erw [affineOrderWordPath_map]
    have wordEq {l m : List ((orderCx (Rose A)).E × Bool)} {a b : Rose A}
        (hl : IsPath (orderCx (Rose A)).src (orderCx (Rose A)).tgt l a b)
        (hm : IsPath (orderCx (Rose A)).src (orderCx (Rose A)).tgt m a b) (he : l = m) :
        affineOrderWordPath l hl t = affineOrderWordPath m hm t := by
      subst m
      rfl
    exact wordEq _ _ (mapPath_aFun_circLoop w j)
  erw [hleft, hright] at H
  exact H.trans (roseWord_homotopic_read (w j))

def classicalPresReadTraversal :=
  ((presReadTraversal w j hn).map (orderRoseRealizationHomeomorph A).continuous).cast
    (orderRoseRealizationHomeomorph_base A).symm (orderRoseRealizationHomeomorph_base A).symm

theorem classicalPresReadTraversal_homotopic_word :
    (classicalPresReadTraversal w j hn).Homotopic (classicalRoseRead (w j)) := by
  have H := ((presReadTraversal_homotopic_word w j hn).map
    (orderRoseRealizationHomeomorph A).toContinuousMap).pathCast
    (orderRoseRealizationHomeomorph_base A).symm (orderRoseRealizationHomeomorph_base A).symm
  have he : ((orderRoseRead (w j)).map (orderRoseRealizationHomeomorph A).continuous).cast
      (orderRoseRealizationHomeomorph_base A).symm (orderRoseRealizationHomeomorph_base A).symm =
        classicalRoseRead (w j) := by
    apply Path.ext
    funext t
    exact orderRoseRead_classical (w j) t
  rwa [he] at H

variable (hw : ∀ j, w j ≠ [])

def classicalPresCellBoundary :=
  (classicalPresWordAttaching w hw).comp
    ⟨fun z : UnitBoundary (Fin 2 → ℝ) => ⟨j, z⟩, by
      exact continuous_sigmaMk («σ» := fun _ : J => UnitBoundary (Fin 2 → ℝ)) (i := j)⟩

theorem squareLoopDesc_classicalPresReadTraversal :
    squareLoopDesc (classicalPresReadTraversal w j (List.length_pos_of_ne_nil (hw j))) =
      (classicalPresCellBoundary w j hw).comp unitBoundarySquareHomeomorph.symm.toContinuousMap := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨t, rfl⟩ := squareBoundaryTraversal_surjective z
  erw [squareLoopDesc_traversal]
  have hb := (relatorCircleCycle w j (List.length_pos_of_ne_nil (hw j))).boundaryHomeomorph_traversal t
  change relatorCircleBoundaryHomeomorph w j (List.length_pos_of_ne_nil (hw j))
    (relatorCircleTraversal w j (List.length_pos_of_ne_nil (hw j)) t) =
      unitBoundarySquareHomeomorph.symm (squareBoundaryTraversal t) at hb
  change orderRoseRealizationHomeomorph A
    (presCircleWordMap w j (relatorCircleTraversal w j (List.length_pos_of_ne_nil (hw j)) t)) =
      classicalPresWordAttaching w hw
        ⟨j, unitBoundarySquareHomeomorph.symm (squareBoundaryTraversal t)⟩
  erw [← hb]
  exact (classicalPresWordAttaching_link w hw j _).symm

/-- The actual canonical disk attaching map reads exactly its word,
up to endpoint-preserving reparametrization of the traversal. -/
theorem classicalPresWordAttaching_homotopic_read :
    (classicalPresCellBoundary w j hw).Homotopic
      ((squareLoopDesc (classicalRoseRead (w j))).comp unitBoundarySquareHomeomorph.toContinuousMap) := by
  have H := squareLoopDesc_homotopic
    (classicalPresReadTraversal_homotopic_word w j (List.length_pos_of_ne_nil (hw j)))
  erw [squareLoopDesc_classicalPresReadTraversal w j hw] at H
  have H' := H.comp (ContinuousMap.Homotopic.refl unitBoundarySquareHomeomorph.toContinuousMap)
  simp_all

end FiniteChains.PresModel

namespace FiniteChains.PresModel.PresWordEmbedding

section

open Comb

section

open scoped Topology
variable {A B J K : Type} {w : J → List (A × Bool)} {v : K → List (B × Bool)}
  (h : PresWordEmbedding w v)

/-! Restrict a literal presentation-word embedding to each actual
relator circle. Positions, cyclic indices, and the letter-reading map
are retained exactly. -/

def relatorCircleMap j : RelatorCircle w j ↪o RelatorCircle v (h.cell j) where
  toFun x := ⟨h.circleFun x.val, by
    constructor
    · exact congrArg h.cell x.property.1
    · change x.val.2.1 < (v (h.cell j)).length
      erw [h.word_length]
      exact x.property.2⟩
  inj' := fun _ _ he => Subtype.ext (h.circleFun_injective (congrArg Subtype.val he))
  map_rel_iff' := h.circleFun_le_iff ..

@[simp] theorem relatorCircleMap_index j x :
    (relatorCircleIndexEquiv v (h.cell j) (h.relatorCircleMap j x)).val =
      (relatorCircleIndexEquiv w j x).val := rfl

theorem relatorCircleMap_surjective j : Function.Surjective (h.relatorCircleMap j) := by
  intro y
  let k : Fin (w j).length := ⟨y.val.2.1, by
    simpa [h.word_length] using y.property.2⟩
  refine ⟨relatorCirclePoint w j k y.val.2.2, ?_⟩
  apply Subtype.ext <;> exact Prod.ext y.property.1.symm rfl

def relatorCircleOrderIso j : RelatorCircle w j ≃o RelatorCircle v (h.cell j) where
  toEquiv := Equiv.ofBijective (h.relatorCircleMap j)
    ⟨(h.relatorCircleMap j).injective, h.relatorCircleMap_surjective j⟩
  map_rel_iff' := (h.relatorCircleMap j).le_iff_le

def relatorCircleRealizationMap j :
    C(orderNerveRealization (RelatorCircle w j), orderNerveRealization (RelatorCircle v (h.cell j))) :=
  ⟨orderNerveRealizationMap (h.relatorCircleMap j) (h.relatorCircleMap j).monotone,
    (orderNerveRealizationMap (h.relatorCircleMap j) (h.relatorCircleMap j).monotone).hom.continuous⟩

theorem presCircleWordMap_natural j x :
    orderNerveRealizationMap h.roseMap h.roseMap.monotone (presCircleWordMap w j x) =
      presCircleWordMap v (h.cell j) (h.relatorCircleRealizationMap j x) := by
  change orderNerveRealizationMap h.roseMap h.roseMap.monotone
      (orderNerveRealizationMap (fun c : RelatorCircle w j => aFun w c.val)
        (fun _ _ h => aFun_monotone w h) x) =
    orderNerveRealizationMap (fun c : RelatorCircle v (h.cell j) => aFun v c.val)
      (fun _ _ h => aFun_monotone v h)
      (orderNerveRealizationMap (h.relatorCircleMap j) (h.relatorCircleMap j).monotone x)
  erw [orderNerveRealizationMap_comp, orderNerveRealizationMap_comp]
  have hf : (h.roseMap ∘ (fun c : RelatorCircle w j => aFun w c.val)) =
      ((fun c : RelatorCircle v (h.cell j) => aFun v c.val) ∘ h.relatorCircleMap j) := by
    funext c
    exact (h.attaching_map c.val).symm
  simp_all

end

variable {A B J K : Type} {w : J → List (A × Bool)} {v : K → List (B × Bool)}
  (h : PresWordEmbedding w v)

/-! Literal presentation inclusions preserve the actual boundary-circle
parametrization exactly. -/

theorem relatorCircleSize_eq j :
    relatorCircleSize w j = relatorCircleSize v (h.cell j) := by
  simp [relatorCircleSize, h.word_length]

theorem relatorCircleEnumeration_natural j
    hw hv
    i :
    h.relatorCircleMap j (relatorCircleEnumeration w j hw i) =
      relatorCircleEnumeration v (h.cell j) hv
        (Fin.cast (congrArg (fun n => n + 2) (h.relatorCircleSize_eq j)) i) := rfl

/-- The actual boundary coordinates of every retained cell commute with
the literal presentation inclusion. -/
theorem relatorCircleBoundaryHomeomorph_natural j
    hw hv
    x :
    relatorCircleBoundaryHomeomorph v (h.cell j) hv
      (h.relatorCircleRealizationMap j x) =
        relatorCircleBoundaryHomeomorph w j hw x := (relatorCircleCycle w j hw).boundaryHomeomorph_natural_cast
    (relatorCircleCycle v (h.cell j) hv) (h.relatorCircleSize_eq j)
    (h.relatorCircleMap j) (h.relatorCircleMap j).monotone
    (h.relatorCircleEnumeration_natural j hw hv) x

theorem relatorCircleBoundaryHomeomorph_symm_natural j
    hw hv
    z :
    h.relatorCircleRealizationMap j ((relatorCircleBoundaryHomeomorph w j hw).symm z) =
      (relatorCircleBoundaryHomeomorph v (h.cell j) hv).symm z := by
  apply (relatorCircleBoundaryHomeomorph v (h.cell j) hv).injective
  simp_all [h.relatorCircleBoundaryHomeomorph_natural]

end

section

open Comb RelativeAttachment ClassicalGraphModel
open scoped Topology
variable {A B J K : Type} {w : J → List (A × Bool)} {v : K → List (B × Bool)}
  (h : PresWordEmbedding w v) (hw : ∀ j, w j ≠ []) (hv : ∀ k, v k ≠ [])

/-! The actual attaching maps and disk-model maps commute with literal
presentation-word embeddings. Circle-coordinate compatibility is proved
by the explicit traversal, rather than supplied as an extra hypothesis. -/

theorem actualPresWordAttaching_natural z :
    orderNerveRealizationMap h.roseMap h.roseMap.monotone (actualPresWordAttaching w hw z) =
      actualPresWordAttaching v hv ⟨h.cell z.1, z.2⟩ := by
  rcases z with ⟨j, a⟩
  rw [actualPresWordAttaching_apply, actualPresWordAttaching_apply]
  have hs := h.relatorCircleBoundaryHomeomorph_symm_natural j
    (List.length_pos_of_ne_nil (hw j)) (List.length_pos_of_ne_nil (hv (h.cell j))) a
  erw [← hs]
  exact h.presCircleWordMap_natural j _

theorem classicalPresWordAttaching_natural z :
    diskRoseMap h.gen (classicalPresWordAttaching w hw z) =
      classicalPresWordAttaching v hv ⟨h.cell z.1, z.2⟩ := by
  change diskRoseMap h.gen (orderRoseRealizationHomeomorph A (actualPresWordAttaching w hw z)) =
    orderRoseRealizationHomeomorph B (actualPresWordAttaching v hv ⟨h.cell z.1, z.2⟩)
  rw [← orderRoseRealizationHomeomorph_natural, h.actualPresWordAttaching_natural]

def orderRoseMapContinuous :=
  (orderNerveRealizationMap h.roseMap h.roseMap.monotone).hom

def wordDiskCellMap : C(DiskFamily J (Fin 2 → ℝ), ActualPresWordDisks v hv) :=
  (⟨RelativeAttachment.cell (actualPresWordAttaching v hv) (boundaryFamilyInclusion K (Fin 2 → ℝ)),
    cell_continuous ..⟩ : C(DiskFamily K (Fin 2 → ℝ), _)).comp
      ⟨fun d => ⟨h.cell d.1, d.2⟩, continuous_sigma fun j => continuous_sigmaMk
          (σ := fun _ : K => ClosedUnitBall (Fin 2 → ℝ)) (i := h.cell j)⟩

def wordDiskMap :=
  desc (actualPresWordAttaching w hw) (boundaryFamilyInclusion J (Fin 2 → ℝ))
    ((⟨old (actualPresWordAttaching v hv) (boundaryFamilyInclusion K (Fin 2 → ℝ)),
      old_continuous ..⟩ : C(orderNerveRealization (PresModel.Rose B), _)).comp
        h.orderRoseMapContinuous)
    (h.wordDiskCellMap hv)
    fun a => by
      change old (actualPresWordAttaching v hv) (boundaryFamilyInclusion K (Fin 2 → ℝ))
        (orderNerveRealizationMap h.roseMap h.roseMap.monotone
        (actualPresWordAttaching w hw a)) =
          RelativeAttachment.cell _ _ (boundaryFamilyInclusion K (Fin 2 → ℝ) ⟨h.cell a.1, a.2⟩)
      rw [cell_boundary _ _ (boundaryFamilyInclusion_isClosedEmbedding K (Fin 2 → ℝ)).injective,
        h.actualPresWordAttaching_natural]

@[simp] theorem wordDiskMap_old x :
    h.wordDiskMap hw hv (old (actualPresWordAttaching w hw) (boundaryFamilyInclusion J (Fin 2 → ℝ)) x) =
      old (actualPresWordAttaching v hv) (boundaryFamilyInclusion K (Fin 2 → ℝ))
        (orderNerveRealizationMap h.roseMap h.roseMap.monotone x) := rfl

@[simp] theorem wordDiskMap_cell d :
    h.wordDiskMap hw hv (RelativeAttachment.cell (actualPresWordAttaching w hw) (boundaryFamilyInclusion J (Fin 2 → ℝ)) d) =
      RelativeAttachment.cell (actualPresWordAttaching v hv) (boundaryFamilyInclusion K (Fin 2 → ℝ))
        ⟨h.cell d.1, d.2⟩ := desc_cell ..

def classicalWordDiskMap :=
  desc (classicalPresWordAttaching w hw) (boundaryFamilyInclusion J (Fin 2 → ℝ))
    ((⟨old (classicalPresWordAttaching v hv) (boundaryFamilyInclusion K (Fin 2 → ℝ)),
      old_continuous ..⟩ : C(ClassicalGraphModel.Rose B, _)).comp (diskRoseMap h.gen))
    ((⟨RelativeAttachment.cell (classicalPresWordAttaching v hv) (boundaryFamilyInclusion K (Fin 2 → ℝ)),
      cell_continuous ..⟩ : C(DiskFamily K (Fin 2 → ℝ), _)).comp
        ⟨fun d => ⟨h.cell d.1, d.2⟩, continuous_sigma fun j => continuous_sigmaMk
          (σ := fun _ : K => ClosedUnitBall (Fin 2 → ℝ)) (i := h.cell j)⟩)
    fun a => by
      change old (classicalPresWordAttaching v hv) (boundaryFamilyInclusion K (Fin 2 → ℝ))
        (diskRoseMap h.gen (classicalPresWordAttaching w hw a)) =
        RelativeAttachment.cell _ _ (boundaryFamilyInclusion K (Fin 2 → ℝ) ⟨h.cell a.1, a.2⟩)
      rw [cell_boundary _ _ (boundaryFamilyInclusion_isClosedEmbedding K (Fin 2 → ℝ)).injective,
        h.classicalPresWordAttaching_natural]

@[simp] theorem classicalWordDiskMap_old x :
    h.classicalWordDiskMap hw hv
      (old (classicalPresWordAttaching w hw) (boundaryFamilyInclusion J (Fin 2 → ℝ)) x) =
      old (classicalPresWordAttaching v hv) (boundaryFamilyInclusion K (Fin 2 → ℝ))
        (diskRoseMap h.gen x) := rfl

@[simp] theorem classicalWordDiskMap_cell d :
    h.classicalWordDiskMap hw hv
      (RelativeAttachment.cell (classicalPresWordAttaching w hw) (boundaryFamilyInclusion J (Fin 2 → ℝ)) d) =
      RelativeAttachment.cell (classicalPresWordAttaching v hv) (boundaryFamilyInclusion K (Fin 2 → ℝ))
        ⟨h.cell d.1, d.2⟩ := desc_cell ..

end

open Comb RelativeAttachment
variable {A B J K : Type} {w : J → List (A × Bool)} {v : K → List (B × Bool)}
  (h : PresWordEmbedding w v) (j : J)

/-! A literal presentation embedding preserves the actual parameters of
each old cone disk as soon as its circle parametrization is preserved. -/

def coneLowerMap : Set.Iic (apexOf w j) ↪o Set.Iic (apexOf v (h.cell j)) where
  toFun x := ⟨h.posMap x.val, h.posMap.monotone x.property⟩
  inj' := fun _ _ he => Subtype.ext (h.posMap.injective (congrArg Subtype.val he))
  map_rel_iff' := h.posMap.le_iff_le

theorem coneLowerMap_withTop p :
    h.coneLowerMap j (lowerConeOrderIso (apexOf w j) (PresModel.relatorCircleOrderIso w j) p) =
      lowerConeOrderIso (apexOf v (h.cell j)) (PresModel.relatorCircleOrderIso v (h.cell j))
        ((h.relatorCircleOrderIso j).withTopCongr p) := by
  induction p using WithTop.recTopCoe <;> rfl

theorem coneLowerMap_realization_withTop x :
    orderNerveRealizationMap (h.coneLowerMap j) (h.coneLowerMap j).monotone
      (orderNerveRealizationOrderIso
        (lowerConeOrderIso (apexOf w j) (PresModel.relatorCircleOrderIso w j)) x) =
      orderNerveRealizationOrderIso
        (lowerConeOrderIso (apexOf v (h.cell j)) (PresModel.relatorCircleOrderIso v (h.cell j)))
        (orderNerveRealizationOrderIso (h.relatorCircleOrderIso j).withTopCongr x) := by
  erw [orderNerveRealizationMap_comp, orderNerveRealizationMap_comp]
  have hf : (h.coneLowerMap j ∘
      lowerConeOrderIso (apexOf w j) (PresModel.relatorCircleOrderIso w j)) =
      (lowerConeOrderIso (apexOf v (h.cell j)) (PresModel.relatorCircleOrderIso v (h.cell j)) ∘
        (h.relatorCircleOrderIso j).withTopCongr) :=
    funext (h.coneLowerMap_withTop j)
  simp_all

variable (hn : 0 < (w j).length) (hn' : 0 < (v (h.cell j)).length)
local instance sourceCircleFintype : Fintype (RelatorCircle w j) := Fintype.ofFinite _
local instance targetCircleFintype : Fintype (RelatorCircle v (h.cell j)) := Fintype.ofFinite _

theorem presConeBallHomeomorph_natural_of_boundary
    (hb : ∀ x, relatorCircleBoundaryHomeomorph v (h.cell j) hn'
      (h.relatorCircleRealizationMap j x) = relatorCircleBoundaryHomeomorph w j hn x)
    x :
    presConeBallHomeomorph v (h.cell j) hn'
      (orderNerveRealizationMap (h.coneLowerMap j) (h.coneLowerMap j).monotone x) =
      presConeBallHomeomorph w j hn x := by
  letI := relatorCircle_nonempty w j (List.ne_nil_of_length_pos hn)
  letI :=
    relatorCircle_nonempty v (h.cell j) (List.ne_nil_of_length_pos hn')
  let e₀ := orderNerveRealizationOrderIso
    (lowerConeOrderIso (apexOf w j) (PresModel.relatorCircleOrderIso w j))
  obtain ⟨y, rfl⟩ := e₀.surjective x
  rw [coneLowerMap_realization_withTop]
  change orderNerveWithTopBallHomeomorph (relatorCircleBoundaryHomeomorph v (h.cell j) hn')
      ((orderNerveRealizationOrderIso
        (lowerConeOrderIso (apexOf v (h.cell j)) (PresModel.relatorCircleOrderIso v (h.cell j)))).symm
        (orderNerveRealizationOrderIso
          (lowerConeOrderIso (apexOf v (h.cell j)) (PresModel.relatorCircleOrderIso v (h.cell j)))
          (orderNerveRealizationOrderIso (h.relatorCircleOrderIso j).withTopCongr y))) =
    orderNerveWithTopBallHomeomorph (relatorCircleBoundaryHomeomorph w j hn) (e₀.symm (e₀ y))
  simpa using orderNerveWithTopBallHomeomorph_natural (h.relatorCircleOrderIso j) (relatorCircleBoundaryHomeomorph w j hn) (relatorCircleBoundaryHomeomorph v (h.cell j) hn') hb y

theorem presConeBallHomeomorph_natural
    x :
    presConeBallHomeomorph v (h.cell j) hn'
      (orderNerveRealizationMap (h.coneLowerMap j) (h.coneLowerMap j).monotone x) =
      presConeBallHomeomorph w j hn x :=
  h.presConeBallHomeomorph_natural_of_boundary j hn hn'
    (h.relatorCircleBoundaryHomeomorph_natural j hn hn') x

end FiniteChains.PresModel.PresWordEmbedding

namespace FiniteChains.PresModel

open Comb RelativeAttachment
open scoped Topology
variable {A B J K : Type} {w : J → List (A × Bool)} {v : K → List (B × Bool)}

/-! Naturality of the entire presentation-to-disk-model comparison.
The proof uses the actual old/cone quotient cover and the actual radial
disk coordinates; no relative-model comparison is assumed. -/

theorem actualPresWordDiskComparison_cone hw j
    x :
    actualPresWordDiskComparison w hw (coneAdjRealizationCell (circSet w) ⟨j, x⟩) =
      RelativeAttachment.cell (actualPresWordAttaching w hw) (boundaryFamilyInclusion J (Fin 2 → ℝ))
        ⟨j, presConeBallHomeomorph w j (List.length_pos_of_ne_nil (hw j)) x⟩ := by
  letI := fun j => relatorCircle_nonempty w j (hw j)
  change diskAttachmentBaseChangeHomotopyEquiv _ _
    (coneAdjRealizationDiskHomeomorph _ _ _ _ (coneAdjRealizationCell _ ⟨j, x⟩)) = _
  erw [coneAdjRealizationDiskHomeomorph_cell, diskAttachmentBaseChangeHomotopyEquiv_cell]
  rfl

namespace PresWordEmbedding

variable (h : PresWordEmbedding w v)

def cylinderMap : CylBase w →o CylBase v where
  toFun
    | .inl r => .inl (h.roseMap r)
    | .inr c => .inr (h.circleMap c)
  monotone' := by
    intro p q hpq
    have H := h.posMap.monotone (show (ConeAdj.inc p) ≤ ConeAdj.inc q from hpq)
    cases p <;> cases q <;> exact H

theorem cylinderMap_inc p :
    ConeAdj.inc (h.cylinderMap p) = h.posMap (ConeAdj.inc p) := by
  cases p <;> rfl

theorem cylinderRetr_natural p :
    cylRetr (aHom v) (h.cylinderMap p) = h.roseMap (cylRetr (aHom w) p) := by
  cases p with
  | inl r => rfl
  | inr c => exact h.attaching_map c

def oldPartMap : ConeAdjBase (circSet w) →o ConeAdjBase (circSet v) where
  toFun x := ⟨h.posMap x.val, by
    obtain ⟨p, hp⟩ := x.property
    erw [← hp]
    exact ⟨h.cylinderMap p, h.cylinderMap_inc p⟩⟩
  monotone' := fun _ _ hxy => h.posMap.monotone hxy

theorem oldPartMap_baseOrderIso x :
    coneAdjBaseOrderIso (h.oldPartMap x) = h.cylinderMap (coneAdjBaseOrderIso x) := by
  apply ConeAdj.inc_injective
  erw [h.cylinderMap_inc]
  exact (Classical.choose_spec (h.oldPartMap x).property).trans
    (congrArg h.posMap (Classical.choose_spec x.property)).symm

theorem realization_old_natural x :
    orderNerveRealizationMap h.posMap h.posMap.monotone (coneAdjRealizationOld (circSet w) x) =
      coneAdjRealizationOld (circSet v)
        (orderNerveRealizationMap h.oldPartMap h.oldPartMap.monotone x) := by
  change orderNerveRealizationMap _ _ (orderNerveRealizationMap _ _ x) =
    orderNerveRealizationMap _ _ (orderNerveRealizationMap _ _ x)
  erw [orderNerveRealizationMap_comp, orderNerveRealizationMap_comp]
  rfl

theorem oldRoseCollapse_natural x :
    presOldRoseHomotopyEquiv v (orderNerveRealizationMap h.oldPartMap h.oldPartMap.monotone x) =
      orderNerveRealizationMap h.roseMap h.roseMap.monotone (presOldRoseHomotopyEquiv w x) := by
  change orderNerveRealizationMap (cylRetr (aHom v)) (cylRetr_monotone (aHom v))
      (orderNerveRealizationMap coneAdjBaseOrderIso
        (coneAdjBaseOrderIso (S := circSet v)).monotone
        (orderNerveRealizationMap h.oldPartMap h.oldPartMap.monotone x)) =
    orderNerveRealizationMap h.roseMap h.roseMap.monotone
      (orderNerveRealizationMap (cylRetr (aHom w)) (cylRetr_monotone (aHom w))
        (orderNerveRealizationMap coneAdjBaseOrderIso
          (coneAdjBaseOrderIso (S := circSet w)).monotone x))
  simp only [orderNerveRealizationMap_comp]
  have hf : (cylRetr (aHom v) ∘ coneAdjBaseOrderIso ∘ h.oldPartMap) =
      (h.roseMap ∘ cylRetr (aHom w) ∘ coneAdjBaseOrderIso) := by
    grind [h.oldPartMap_baseOrderIso, h.cylinderRetr_natural]
  simp_all

theorem realization_cone_natural j x :
    orderNerveRealizationMap h.posMap h.posMap.monotone (coneAdjRealizationCell (circSet w) ⟨j, x⟩) =
      coneAdjRealizationCell (circSet v)
        ⟨h.cell j, orderNerveRealizationMap (h.coneLowerMap j) (h.coneLowerMap j).monotone x⟩ := by
  change orderNerveRealizationMap _ _ (orderNerveRealizationMap _ _ x) =
    orderNerveRealizationMap _ _ (orderNerveRealizationMap _ _ x)
  erw [orderNerveRealizationMap_comp, orderNerveRealizationMap_comp]
  rfl

variable (hw : ∀ j, w j ≠ []) (hv : ∀ k, v k ≠ [])

theorem actualPresWordDiskComparison_natural x :
    actualPresWordDiskComparison v hv (orderNerveRealizationMap h.posMap h.posMap.monotone x) =
      h.wordDiskMap hw hv (actualPresWordDiskComparison w hw x) := by
  obtain ⟨z, rfl⟩ := (coneAdjRealization_piece_isQuotientMap (circSet w)).surjective x
  cases z with
  | inl x =>
      simp [h.realization_old_natural, actualPresWordDiskComparison_old, h.wordDiskMap_old, h.oldRoseCollapse_natural]
  | inr z =>
      rcases z with ⟨j, x⟩
      change actualPresWordDiskComparison v hv
        (orderNerveRealizationMap h.posMap h.posMap.monotone (coneAdjRealizationCell (circSet w) ⟨j, x⟩)) =
          h.wordDiskMap hw hv (actualPresWordDiskComparison w hw (coneAdjRealizationCell (circSet w) ⟨j, x⟩))
      erw [h.realization_cone_natural, actualPresWordDiskComparison_cone,
        actualPresWordDiskComparison_cone, h.wordDiskMap_cell, h.presConeBallHomeomorph_natural]

theorem diskRoseBaseChange_natural x :
    diskAttachmentBaseChangeHomotopyEquiv (actualPresWordAttaching v hv)
        (orderRoseRealizationHomeomorph B).toHomotopyEquiv (h.wordDiskMap hw hv x) =
      h.classicalWordDiskMap hw hv
        (diskAttachmentBaseChangeHomotopyEquiv (actualPresWordAttaching w hw)
          (orderRoseRealizationHomeomorph A).toHomotopyEquiv x) := by
  obtain ⟨z, rfl⟩ := quotientMap_surjective (actualPresWordAttaching w hw)
    (boundaryFamilyInclusion J (Fin 2 → ℝ)) x
  cases z with
  | inl x =>
      change diskAttachmentBaseChangeHomotopyEquiv _ _
        (h.wordDiskMap hw hv (old _ _ x)) =
          h.classicalWordDiskMap hw hv
            (diskAttachmentBaseChangeHomotopyEquiv (actualPresWordAttaching w hw)
              (orderRoseRealizationHomeomorph A).toHomotopyEquiv (old _ _ x))
      erw [h.wordDiskMap_old, diskAttachmentBaseChangeHomotopyEquiv_old,
        diskAttachmentBaseChangeHomotopyEquiv_old]
      exact (congrArg
        (old (classicalPresWordAttaching v hv) (boundaryFamilyInclusion K (Fin 2 → ℝ)))
        (orderRoseRealizationHomeomorph_natural h x)).trans
          (h.classicalWordDiskMap_old hw hv (orderRoseRealizationHomeomorph A x)).symm
  | inr d =>
      change diskAttachmentBaseChangeHomotopyEquiv _ _
        (h.wordDiskMap hw hv (RelativeAttachment.cell _ _ d)) =
          h.classicalWordDiskMap hw hv
            (diskAttachmentBaseChangeHomotopyEquiv (actualPresWordAttaching w hw)
              (orderRoseRealizationHomeomorph A).toHomotopyEquiv (RelativeAttachment.cell _ _ d))
      erw [h.wordDiskMap_cell, diskAttachmentBaseChangeHomotopyEquiv_cell,
        diskAttachmentBaseChangeHomotopyEquiv_cell]
      exact (h.classicalWordDiskMap_cell hw hv d).symm

theorem presClassicalDiskComparison_natural x :
    presClassicalDiskComparison v hv (orderNerveRealizationMap h.posMap h.posMap.monotone x) =
      h.classicalWordDiskMap hw hv (presClassicalDiskComparison w hw x) := by
  change diskAttachmentBaseChangeHomotopyEquiv _ _
    (actualPresWordDiskComparison v hv (orderNerveRealizationMap h.posMap h.posMap.monotone x)) = _
  erw [h.actualPresWordDiskComparison_natural, h.diskRoseBaseChange_natural]
  rfl

theorem classicalWordDiskMap_killsPi2_iff :
    Whitehead.KillsPi2 (h.classicalWordDiskMap hw hv) ↔
      Whitehead.KillsPi2 (orderNerveRealizationMap h.posMap h.posMap.monotone).hom := by
  apply Whitehead.killsPi2_homotopyEquiv_square_iff
    (presClassicalDiskComparison w hw) (presClassicalDiskComparison v hv)
  have hs : (h.classicalWordDiskMap hw hv).comp (presClassicalDiskComparison w hw).toFun =
      (presClassicalDiskComparison v hv).toFun.comp
        (orderNerveRealizationMap h.posMap h.posMap.monotone).hom := by
    apply ContinuousMap.ext
    exact fun x => (h.presClassicalDiskComparison_natural hw hv x).symm
  erw [hs]

end PresWordEmbedding

end FiniteChains.PresModel

namespace FiniteChains.PresModel.PresWordEmbedding

open RelativeAttachment ClassicalGraphModel
variable {A B J K : Type} {w : J → List (A × Bool)} {v : K → List (B × Bool)}
  (h : PresWordEmbedding w v) (hw : ∀ j, w j ≠ []) (hv : ∀ k, v k ≠ [])

/-! Every genuine labelled presentation-word embedding is realized as
an actual relative attachment of its new generators and new relators.
All compatibility inputs of the generic construction are discharged by
the previously constructed circle and rose naturality maps. -/

def classicalDiskExtension :=
  DiskPresentationExtension.extensionModel h.gen h.cell
    (classicalPresWordAttaching w hw) (classicalPresWordAttaching v hv)
    (h.classicalPresWordAttaching_natural hw hv)

theorem classicalDiskExtension_map : (h.classicalDiskExtension hw hv).map =
    h.classicalWordDiskMap hw hv := rfl

theorem classicalDiskExtension_nonempty_of_generator b (hb : b ∉ Set.range h.gen) :
    Nonempty (h.classicalDiskExtension hw hv).oneCells := ⟨⟨b, hb⟩⟩

theorem classicalDiskExtension_nonempty_of_relator k (hk : k ∉ Set.range h.cell) :
    Nonempty (h.classicalDiskExtension hw hv).twoCells := ⟨⟨k, hk⟩⟩

theorem classicalDiskExtension_finite [Finite B] [Finite K] :
    Finite (h.classicalDiskExtension hw hv).oneCells ∧
      Finite (h.classicalDiskExtension hw hv).twoCells :=
  ⟨inferInstanceAs (Finite {b : B // b ∉ Set.range h.gen}),
    inferInstanceAs (Finite {k : K // k ∉ Set.range h.cell})⟩

end FiniteChains.PresModel.PresWordEmbedding

namespace FiniteChains.ClassicalCW

open scoped unitInterval Topology
open RelativeAttachment ClassicalGraphModel PresModel
variable (K : Whitehead.TwoComplex)

/-! Every original connected two-dimensional CW complex has an actual
homotopy equivalence to the canonical nonempty-word presentation model. -/

abbrev CanonicalGen := OriginalRoseGen K ⊕ PUnit

abbrev CanonicalRel := OriginalRoseRel K ⊕ PUnit

def canonicalDummy : CanonicalGen K := Sum.inr PUnit.unit

def canonicalRelators : CanonicalRel K → FreeGroup (CanonicalGen K)
  | Sum.inl j => FreeGroup.map Sum.inl (originalRelators K j)
  | Sum.inr _ => FreeGroup.of (canonicalDummy K)

/-- This is literally the selector used by the presentation-chain
construction, including its final cancelling pair. -/
def canonicalWords :=
  presCanonicalWords (canonicalRelators K) (canonicalDummy K)

theorem canonicalWords_ne_nil j : canonicalWords K j ≠ [] :=
  presCanonicalWords_ne_nil (canonicalRelators K) (canonicalDummy K) j

theorem canonicalWords_mk j :
    FreeGroup.mk (canonicalWords K j) = canonicalRelators K j :=
  mk_presCanonicalWords (canonicalRelators K) (canonicalDummy K) j

def stabilizedOriginalCellBoundary j :=
  (StabilizedDiskPresentation.attaching (originalRoseWordAttaching K)).comp
    ⟨Sigma.mk j,
      continuous_sigmaMk⟩

theorem stabilizedOriginalCellBoundary_old j :
    (stabilizedOriginalCellBoundary K (Sum.inl j)).Homotopic
      (classicalPresCellBoundary (canonicalWords K) (Sum.inl j) (canonicalWords_ne_nil K)) := by
  let f : OriginalRoseGen K → CanonicalGen K := Sum.inl
  have H := (ContinuousMap.Homotopic.refl (diskRoseMap f)).comp
    (boundaryWords_homotopic_classicalWord (originalRoseWords K j))
  rw [classicalRoseWordBoundary_map] at H
  have he : FreeGroup.mk ((originalRoseWords K j).loopWord.map fun p => (f p.1, p.2)) =
      FreeGroup.mk (canonicalWords K (Sum.inl j)) := by
    calc
      _ = canonicalRelators K (Sum.inl j) := rfl
      _ = _ := (canonicalWords_mk K (Sum.inl j)).symm
  have Hword := classicalRoseWordBoundary_homotopic_of_mk_eq he
  have Hcanonical := classicalPresWordAttaching_homotopic_read
    (canonicalWords K) (Sum.inl j) (canonicalWords_ne_nil K)
  exact H.trans (Hword.trans Hcanonical.symm)

theorem stabilizedOriginalCellBoundary_dummy u :
    (stabilizedOriginalCellBoundary K (Sum.inr u)).Homotopic
      (classicalPresCellBoundary (canonicalWords K) (Sum.inr u) (canonicalWords_ne_nil K)) := by
  cases u
  let f : PUnit → CanonicalGen K := Sum.inr
  have H := (ContinuousMap.Homotopic.refl (diskRoseMap f)).comp
    dummyCircleBoundaryHomeomorph_homotopic_word
  rw [classicalRoseWordBoundary_map] at H
  have he :=
    (canonicalWords_mk K (Sum.inr PUnit.unit)).symm
  have Hword := classicalRoseWordBoundary_homotopic_of_mk_eq he
  have Hcanonical := classicalPresWordAttaching_homotopic_read
    (canonicalWords K) (Sum.inr PUnit.unit) (canonicalWords_ne_nil K)
  exact H.trans (Hword.trans Hcanonical.symm)

theorem stabilizedOriginalCellBoundary_homotopic j :
    (stabilizedOriginalCellBoundary K j).Homotopic
      (classicalPresCellBoundary (canonicalWords K) j (canonicalWords_ne_nil K)) := by
  cases j with
  | inl j => exact stabilizedOriginalCellBoundary_old K j
  | inr u => exact stabilizedOriginalCellBoundary_dummy K u

/-- Disjoint-union topology assembles all the actual circle homotopies;
the original cell family is allowed to be infinite. -/
def originalCanonicalAttachingHomotopy :
    (StabilizedDiskPresentation.attaching (originalRoseWordAttaching K)).Homotopy
      (classicalPresWordAttaching (canonicalWords K) (canonicalWords_ne_nil K)) := by
  let H j := Classical.choice (stabilizedOriginalCellBoundary_homotopic K j)
  let F : C(BoundaryFamily (CanonicalRel K) (Fin 2 → ℝ),
      C(I, ClassicalGraphModel.Rose (CanonicalGen K))) :=
    ⟨fun a => ((H a.1).toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry a.2,
      continuous_sigma fun j =>
        ((H j).toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry.continuous⟩
  exact {
    toContinuousMap := F.uncurry.comp ⟨Prod.swap, continuous_swap⟩
    map_zero_left := fun a => (H a.1).apply_zero a.2
    map_one_left := fun a => (H a.1).apply_one a.2 }

/-- The original space itself, with no replacement hypothesis, is
homotopy equivalent to the literal canonical rose-and-word-disks model. -/
def originalClassicalPresWordDiskEquiv :=
  ((originalWordDiskHomotopyEquiv K).trans
    (StabilizedDiskPresentation.homotopyEquiv (originalRoseWordAttaching K))).trans
      (diskAttachingHomotopyEquiv
        (StabilizedDiskPresentation.attaching (originalRoseWordAttaching K))
        (classicalPresWordAttaching (canonicalWords K) (canonicalWords_ne_nil K))
        (originalCanonicalAttachingHomotopy K))

def originalCanonicalRealizationEquiv :=
  (originalClassicalPresWordDiskEquiv K).trans
    (presClassicalDiskComparison (canonicalWords K) (canonicalWords_ne_nil K)).symm

theorem canonicalGen_finite (hK : Whitehead.FiniteCells K) : Finite (CanonicalGen K) := by
  letI := originalRoseGen_finite K hK
  infer_instance

theorem canonicalRel_finite (hK : Whitehead.FiniteCells K) : Finite (CanonicalRel K) := by
  letI := originalRoseRel_finite K hK
  infer_instance

end FiniteChains.ClassicalCW

namespace FiniteChains.ClassicalGraphModel

/-! The filled-circle stabilization is natural for literal disk
inclusions. -/

open RelativeAttachment in
variable {A B D : Type} in
theorem diskRoseMap_comp (f : A → B) (g : B → D) :
    (diskRoseMap g).comp (diskRoseMap f) = diskRoseMap (g ∘ f) := by
  apply hom_ext (roseAttaching A) (boundaryFamilyInclusion A (Fin 1 → ℝ))
  · intro u
    cases u
    rfl
  · rintro ⟨a, x⟩
    change diskRoseMap g (diskRoseMap f (cell _ _ ⟨a, x⟩)) = _
    rw [diskRoseMap_cell, diskRoseMap_cell, diskRoseMap_cell]
    rfl

end FiniteChains.ClassicalGraphModel

namespace FiniteChains.RelativeAttachment.StabilizedDiskPresentation

open ClassicalGraphModel
variable {A B J K : Type}

def withDummy (f : A ↪ B) : A ⊕ PUnit ↪ B ⊕ PUnit where
  toFun := Sum.map f id
  inj' := by
    intro a b hab <;> grind

variable (f : A ↪ B) (c : J ↪ K) (r : C(BoundaryFamily J (Fin 2 → ℝ), Rose A))
  (s : C(BoundaryFamily K (Fin 2 → ℝ), Rose B)) (h : ∀ z, diskRoseMap f (r z) = s ⟨c z.1, z.2⟩)

include h in
theorem attaching_natural z :
    diskRoseMap (withDummy f) (attaching r z) =
      attaching s ⟨withDummy c z.1, z.2⟩ := by
  rcases z with ⟨j | u, a⟩
  · change diskRoseMap (withDummy f) (diskRoseMap Sum.inl (r ⟨j, a⟩)) =
      diskRoseMap Sum.inl (s ⟨c j, a⟩)
    rw [← h ⟨j, a⟩]
    exact congrArg (fun m => m (r ⟨j, a⟩))
      ((diskRoseMap_comp Sum.inl (withDummy f)).trans
        (diskRoseMap_comp f Sum.inl).symm)
  · exact congrArg (fun m => m (dummyCircleBoundaryHomeomorph a)) (diskRoseMap_comp Sum.inr (withDummy f))

def map :=
  diskFamilyMap (attaching r) (attaching s) (diskRoseMap (withDummy f))
    (withDummy c) fun j a => attaching_natural f c r s h ⟨j, a⟩

theorem homotopyEquiv_natural :
    (map f c r s h).comp (homotopyEquiv r).toFun =
      (homotopyEquiv s).toFun.comp
        (DiskPresentationExtension.sourceMap f c r s h) := by
  rw [homotopyEquiv_toFun, homotopyEquiv_toFun]
  apply hom_ext r (boundaryFamilyInclusion J (Fin 2 → ℝ))
  · intro x
    change map f c r s h (DiskPresentationExtension.sourceMap oldGenerator oldRelator
      r (attaching r) (attaching_old r) (old r (boundaryFamilyInclusion J (Fin 2 → ℝ)) x)) =
      DiskPresentationExtension.sourceMap oldGenerator oldRelator s (attaching s) (attaching_old s)
        (DiskPresentationExtension.sourceMap f c r s h (old r (boundaryFamilyInclusion J (Fin 2 → ℝ)) x))
    rw [DiskPresentationExtension.sourceMap_old]
    change diskFamilyMap (attaching r) (attaching s) (diskRoseMap (withDummy f))
      (withDummy c) (fun j a => attaching_natural f c r s h ⟨j, a⟩)
        (old (attaching r) (boundaryFamilyInclusion (J ⊕ PUnit) (Fin 2 → ℝ))
          (diskRoseMap oldGenerator x)) = _
    rw [diskFamilyMap_old, DiskPresentationExtension.sourceMap_old,
      DiskPresentationExtension.sourceMap_old]
    exact congrArg (old (attaching s) (boundaryFamilyInclusion (K ⊕ PUnit) (Fin 2 → ℝ)))
      (congrArg (fun m => m x)
      ((diskRoseMap_comp Sum.inl (withDummy f)).trans
        (diskRoseMap_comp f Sum.inl).symm))
  · rintro ⟨j, x⟩
    change map f c r s h (DiskPresentationExtension.sourceMap oldGenerator oldRelator
      r (attaching r) (attaching_old r) (cell r (boundaryFamilyInclusion J (Fin 2 → ℝ)) ⟨j, x⟩)) =
      DiskPresentationExtension.sourceMap oldGenerator oldRelator s (attaching s) (attaching_old s)
        (DiskPresentationExtension.sourceMap f c r s h
          (cell r (boundaryFamilyInclusion J (Fin 2 → ℝ)) ⟨j, x⟩))
    rw [DiskPresentationExtension.sourceMap_cell]
    erw [diskFamilyMap_cell, DiskPresentationExtension.sourceMap_cell,
      DiskPresentationExtension.sourceMap_cell]
    rfl

theorem map_killsPi2_iff : Whitehead.KillsPi2 (map f c r s h) ↔
    Whitehead.KillsPi2 (DiskPresentationExtension.sourceMap f c r s h) := by
  apply Whitehead.killsPi2_homotopyEquiv_square_iff (homotopyEquiv r) (homotopyEquiv s)
  rw [homotopyEquiv_natural]

end FiniteChains.RelativeAttachment.StabilizedDiskPresentation
