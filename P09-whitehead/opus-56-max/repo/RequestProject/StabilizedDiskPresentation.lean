module

public import RequestProject.PresCircleWordParametrization
public import RequestProject.ClassicalCWModelSequenceTransfer

@[expose] public noncomputable section

namespace FiniteChains.RelativeAttachment.DiskPresentationExtension
open ClassicalGraphModel
open scoped Classical
/-! A literal inclusion of disk presentations is a relative one-cell
attachment followed by a relative two-cell attachment. The cell sets are
the actual complements of the two injective label maps. All characteristic
disk parameters are preserved, including on the old presentation. -/

variable {A B J K : Type} (f : A ↪ B) (c : J ↪ K)
    (r : C(BoundaryFamily J (Fin 2 → ℝ), Rose A))
    (s : C(BoundaryFamily K (Fin 2 → ℝ), Rose B))
    (h : ∀ z, diskRoseMap f (r z) = s ⟨c z.1, z.2⟩)

abbrev NewGenerators := {b : B // b ∉ Set.range f}
abbrev NewRelators := {k : K // k ∉ Set.range c}

def sourceMap : C(DiskAttachment r, DiskAttachment s) :=
  desc r _
    ((⟨old s _, old_continuous _ _⟩ : C(Rose B, _)).comp
      (diskRoseMap f))
    ⟨fun d => cell s _ ⟨c d.1, d.2⟩,
      continuous_sigma fun j => (cell_continuous s _).comp
        (continuous_sigmaMk (σ := fun _ : K => ClosedUnitBall _) (i := c j))⟩
    fun z => by
      change old s _ _ =
        _
      rw [h z]
      exact (cell_boundary s _ (boundaryFamilyInclusion_isClosedEmbedding K _).injective
        ⟨c z.1, z.2⟩).symm

@[simp] theorem sourceMap_old x :
    sourceMap f c r s h (old r _ x) =
      old s _ (diskRoseMap f x) := rfl

@[simp] theorem sourceMap_cell d :
    sourceMap f c r s h (cell r _ d) =
      cell s _ ⟨c d.1, d.2⟩ := desc_cell ..

def oneAttaching : C(BoundaryFamily (NewGenerators f) (Fin 1 → ℝ), DiskAttachment r) :=
  ContinuousMap.const _ (old r _ (roseVertex A))

def roseDiskIntoOne : C(DiskFamily B (Fin 1 → ℝ), DiskAttachment (oneAttaching f r)) where
  toFun d := if hb : d.1 ∈ Set.range f then
    old _ _
      (old r _
        (cell _ _ ⟨Classical.choose hb, d.2⟩))
    else cell _ _ ⟨⟨d.1, hb⟩, d.2⟩
  continuous_toFun := by
    apply continuous_sigma
    intro b
    by_cases hb : b ∈ Set.range f
    · simp only [dif_pos hb]
      exact (old_continuous _ _).comp ((old_continuous _ _).comp
        ((cell_continuous _ _).comp
          (continuous_sigmaMk (σ := fun _  => _)
            (i := Classical.choose hb))))
    · simp only [dif_neg hb]
      exact (cell_continuous _ _).comp
        (continuous_sigmaMk (σ := fun _ : NewGenerators f => _)
          (i := ⟨b, hb⟩))

def roseIntoOne : C(Rose B, DiskAttachment (oneAttaching f r)) :=
  desc _ _
    (ContinuousMap.const _ (old _ _
      (old r _ (roseVertex A))))
    (roseDiskIntoOne f r) (by
      intro hh
      change _ = if hb : hh.1 ∈ Set.range f then _ else _
      split_ifs with hb
      · exact congrArg (fun y => old _ _ _)
          (cell_boundary _ _
            (boundaryFamilyInclusion_isClosedEmbedding A _).injective
            ⟨Classical.choose hb, hh.2⟩).symm
      · exact (cell_boundary (oneAttaching f r) _
          (boundaryFamilyInclusion_isClosedEmbedding _ _).injective
          ⟨⟨hh.1, hb⟩, hh.2⟩).symm)

@[simp] theorem roseIntoOne_vertex : roseIntoOne f r (roseVertex B) =
    old (oneAttaching f r) _
      (old r _ (roseVertex A)) := rfl

theorem roseIntoOne_cell_image a d :
    roseIntoOne f r (cell _ _ ⟨f a, d⟩) =
      old (oneAttaching f r) _
        (old r _
          (cell _ _ ⟨a, d⟩)) := by
  change desc _ _ _ _ _ _ = _
  simp  [roseDiskIntoOne]

theorem roseIntoOne_cell_new b d :
    roseIntoOne f r (cell _ _ ⟨b.val, d⟩) =
      cell _ _ ⟨b, d⟩ := by
  change desc _ _ _ _ _ _ = _
  rw [desc_cell]
  simp only [roseDiskIntoOne, ContinuousMap.coe_mk, dif_neg b.property]

theorem roseIntoOne_map x : roseIntoOne f r (diskRoseMap f x) =
    old (oneAttaching f r) _
      (old r _ x) := by
  obtain ⟨z, rfl⟩ := quotientMap_surjective _ _ x
  cases z with
  | inl a => rfl
  | inr d =>
      change roseIntoOne f r (diskRoseMap f (cell _ _ d)) = _
      rw [diskRoseMap_cell, roseIntoOne_cell_image]
      rfl

def twoAttaching : C(BoundaryFamily (NewRelators c) (Fin 2 → ℝ),
    DiskAttachment (oneAttaching f r)) :=
  (roseIntoOne f r).comp ⟨fun z => s ⟨z.1.val, z.2⟩,
    continuous_sigma fun k => s.continuous.comp
      (continuous_sigmaMk (σ := fun _ : K => UnitBoundary _) (i := k.val))⟩

def oneToTarget : C(DiskAttachment (oneAttaching f r), DiskAttachment s) :=
  desc _ _
    (sourceMap f c r s h)
    ⟨fun d => old s _
      (cell _ _ ⟨d.1.val, d.2⟩),
      continuous_sigma fun b => (old_continuous s _).comp
        ((cell_continuous _ _).comp
          (continuous_sigmaMk (σ := fun _ : B => ClosedUnitBall _) (i := b.val)))⟩
    fun z => by
      change old s _ _ = _
      rw [diskRoseMap_vertex]
      exact congrArg _ (cell_boundary _ _
        (boundaryFamilyInclusion_isClosedEmbedding B _).injective ⟨z.1.val, z.2⟩).symm

@[simp] theorem oneToTarget_old x :
    oneToTarget f c r s h (old _ _ x) =
      sourceMap f c r s h x := rfl

@[simp] theorem oneToTarget_cell d :
    oneToTarget f c r s h (cell _ _ d) =
      old s _
        (cell _ _ ⟨d.1.val, d.2⟩) := desc_cell ..

theorem oneToTarget_rose x :
    oneToTarget f c r s h (roseIntoOne f r x) = old s _ x := by
  obtain ⟨z, rfl⟩ := quotientMap_surjective _ _ x
  cases z with
  | inl a =>
      rfl
  | inr d =>
      rcases d with ⟨b, d⟩
      by_cases hb : b ∈ Set.range f
      · obtain ⟨a, rfl⟩ := hb
        change oneToTarget f c r s h (roseIntoOne f r (cell _ _ ⟨f a, d⟩)) = _
        rw [roseIntoOne_cell_image, oneToTarget_old, sourceMap_old, diskRoseMap_cell]
        rfl
      · change oneToTarget f c r s h (roseIntoOne f r (cell _ _ ⟨b, d⟩)) = _
        rw [roseIntoOne_cell_new f r ⟨b, hb⟩ d, oneToTarget_cell]
        rfl

def extensionToTarget : C(DiskAttachment (twoAttaching f c r s), DiskAttachment s) :=
  desc _ _
    _
    ⟨fun d => cell s _ ⟨d.1.val, d.2⟩,
      continuous_sigma fun k => (cell_continuous s _).comp
        (continuous_sigmaMk (σ := fun _ : K => ClosedUnitBall _) (i := k.val))⟩
    fun z => (oneToTarget_rose f c r s h _).trans
      (cell_boundary s _ (boundaryFamilyInclusion_isClosedEmbedding K _).injective
        ⟨z.1.val, z.2⟩).symm

@[simp] theorem extensionToTarget_old x :
    extensionToTarget f c r s h (old _
      _ x) = oneToTarget f c r s h x := rfl

@[simp] theorem extensionToTarget_cell d :
    extensionToTarget f c r s h (cell _
      _ d) =
      cell s _ ⟨d.1.val, d.2⟩ := desc_cell ..

def sourceIntoExtension : C(DiskAttachment r, DiskAttachment (twoAttaching f c r s)) :=
  (⟨old _ _,
    old_continuous _ _⟩ : C(DiskAttachment _, _)).comp
      ⟨old _ _, old_continuous _ _⟩

def relatorDiskIntoExtension :
    C(DiskFamily K (Fin 2 → ℝ), DiskAttachment (twoAttaching f c r s)) where
  toFun d := if hk : d.1 ∈ Set.range c then
    sourceIntoExtension f c r s (cell r _ ⟨Classical.choose hk, d.2⟩)
    else cell _ _ ⟨⟨d.1, hk⟩, d.2⟩
  continuous_toFun := by
    apply continuous_sigma
    intro k
    by_cases hk : k ∈ Set.range c
    · simp only [dif_pos hk]
      exact (sourceIntoExtension f c r s).continuous.comp
        ((cell_continuous r _).comp
          (continuous_sigmaMk (σ := fun _  => _)
            (i := Classical.choose hk)))
    · simp only [dif_neg hk]
      exact (cell_continuous _ _).comp
        (continuous_sigmaMk (σ := fun _ : NewRelators c => _)
          (i := ⟨k, hk⟩))

def targetToExtension : C(DiskAttachment s, DiskAttachment (twoAttaching f c r s)) :=
  desc s _
    ((⟨old _ _,
      old_continuous _ _⟩ : C(DiskAttachment _, _)).comp (roseIntoOne f r))
    (relatorDiskIntoExtension f c r s) (by
      intro hh
      change old _ _ _ =
        if hk : hh.1 ∈ Set.range c then _ else _
      split_ifs with hk
      · rw [(by
          grind : s ⟨hh.1, hh.2⟩ = diskRoseMap f (r ⟨Classical.choose hk, hh.2⟩)), roseIntoOne_map]
        exact congrArg (sourceIntoExtension f c r s)
          (cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J _).injective
            ⟨Classical.choose hk, hh.2⟩).symm
      · exact (cell_boundary _ _
          (boundaryFamilyInclusion_isClosedEmbedding (NewRelators c) _).injective
          ⟨⟨hh.1, hk⟩, hh.2⟩).symm)

@[simp] theorem targetToExtension_old x :
    targetToExtension f c r s h (old s _ x) =
      old _ _
        (roseIntoOne f r x) := rfl

theorem targetToExtension_cell_image j d :
    targetToExtension f c r s h (cell s _ ⟨c j, d⟩) =
      sourceIntoExtension f c r s (cell r _ ⟨j, d⟩) := by
  change desc _ _ _ _ _ _ = _
  simp  [relatorDiskIntoExtension]

theorem targetToExtension_cell_new k d :
    targetToExtension f c r s h (cell s _ ⟨k.val, d⟩) =
      cell _ _ ⟨k, d⟩ := by
  change desc _ _ _ _ _ _ = _
  rw [desc_cell]
  simp only [relatorDiskIntoExtension, ContinuousMap.coe_mk, dif_neg k.property]

theorem targetToExtension_source x :
    targetToExtension f c r s h (sourceMap f c r s h x) = sourceIntoExtension f c r s x := by
  obtain ⟨z, rfl⟩ := quotientMap_surjective r _ x
  cases z with
  | inl x =>
      change targetToExtension f c r s h (sourceMap f c r s h (old r _ x)) = _
      rw [sourceMap_old, targetToExtension_old, roseIntoOne_map]
      rfl
  | inr d =>
      change targetToExtension f c r s h (sourceMap f c r s h (cell r _ d)) = _
      rw [sourceMap_cell, targetToExtension_cell_image]
      rfl

theorem extensionToTarget_source x :
    extensionToTarget f c r s h (sourceIntoExtension f c r s x) = sourceMap f c r s h x := rfl

def extensionHomeomorph : DiskAttachment (twoAttaching f c r s) ≃ₜ DiskAttachment s where
  toFun := extensionToTarget f c r s h
  invFun := targetToExtension f c r s h
  left_inv := fun x => by
    obtain ⟨z, rfl⟩ := quotientMap_surjective _
      _ x
    cases z with
    | inl x =>
        obtain ⟨z, rfl⟩ := quotientMap_surjective _
          _ x
        cases z with
        | inl x =>
            change targetToExtension f c r s h
              (extensionToTarget f c r s h (sourceIntoExtension f c r s x)) = _
            rw [extensionToTarget_source, targetToExtension_source]
            rfl
        | inr d =>
            change targetToExtension f c r s h (extensionToTarget f c r s h
              (old _ _ (cell _ _ d))) = _
            rw [extensionToTarget_old, oneToTarget_cell, targetToExtension_old,
              roseIntoOne_cell_new]
            rfl
    | inr d =>
        change targetToExtension f c r s h
          (extensionToTarget f c r s h (cell _ _ d)) = _
        rw [extensionToTarget_cell, targetToExtension_cell_new]
        rfl
  right_inv := fun x => by
    obtain ⟨z, rfl⟩ := quotientMap_surjective s _ x
    cases z with
    | inl x =>
        change extensionToTarget f c r s h (targetToExtension f c r s h (old s _ x)) = _
        rw [targetToExtension_old, extensionToTarget_old, oneToTarget_rose]
        rfl
    | inr d =>
        rcases d with ⟨k, d⟩
        by_cases hk : k ∈ Set.range c
        · obtain ⟨j, rfl⟩ := hk
          change extensionToTarget f c r s h (targetToExtension f c r s h (cell s _ ⟨c j, d⟩)) = _
          rw [targetToExtension_cell_image, extensionToTarget_source, sourceMap_cell]
          rfl
        · change extensionToTarget f c r s h (targetToExtension f c r s h (cell s _ ⟨k, d⟩)) = _
          rw [targetToExtension_cell_new f c r s h ⟨k, hk⟩ d, extensionToTarget_cell]
          rfl
  continuous_toFun := (extensionToTarget f c r s h).continuous
  continuous_invFun := (targetToExtension f c r s h).continuous

@[simp] theorem extensionHomeomorph_old x :
    extensionHomeomorph f c r s h (sourceIntoExtension f c r s x) = sourceMap f c r s h x := rfl

def extensionModel : Whitehead.DiskExtensionModel (DiskAttachment r) (DiskAttachment s) where
  oneCells := NewGenerators f
  twoCells := NewRelators c
  oneAttaching := oneAttaching f r
  twoAttaching := twoAttaching f c r s
  comparison := (extensionHomeomorph f c r s h).toHomotopyEquiv

end FiniteChains.RelativeAttachment.DiskPresentationExtension
namespace FiniteChains.RelativeAttachment.StabilizedDiskPresentation
open ClassicalGraphModel DiskPresentationExtension
open scoped Classical Topology
/-! Stabilize any literal rose-and-disks model by one fresh generator
and a disk killing exactly that generator. This gives a nonempty alphabet
even when the original graph has no non-tree edges. The homotopy
equivalence is constructed from the actual filled-loop contraction. -/

variable {A J : Type}

def oldGenerator : A ↪ A ⊕ PUnit := ⟨Sum.inl, Sum.inl_injective⟩
def oldRelator : J ↪ J ⊕ PUnit := ⟨Sum.inl, Sum.inl_injective⟩

def freshLabelEquiv (A : Type) : {a : A ⊕ PUnit // a ∉ Set.range Sum.inl} ≃ PUnit where
  toFun _ := PUnit.unit
  invFun _ := ⟨Sum.inr PUnit.unit, by simp⟩
  left_inv a := by
    rcases a with ⟨a | u, ha⟩
    · exact (ha ⟨a, rfl⟩).elim
    rfl
  right_inv _ := Subsingleton.elim _ _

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
        (continuous_sigmaMk (σ := fun _ : J => UnitBoundary (Fin 2 → ℝ)) (i := j)))
    | inr u => exact (diskRoseMap Sum.inr).continuous.comp dummyCircleBoundaryHomeomorph.continuous

abbrev Model := DiskAttachment (attaching r)

theorem attaching_old z :
    diskRoseMap (oldGenerator ) (r z) = attaching r ⟨oldRelator z.1, z.2⟩ := rfl

def extension := DiskPresentationExtension.extensionModel oldGenerator oldRelator r _
  (attaching_old r)

def basepoint : DiskAttachment r := old r _ (roseVertex A)

def oneHomeomorph :
    DiskAttachment (extension r).oneAttaching ≃ₜ DiskAttachment (dummyOneAttaching (basepoint r)) :=
  diskAttachmentReindexHomeomorph
    (DiskPresentationExtension.oneAttaching oldGenerator r) (freshLabelEquiv A)

@[simp] theorem oneHomeomorph_old x :
    oneHomeomorph r
      (old (extension r).oneAttaching _ x) =
        old _ _ x :=
  diskAttachmentReindexHomeomorph_old ..

@[simp] theorem oneHomeomorph_cell d :
    oneHomeomorph r
      (cell (extension r).oneAttaching _ d) =
        cell _ _
          ⟨PUnit.unit, d.2⟩ := diskAttachmentReindexHomeomorph_cell ..

theorem oneHomeomorph_dummyCircle y :
    oneHomeomorph r
      (DiskPresentationExtension.roseIntoOne oldGenerator r (diskRoseMap Sum.inr y)) =
        dummyLoopMap _ y := by
  obtain ⟨z, rfl⟩ := quotientMap_surjective _
    _ y
  cases z with
  | inl u =>
      rfl
  | inr d =>
      rcases d with ⟨u, d⟩
      cases u
      change oneHomeomorph r (DiskPresentationExtension.roseIntoOne oldGenerator r
        (diskRoseMap Sum.inr (cell _ _ ⟨PUnit.unit, d⟩))) = _
      rw [diskRoseMap_cell]
      let a : NewGenerators (oldGenerator (A := A)) :=
        ⟨Sum.inr PUnit.unit, by simp [oldGenerator]⟩
      rw [DiskPresentationExtension.roseIntoOne_cell_new oldGenerator r a d]
      exact (oneHomeomorph_cell r ⟨a, d⟩).trans (singletonAttachmentInto_cell _
        _
        (boundaryFamilyInclusion_isClosedEmbedding PUnit _).injective
        ⟨PUnit.unit, d⟩).symm

def twoHomeomorph : DiskAttachment (extension r).twoAttaching ≃ₜ DummyLoopFilled (basepoint r) :=
  attachmentDiagramHomeomorph (extension r).twoAttaching
    (boundaryFamilyInclusion (extension r).twoCells (Fin 2 → ℝ))
    (dummyTwoAttaching (basepoint r)) (boundaryFamilyInclusion PUnit (Fin 2 → ℝ))
    (sigmaLabelHomeomorph (Y := UnitBoundary (Fin 2 → ℝ)) (freshLabelEquiv J)).toEquiv
    (oneHomeomorph r)
    (sigmaLabelHomeomorph (Y := ClosedUnitBall (Fin 2 → ℝ)) (freshLabelEquiv J))
    (fun z => by
      rcases z with ⟨⟨j | u, hj⟩, z⟩
      · exact (hj ⟨j, rfl⟩).elim
      · cases u
        exact oneHomeomorph_dummyCircle r _) (fun _ => rfl)
    (boundaryFamilyInclusion_isClosedEmbedding PUnit (Fin 2 → ℝ)).injective
    (boundaryFamilyInclusion_isClosedEmbedding (extension r).twoCells (Fin 2 → ℝ)).injective

def homotopyEquiv : ContinuousMap.HomotopyEquiv (DiskAttachment r) (Model r) :=
  ((dummyLoopFillingHomotopyEquiv _).trans (twoHomeomorph r).symm.toHomotopyEquiv).trans
    (DiskPresentationExtension.extensionHomeomorph oldGenerator oldRelator r _
      (attaching_old r)).toHomotopyEquiv

theorem homotopyEquiv_toFun :
    (homotopyEquiv r).toFun =
      DiskPresentationExtension.sourceMap oldGenerator oldRelator r _ (attaching_old r) := by
  aesop

end FiniteChains.RelativeAttachment.StabilizedDiskPresentation
section
/-! The filled-circle stabilization is natural for literal disk
inclusions. This includes its actual forward homotopy equivalence,
so stabilization preserves a chain's zero-on-pi2 maps. Unverified. -/

noncomputable section
namespace FiniteChains.ClassicalGraphModel
open RelativeAttachment
variable {A B D : Type}

theorem diskRoseMap_comp (f : A → B) (g : B → D) :
    (diskRoseMap g).comp (diskRoseMap f) = diskRoseMap (g ∘ f) := by
  apply hom_ext _ _
  · aesop
  · intro hh
    change diskRoseMap g _ = _
    rw [diskRoseMap_cell, diskRoseMap_cell, diskRoseMap_cell]
    rfl

end FiniteChains.ClassicalGraphModel

namespace FiniteChains.RelativeAttachment.StabilizedDiskPresentation
open ClassicalGraphModel
variable {A B J K : Type}

def withDummy (f : A ↪ B) : A ⊕ PUnit ↪ B ⊕ PUnit where
  toFun := Sum.map f id
  inj' := by
    intro a b hab
    grind

variable (f : A ↪ B) (c : J ↪ K)
  (r : C(BoundaryFamily J (Fin 2 → ℝ), Rose A))
  (s : C(BoundaryFamily K (Fin 2 → ℝ), Rose B))
  (h : ∀ z, diskRoseMap f (r z) = s ⟨c z.1, z.2⟩)

include h in
theorem attaching_natural z :
    diskRoseMap (withDummy f) (attaching r z) =
      attaching s ⟨withDummy c z.1, z.2⟩ := by
  rcases z with ⟨j | u, a⟩
  · change _ =
      diskRoseMap Sum.inl _
    rw [← h ⟨j, a⟩]
    exact congrArg (fun m => m (r ⟨j, a⟩))
      ((diskRoseMap_comp Sum.inl (withDummy f)).trans
        (diskRoseMap_comp f Sum.inl).symm)
  · exact congrArg (fun m => m (dummyCircleBoundaryHomeomorph a))
      (diskRoseMap_comp Sum.inr (withDummy f))

def map : C(Model r, Model s) :=
  diskFamilyMap _ _ _
    _ fun j a => attaching_natural f c r s h ⟨j, a⟩

theorem map_killsPi2_iff : Whitehead.KillsPi2 (map f c r s h) ↔
    Whitehead.KillsPi2 (DiskPresentationExtension.sourceMap f c r s h) := by
  apply Whitehead.killsPi2_homotopyEquiv_square_iff _ _
  rw [(by
    rw [homotopyEquiv_toFun, homotopyEquiv_toFun]
    apply hom_ext r _
    · intro x
      exact congrArg _
        (congrArg (fun m => m x)
        ((diskRoseMap_comp Sum.inl (withDummy f)).trans
          (diskRoseMap_comp f Sum.inl).symm))
    · rintro ⟨j, x⟩
      change map f c r s h (DiskPresentationExtension.sourceMap oldGenerator oldRelator
        r _ _ _) =
        DiskPresentationExtension.sourceMap oldGenerator oldRelator s _ (attaching_old s)
          _
      rw [DiskPresentationExtension.sourceMap_cell]
      change diskFamilyMap _ _ _
        _ _
          _ = _
      rw [diskFamilyMap_cell, DiskPresentationExtension.sourceMap_cell,
        DiskPresentationExtension.sourceMap_cell]
      rfl : (map f c r s h).comp (homotopyEquiv r).toFun =
      (homotopyEquiv s).toFun.comp
        (DiskPresentationExtension.sourceMap f c r s h))]

end FiniteChains.RelativeAttachment.StabilizedDiskPresentation

end
end
namespace FiniteChains.PresModel.PresWordEmbedding
open RelativeAttachment ClassicalGraphModel
open scoped Classical
/-! Every genuine labelled presentation-word embedding is realized as
an actual relative attachment of its new generators and new relators.
All compatibility inputs of the generic construction are discharged by
the previously constructed circle and rose naturality maps. -/

variable {A B J K : Type} {w : J → List (A × Bool)} {v : K → List (B × Bool)}
    (h : PresWordEmbedding w v) (hw : ∀ j, w j ≠ []) (hv : ∀ k, v k ≠ [])

def classicalDiskExtension :
    Whitehead.DiskExtensionModel (ClassicalPresWordDisks w hw) (ClassicalPresWordDisks v hv) :=
  DiskPresentationExtension.extensionModel h.gen h.cell
    _ _
    (h.classicalPresWordAttaching_natural hw hv)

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
