module

public import RequestProject.Bundle09
public import RequestProject.Bundle14
public import RequestProject.Bundle13
public import RequestProject.Bundle12
public import RequestProject.Bundle06
public import RequestProject.Bundle07
public import RequestProject.Bundle05
public import Mathlib.Order.Hom.WithTopBot
public import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
public import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
public import Mathlib.LinearAlgebra.Quotient.Basic
public import RequestProject.Bundle11
public import RequestProject.Bundle04
public import RequestProject.Bundle02
public import RequestProject.Bundle08
public import RequestProject.Bundle01

@[expose] public section
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u v

namespace FiniteChains.Comb
section
variable {X Y Z X' Y' : Complex2.{u}}
theorem zeroPi2_comp_left (g : Hom Y Z) (f : Hom X Y) (hz : ZeroPi2 f) :
    ZeroPi2 (g.comp f) := by
  intro x c hc
  have he : Finsupp.mapDomain (univLift X (g.comp f) x).onF c =
      Finsupp.mapDomain (univLift Y g (f.onV x)).onF
        (Finsupp.mapDomain (univLift X f x).onF c) := by
    rw [← Finsupp.mapDomain_comp]
    exact Finsupp.mapDomain_congr fun F _ => (univLiftF_comp g f x F).symm
  change Finsupp.mapDomain (univLift X (g.comp f) x).onF c = 0
  have hz' : Finsupp.mapDomain (univLift X f x).onF c = 0 := hz x c hc
  simp_all

theorem hom_retraction_square (f : Hom X Y) (g : Hom X' Y')
    (a : Hom X X') (b : Hom Y Y') (r : Hom Y' Y)
    (hV : ∀ y, r.onV (b.onV y) = y)
    (hE : ∀ y, r.onE (b.onE y) = y)
    (hF : ∀ y, r.onF (b.onF y) = y)
    (hsq : b.comp f = g.comp a) : r.comp (g.comp a) = f := by
  rw [← hsq]
  apply Hom.ext'
  · exact funext fun x => hV (f.onV x)
  · exact funext fun x => hE (f.onE x)
  · exact funext fun x => hF (f.onF x)

theorem zeroPi2_of_retraction_square (f : Hom X Y) (g : Hom X' Y')
    (a : Hom X X') (b : Hom Y Y') (r : Hom Y' Y)
    (hV : ∀ y, r.onV (b.onV y) = y)
    (hE : ∀ y, r.onE (b.onE y) = y)
    (hF : ∀ y, r.onF (b.onF y) = y)
    (hsq : b.comp f = g.comp a) (hz : ZeroPi2 g) : ZeroPi2 f := by
  have H := zeroPi2_comp_left r (g.comp a) (zeroPi2_comp_right g a hz)
  grind [hom_retraction_square]

theorem pi1Trivial_comp_right (g : Hom Y Z) (f : Hom X Y) (hz : Pi1Trivial g) :
    Pi1Trivial (g.comp f) := by
  intro x p hp
  simpa [mapPath_comp, Hom.comp, Function.comp_def] using hz (f.onV x) (mapPath f p) (isPath_mapPath f hp)

theorem pi1Trivial_of_retraction_square (f : Hom X Y) (g : Hom X' Y')
    (a : Hom X X') (b : Hom Y Y') (r : Hom Y' Y)
    (hV : ∀ y, r.onV (b.onV y) = y)
    (hE : ∀ y, r.onE (b.onE y) = y)
    (hF : ∀ y, r.onF (b.onF y) = y)
    (hsq : b.comp f = g.comp a) (hz : Pi1Trivial g) : Pi1Trivial f := by
  have H := Pi1Trivial.comp_left r (pi1Trivial_comp_right g a hz)
  grind [hom_retraction_square]
end

section
open CategoryTheory AlgebraicTopology TopologicalSingular
open scoped Simplicial
variable {P : Type} [PartialOrder P]
theorem mathlibOrderNerve_d_single n s r :
    (AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) n).hom (Finsupp.single s r) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Finsupp.single ((nerve P).δ i s) r := by
  simp [AlternatingFaceMapComplex.objD, mathlibOrderNerveModule,
    SimplicialObject.δ, ModuleCat.free]

/-- Mathlib's differential and the augmented list boundary coincide in every positive degree. -/
theorem orderNerveGradedEncode_boundary n c :
    orderNerveGradedEncode n ((AlternatingFaceMapComplex.objD
      (mathlibOrderNerveModule P) n).hom c) =
      Nerve.bdry (orderNerveGradedEncode (n + 1) c) := by
  induction c using Finsupp.induction_linear with
  | single s r =>
    rw [mathlibOrderNerve_d_single, map_sum, orderNerveGradedEncode_single,
      map_zsmul, Nerve.bdry_of]
    unfold orderNerveVertexList
    rw [Nerve.bdryOn_ofFn, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, orderNerveGradedEncode_single, smul_comm]
    rfl

  | _ => simp_all [map_add]
/-- Realize a homogeneous part of the augmented nerve by the canonical unit. -/
def orderNerveGradedRealize (P : Type) [PartialOrder P] n :
    Nerve.Ch P →ₗ[ℤ] Chain (orderNerveRealization P) n :=
  ((orderNerveExplicitSingularMap P).f n).hom.comp (orderNerveGradedDecode n)

theorem orderNerveGradedRealize_boundary n {c} (hc : c ∈ Nerve.Inc P) :
    boundary n (orderNerveGradedRealize P (n + 1) c) =
      orderNerveGradedRealize P n (Nerve.bdry c) := by
  have hd : (AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) n).hom
      (orderNerveGradedDecode (n + 1) c) = orderNerveGradedDecode n (Nerve.bdry c) := by
    apply orderNerveGradedEncode_injective n
    rw [orderNerveGradedEncode_boundary, orderNerveGradedEncode_decode _ hc,
      orderNerveGradedEncode_decode _ (Nerve.bdry_mem_inc hc), Nerve.lengthProjection_bdry]
  have he := congrArg (fun f => f (orderNerveGradedDecode (n + 1) c))
    ((orderNerveExplicitSingularMap P).comm (n + 1) n)
  rw [complex_d, AlternatingFaceMapComplex.obj_d_eq] at he
  change (boundary n) ((orderNerveExplicitSingularMap P).f (n + 1)
      (orderNerveGradedDecode (n + 1) c)) =
    (orderNerveExplicitSingularMap P).f n (orderNerveGradedDecode n (Nerve.bdry c))
  rw [← hd]
  exact he

theorem orderNerveGradedRealize_supported n A
    {c} (hc : c ∈ Nerve.IncOn A) :
    orderNerveGradedRealize P n c ∈
      subChains (orderNerveRealizationSubcomplex P A : Set (orderNerveRealization P)) n := by
  classical
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨l, hl, rfl⟩
    change (orderNerveExplicitSingularMap P).f n (orderNerveGradedDecode n
      (FreeAbelianGroup.of l)) ∈ _
    rw [orderNerveGradedDecode_of]
    by_cases h : ∃ s : ComposableArrows P n, orderNerveVertexList s = l
    · rw [orderNerveGradedDecodeList, dif_pos h, orderNerveExplicitSingularMap_single]
      apply single_mem_subChains
      intro z
      apply orderNerveSingularSimplex_supported
      intro i
      apply hl.2
      have hs : h.choose.obj i ∈ orderNerveVertexList h.choose := List.mem_ofFn.mpr ⟨i, rfl⟩
      exact (congrArg (fun L => h.choose.obj i ∈ L) h.choose_spec).mp hs
    · simp_all [orderNerveGradedDecodeList, map_zero]
  | zero => simp
  | add x y _ _ hx hy => aesop
  | neg x _ hx => simp_all
end

section
variable {P Q : Type} [PartialOrder P] [PartialOrder Q] (v : Q)
    (e : P ≃o StrictBelow v)
def lowerConeMap : WithTop P → Set.Iic v := WithTop.recTopCoe
  ⟨v, le_rfl⟩ (fun p => ⟨(e p).val, (e p).property.le⟩)


theorem lowerConeMap_bijective : Function.Bijective (lowerConeMap v e) := by
  constructor
  · intro a b h
    induction a using WithTop.recTopCoe with
    | top =>
        induction b using WithTop.recTopCoe with
        | top => rfl
        | coe b => exact ((ne_of_lt (e b).property)
            (congrArg Subtype.val h).symm).elim
    | coe a =>
        induction b using WithTop.recTopCoe with
        | top => exact ((ne_of_lt (e a).property) (congrArg Subtype.val h)).elim
        | coe b =>
            exact congrArg (fun p : P => (p : WithTop P))
              (e.injective (Subtype.ext (congrArg (fun y : Set.Iic v => y.val) h)))
  · intro x
    by_cases hx : x.val = v
    · exact ⟨⊤, Subtype.ext hx.symm⟩
    · let p : StrictBelow v := ⟨x.val, lt_of_le_of_ne x.property hx⟩
      exact ⟨(e.symm p : WithTop P), Subtype.ext
        (congrArg (fun y : StrictBelow v => y.val) (e.apply_symm_apply p))⟩

def lowerConeOrderIso : WithTop P ≃o Set.Iic v where
  toEquiv := Equiv.ofBijective (lowerConeMap v e) (lowerConeMap_bijective v e)
  map_rel_iff' := by
    intro a b
    induction a using WithTop.recTopCoe with
    | top =>
        induction b using WithTop.recTopCoe with
        | top => exact iff_of_true le_rfl le_rfl
        | coe b =>
            exact iff_of_false (not_le_of_gt (e b).property) (not_le_of_gt (WithTop.coe_lt_top b))
    | coe a =>
        induction b using WithTop.recTopCoe with
        | top => exact iff_of_true (e a).property.le le_top
        | coe b =>
            exact e.map_rel_iff.trans WithTop.coe_le_coe.symm

def lowerConeBoundary : P →o Set.Iic v where
  toFun p := ⟨(e p).val, (e p).property.le⟩
  monotone' := fun _ _ h => e.monotone h

theorem lowerConeRealization_boundary x :
    orderNerveRealizationOrderIso (lowerConeOrderIso v e) (orderNerveConeBase P x) =
      orderNerveRealizationMap (lowerConeBoundary v e) (lowerConeBoundary v e).monotone x := by
  erw [orderNerveRealizationMap_comp]
  rfl

variable [Fintype P] [Nonempty P]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (b : orderNerveRealization P ≃ₜ RelativeAttachment.UnitBoundary E)

def lowerConeBallHomeomorph :
    orderNerveRealization (Set.Iic v) ≃ₜ RelativeAttachment.ClosedUnitBall E :=
  (orderNerveRealizationOrderIso (lowerConeOrderIso v e)).symm.trans
    (orderNerveWithTopBallHomeomorph b)

theorem lowerConeBallHomeomorph_boundary x :
    lowerConeBallHomeomorph v e b
      (orderNerveRealizationMap (lowerConeBoundary v e) (lowerConeBoundary v e).monotone x) =
      RelativeAttachment.unitBoundaryInclusion E (b x) := by
  rw [← lowerConeRealization_boundary]
  change orderNerveWithTopBallHomeomorph b
      ((orderNerveRealizationOrderIso (lowerConeOrderIso v e)).symm
        (orderNerveRealizationOrderIso (lowerConeOrderIso v e) (orderNerveConeBase P x))) = _
  rw [Homeomorph.symm_apply_apply, orderNerveWithTopBallHomeomorph_boundary]
end

section
open scoped Topology
open RelativeAttachment
variable {P J : Type} [PartialOrder P] (S : J → P → Prop)
  (C : J → Type) [∀ j, PartialOrder (C j)] [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)]
  (e : ∀ j, C j ≃o StrictBelow (ConeAdj.apex (S := S) j))
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  (b : ∀ j, orderNerveRealization (C j) ≃ₜ UnitBoundary E)
def coneAdjLinkOrderIso j : C j ≃o ConeAdjBoundary S j :=
  (e j).trans (coneAdjBoundaryOrderIso S j).symm

def coneAdjLinkRealizationHomeomorph j :
    orderNerveRealization (C j) ≃ₜ orderNerveRealization (ConeAdjBoundary S j) :=
  orderNerveRealizationOrderIso (coneAdjLinkOrderIso S C e j)

def coneAdjSphereHomeomorph j :
    orderNerveRealization (ConeAdjBoundary S j) ≃ₜ UnitBoundary E :=
  (coneAdjLinkRealizationHomeomorph S C e j).symm.trans (b j)

def coneAdjBallHomeomorph j :
    orderNerveRealization (ConeAdjDisk S j) ≃ₜ ClosedUnitBall E :=
  lowerConeBallHomeomorph (ConeAdj.apex j) (e j) (b j)

theorem coneAdjLinkRealization_boundary j x :
    orderNerveRealizationMap (Subtype.val : ConeAdjBoundary S j → ConeAdjDisk S j)
        (fun _ _ h => h) (coneAdjLinkRealizationHomeomorph S C e j x) =
      orderNerveRealizationMap (lowerConeBoundary (ConeAdj.apex j) (e j))
        (lowerConeBoundary (ConeAdj.apex j) (e j)).monotone x := by
  erw [orderNerveRealizationMap_comp]
  rfl

theorem coneAdjBallHomeomorph_boundary j
    x :
    coneAdjBallHomeomorph S C e b j
        (orderNerveRealizationMap Subtype.val (fun _ _ h => h) x) =
      unitBoundaryInclusion E (coneAdjSphereHomeomorph S C e b j x) := by
  have h := lowerConeBallHomeomorph_boundary (ConeAdj.apex (S := S) j) (e j) (b j)
    ((coneAdjLinkRealizationHomeomorph S C e j).symm x)
  rw [← coneAdjLinkRealization_boundary S C e j, Homeomorph.apply_symm_apply] at h
  exact h

def coneAdjSphereFamilyHomeomorph :
    (Σ j, orderNerveRealization (ConeAdjBoundary S j)) ≃ₜ BoundaryFamily J E :=
  sigmaFiberHomeomorph (coneAdjSphereHomeomorph S C e b)

def coneAdjBallFamilyHomeomorph :
    (Σ j, orderNerveRealization (ConeAdjDisk S j)) ≃ₜ DiskFamily J E :=
  sigmaFiberHomeomorph (coneAdjBallHomeomorph S C e b)

def coneAdjDiskAttaching : C(BoundaryFamily J E, orderNerveRealization (ConeAdjBase S)) :=
  (coneAdjRealizationAttaching S).comp (coneAdjSphereFamilyHomeomorph S C e b).symm.toContinuousMap

omit [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)] [ProperSpace E] in
theorem coneAdjDiskAttaching_link j x :
    coneAdjDiskAttaching S C e b ⟨j, b j x⟩ =
      coneAdjRealizationAttaching S ⟨j, coneAdjLinkRealizationHomeomorph S C e j x⟩ := by
  have hs : coneAdjSphereFamilyHomeomorph S C e b
      ⟨j, coneAdjLinkRealizationHomeomorph S C e j x⟩ = ⟨j, b j x⟩ := by
    change (⟨j, b j ((coneAdjLinkRealizationHomeomorph S C e j).symm
      (coneAdjLinkRealizationHomeomorph S C e j x))⟩ : BoundaryFamily J E) = _
    rw [Homeomorph.symm_apply_apply]
  change coneAdjRealizationAttaching S
    ((coneAdjSphereFamilyHomeomorph S C e b).symm ⟨j, b j x⟩) = _
  rw [← hs, Homeomorph.symm_apply_apply]

theorem coneAdjRealizationBoundary_injective : Function.Injective (coneAdjRealizationBoundary S) := by
  rintro ⟨j, x⟩ ⟨k, y⟩ h
  have hk : j = k := congrArg Sigma.fst h
  subst k
  exact congrArg (Sigma.mk j) (orderNerveRealizationMap_injective
    (Subtype.val : ConeAdjBoundary S j → ConeAdjDisk S j) (fun _ _ h => h)
    Subtype.val_injective (eq_of_heq (Sigma.mk.inj h).2))

def coneAdjAttachmentDiskHomeomorph :
    RelativeAttachment.Space (coneAdjRealizationAttaching S) (coneAdjRealizationBoundary S)
      ≃ₜ DiskAttachment (coneAdjDiskAttaching S C e b) :=
  attachmentDiagramHomeomorph
    (coneAdjRealizationAttaching S) (coneAdjRealizationBoundary S)
    (coneAdjDiskAttaching S C e b) (boundaryFamilyInclusion J E)
    (coneAdjSphereFamilyHomeomorph S C e b).toEquiv (Homeomorph.refl _)
    (coneAdjBallFamilyHomeomorph S C e b)
    (fun a => by
      change coneAdjRealizationAttaching S a = coneAdjRealizationAttaching S
        ((coneAdjSphereFamilyHomeomorph S C e b).symm
          (coneAdjSphereFamilyHomeomorph S C e b a))
      rw [Homeomorph.symm_apply_apply])
    (fun a => by
      rcases a with ⟨j, x⟩
      exact congrArg (Sigma.mk j) (coneAdjBallHomeomorph_boundary S C e b j x))
    (boundaryFamilyInclusion_isClosedEmbedding J E).injective
    (coneAdjRealizationBoundary_injective S)

/-- The realization is a genuine family of disks attached to its old part. -/
def coneAdjRealizationDiskHomeomorph :
    orderNerveRealization (ConeAdj S) ≃ₜ DiskAttachment (coneAdjDiskAttaching S C e b) :=
  (coneAdjRealizationAttachmentHomeomorph S).symm.trans
    (coneAdjAttachmentDiskHomeomorph S C e b)

@[simp] theorem coneAdjRealizationDiskHomeomorph_old
    x :
    coneAdjRealizationDiskHomeomorph S C e b (coneAdjRealizationOld S x) =
      old (coneAdjDiskAttaching S C e b) (boundaryFamilyInclusion J E) x := by
  rw [← coneAdjRealizationAttachmentHomeomorph_old]
  change coneAdjAttachmentDiskHomeomorph S C e b
    ((coneAdjRealizationAttachmentHomeomorph S).symm
      (coneAdjRealizationAttachmentHomeomorph S _)) = _
  rw [Homeomorph.symm_apply_apply]
  exact attachmentDiagramHomeomorph_old ..

@[simp] theorem coneAdjRealizationDiskHomeomorph_cell
    z :
    coneAdjRealizationDiskHomeomorph S C e b (coneAdjRealizationCell S z) =
      cell (coneAdjDiskAttaching S C e b) (boundaryFamilyInclusion J E)
        (coneAdjBallFamilyHomeomorph S C e b z) := by
  rw [← coneAdjRealizationAttachmentHomeomorph_cell]
  change coneAdjAttachmentDiskHomeomorph S C e b
    ((coneAdjRealizationAttachmentHomeomorph S).symm
      (coneAdjRealizationAttachmentHomeomorph S _)) = _
  rw [Homeomorph.symm_apply_apply]
  exact attachmentDiagramHomeomorph_cell ..
end

section
open RelativeAttachment
open scoped unitInterval
variable {P Q : Type} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q)
theorem orderNerveRadialCone_natural r x :
    orderNerveRealizationOrderIso e.withTopCongr (orderNerveRadialCone P (r, x)) =
      orderNerveRadialCone Q (r, orderNerveRealizationOrderIso e x) := by
  apply orderNerveRealizationCoordinates_injective (WithTop Q)
  funext q
  obtain ⟨p, rfl⟩ := e.withTopCongr.surjective q
  erw [orderNerveRealizationCoordinates_map_injective _ _ e.withTopCongr.injective]
  induction p using WithTop.recTopCoe with
  | top => simp
  | coe p =>
      erw [orderNerveRadialCone_coordinate, orderNerveRadialCone_coordinate]
      exact congrArg ((r : ℝ) * ·)
        (orderNerveRealizationCoordinates_map_injective e e.monotone e.injective x p).symm

variable [Fintype P] [Nonempty P] [Fintype Q] [Nonempty Q]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  (bP : orderNerveRealization P ≃ₜ UnitBoundary E)
  (bQ : orderNerveRealization Q ≃ₜ UnitBoundary E)
  (hb : ∀ x, bQ (orderNerveRealizationOrderIso e x) = bP x)

include hb in
theorem orderNerveWithTopBallHomeomorph_natural x :
    orderNerveWithTopBallHomeomorph bQ (orderNerveRealizationOrderIso e.withTopCongr x) =
      orderNerveWithTopBallHomeomorph bP x := by
  obtain ⟨⟨r, y⟩, rfl⟩ := orderNerveRadialCone_surjective P x
  simp_all [orderNerveRadialCone_natural, orderNerveWithTopBallHomeomorph_radial]
end

section
open CategoryTheory AlgebraicTopology TopologicalSingular SingularSubdivision
variable {P : Type} [PartialOrder P]
def orderRefinementSmall (P : Type) [PartialOrder P] n :
    Chain (orderNerveRealization P) n →ₗ[ℤ] smallChains (orderNerveRealizationOpenStar P) n :=
  (smallRefinement (orderNerveRealizationOpenStar P) (orderNerveRealizationOpenStar_isOpen P)
    (orderNerveRealizationOpenStar_cover P) n).codRestrict _
      (smallRefinement_mem_small _ _ _ n)

theorem orderRefinementSmall_boundary n c :
    smallBoundary (orderNerveRealizationOpenStar P) n (orderRefinementSmall P (n + 1) c) =
      orderRefinementSmall P n (boundary n c) := by
  apply Subtype.ext
  exact smallRefinement_boundary _ _ _ n c

def orderSingularToNerve (P : Type) [PartialOrder P] n :
    Chain (orderNerveRealization P) n →ₗ[ℤ] Nerve.Ch P :=
  (orderTightToNerve P n).comp (orderRefinementSmall P n)

theorem orderSingularToNerve_boundary n c :
    Nerve.bdry (orderSingularToNerve P (n + 1) c) =
      orderSingularToNerve P n (boundary n c) := by
  erw [orderTightToNerve_boundary, orderRefinementSmall_boundary]
  rfl

theorem orderSingularToNerve_zero_boundary c :
    Nerve.bdry (orderSingularToNerve P 0 c) =
      augmentation c • FreeAbelianGroup.of ([] : List P) := by
  erw [orderSmallToNerve0_boundary]
  rfl

theorem orderSingularToNerve_length n c :
    Nerve.lengthProjection (n + 1) (orderSingularToNerve P n c) = orderSingularToNerve P n c :=
  orderTightToNerve_length n _

theorem orderSingularToNerve_mem_inc n c :
    orderSingularToNerve P n c ∈ Nerve.Inc P := orderTightToNerve_mem_inc n _

theorem orderSingularToNerve_supported n A
    {c}
    (hc : c ∈ subChains (orderNerveRealizationSubcomplex P A : Set (orderNerveRealization P)) n) :
    orderSingularToNerve P n c ∈ Nerve.IncOn A :=
  orderTightToNerve_supported n A _ (smallRefinement_support _ _ _ n _ hc)

/-- The return map on the original simplicial chains. -/
def orderNerveRoundTrip (P : Type) [PartialOrder P] n :
    (ComposableArrows P n →₀ ℤ) →ₗ[ℤ] Nerve.Ch P :=
  (orderSingularToNerve P n).comp ((orderNerveExplicitSingularMap P).f n).hom

theorem orderNerveRoundTrip_boundary n c :
    Nerve.bdry (orderNerveRoundTrip P (n + 1) c) =
      orderNerveRoundTrip P n
        ((AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) n).hom c) := by
  have he := congrArg (fun f => f c) ((orderNerveExplicitSingularMap P).comm (n + 1) n)
  rw [complex_d, AlternatingFaceMapComplex.obj_d_eq] at he
  erw [orderSingularToNerve_boundary]
  exact congrArg (orderSingularToNerve P n) he

theorem orderNerveRoundTrip_supported n s :
    orderNerveRoundTrip P n (Finsupp.single s 1) ∈ Nerve.IncOn (Set.range s.obj) := by
  apply orderSingularToNerve_supported
  erw [orderNerveExplicitSingularMap_single]
  exact single_mem_subChains _ n _ 1 (orderNerveSingularSimplex_supported _ s (fun i => ⟨i, rfl⟩))

theorem orderNerveRoundTrip_zero_boundary c :
    Nerve.bdry (orderNerveRoundTrip P 0 c) = Nerve.bdry (orderNerveGradedEncode 0 c) := by
  induction c using Finsupp.induction_linear with
  | single s r =>
    change Nerve.bdry (orderSingularToNerve P 0 ((orderNerveExplicitSingularMap P).f 0 _)) = _
    rw [orderNerveExplicitSingularMap_single, orderSingularToNerve_zero_boundary,
      augmentation_single, orderNerveGradedEncode_single, map_zsmul, Nerve.bdry_of]
    simp [orderNerveVertexList, List.ofFn_succ, Nerve.bdryOn]

  | _ => simp_all
open CategoryTheory AlgebraicTopology
open scoped Simplicial
abbrev orderSimplicialBoundary (P : Type) [PartialOrder P] (n : ℕ) :=
  (AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) n).hom

theorem orderSimplicialBoundary_squared n c :
    orderSimplicialBoundary P n (orderSimplicialBoundary P (n + 1) c) = 0 := by
  apply orderNerveGradedEncode_injective n
  rw [orderNerveGradedEncode_boundary, orderNerveGradedEncode_boundary, Nerve.bdry_bdry, map_zero]

theorem orderNerveGradedEncode_length n (c : ComposableArrows P n →₀ ℤ) :
    Nerve.lengthProjection (n + 1) (orderNerveGradedEncode n c) = orderNerveGradedEncode n c := by
  induction c using Finsupp.induction_linear with
  | single s r =>
    rw [orderNerveGradedEncode_single, map_zsmul, Nerve.lengthProjection_of,
      if_pos (orderNerveVertexList_length s)]

  | _ => simp_all
theorem orderNerveGradedEncode_single_supported (n : ℕ) (s : ComposableArrows P n) :
    orderNerveGradedEncode n (Finsupp.single s 1) ∈ Nerve.IncOn (Set.range s.obj) := by
  rw [orderNerveGradedEncode_single, one_smul]
  apply Nerve.of_mem_incOn (orderNerveVertexList_chain s)
  intro p hp
  exact List.mem_ofFn.mp hp

theorem orderNerveSimplexCarrier_acyclic {n} (s : ComposableArrows P n) :
    Nerve.AcyclicIn (Set.range s.obj) := by
  apply Nerve.acyclicIn_of_subtype _ ⟨s.obj 0, ⟨0, rfl⟩⟩
  intro c hc hz
  apply orderNerve_cycle_bounds_of_comparable (⟨s.obj 0, ⟨0, rfl⟩⟩ : Set.range s.obj) ?_ hc hz
  rintro ⟨p, ⟨i, rfl⟩⟩
  exact Or.inr (s.monotone (Fin.zero_le i))

theorem orderNerveSimplexCarrier_face {n : ℕ} (s : ComposableArrows P (n + 1))
    (i : Fin (n + 2)) : Set.range ((nerve P).δ i s).obj ⊆ Set.range s.obj := by
  rintro p ⟨j, rfl⟩
  aesop

theorem orderSimplicialBoundary_map_carrier {n}
    (f : (ComposableArrows P n →₀ ℤ) →ₗ[ℤ] Nerve.Ch P)
    (hf : ∀ s, f (Finsupp.single s 1) ∈ Nerve.IncOn (Set.range s.obj))
    s :
    f (orderSimplicialBoundary P n (Finsupp.single s 1)) ∈ Nerve.IncOn (Set.range s.obj) := by
  rw [mathlibOrderNerve_d_single, map_sum]
  apply AddSubgroup.sum_mem
  intro i _
  rw [map_smul]
  apply AddSubgroup.zsmul_mem
  exact Nerve.incOn_mono (fun _ hp => orderNerveSimplexCarrier_face s i hp) (hf _)

theorem orderSimplicialMap_mem_inc {n}
    (f : (ComposableArrows P n →₀ ℤ) →ₗ[ℤ] Nerve.Ch P)
    (hf : ∀ s, f (Finsupp.single s 1) ∈ Nerve.IncOn (Set.range s.obj))
    (c : ComposableArrows P n →₀ ℤ) : f c ∈ Nerve.Inc P := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simpa [map_add] using (Nerve.Inc P).add_mem hc hd
  | single s r =>
    rw [show Finsupp.single s r = r • Finsupp.single s 1 by simp, map_smul]
    exact (Nerve.Inc P).zsmul_mem (Nerve.incOn_le_inc _ (hf s)) r
end

section
open CategoryTheory AlgebraicTopology TopologicalSingular
variable {P : Type} [PartialOrder P]
structure OrderReturnHomotopyStage (P : Type) [PartialOrder P] (n : ℕ) where
  map : (ComposableArrows P n →₀ ℤ) →ₗ[ℤ] Nerve.Ch P
  carrier : ∀ s, map (Finsupp.single s 1) ∈ Nerve.IncOn (Set.range s.obj)
  homogeneous : ∀ c, Nerve.lengthProjection (n + 2) (map c) = map c
  on_boundary : ∀ c : ComposableArrows P (n + 1) →₀ ℤ,
    Nerve.bdry (map (orderSimplicialBoundary P n c)) =
      orderNerveGradedEncode n (orderSimplicialBoundary P n c) -
        orderNerveRoundTrip P n (orderSimplicialBoundary P n c)

theorem orderNerveCarriedFill {n} (s : ComposableArrows P n) c
    (hc : c ∈ Nerve.IncOn (Set.range s.obj)) (hlen : Nerve.lengthProjection (n + 1) c = c)
    (hz : Nerve.bdry c = 0) :
    ∃ b, b ∈ Nerve.IncOn (Set.range s.obj) ∧
      Nerve.lengthProjection (n + 2) b = b ∧ Nerve.bdry b = c := by
  obtain ⟨b, hb, he⟩ := orderNerveSimplexCarrier_acyclic s c hc hz
  refine ⟨Nerve.lengthProjection (n + 2) b, Nerve.lengthProjection_mem_incOn _ hb,
    Nerve.lengthProjection_idempotent _ _, ?_⟩
  rw [← Nerve.lengthProjection_bdry, he, hlen]

theorem orderReturnHomotopyZero_fill (s : ComposableArrows P 0) :
    ∃ b, b ∈ Nerve.IncOn (Set.range s.obj) ∧
      Nerve.lengthProjection 2 b = b ∧ Nerve.bdry b =
        orderNerveGradedEncode 0 (Finsupp.single s 1) - orderNerveRoundTrip P 0 (Finsupp.single s 1) := by
  apply orderNerveCarriedFill s
  · simp [AddSubgroup.sub_mem, orderNerveGradedEncode_single_supported, orderNerveRoundTrip_supported]
  · rw [map_sub, orderNerveGradedEncode_length]
    congr 1
    exact orderSingularToNerve_length 0 _
  · rw [map_sub, orderNerveRoundTrip_zero_boundary, sub_self]

def orderReturnHomotopyZero : (ComposableArrows P 0 →₀ ℤ) →ₗ[ℤ] Nerve.Ch P :=
  Finsupp.linearCombination ℤ (fun s => (orderReturnHomotopyZero_fill s).choose)

theorem orderReturnHomotopyZero_single (s : ComposableArrows P 0) :
    orderReturnHomotopyZero (Finsupp.single s 1) = (orderReturnHomotopyZero_fill s).choose := by
  rw [orderReturnHomotopyZero, Finsupp.linearCombination_single, one_smul]

theorem orderReturnHomotopyZero_identity (c : ComposableArrows P 0 →₀ ℤ) :
    Nerve.bdry (orderReturnHomotopyZero c) = orderNerveGradedEncode 0 c - orderNerveRoundTrip P 0 c := by
  have he : Nerve.bdry.toIntLinearMap.comp orderReturnHomotopyZero =
      orderNerveGradedEncode 0 - orderNerveRoundTrip P 0 := by
    apply Finsupp.lhom_ext'
    intro s
    apply LinearMap.ext_ring
    simp
    rw [orderReturnHomotopyZero_single]
    exact (orderReturnHomotopyZero_fill s).choose_spec.2.2
  exact DFunLike.congr_fun he c

def orderReturnHomotopyStageZero : OrderReturnHomotopyStage P 0 where
  map := orderReturnHomotopyZero
  carrier s := by
    rw [orderReturnHomotopyZero_single]
    exact (orderReturnHomotopyZero_fill s).choose_spec.1
  homogeneous c := by
    have he : (Nerve.lengthProjection 2).toIntLinearMap.comp orderReturnHomotopyZero =
        (orderReturnHomotopyZero : (ComposableArrows P 0 →₀ ℤ) →ₗ[ℤ] Nerve.Ch P) := by
      apply Finsupp.lhom_ext'
      intro s
      apply LinearMap.ext_ring
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
      rw [orderReturnHomotopyZero_single]
      exact (orderReturnHomotopyZero_fill s).choose_spec.2.1
    exact DFunLike.congr_fun he c
  on_boundary c := orderReturnHomotopyZero_identity _
theorem orderReturnHomotopyNext_fill {n : ℕ} (H : OrderReturnHomotopyStage P n)
    (s : ComposableArrows P (n + 1)) :
    ∃ b, b ∈ Nerve.IncOn (Set.range s.obj) ∧
      Nerve.lengthProjection (n + 3) b = b ∧ Nerve.bdry b =
        orderNerveGradedEncode (n + 1) (Finsupp.single s 1) -
          orderNerveRoundTrip P (n + 1) (Finsupp.single s 1) -
            H.map (orderSimplicialBoundary P n (Finsupp.single s 1)) := by
  apply orderNerveCarriedFill s
  · exact AddSubgroup.sub_mem _
      (AddSubgroup.sub_mem _ (orderNerveGradedEncode_single_supported (n + 1) s)
        (orderNerveRoundTrip_supported (n + 1) s))
      (orderSimplicialBoundary_map_carrier H.map H.carrier s)
  · rw [map_sub, map_sub, orderNerveGradedEncode_length, H.homogeneous]
    congr 2
    exact orderSingularToNerve_length (n + 1) _
  · rw [map_sub, map_sub, ← orderNerveGradedEncode_boundary,
      orderNerveRoundTrip_boundary, H.on_boundary, sub_self]

def orderReturnHomotopyNextMap {n} (H : OrderReturnHomotopyStage P n) :
    (ComposableArrows P (n + 1) →₀ ℤ) →ₗ[ℤ] Nerve.Ch P :=
  Finsupp.linearCombination ℤ (fun s => (orderReturnHomotopyNext_fill H s).choose)

theorem orderReturnHomotopyNextMap_single {n : ℕ} (H : OrderReturnHomotopyStage P n)
    (s : ComposableArrows P (n + 1)) :
    orderReturnHomotopyNextMap H (Finsupp.single s 1) = (orderReturnHomotopyNext_fill H s).choose := by
  rw [orderReturnHomotopyNextMap, Finsupp.linearCombination_single, one_smul]

theorem orderReturnHomotopyNextMap_identity {n} H
    (c : ComposableArrows P (n + 1) →₀ ℤ) :
    Nerve.bdry (orderReturnHomotopyNextMap H c) =
      orderNerveGradedEncode (n + 1) c - orderNerveRoundTrip P (n + 1) c -
        H.map (orderSimplicialBoundary P n c) := by
  let D : (ComposableArrows P (n + 1) →₀ ℤ) →ₗ[ℤ] (ComposableArrows P n →₀ ℤ) :=
    orderSimplicialBoundary P n
  have he : Nerve.bdry.toIntLinearMap.comp (orderReturnHomotopyNextMap H) =
      orderNerveGradedEncode (n + 1) - orderNerveRoundTrip P (n + 1) -
        H.map.comp D := by
    apply Finsupp.lhom_ext'
    intro s
    apply LinearMap.ext_ring
    simp
    rw [orderReturnHomotopyNextMap_single]
    exact (orderReturnHomotopyNext_fill H s).choose_spec.2.2
  exact DFunLike.congr_fun he c

def orderReturnHomotopyStageNext {n} (H : OrderReturnHomotopyStage P n) :
    OrderReturnHomotopyStage P (n + 1) where
  map := orderReturnHomotopyNextMap H
  carrier s := by
    rw [orderReturnHomotopyNextMap_single]
    exact (orderReturnHomotopyNext_fill H s).choose_spec.1
  homogeneous c := by
    have he : (Nerve.lengthProjection (n + 3)).toIntLinearMap.comp (orderReturnHomotopyNextMap H) =
        orderReturnHomotopyNextMap H := by
      apply Finsupp.lhom_ext'
      intro s
      apply LinearMap.ext_ring
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
      rw [orderReturnHomotopyNextMap_single]
      exact (orderReturnHomotopyNext_fill H s).choose_spec.2.1
    exact DFunLike.congr_fun he c
  on_boundary c := by
    rw [orderReturnHomotopyNextMap_identity, orderSimplicialBoundary_squared, map_zero, sub_zero]

def orderReturnHomotopyStage (P : Type) [PartialOrder P] :
    (n : ℕ) → OrderReturnHomotopyStage P n
  | 0 => orderReturnHomotopyStageZero
  | n + 1 => orderReturnHomotopyStageNext (orderReturnHomotopyStage P n)

def orderReturnHomotopy (P : Type) [PartialOrder P] n :
    (ComposableArrows P n →₀ ℤ) →ₗ[ℤ] Nerve.Ch P :=
  (orderReturnHomotopyStage P n).map

/-- Going through actual singular chains and returning to the nerve is
chain homotopic to the original simplicial chain map. -/
theorem orderReturnHomotopy_identity n c :
    Nerve.bdry (orderReturnHomotopy P (n + 1) c) =
      orderNerveGradedEncode (n + 1) c - orderNerveRoundTrip P (n + 1) c -
        orderReturnHomotopy P n (orderSimplicialBoundary P n c) :=
  orderReturnHomotopyNextMap_identity (orderReturnHomotopyStage P n) c


theorem orderNerveExplicitSingular_reflects_boundaries n
    (c : ComposableArrows P (n + 1) →₀ ℤ) (hc : orderSimplicialBoundary P n c = 0)
    b
    (hb : boundary (n + 1) b = (orderNerveExplicitSingularMap P).f (n + 1) c) :
    ∃ a, orderSimplicialBoundary P (n + 1) a = c := by
  let w := orderSingularToNerve P (n + 2) b + orderReturnHomotopy P (n + 1) c
  have hw : w ∈ Nerve.Inc P := AddSubgroup.add_mem _
    (orderSingularToNerve_mem_inc _ _) ((fun n c => orderSimplicialMap_mem_inc _ (orderReturnHomotopyStage P n).carrier c) _ _)
  have hd : Nerve.bdry w = orderNerveGradedEncode (n + 1) c := by
    rw [map_add, orderSingularToNerve_boundary, hb, orderReturnHomotopy_identity,
      hc, map_zero, sub_zero]
    change orderNerveRoundTrip P (n + 1) c +
      (orderNerveGradedEncode (n + 1) c - orderNerveRoundTrip P (n + 1) c) = _
    abel
  refine ⟨orderNerveGradedDecode (n + 2) w, ?_⟩
  apply orderNerveGradedEncode_injective (n + 1)
  rw [orderNerveGradedEncode_boundary, orderNerveGradedEncode_decode _ hw,
    ← Nerve.lengthProjection_bdry, hd, orderNerveGradedEncode_length]

end

section
open CategoryTheory AlgebraicTopology TopologicalSingular
theorem orderNerveExplicitSingularHomology_mono (P : Type) [PartialOrder P] n :
    Mono (HomologicalComplex.homologyMap (orderNerveExplicitSingularMap P) (n + 1)) := by
  apply shortComplex_homologyMap_mono_of_reflects_boundaries
  intro c hc hb
  change (AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P)).d (n + 1)
    ((ComplexShape.down ℕ).next (n + 1)) c = 0 at hc
  rw [ChainComplex.next_nat_succ, AlternatingFaceMapComplex.obj_d_eq] at hc
  change ∃ b,
    (complex (orderNerveRealization P)).d ((ComplexShape.down ℕ).prev (n + 1)) (n + 1) b = _ at hb
  rw [ChainComplex.prev] at hb
  obtain ⟨b, hb⟩ := hb
  rw [complex_d] at hb
  obtain ⟨a, ha⟩ := orderNerveExplicitSingular_reflects_boundaries n c hc b hb
  change ∃ a,
    (AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P)).d
      ((ComplexShape.down ℕ).prev (n + 1)) (n + 1) a = c
  rw [ChainComplex.prev]
  refine ⟨a, ?_⟩
  rw [AlternatingFaceMapComplex.obj_d_eq]
  exact ha

theorem orderNerveSingularH2Comparison_mono (P : Type) [PartialOrder P] :
    Mono (orderNerveSingularH2Comparison P) := by
  rw [orderNerveSingularH2Comparison_factor]
  letI := orderNerveExplicitSingularHomology_mono P 1
  infer_instance

theorem orderCellSingularH2Map_injective (P : Type) [PartialOrder P] :
    Function.Injective (orderCellSingularH2Map P) := by
  have h := (ModuleCat.mono_iff_injective _).mp (orderNerveSingularH2Comparison_mono P)
  exact h.comp (mathlibOrderNerveComplexH2Equiv P).injective

/-- An actual isomorphism, with the original natural comparison as forward map. -/
def orderCellSingularH2Equiv (P : Type) [PartialOrder P] :
    OrderNerveH2 P ≃ₗ[ℤ]
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
        (orderNerveRealization P)) :=
  LinearEquiv.ofBijective (orderCellSingularH2Map P)
    ⟨orderCellSingularH2Map_injective P, orderCellSingularH2Map_surjective P⟩

theorem orderCellSingularH2Equiv_natural {P Q : Type} [PartialOrder P] [PartialOrder Q]
    f hf z :
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (orderNerveRealizationMap f hf)).hom (orderCellSingularH2Equiv P z)) =
        orderCellSingularH2Equiv Q (orderNerveH2Map f hf z) :=
  orderCellSingularH2Map_natural f hf z

open CategoryTheory SingularSubdivision
variable {P : Type} [PartialOrder P]
def orderSmallSingularApproximation (P : Type) [PartialOrder P] n :
    smallChains (orderNerveRealizationOpenStar P) n →ₗ[ℤ] Chain (orderNerveRealization P) n :=
  (orderNerveGradedRealize P n).comp (orderSmallToNerve P n)

theorem orderSmallSingularApproximation_boundary n
    c :
    boundary n (orderSmallSingularApproximation P (n + 1) c) =
      orderSmallSingularApproximation P n (smallBoundary (orderNerveRealizationOpenStar P) n c) := by
  erw [orderNerveGradedRealize_boundary n (orderSmallToNerve_mem_inc (n + 1) c),
    orderSmallToNerve_boundary]
  rfl

theorem orderSmallSingularApproximation_carrier n (σ : OrderSmallSimplex P n) :
    orderSmallSingularApproximation P n (orderSmallSingle σ 1) ∈
      orderSingularCarrierChains σ.val n :=
  orderNerveGradedRealize_supported n _ (orderSmallToNerve_carrier n σ)

theorem orderSmallSingularApproximation_zero :
    orderSmallSingularApproximation P 0 = orderSmallSingularApproximation0 := by
  apply orderSmallSingle_spans
  intro σ
  change orderNerveGradedRealize P 0 (orderSmallToNerve0 (orderSmallSingle σ 1)) = _
  rw [orderSmallToNerve0_single, one_smul, orderSmallSingularApproximation0_single]
  have hl : orderNerveVertexList (ComposableArrows.mk₀ (orderSmallChosenVertex σ)) =
      [orderSmallChosenVertex σ] := by simp [orderNerveVertexList, List.ofFn_succ]
  change (orderNerveExplicitSingularMap P).f 0
    (orderNerveGradedDecode 0 (FreeAbelianGroup.of [orderSmallChosenVertex σ])) = _
  rw [orderNerveGradedDecode_of, ← hl, orderNerveGradedDecodeList_vertexList,
    orderNerveExplicitSingularMap_single]
  rfl

open SingularSubdivision
structure OrderSmallHomotopyStage (P : Type) [PartialOrder P] (n : ℕ) where
  map : smallChains (orderNerveRealizationOpenStar P) n →ₗ[ℤ]
    Chain (orderNerveRealization P) (n + 1)
  carrier : ∀ σ : OrderSmallSimplex P n,
    map (orderSmallSingle σ 1) ∈ orderSingularCarrierChains σ.val (n + 1)
  on_boundary : ∀ c : smallChains (orderNerveRealizationOpenStar P) (n + 1),
    boundary n (map (smallBoundary (orderNerveRealizationOpenStar P) n c)) =
      boundary n c.val - orderSmallSingularApproximation P n
        (smallBoundary (orderNerveRealizationOpenStar P) n c)

def orderSmallHomotopyStageZero : OrderSmallHomotopyStage P 0 where
  map := orderSmallHomotopy0
  carrier := orderSmallHomotopy0_carrier
  on_boundary c := by
    rw [orderSmallHomotopy0_boundary, orderSmallSingularApproximation_zero]
    rfl

theorem orderSmallHomotopyStage_fill {n} (s : OrderSmallHomotopyStage P n)
    (σ : OrderSmallSimplex P (n + 1)) :
    ∃ b,
      b ∈ orderSingularCarrierChains σ.val (n + 2) ∧
      boundary (n + 1) b = Finsupp.single σ.val 1 -
        orderSmallSingularApproximation P (n + 1) (orderSmallSingle σ 1) -
        s.map (smallBoundary (orderNerveRealizationOpenStar P) n (orderSmallSingle σ 1)) := by
  apply orderSingularCarrierChains_cycle_bounds σ.val σ.property n
  · exact Submodule.sub_mem _
      (Submodule.sub_mem _ (orderSingularCarrierChains_single σ.val 1)
        (orderSmallSingularApproximation_carrier (n + 1) σ))
      (orderSmallBoundary_map_carrier s.map s.carrier σ)
  · rw [map_sub, map_sub, orderSmallSingularApproximation_boundary, s.on_boundary]
    exact sub_self _

def orderSmallHomotopyStageNextMap {n} (s : OrderSmallHomotopyStage P n) :
    smallChains (orderNerveRealizationOpenStar P) (n + 1) →ₗ[ℤ]
      Chain (orderNerveRealization P) (n + 2) :=
  (Finsupp.linearCombination ℤ (fun σ => (orderSmallHomotopyStage_fill s σ).choose)).comp
    (orderSmallChainEquiv P (n + 1)).toLinearMap

theorem orderSmallHomotopyStageNextMap_single {n} s
    (σ : OrderSmallSimplex P (n + 1)) :
    orderSmallHomotopyStageNextMap s (orderSmallSingle σ 1) =
      (orderSmallHomotopyStage_fill s σ).choose := by
  have he := (orderSmallChainEquiv P (n + 1)).apply_symm_apply (Finsupp.single σ 1)
  rw [orderSmallChainEquiv_symm_single] at he
  change (Finsupp.linearCombination ℤ (fun τ : OrderSmallSimplex P (n + 1) =>
    (orderSmallHomotopyStage_fill s τ).choose))
      ((orderSmallChainEquiv P (n + 1)) (orderSmallSingle σ 1)) = _
  simp_all

theorem orderSmallHomotopyStageNextMap_boundary {n} s
    c :
    boundary (n + 1) (orderSmallHomotopyStageNextMap s c) =
      c.val - orderSmallSingularApproximation P (n + 1) c -
        s.map (smallBoundary (orderNerveRealizationOpenStar P) n c) := by
  have he : (boundary (n + 1)).comp (orderSmallHomotopyStageNextMap s) =
      (smallChains (orderNerveRealizationOpenStar P) (n + 1)).subtype -
        orderSmallSingularApproximation P (n + 1) -
        s.map.comp (smallBoundary (orderNerveRealizationOpenStar P) n) := by
    apply orderSmallSingle_spans
    intro σ
    simp [LinearMap.comp_apply, LinearMap.sub_apply, orderSmallHomotopyStageNextMap_single]
    exact (orderSmallHomotopyStage_fill s σ).choose_spec.2
  exact DFunLike.congr_fun he c

def orderSmallHomotopyStageNext {n} (s : OrderSmallHomotopyStage P n) :
    OrderSmallHomotopyStage P (n + 1) where
  map := orderSmallHomotopyStageNextMap s
  carrier σ := by
    rw [orderSmallHomotopyStageNextMap_single]
    exact (orderSmallHomotopyStage_fill s σ).choose_spec.1
  on_boundary c := by
    rw [orderSmallHomotopyStageNextMap_boundary]
    have hd := DFunLike.congr_fun (smallBoundary_squared (orderNerveRealizationOpenStar P) n) c
    change smallBoundary (orderNerveRealizationOpenStar P) n
      (smallBoundary (orderNerveRealizationOpenStar P) (n + 1) c) = 0 at hd
    rw [hd, map_zero, sub_zero]
    rfl

def orderSmallHomotopyStage (P : Type) [PartialOrder P] :
    (n : ℕ) → OrderSmallHomotopyStage P n
  | 0 => orderSmallHomotopyStageZero
  | n + 1 => orderSmallHomotopyStageNext (orderSmallHomotopyStage P n)

def orderSmallHomotopy (P : Type) [PartialOrder P] n :
    smallChains (orderNerveRealizationOpenStar P) n →ₗ[ℤ]
      Chain (orderNerveRealization P) (n + 1) :=
  (orderSmallHomotopyStage P n).map

/-- A carried chain homotopy from the realized approximation to inclusion, in every degree. -/
theorem orderSmallHomotopy_boundary n
    c :
    boundary (n + 1) (orderSmallHomotopy P (n + 1) c) =
      c.val - orderSmallSingularApproximation P (n + 1) c -
        orderSmallHomotopy P n (smallBoundary (orderNerveRealizationOpenStar P) n c) :=
  orderSmallHomotopyStageNextMap_boundary (orderSmallHomotopyStage P n) c

theorem orderSmallSingularApproximation_homologous n
    c
    (hc : smallBoundary (orderNerveRealizationOpenStar P) n c = 0) :
    ∃ b,
      boundary (n + 1) b = c.val - orderSmallSingularApproximation P (n + 1) c := by
  refine ⟨orderSmallHomotopy P (n + 1) c, ?_⟩
  rw [orderSmallHomotopy_boundary, hc, map_zero, sub_zero]

theorem orderNerveRealization_cycle_nerveRepresentative n
    c (hc : boundary n c = 0) :
    ∃ z, z ∈ Nerve.Inc P ∧ Nerve.lengthProjection (n + 2) z = z ∧
      Nerve.bdry z = 0 ∧ ∃ b,
        boundary (n + 1) b = c - orderNerveGradedRealize P (n + 1) z := by
  obtain ⟨d, hd, hz, a, ha⟩ := orderNerveRealization_exists_small_cycle P n c hc
  let d' : smallChains (orderNerveRealizationOpenStar P) (n + 1) := ⟨d, hd⟩
  have hd' : smallBoundary (orderNerveRealizationOpenStar P) n d' = 0 := Subtype.ext hz
  obtain ⟨b, hb⟩ := orderSmallSingularApproximation_homologous n d' hd'
  refine ⟨orderSmallToNerve P (n + 1) d', orderSmallToNerve_mem_inc _ _,
    orderSmallToNerve_length _ _, ?_, b - a, ?_⟩
  · rw [orderSmallToNerve_boundary, hd', map_zero]
  · aesop
end

section
open CategoryTheory AlgebraicTopology TopologicalSingular
theorem orderNerveExplicitSingularHomology_epi (P : Type) [PartialOrder P] n :
    Epi (HomologicalComplex.homologyMap (orderNerveExplicitSingularMap P) (n + 1)) := by
  apply shortComplex_homologyMap_epi_of_representatives
  intro c hc
  change (complex (orderNerveRealization P)).d (n + 1)
    ((ComplexShape.down ℕ).next (n + 1)) c = 0 at hc
  rw [ChainComplex.next_nat_succ, complex_d] at hc
  obtain ⟨z, hz, _, hz0, b, hb⟩ := orderNerveRealization_cycle_nerveRepresentative n c hc
  refine ⟨orderNerveGradedDecode (n + 1) z, ?_, ?_⟩
  · change (AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P)).d (n + 1)
      ((ComplexShape.down ℕ).next (n + 1)) _ = 0
    rw [ChainComplex.next_nat_succ, AlternatingFaceMapComplex.obj_d_eq]
    apply orderNerveGradedEncode_injective n
    erw [orderNerveGradedEncode_boundary, orderNerveGradedEncode_decode _ hz,
      ← Nerve.lengthProjection_bdry, hz0, map_zero]
  · change ∃ a,
      (complex (orderNerveRealization P)).d ((ComplexShape.down ℕ).prev (n + 1)) (n + 1) a = _
    erw [ChainComplex.prev]
    refine ⟨b, ?_⟩
    erw [complex_d]
    exact hb

/-- The canonical realized-simplex map computes the actual positive integral
singular homology of every order-nerve realization, without finiteness assumptions. -/
theorem orderNerveExplicitSingularHomology_isIso (P : Type) [PartialOrder P] n :
    IsIso (HomologicalComplex.homologyMap (orderNerveExplicitSingularMap P) (n + 1)) := by simp [orderNerveExplicitSingularHomology_mono, orderNerveExplicitSingularHomology_epi, isIso_of_mono_of_epi]

def orderNervePositiveSingularHomologyIso (P : Type) [PartialOrder P] n :
    (AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P)).homology (n + 1) ≅
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj (ModuleCat.of ℤ ℤ)).obj
        (orderNerveRealization P)) := by
  letI := orderNerveExplicitSingularHomology_isIso P n
  exact asIso (HomologicalComplex.homologyMap (orderNerveExplicitSingularMap P) (n + 1)) ≪≫
    homologyMathlibIso (orderNerveRealization P) (n + 1)

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
  AlgebraicTopology Simplicial
theorem freeSSet_PInfty_eq_zero (X : SSet) (d n : ℕ)
    [X.HasDimensionLT d] (hn : d ≤ n) :
    (DoldKan.PInfty (X := X ⋙ ModuleCat.free ℤ)).f n = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  change ((DoldKan.PInfty (X := X ⋙ ModuleCat.free ℤ)).f n).hom c = 0
  induction c using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add c e hc he => rw [map_add, hc, he, add_zero]
  | single s r =>
    have hs : s ∈ X.degenerate n := by
      rw [X.degenerate_eq_top_of_hasDimensionLT d n hn]
      trivial
    obtain ⟨m, hm, θ, y, rfl⟩ := hs
    have hθ : ¬ Mono θ := by
      intro hθ
      exact (not_le_of_gt hm) (SimplexCategory.len_le_of_mono θ)
    have h := DoldKan.degeneracy_comp_PInfty (X ⋙ ModuleCat.free ℤ) n θ hθ
    simpa [ModuleCat.free] using congrArg (fun f => f.hom (Finsupp.single y r)) h

/-- Homology of the alternating-face complex vanishes above simplicial dimension. -/
theorem freeSSet_homology_isZero_of_dimension (X : SSet) (d n : ℕ)
    [X.HasDimensionLT d] (hn : d ≤ n) :
    Limits.IsZero ((AlternatingFaceMapComplex.obj (X ⋙ ModuleCat.free ℤ)).homology n) := by
  let K := AlternatingFaceMapComplex.obj (X ⋙ ModuleCat.free ℤ)
  let p : K ⟶ K := DoldKan.PInfty
  have hp := freeSSet_PInfty_eq_zero X d n hn
  have hz : HomologicalComplex.homologyMap p n = 0 := by
    rw [← cancel_epi (K.homologyπ n), HomologicalComplex.homologyπ_naturality,
      comp_zero]
    have hc : HomologicalComplex.cyclesMap p n = 0 := by
      rw [← cancel_mono (K.iCycles n), HomologicalComplex.cyclesMap_i, hp,
        zero_comp, comp_zero]
    rw [hc, zero_comp]
  apply (IsZero.iff_id_eq_zero _).mpr
  have hh := (DoldKan.homotopyPInftyToId (X ⋙ ModuleCat.free ℤ)).homologyMap_eq n
  aesop

/-- The dimension bound controls the precise singular homology used in Challenge. -/
theorem orderNerve_singularHomology_isZero_of_dimension (P : Type) [PartialOrder P]
    d n [(nerve P).HasDimensionLE d] (hn : d < n) :
    Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ ℤ)).obj (orderNerveRealization P)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (Nat.zero_le d |>.trans_lt hn))
  exact (freeSSet_homology_isZero_of_dimension (nerve P) (d + 1) (k + 1) hn).of_iso
    (orderNervePositiveSingularHomologyIso P k).symm

variable (P : Type) [PartialOrder P]
theorem orderRealization_acyclic_iff_homology_one_two [(nerve P).HasDimensionLE 2] :
    Whitehead.Acyclic (orderNerveRealization P) ↔
      Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).obj (orderNerveRealization P)) ∧
      Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (orderNerveRealization P)) := by
  constructor
  · tauto
  · rintro ⟨h1, h2⟩ n hn
    by_cases he1 : n = 1
    · simp_all
    by_cases he2 : n = 2
    · simp_all
    exact orderNerve_singularHomology_isZero_of_dimension P 2 n (by omega)

/-- Genuine finite fillings in the order nerve annihilate actual singular H2. -/
theorem orderRealization_homology_two_isZero_of_fillings
    (hfill : ∀ c, bdry2 (orderCx P) c = 0 →
      ∃ b, ordBoundary3 b = c) :
    Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (orderNerveRealization P)) := by
  have hz (z : OrderNerveH2 P) : z = 0 := by
    induction z using Submodule.Quotient.induction_on with
    | H c =>
      exact (orderNerveH2Class_eq_zero_iff P c.val c.property).mpr
        (hfill c.val c.property)
  letI : Subsingleton (OrderNerveH2 P) := ⟨fun x y => (hz x).trans (hz y).symm⟩
  letI := (orderCellSingularH2Equiv P).surjective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- The weak nerve's degenerate chains introduce no extra H2 obstruction. -/
theorem orderRealization_homology_two_isZero_of_strict_cycles_zero
    (hz : ∀ c, bdry2 (strictOrderCx P) c = 0 → c = 0) :
    Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (orderNerveRealization P)) := by
  apply orderRealization_homology_two_isZero_of_fillings P
  apply weak_twoCycle_filling_of_strict
  intro c hc
  exact ⟨0, by rw [map_zero, hz c hc]⟩
end

section
variable {X : Complex2.{u}} {x y : X.V} {p : List (X.E × Bool)}
theorem shiftV_reverse_cancel (hp : IsPath X.src X.tgt p x y) (v : UV X x) :
    shiftV hp (shiftV (isPath_revPath hp) v) = v := by
  induction v using UV.ind with
  | h q =>
      apply Quotient.sound
      change Htpy X x (endpt X x (shiftP hp (shiftP (isPath_revPath hp) q)).val)
        (p ++ (revPath p ++ q.val)) q.val
      rw [endpt_shiftP, endpt_shiftP]
      have h := Htpy.append_congr (hp.append (isPath_revPath hp)) q.property
        (htpy_append_revPath hp) (Htpy.refl q.val)
      simpa using h

theorem shiftF_reverse_cancel (hp : IsPath X.src X.tgt p x y) (f : UF X x) :
    shiftF hp (shiftF (isPath_revPath hp) f) = f :=
  Subtype.ext (Prod.ext (shiftV_reverse_cancel hp f.val.1) rfl)

theorem chain2_shift_reverse_cancel (hp : IsPath X.src X.tgt p x y) (c : UF X x →₀ ℤ) :
    chain2 (shiftHom hp) (chain2 (shiftHom (isPath_revPath hp)) c) = c := by
  change Finsupp.mapDomain (shiftF hp) (Finsupp.mapDomain (shiftF (isPath_revPath hp)) c) = c
  rw [← Finsupp.mapDomain_comp]
  have hf : shiftF hp ∘ shiftF (isPath_revPath hp) = id := funext (shiftF_reverse_cancel hp)
  rw [hf, Finsupp.mapDomain_id]

theorem pi2FromSub_shift {L : Complex2.{u}} (f : Hom L X)
    (hp : IsPath X.src X.tgt p x y) {c : UF X y →₀ ℤ}
    (hc : c ∈ Pi2FromSub f y) : chain2 (shiftHom hp) c ∈ Pi2FromSub f x := by
  obtain ⟨l, φ, hV, hE, hF, z, hz, rfl⟩ := hc
  refine ⟨l, (shiftHom hp).comp φ, ?_, hE, hF, z, hz, ?_⟩
  · intro v
    erw [endV_shiftV, hV]
  · change Finsupp.mapDomain (shiftF hp) (Finsupp.mapDomain φ.onF z) =
      Finsupp.mapDomain ((shiftHom hp).comp φ).onF z
    rw [← Finsupp.mapDomain_comp]
    rfl

theorem pi2Generated_changeBase {L : Complex2.{u}} (f : Hom L X)
    (hp : IsPath X.src X.tgt p x y)
    (hgen : ∀ c : UF X y →₀ ℤ, bdry2 (uCover X y) c = 0 → c ∈ Submodule.span ℤ (Pi2FromSub f y))
    (c : UF X x →₀ ℤ) (hc : bdry2 (uCover X x) c = 0) :
    c ∈ Submodule.span ℤ (Pi2FromSub f x) := by
  let d := chain2 (shiftHom (isPath_revPath hp)) c
  have hd : bdry2 (uCover X y) d = 0 := by rw [bdry2_chain2, hc, map_zero]
  have hg := hgen d hd
  have hm : chain2 (shiftHom hp) d ∈ Submodule.span ℤ (Pi2FromSub f x) := by
    have hle : Submodule.span ℤ (Pi2FromSub f y) ≤
        (Submodule.span ℤ (Pi2FromSub f x)).comap (chain2 (shiftHom hp)) := by
      apply Submodule.span_le.mpr
      intro z hz
      exact Submodule.subset_span (pi2FromSub_shift f hp hz)
    exact hle hg
  rw [show chain2 (shiftHom hp) d = c from chain2_shift_reverse_cancel hp c] at hm
  exact hm
end

section
variable {D K : Complex2.{u}} {Q : Type v} [Group Q]
  (p : Hom D K) (hp : IsCovering p) (a : DeckAction D Q) (hr : IsRegular p a)
  (he : ∀ q e, p.onE (a.smulE q e) = p.onE e)
  (hf : ∀ q f, p.onF (a.smulF q f) = p.onF f)
include hp in
theorem isConnected_of_covering (hD : IsConnected D) : IsConnected K := by
  intro x y
  obtain ⟨d, rfl⟩ := hp.surjV x
  obtain ⟨e, rfl⟩ := hp.surjV y
  obtain ⟨l, hl⟩ := hD d e
  exact ⟨mapPath p l, isPath_mapPath p hl⟩

include hp hr he hf in
/-- Every genuine two-cycle of every universal cover of the pushout lies
in the span of actual lifted spherical classes from L. -/
theorem regularCover_cycle_mem_pi2FromSub_span
    (hDconn : IsConnected D) (hD : IsAcyclic D) (d₀ : D.V)
    {L : Complex2.{u}} (i : Hom D L)
    (hiV : Function.Injective i.onV) (hiE : Function.Injective i.onE)
    (hiF : Function.Injective i.onF) (hL : IsConnected L) (ht : Pi1Trivial i)
    (x : (pushoutComplex p i hiV hiE).V)
    (c : UF (pushoutComplex p i hiV hiE) x →₀ ℤ)
    (hc : bdry2 (uCover (pushoutComplex p i hiV hiE) x) c = 0) :
    c ∈ Submodule.span ℤ (Pi2FromSub (pushoutMap p i hiV hiE hiF) x) := by
  have hT := isConnected_pushoutComplex p i hiV hiE
    (isConnected_of_covering p hp hDconn) hL d₀
  obtain ⟨l, hl⟩ := hT x ((pushoutMap p i hiV hiE hiF).onV (i.onV d₀))
  grind [pi2Generated_changeBase, PushoutRelativeCopies.cycle_mem_span_at_core]
end

section
variable {D K : Complex2.{u}} {p : Hom D K} {d₀ : D.V}
theorem coverV_surjective (hcov : IsCovering p) (hconn : IsConnected D) :
    Function.Surjective (coverV hcov (d₀ := d₀) rfl) := by
  intro v
  obtain ⟨m, hm⟩ := hconn d₀ v
  refine ⟨UV.mk (pathFromMap p d₀ hm), ?_⟩
  exact coverV_eq hcov rfl ⟨m, hm, rfl⟩

/-- Simple connectivity removes precisely the ambiguity between lifts of path classes. -/
theorem coverV_injective (hcov : IsCovering p) (hsc : SimplyConnected D) :
    Function.Injective (coverV hcov (d₀ := d₀) rfl) := by
  intro c d
  induction c using UV.ind with
  | h q =>
    induction d using UV.ind with
    | h r =>
      intro he
      obtain ⟨m, hm, hmq⟩ := coverV_spec hcov rfl q
      obtain ⟨n, hn, hnr⟩ := coverV_spec hcov rfl r
      rw [← he] at hn
      have htriv := fun a l hl => mapPath_htpy p (hsc a l hl)
      have hh := htpy_mapPath_of_pi1Trivial htriv hm hn
      rw [hmq, hnr] at hh
      apply UV.sound
      have hend := onV_coverV hcov rfl (UV.mk q)
      rw [hend] at hh
      exact hh

theorem coverF_injective (hcov : IsCovering p) (hsc : SimplyConnected D) :
    Function.Injective (coverF hcov (d₀ := d₀) rfl) := by
  intro c d he
  apply Subtype.ext
  apply Prod.ext
  · grind [base_coverF, coverV_injective]
  · grind [onF_coverF]

/-- Identify a lifted face by its projected cell and its lifted base vertex. -/
theorem coverF_eq_of_base_and_image (hcov : IsCovering p) (c : UF K (p.onV d₀))
    (g : D.F) (himage : p.onF g = c.1.2)
    (hbase : D.base g = coverV hcov (d₀ := d₀) rfl c.1.1) :
    coverF hcov (d₀ := d₀) rfl c = g := by
  obtain ⟨w, -, hw⟩ := exists_unique_liftCell hcov c.1.2
    (v := coverV hcov (d₀ := d₀) rfl c.1.1) (coverF_cond hcov rfl c)
  grind [onF_coverF, base_coverF]
end

section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]
def UOrdTet (P : Type u) [PartialOrder P] (a : P) :=
  {vt : UV (orderCx P) a × OrdTet P // endV vt.1 = vt.2.1.1}

variable {a : P}

/-- The lifted first face starts at the next vertex of the simplex. -/
def uOrdTetFace0 (t : UOrdTet P a) : UF (orderCx P) a :=
  ⟨(extend (ordPos t.1.2.2.1) t.1.1,
    ⟨(t.1.2.1.2.1, t.1.2.1.2.2.1, t.1.2.1.2.2.2), t.1.2.2.2⟩),
    endV_extend (eb := ordPos t.1.2.2.1) t.2⟩

def uOrdTetFace1 (t : UOrdTet P a) : UF (orderCx P) a :=
  ⟨(t.1.1, ⟨(t.1.2.1.1, t.1.2.1.2.2.1, t.1.2.1.2.2.2),
    t.1.2.2.1.trans t.1.2.2.2.1, t.1.2.2.2.2⟩), t.2⟩

def uOrdTetFace2 (t : UOrdTet P a) : UF (orderCx P) a :=
  ⟨(t.1.1, ⟨(t.1.2.1.1, t.1.2.1.2.1, t.1.2.1.2.2.2),
    t.1.2.2.1, t.1.2.2.2.1.trans t.1.2.2.2.2⟩), t.2⟩

def uOrdTetFace3 (t : UOrdTet P a) : UF (orderCx P) a :=
  ⟨(t.1.1, ⟨(t.1.2.1.1, t.1.2.1.2.1, t.1.2.1.2.2.1),
    t.1.2.2.1, t.1.2.2.2.1⟩), t.2⟩

def uOrdTetBoundary (t : UOrdTet P a) : UF (orderCx P) a →₀ ℤ :=
  Finsupp.single (uOrdTetFace0 t) 1 - Finsupp.single (uOrdTetFace1 t) 1 +
    Finsupp.single (uOrdTetFace2 t) 1 - Finsupp.single (uOrdTetFace3 t) 1

def uOrdBoundary3 : (UOrdTet P a →₀ ℤ) →ₗ[ℤ] (UF (orderCx P) a →₀ ℤ) :=
  Finsupp.linearCombination ℤ uOrdTetBoundary

variable {f : P → Q} (hf : IsPosetCover f) (d₀ : P)

/-- The three-cell lift into a simply connected poset covering, extending the canonical
 path-class covering map on vertices and faces. -/
def coveredOrdTet (t : UOrdTet Q (f d₀)) : OrdTet P :=
  Classical.choose (hf.existsUnique_tetLift t.1.2
    (@coverV (orderCx P) (orderCx Q) (orderCxMap f hf.mono)
      (f d₀) d₀ (isCovering_orderCxMap hf) rfl t.1.1)
    (by
      have h := @onV_coverV (orderCx P) (orderCx Q) (orderCxMap f hf.mono)
        (f d₀) d₀ (isCovering_orderCxMap hf) rfl t.1.1
      exact h.trans t.2))

theorem coveredOrdTet_spec t :
    (coveredOrdTet hf d₀ t).1.1 =
      @coverV (orderCx P) (orderCx Q) (orderCxMap f hf.mono)
        (f d₀) d₀ (isCovering_orderCxMap hf) rfl t.1.1 ∧
    ordTetMap f hf.mono (coveredOrdTet hf d₀ t) = t.1.2 :=
  (Classical.choose_spec (hf.existsUnique_tetLift t.1.2
    (@coverV (orderCx P) (orderCx Q) (orderCxMap f hf.mono)
      (f d₀) d₀ (isCovering_orderCxMap hf) rfl t.1.1)
    (by exact (@onV_coverV (orderCx P) (orderCx Q) (orderCxMap f hf.mono)
      (f d₀) d₀ (isCovering_orderCxMap hf) rfl t.1.1).trans t.2))).1

theorem coveredOrdTet_surjective (hconn : IsConnected (orderCx P)) :
    Function.Surjective (coveredOrdTet hf d₀) := by
  intro t
  obtain ⟨v, hv⟩ := coverV_surjective (d₀ := d₀) (isCovering_orderCxMap hf) hconn t.1.1
  have he : endV v = f t.1.1 := by
    rw [← onV_coverV (isCovering_orderCxMap hf) (d₀ := d₀) (x₀ := f d₀) rfl v, hv]
    rfl
  let s : UOrdTet Q (f d₀) := ⟨(v, ordTetMap f hf.mono t), he⟩
  refine ⟨s, ?_⟩
  obtain ⟨w, -, hw⟩ := hf.existsUnique_tetLift (ordTetMap f hf.mono t) t.1.1 rfl
  exact (hw _ ⟨(coveredOrdTet_spec hf d₀ s).1.trans hv,
      (coveredOrdTet_spec hf d₀ s).2⟩).trans (hw t ⟨rfl, rfl⟩).symm

/-- The four actual two-faces of a weak three-simplex. -/
def ordTetFace0 (t : OrdTet P) : OrdTri P :=
  ⟨(t.1.2.1, t.1.2.2.1, t.1.2.2.2), t.2.2⟩
def ordTetFace1 (t : OrdTet P) : OrdTri P :=
  ⟨(t.1.1, t.1.2.2.1, t.1.2.2.2), t.2.1.trans t.2.2.1, t.2.2.2⟩
def ordTetFace2 (t : OrdTet P) : OrdTri P :=
  ⟨(t.1.1, t.1.2.1, t.1.2.2.2), t.2.1, t.2.2.1.trans t.2.2.2⟩
def ordTetFace3 (t : OrdTet P) : OrdTri P :=
  ⟨(t.1.1, t.1.2.1, t.1.2.2.1), t.2.1, t.2.2.1⟩

theorem coverF_uOrdTetFace1 t :
    coverF (isCovering_orderCxMap hf) (d₀ := d₀) (x₀ := f d₀) rfl (uOrdTetFace1 t) =
      ordTetFace1 (coveredOrdTet hf d₀ t) := by
  apply coverF_eq_of_base_and_image (isCovering_orderCxMap hf)
  · change (orderCxMap f hf.mono).onF (ordTetFace1 (coveredOrdTet hf d₀ t)) =
      ordTetFace1 t.1.2
    rw [← (coveredOrdTet_spec hf d₀ t).2]
    rfl
  · exact (coveredOrdTet_spec hf d₀ t).1

theorem coverF_uOrdTetFace2 t :
    coverF (isCovering_orderCxMap hf) (d₀ := d₀) (x₀ := f d₀) rfl (uOrdTetFace2 t) =
      ordTetFace2 (coveredOrdTet hf d₀ t) := by
  apply coverF_eq_of_base_and_image (isCovering_orderCxMap hf)
  · change (orderCxMap f hf.mono).onF (ordTetFace2 (coveredOrdTet hf d₀ t)) =
      ordTetFace2 t.1.2
    rw [← (coveredOrdTet_spec hf d₀ t).2]
    rfl
  · exact (coveredOrdTet_spec hf d₀ t).1

theorem coverF_uOrdTetFace3 t :
    coverF (isCovering_orderCxMap hf) (d₀ := d₀) (x₀ := f d₀) rfl (uOrdTetFace3 t) =
      ordTetFace3 (coveredOrdTet hf d₀ t) := by
  apply coverF_eq_of_base_and_image (isCovering_orderCxMap hf)
  · change (orderCxMap f hf.mono).onF (ordTetFace3 (coveredOrdTet hf d₀ t)) =
      ordTetFace3 t.1.2
    rw [← (coveredOrdTet_spec hf d₀ t).2]
    rfl
  · exact (coveredOrdTet_spec hf d₀ t).1

theorem coverF_uOrdTetFace0 t :
    coverF (isCovering_orderCxMap hf) (d₀ := d₀) (x₀ := f d₀) rfl (uOrdTetFace0 t) =
      ordTetFace0 (coveredOrdTet hf d₀ t) := by
  apply coverF_eq_of_base_and_image (isCovering_orderCxMap hf)
  · change (orderCxMap f hf.mono).onF (ordTetFace0 (coveredOrdTet hf d₀ t)) =
      ordTetFace0 t.1.2
    rw [← (coveredOrdTet_spec hf d₀ t).2]
    rfl
  · have hm := coverV_extend (isCovering_orderCxMap hf) (d₀ := d₀) (x₀ := f d₀) rfl
      (c := t.1.1) (eb := ordPos t.1.2.2.1) t.2
      (x := ordPos (coveredOrdTet hf d₀ t).2.1)
      (by exact (coveredOrdTet_spec hf d₀ t).1) (by
        rw [← (coveredOrdTet_spec hf d₀ t).2]
        rfl)
    exact hm.symm

/-- The canonical cover map carries the full lifted three-boundary to the actual
 three-boundary upstairs, face by face. -/
theorem coverF_uOrdTetBoundary t :
    Finsupp.mapDomain (coverF (isCovering_orderCxMap hf) (d₀ := d₀) (x₀ := f d₀) rfl)
      (uOrdTetBoundary t) = ordTetBoundary (coveredOrdTet hf d₀ t) := by
  have hsub (x y : UF (orderCx Q) (f d₀) →₀ ℤ) :
      Finsupp.mapDomain (coverF (isCovering_orderCxMap hf) (d₀ := d₀) (x₀ := f d₀) rfl) (x - y) =
        Finsupp.mapDomain (coverF (isCovering_orderCxMap hf) (d₀ := d₀) (x₀ := f d₀) rfl) x -
          Finsupp.mapDomain (coverF (isCovering_orderCxMap hf) (d₀ := d₀) (x₀ := f d₀) rfl) y :=
    (Finsupp.lmapDomain ℤ ℤ (coverF (isCovering_orderCxMap hf) (d₀ := d₀) (x₀ := f d₀) rfl)).map_sub x y
  simp [uOrdTetBoundary, hsub, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
    coverF_uOrdTetFace0 hf d₀ t, coverF_uOrdTetFace1 hf d₀ t,
    coverF_uOrdTetFace2 hf d₀ t, coverF_uOrdTetFace3 hf d₀ t]
  rfl

/-- The canonical covering comparison is a chain map also in degree three. -/
theorem coverHom_uOrdBoundary3 c :
    chain2 (coverHom (isCovering_orderCxMap hf) (d₀ := d₀) (x₀ := f d₀) rfl)
      (uOrdBoundary3 c) =
    ordBoundary3 (Finsupp.mapDomain (coveredOrdTet hf d₀) c) := by
  induction c using Finsupp.induction_linear with
  | single t n =>
    change Finsupp.mapDomain
      (coverF (isCovering_orderCxMap hf) (d₀ := d₀) (x₀ := f d₀) rfl)
      (uOrdBoundary3 (Finsupp.single t n)) = _
    simp [uOrdBoundary3, Finsupp.linearCombination_single, Finsupp.mapDomain_smul,
      coverF_uOrdTetBoundary hf d₀ t, Finsupp.mapDomain_single, ordBoundary3]

  | _ => simp_all [map_add, Finsupp.mapDomain_add]
include hf in
/-- Actual full-nerve degree-two exactness transports to the path-class universal cover
 through the constructed covering comparison. -/
theorem exists_uOrdBoundary3_of_cover_exact (hconn : IsConnected (orderCx P))
    (hsc : SimplyConnected (orderCx P))
    (hfill : ∀ z, bdry2 (orderCx P) z = 0 →
      ∃ y, ordBoundary3 y = z)
    z
    (hz : bdry2 (uCover (orderCx Q) (f d₀)) z = 0) :
    ∃ y, uOrdBoundary3 y = z := by
  let p := coverHom (isCovering_orderCxMap hf) (d₀ := d₀) (x₀ := f d₀) rfl
  have hz' : bdry2 (orderCx P) (chain2 p z) = 0 := by
    rw [bdry2_chain2, hz, map_zero]
  obtain ⟨w, hw⟩ := hfill (chain2 p z) hz'
  obtain ⟨y, hy⟩ := Finsupp.mapDomain_surjective (coveredOrdTet_surjective hf d₀ hconn) w
  refine ⟨y, ?_⟩
  apply Finsupp.mapDomain_injective
    (coverF_injective (d₀ := d₀) (isCovering_orderCxMap hf) hsc)
  change chain2 p (uOrdBoundary3 y) = chain2 p z
  rw [coverHom_uOrdBoundary3 hf d₀ y, hy, hw]
end

section
variable {P : Type u} [PartialOrder P] {a : P}
def uOrderTet (t : OrdTet (UOrder P a)) : UOrdTet P a :=
  ⟨(t.1.1, ⟨(uOrderEnd t.1.1, uOrderEnd t.1.2.1,
    uOrderEnd t.1.2.2.1, uOrderEnd t.1.2.2.2),
    uOrderEnd_monotone t.2.1, uOrderEnd_monotone t.2.2.1,
    uOrderEnd_monotone t.2.2.2⟩), rfl⟩

/-- The four actual lifted faces have precisely the alternating nerve boundary. -/
theorem uOrderTet_boundary (t : OrdTet (UOrder P a)) :
    Finsupp.mapDomain uOrderFace (ordTetBoundary t) = uOrdTetBoundary (uOrderTet t) := by
  obtain ⟨⟨v, w, z, r⟩, hvw, hwz, hzr⟩ := t
  let t : OrdTet (UOrder P a) := ⟨(v, w, z, r), hvw, hwz, hzr⟩
  have h0 : uOrderFace ⟨(w, z, r), hwz, hzr⟩ = uOrdTetFace0 (uOrderTet t) := by
    apply Subtype.ext
    exact Prod.ext hvw.2.symm (Subtype.ext rfl)
  have h1 : uOrderFace ⟨(v, z, r), hvw.trans hwz, hzr⟩ =
      uOrdTetFace1 (uOrderTet t) := rfl
  have h2 : uOrderFace ⟨(v, w, r), hvw, hwz.trans hzr⟩ =
      uOrdTetFace2 (uOrderTet t) := rfl
  have h3 : uOrderFace ⟨(v, w, z), hvw, hwz⟩ = uOrdTetFace3 (uOrderTet t) := rfl
  have hsub (x y : OrdTri (UOrder P a) →₀ ℤ) :
      Finsupp.mapDomain uOrderFace (x - y) =
        Finsupp.mapDomain uOrderFace x - Finsupp.mapDomain uOrderFace y :=
    (Finsupp.lmapDomain ℤ ℤ uOrderFace).map_sub x y
  simp [ordTetBoundary, hsub, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
    uOrdTetBoundary]
  grind

/-- The cellular comparison commutes with the full actual universal-cover three-boundary. -/
theorem uOrderHom_ordBoundary3 (c : OrdTet (UOrder P a) →₀ ℤ) :
    chain2 uOrderHom (ordBoundary3 c) = uOrdBoundary3 (Finsupp.mapDomain uOrderTet c) := by
  induction c using Finsupp.induction_linear with
  | single t n =>
    rw [ordBoundary3, Finsupp.linearCombination_single, map_smul]
    change n • Finsupp.mapDomain uOrderFace (ordTetBoundary t) = _
    rw [uOrderTet_boundary, Finsupp.mapDomain_single, uOrdBoundary3,
      Finsupp.linearCombination_single]
  | _ => simp_all [map_add, Finsupp.mapDomain_add]
theorem uOrderTet_surjective : Function.Surjective (uOrderTet (P := P) (a := a)) := by
  rintro ⟨⟨v, t⟩, hv⟩
  have hv' : uOrderEnd (v : UOrder P a) = t.1.1 := hv
  let h : uOrderEnd (v : UOrder P a) ≤ t.1.2.1 := hv'.le.trans t.2.1
  let w := uOrderStep (v : UOrder P a) t.1.2.1 h
  let h' : uOrderEnd w ≤ t.1.2.2.1 := (uOrderStep_end v _ h).le.trans t.2.2.1
  let z := uOrderStep w t.1.2.2.1 h'
  let h'' : uOrderEnd z ≤ t.1.2.2.2 := (uOrderStep_end w _ h').le.trans t.2.2.2
  let r := uOrderStep z t.1.2.2.2 h''
  refine ⟨⟨(v, w, z, r), uOrderStep_le v _ h, uOrderStep_le w _ h',
    uOrderStep_le z _ h''⟩, ?_⟩
  exact Subtype.ext (Prod.ext rfl (Subtype.ext
    (Prod.ext hv (Prod.ext (uOrderStep_end v _ h)
      (Prod.ext (uOrderStep_end w _ h') (uOrderStep_end z _ h''))))))

/-- Genuine finite three-chains lift to genuine finite lifted-order three-chains. -/
theorem exists_uOrder_three_chain (c : UOrdTet P a →₀ ℤ) :
    ∃ d, Finsupp.mapDomain uOrderTet d = c :=
  Finsupp.mapDomain_surjective uOrderTet_surjective c

end

section
structure TopChainFS (K : Complex2.{u}) (n : ℕ) where
  X : ℕ → Complex2.{u}
  inc : ∀ r, Hom (X r) (X (r + 1))
  incV : ∀ r, Function.Injective (inc r).onV
  incE : ∀ r, Function.Injective (inc r).onE
  incF : ∀ r, Function.Injective (inc r).onF
  conn : ∀ r, IsConnected (X r)
  zero_pi2 : ∀ r, r < n → ZeroPi2 (inc r)
end

section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]
def uOrdTetMap f (hf : Monotone f) a (t : UOrdTet P a) : UOrdTet Q (f a) :=
  ⟨(@univLiftV (orderCx P) (orderCx Q) a (orderCxMap f hf) t.1.1, ordTetMap f hf t.1.2), by
    rw [endV_univLiftV, t.2]
    rfl⟩

theorem uOrdTetMap_face0 (f : P → Q) hf a t :
    univLiftF a (orderCxMap f hf) (uOrdTetFace0 t) = uOrdTetFace0 (uOrdTetMap f hf a t) := by
  apply Subtype.ext
  apply Prod.ext
  · exact univLiftV_extend a (orderCxMap f hf) (eb := ordPos t.1.2.2.1)
      (c := t.1.1) t.2
  · rfl

theorem uOrdTetMap_boundary (f : P → Q) hf a t :
    Finsupp.mapDomain (@univLiftF (orderCx P) (orderCx Q) a (orderCxMap f hf))
      (uOrdTetBoundary t) = uOrdTetBoundary (uOrdTetMap f hf a t) := by
  let L :=
    Finsupp.lmapDomain ℤ ℤ (@univLiftF (orderCx P) (orderCx Q) a (orderCxMap f hf))
  change L (uOrdTetBoundary t) = _
  simp only [uOrdTetBoundary, map_sub, map_add]
  simp only [L, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [uOrdTetMap_face0]
  rfl

theorem univLift_uOrdBoundary3 (f : P → Q) hf a
    (y : UOrdTet P a →₀ ℤ) :
    chain2 (univLift (orderCx P) (orderCxMap f hf) a) (uOrdBoundary3 y) =
      uOrdBoundary3 (Finsupp.mapDomain (uOrdTetMap f hf a) y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp [chain2, uOrdBoundary3]
  | add c d hc hd => rw [map_add, map_add, hc, hd, Finsupp.mapDomain_add, map_add]
  | single t n =>
    rw [uOrdBoundary3, Finsupp.linearCombination_single, map_smul]
    change n • Finsupp.mapDomain (@univLiftF (orderCx P) (orderCx Q) a (orderCxMap f hf))
      (uOrdTetBoundary t) = _
    rw [uOrdTetMap_boundary, Finsupp.mapDomain_single, uOrdBoundary3,
      Finsupp.linearCombination_single]
end

section
variable {P : Type u} [PartialOrder P] (a : P)
theorem hurewicz_uOrdTetBoundary t :
    hurewicz (orderCx P) a (uOrdTetBoundary t) = ordTetBoundary t.1.2 := by
  have hs (c d : UF (orderCx P) a →₀ ℤ) :
      Finsupp.mapDomain (univProj (orderCx P) a).onF (c - d) =
        Finsupp.mapDomain (univProj (orderCx P) a).onF c -
          Finsupp.mapDomain (univProj (orderCx P) a).onF d :=
    (Finsupp.lmapDomain ℤ ℤ (univProj (orderCx P) a).onF).map_sub c d
  change Finsupp.mapDomain (univProj (orderCx P) a).onF (uOrdTetBoundary t) = _
  simp [uOrdTetBoundary, hs, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
  rfl

/-- Augmentation commutes with the actual degree-three cellular boundary. -/
theorem hurewicz_uOrdBoundary3 c :
    hurewicz (orderCx P) a (uOrdBoundary3 c) =
      ordBoundary3 (Finsupp.mapDomain (fun t => t.1.2) c) := by
  induction c using Finsupp.induction_linear with
  | single t n =>
      rw [uOrdBoundary3, Finsupp.linearCombination_single, map_smul,
        hurewicz_uOrdTetBoundary, Finsupp.mapDomain_single, ordBoundary3,
        Finsupp.linearCombination_single]
  | _ => simp_all [map_add, Finsupp.mapDomain_add]
end

end FiniteChains.Comb

/-! Literal cellular isomorphisms for a bijective change of generator
labels, with two-cell labels fixed. Pending final Lean verification. -/

namespace FiniteChains.Comb.PresGeneratorRelabel
variable {A B J : Type u} [DecidableEq A] [DecidableEq B]
  (e : A ≃ B) (ρ : J → FreeGroup A) (σ : J → FreeGroup B)
  (hrel : ∀ j, σ j = FreeGroup.map e (ρ j))

def forward : Hom (presComplex ρ) (presComplex σ) :=
  presInclHom e e.injective ρ σ id hrel

include hrel in
theorem inverse_rel j : ρ j = FreeGroup.map e.symm (σ j) := by simp [hrel, FreeGroup.map.comp, FreeGroup.map.id]

def backward : Hom (presComplex σ) (presComplex ρ) :=
  presInclHom e.symm e.symm.injective σ ρ id (inverse_rel e ρ σ hrel)

theorem backward_forward_V x :
    (backward e ρ σ hrel).onV ((forward e ρ σ hrel).onV x) = x :=
  Subsingleton.elim _ _

theorem backward_forward_E x :
    (backward e ρ σ hrel).onE ((forward e ρ σ hrel).onE x) = x :=
  e.symm_apply_apply x

theorem backward_forward_F x :
    (backward e ρ σ hrel).onF ((forward e ρ σ hrel).onF x) = x := rfl

end FiniteChains.Comb.PresGeneratorRelabel

/-! Regular-cover descent for arbitrary cell sets, carrying the actual
inclusions. No finite-complement hypothesis is needed for the chain or
its spherical vanishing. Finiteness can be supplied only where wanted.
Unverified source. -/


namespace FiniteChains.Comb

theorem pushE_eq_inr_imp {D K L : Complex2.{u}} (p : Hom D K) (i : Hom D L)
    (hi : Function.Injective i.onE) (e : L.E) (w : OffE i)
    (h : pushE p i e = Sum.inr w) : e = w.val := by
  by_cases he : ∃ d, i.onE d = e
  · obtain ⟨d, rfl⟩ := he
    rw [pushE_of_mem p hi] at h
    exact (Sum.inl_ne_inr h).elim
  · rw [pushE_of_off p i ⟨e, fun d hd => he ⟨d, hd⟩⟩] at h
    exact congrArg (fun x => x.val) (Sum.inr.inj h)

theorem pushF_eq_inr_imp {D K L : Complex2.{u}} (p : Hom D K) (i : Hom D L)
    (hi : Function.Injective i.onF) (e : L.F) (w : OffF i)
    (h : pushF p i e = Sum.inr w) : e = w.val := by
  by_cases he : ∃ d, i.onF d = e
  · obtain ⟨d, rfl⟩ := he
    rw [pushF_of_mem p hi] at h
    exact (Sum.inl_ne_inr h).elim
  · rw [pushF_of_off p i ⟨e, fun d hd => he ⟨d, hd⟩⟩] at h
    exact congrArg (fun x => x.val) (Sum.inr.inj h)

section Proper
variable {D K L L' : Complex2.{u}} (p : Hom D K) (j : Hom D L) (j' : Hom D L')
  (k : Hom L L') (hjV : Function.Injective j.onV) (hjE : Function.Injective j.onE)
  (hj'V : Function.Injective j'.onV) (hj'E : Function.Injective j'.onE)
  (hj'F : Function.Injective j'.onF) (hkj : k.comp j = j')

end Proper

/-- Only actual map properties used in descent; no finite-cell assumptions. -/
structure RelativeCellChain (c : ℕ → Complex2.{u}) (n : ℕ) where
  inc : ∀ i, Hom (c i) (c (i + 1))
  incV : ∀ i, Function.Injective (inc i).onV
  incE : ∀ i, Function.Injective (inc i).onE
  incF : ∀ i, Function.Injective (inc i).onF
  conn : ∀ i, IsConnected (c i)
  zero : ∀ i < n, ZeroPi2 (inc i)
  pi1 : ∀ i, 1 ≤ i → i ≤ n → Pi1Trivial (inclFrom c inc i)

namespace RelativeCellChain
variable {c : ℕ → Complex2.{u}} {n : ℕ} (R : RelativeCellChain c n)

theorem inclV i : Function.Injective (inclFrom c R.inc i).onV := by
  induction i with
  | zero => exact Function.injective_id
  | succ i hi => exact (R.incV i).comp hi
theorem inclE i : Function.Injective (inclFrom c R.inc i).onE := by
  induction i with
  | zero => exact Function.injective_id
  | succ i hi => exact (R.incE i).comp hi
theorem inclF i : Function.Injective (inclFrom c R.inc i).onF := by
  induction i with
  | zero => exact Function.injective_id
  | succ i hi => exact (R.incF i).comp hi

variable {K : Complex2.{u}} (p : Hom (c 0) K)

def desc : ℕ → Complex2.{u}
  | 0 => K
  | i + 1 => pushoutComplex p (inclFrom c R.inc (i + 1)) (R.inclV (i + 1)) (R.inclE (i + 1))

def descInc : ∀ i, Hom (R.desc p i) (R.desc p (i + 1))
  | 0 => pushoutInl p (inclFrom c R.inc 1) (R.inclV 1) (R.inclE 1)
  | i + 1 => pushoutFunctor p (inclFrom c R.inc (i + 1)) (inclFrom c R.inc (i + 2))
      (R.inc (i + 1)) (R.inclV (i + 1)) (R.inclE (i + 1))
      (R.inclV (i + 2)) (R.inclE (i + 2)) (R.inclF (i + 2)) rfl

theorem descInc_injective_V : ∀ i, Function.Injective (R.descInc p i).onV
  | 0 => Sum.inl_injective
  | i + 1 => RelChainW.pushoutFunctor_injV K p _ _ _ _ _ _ _ _ rfl (R.incV (i + 1))
theorem descInc_injective_E : ∀ i, Function.Injective (R.descInc p i).onE
  | 0 => Sum.inl_injective
  | i + 1 => RelChainW.pushoutFunctor_injE K p _ _ _ _ _ _ _ _ rfl (R.incE (i + 1))
theorem descInc_injective_F : ∀ i, Function.Injective (R.descInc p i).onF
  | 0 => Sum.inl_injective
  | i + 1 => RelChainW.pushoutFunctor_injF K p _ _ _ _ _ _ _ _ rfl (R.incF (i + 1))

theorem desc_connected (hp : IsCovering p) (d₀ : (c 0).V) : ∀ i, IsConnected (R.desc p i)
  | 0 => isConnected_of_covering p hp (R.conn 0)
  | i + 1 => isConnected_pushoutComplex p (inclFrom c R.inc (i + 1))
      (R.inclV (i + 1)) (R.inclE (i + 1))
      (isConnected_of_covering p hp (R.conn 0)) (R.conn (i + 1)) d₀

theorem descInc_zeroPi2 (hp : IsCovering p) {Q : Type v} [Group Q]
    (a : DeckAction (c 0) Q) (hr : IsRegular p a)
    (he : ∀ q e, p.onE (a.smulE q e) = p.onE e)
    (hf : ∀ q f, p.onF (a.smulF q f) = p.onF f)
    (hD : IsAcyclic (c 0)) (d₀ : (c 0).V) : ∀ i < n, ZeroPi2 (R.descInc p i)
  | 0, hi => zeroPi2_pushoutInl (inclFrom c R.inc 1) (R.inclV 1) (R.inclE 1) (R.inclF 1)
      hp hD (R.conn 0) (isConnected_of_covering p hp (R.conn 0)) (R.conn 1)
      (R.pi1 1 le_rfl (by omega))
  | i + 1, hi => by
      apply zeroPi2_of_pi2Generated (pushoutMap p _ (R.inclV (i + 1)) (R.inclE (i + 1)) (R.inclF (i + 1)))
        (R.inc (i + 1)) (pushoutMap p _ (R.inclV (i + 2)) (R.inclE (i + 2)) (R.inclF (i + 2))) _
        (pushoutFunctor_comm p _ _ _ _ _ _ _ _ _ rfl)
        (R.desc_connected p hp d₀ (i + 2)) (R.zero (i + 1) hi)
      intro x z hz
      exact regularCover_cycle_mem_pi2FromSub_span p hp a hr he hf (R.conn 0) hD d₀
        (inclFrom c R.inc (i + 1)) (R.inclV (i + 1)) (R.inclE (i + 1))
        (R.inclF (i + 1)) (R.conn (i + 1))
        (R.pi1 (i + 1) (by omega) (by omega)) x z hz

end RelativeCellChain
end FiniteChains.Comb

namespace FiniteChains.Comb.IsPosetCover
section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] {f : P → Q}
  (hf : IsPosetCover f)
def puncturedLowerOrderIso v a :
    {p : P // p < v ∧ f p ≠ a} ≃o {q : Q // q < f v ∧ q ≠ a} where
  toFun p := ⟨f p.1, hf.strictMono p.2.1, p.2.2⟩
  invFun q := ⟨(hf.lowerIntervalLift v ⟨q.1, q.2.1⟩).1,
    (hf.lowerIntervalLift v ⟨q.1, q.2.1⟩).2, by
      rw [hf.lowerIntervalLift_projection]
      exact q.2.2⟩
  left_inv p := Subtype.ext (hf.down_inj
    (hf.lowerIntervalLift v ⟨f p.1, hf.strictMono p.2.1⟩).2.le p.2.1.le
    (hf.lowerIntervalLift_projection v _))
  right_inv q := Subtype.ext (hf.lowerIntervalLift_projection v _)
  map_rel_iff' {a b} :=
    ⟨fun h => hf.le_of_le_below a.2.1.le b.2.1.le h, fun h => hf.mono h⟩

/-- Unlike the full inverse image, this interval cover is one fixed sheet. -/
theorem puncturedLower_isPosetCover v a :
    IsPosetCover (fun p : {p : P // p < v ∧ f p ≠ a} =>
      (⟨f p.1, hf.strictMono p.2.1, p.2.2⟩ : {q : Q // q < f v ∧ q ≠ a})) := by
  let hi : IsPosetCover (id : {p : P // p < v ∧ f p ≠ a} → _) :=
    ⟨monotone_id, Function.surjective_id,
      fun x y h => ⟨y, ⟨h, rfl⟩, fun z hz => hz.2⟩,
      fun x y h => ⟨y, ⟨h, rfl⟩, fun z hz => hz.2⟩⟩
  exact hi.postcompose_orderIso (hf.puncturedLowerOrderIso v a)
end

end FiniteChains.Comb.IsPosetCover

namespace FiniteChains.Comb.OrdCocycle
section
variable {P : Type u} [Preorder P] {M : Type v} [AddCommGroup M]
  (c : OrdCocycle P (Multiplicative M))
def chain1 : ((orderCx P).E →₀ ℤ) →ₗ[ℤ] M :=
  Finsupp.linearCombination ℤ (fun e => Multiplicative.toAdd (c.val e.1.1 e.1.2))

theorem chain1_pathChain p :
    c.chain1 (pathChain p) = Multiplicative.toAdd (c.readPath p) := by
  induction p with
  | nil => rfl
  | cons eb p ih =>
      rw [pathChain_cons, map_add, ih, readPath_cons]
      apply congrArg₂ (· + ·) _ rfl
      obtain ⟨e, b⟩ := eb
      cases b <;> simp [chain1, readGerm]

theorem chain1_bdry2 d : c.chain1 (bdry2 (orderCx P) d) = 0 := by
  induction d using Finsupp.induction_linear with
  | single t n => simp [bdry2_single, chain1_pathChain]

  | _ => simp_all
/-- Pull an actual order cocycle back along a monotone map. -/
def pullback {Q : Type u} [Preorder Q] (f : Q → P) (hf : Monotone f) :
    OrdCocycle Q (Multiplicative M) where
  val a b := c.val (f a) (f b)
  comp hab hbc := c.comp (hf hab) (hf hbc)

theorem pullback_readPath {Q : Type u} [Preorder Q] (f : Q → P) hf
    p :
    (c.pullback f hf).readPath p = c.readPath (mapPath (orderCxMap f hf) p) := by
  induction p with
  | nil => rfl
  | cons eb p ih => aesop
end

section
variable {P G : Type u} [PartialOrder P] [Group G] (c : OrdCocycle P G)
def coverFibreEquiv p : {x : c.Cover // x.point = p} ≃ G where
  toFun x := x.val.sheet
  invFun g := ⟨⟨p, g⟩, rfl⟩
  left_inv x := by
    apply Subtype.ext
    cases x with
    | mk x hx => cases x; cases hx; rfl
  right_inv _ := rfl

/-- The genuine universal-cover path class maps to its endpoint and reading. -/
def universalReading a (v : UOrder P a) : c.Cover :=
  ⟨uOrderEnd v, c.readVertex a v⟩

theorem universalReading_monotone a : Monotone (c.universalReading a) := by
  intro v w h
  obtain ⟨h, hw⟩ := h
  refine ⟨h, ?_⟩
  have he := c.readVertex_extend a (ordPos h) v rfl
  change c.readVertex a (uOrderStep v (uOrderEnd w) h) =
    c.readVertex a v * c.val (uOrderEnd v) (uOrderEnd w) at he
  rw [hw] at he
  exact he.symm

theorem universalReading_surjective (a : P) (hP : IsConnected (orderCx P))
    (hm : Function.Surjective (c.monodromy a)) :
    Function.Surjective (c.universalReading a) := by
  rintro ⟨p, g⟩
  obtain ⟨v, hv⟩ := (uOrderEnd_isPosetCover (a := a) hP).surj p
  obtain ⟨z, hz, hg⟩ := c.readVertex_fibre_surjective a hm v g
  refine ⟨z, ?_⟩
  change Cover.mk (uOrderEnd z) (c.readVertex a z) = Cover.mk p g
  rw [hg, show uOrderEnd z = p from hz.trans hv]

/-- Surjective monodromy, rather than faithful monodromy, gives a connected cover. -/
theorem cover_isConnected a (hP : IsConnected (orderCx P))
    (hm : Function.Surjective (c.monodromy a)) : IsConnected (orderCx c.Cover) := by
  intro v w
  obtain ⟨v', rfl⟩ := c.universalReading_surjective a hP hm v
  obtain ⟨w', rfl⟩ := c.universalReading_surjective a hP hm w
  obtain ⟨p, hp⟩ := uOrder_complex_isConnected (P := P) (a := a) v' w'
  exact ⟨mapPath (orderCxMap (c.universalReading a) (c.universalReading_monotone a)) p,
    isPath_mapPath _ hp⟩

theorem cover_deck_transitive v w (h : v.point = w.point) :
    ∃ e : c.Cover ≃o c.Cover,
      (∀ p, (e p).point = p.point) ∧ e v = w := by
  refine ⟨c.coverDeck (w.sheet * v.sheet⁻¹), fun _ => rfl, ?_⟩
  cases v with
  | mk vp vg =>
    cases w with
    | mk wp wg => simp_all [coverDeck, mul_assoc]
end

end FiniteChains.Comb.OrdCocycle

namespace FiniteChains.Comb.ReceivedTree
section
open SpanningTree
variable {K : Complex2.{u}} (T : SpanningTree K) {G : Type u} [Group G]
  (φ : PresGroup (treeRel T) →* G)
def germValue (e : K.E × Bool) : G :=
  φ (QuotientGroup.mk (germWord T e))

def wordValue (p : List (K.E × Bool)) : G :=
  φ (QuotientGroup.mk (pathWord T p))

@[simp] theorem wordValue_nil : wordValue T φ [] = 1 := by
  simp [wordValue, pathWord_nil]

theorem wordValue_cons e p :
    wordValue T φ (e :: p) = germValue T φ e * wordValue T φ p := by
  rw [wordValue, pathWord_cons, QuotientGroup.mk_mul, map_mul]
  rfl

theorem germValue_revGerm e :
    germValue T φ (revGerm e) = (germValue T φ e)⁻¹ := by simp [germValue, germWord_revGerm, QuotientGroup.mk_inv]

theorem germValue_false_eq_inv e :
    germValue T φ (e, false) = (germValue T φ (e, true))⁻¹ := by
  simpa [revGerm] using germValue_revGerm T φ (e, true)

theorem germValue_false_mul_true e :
    germValue T φ (e, false) * germValue T φ (e, true) = 1 := by
  rw [germValue_false_eq_inv, inv_mul_cancel]


theorem wordValue_att f : wordValue T φ (K.att f) = 1 := by
  have h : (QuotientGroup.mk (treeRel T f) : PresGroup (treeRel T)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_range_self f))
  change φ (QuotientGroup.mk (treeRel T f)) = 1
  rw [h, map_one]

def src (x : G × K.E) : G × K.V := (x.1, K.src x.2)

def tgt (x : G × K.E) : G × K.V :=
  (x.1 * germValue T φ (x.2, true), K.tgt x.2)

def liftGerm (g : G) (e : K.E × Bool) : (G × K.E) × Bool :=
  if e.2 then ((g, e.1), true) else ((g * germValue T φ e, e.1), false)

def liftPath : List (K.E × Bool) → G → List ((G × K.E) × Bool)
  | [], _ => []
  | e :: p, g => liftGerm T φ g e :: liftPath p (g * germValue T φ e)


@[simp] theorem liftPath_cons e p g :
    liftPath T φ (e :: p) g = liftGerm T φ g e :: liftPath T φ p (g * germValue T φ e) := rfl

@[simp] theorem liftGerm_projection g e :
    ((liftGerm T φ g e).1.2, (liftGerm T φ g e).2) = e := by grind [liftGerm]

theorem germSrc_liftGerm g e :
    germSrc (src (K := K)) (tgt T φ) (liftGerm T φ g e) = (g, germSrc K.src K.tgt e) := by
  obtain ⟨e, b⟩ := e
  cases b
  · change (g * germValue T φ (e, false) * germValue T φ (e, true), K.tgt e) = _
    rw [mul_assoc, germValue_false_mul_true, mul_one]
    rfl
  · rfl

theorem germTgt_liftGerm g e :
    germTgt (src (K := K)) (tgt T φ) (liftGerm T φ g e) =
      (g * germValue T φ e, germTgt K.src K.tgt e) := by
  obtain ⟨e, b⟩ := e
  cases b <;> rfl

theorem liftPath_projection p g :
    (liftPath T φ p g).map (fun eb => (eb.1.2, eb.2)) = p := by
  induction p generalizing g with
  | nil => rfl
  | cons e p ih => simp [ih]

theorem liftPath_translate p h g :
    liftPath T φ p (h * g) =
      (liftPath T φ p g).map (fun eb => ((h * eb.1.1, eb.1.2), eb.2)) := by
  induction p generalizing g with
  | nil => rfl
  | cons e p ih =>
    have he : liftGerm T φ (h * g) e =
        ((h * (liftGerm T φ g e).1.1, (liftGerm T φ g e).1.2), (liftGerm T φ g e).2) := by
      obtain ⟨e, b⟩ := e
      cases b <;> simp [liftGerm, mul_assoc]
    simp_all [liftPath_cons, mul_assoc]

theorem liftPath_isPath {p} {a b}
    (hp : IsPath K.src K.tgt p a b) g :
    IsPath (src (K := K)) (tgt T φ) (liftPath T φ p g)
      (g, a) (g * wordValue T φ p, b) := by
  induction p generalizing a g with
  | nil => aesop
  | cons e p ih =>
    obtain ⟨ha, hp⟩ := hp
    subst a
    refine ⟨?_, ?_⟩
    · rw [germSrc_liftGerm]
    · grind [germTgt_liftGerm, wordValue_cons, mul_assoc]
def cover : Complex2.{u} where
  V := G × K.V
  E := G × K.E
  F := G × K.F
  src := src
  tgt := tgt T φ
  base f := (f.1, K.base f.2)
  att f := liftPath T φ (K.att f.2) f.1
  att_isLoop f := by
    have h := liftPath_isPath T φ (K.att_isLoop f.2) f.1
    rwa [wordValue_att, mul_one] at h

def projection : Hom (cover T φ) K where
  onV := Prod.snd
  onE := Prod.snd
  onF := Prod.snd
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF _ := rfl
  att_onF f := (liftPath_projection T φ (K.att f.2) f.1).symm

def deck : DeckAction (cover T φ) G where
  smulV h x := (h * x.1, x.2)
  smulE h x := (h * x.1, x.2)
  smulF h x := (h * x.1, x.2)
  one_smulV _ := by simp
  mul_smulV _ _ _ := by simp [mul_assoc]
  one_smulE _ := by simp
  mul_smulE _ _ _ := by simp [mul_assoc]
  one_smulF _ := by simp
  mul_smulF _ _ _ := by simp [mul_assoc]
  src_smul _ _ := rfl
  tgt_smul h x := by
    change (h * x.1 * germValue T φ (x.2, true), K.tgt x.2) =
      (h * (x.1 * germValue T φ (x.2, true)), K.tgt x.2)
    rw [mul_assoc]
  base_smul _ _ := rfl
  att_smul h f := liftPath_translate T φ (K.att f.2) h f.1

end

section
open SpanningTree
variable {G : Type u} [Group G]
def cellCoefficient {E : Type u} (e : E) :
    ((G × E) →₀ ℤ) →ₗ[ℤ] MonoidAlgebra ℤ G := by
  classical
  exact Finsupp.linearCombination ℤ (fun x =>
    if x.2 = e then MonoidAlgebra.single x.1 1 else 0)

theorem cellCoefficient_single {E : Type u} (e : E) (g : G) (j : E) (n : ℤ) :
    cellCoefficient e (Finsupp.single (g, j) n) =
      if j = e then MonoidAlgebra.single g n else 0 := by simp [cellCoefficient, Finsupp.linearCombination_single, MonoidAlgebra.smul_single]

theorem cellCoefficient_apply {E : Type u} e (c : (G × E) →₀ ℤ) g :
    (cellCoefficient e c).coeff g = c (g, e) := by
  induction c using Finsupp.induction_linear with
  | single x n =>
    obtain ⟨h, j⟩ := x
    rw [cellCoefficient_single]
    by_cases hj : j = e <;> by_cases hg : h = g <;> simp [hj, hg]

  | _ => simp_all
/-- Assemble arbitrary group-ring coefficients into the actual finite cell chain. -/
def cellCoordinates (E : Type u) [Fintype E] :
    ((G × E) →₀ ℤ) ≃ₗ[ℤ] (E → MonoidAlgebra ℤ G) :=
  (Finsupp.domLCongr (Equiv.prodComm G E)).trans
    ((Finsupp.curryLinearEquiv (R := ℤ)).trans
      ((Finsupp.linearEquivFunOnFinite ℤ (G →₀ ℤ) E).trans
        (LinearEquiv.piCongrRight (fun _ => (MonoidAlgebra.coeffLinearEquiv ℤ).symm))))

theorem cellCoordinates_apply (E : Type u) [Fintype E]
    (c : (G × E) →₀ ℤ) e g :
    (cellCoordinates E c e).coeff g = c (g, e) := rfl

theorem cellCoefficient_eq_coordinates (E : Type u) [Fintype E]
    (c : (G × E) →₀ ℤ) e :
    cellCoefficient e c = cellCoordinates E c e := by
  ext g
  rw [cellCoefficient_apply, cellCoordinates_apply]

theorem cellCoefficient_coordinates_symm (E : Type u) [Fintype E]
    (v : E → MonoidAlgebra ℤ G) e :
    cellCoefficient e ((cellCoordinates E).symm v) = v e := by
  rw [cellCoefficient_eq_coordinates, LinearEquiv.apply_symm_apply]

variable {K : Complex2.{u}} (T : SpanningTree K)
  (φ : PresGroup (treeRel T) →* G)

def coefficientMap : FreeGroupRing (NonTree T) →+* MonoidAlgebra ℤ G :=
  (MonoidAlgebra.mapDomainRingHom ℤ φ).comp (quotRingHom ℤ (relSub (treeRel T)))

theorem coefficientMap_grp w :
    coefficientMap T φ (grp w) = MonoidAlgebra.single (φ (QuotientGroup.mk w)) 1 := by
  change MonoidAlgebra.mapDomain φ
    (quotRingHom ℤ (relSub (treeRel T)) (MonoidAlgebra.single w 1)) = _
  simp_all

variable [DecidableEq (NonTree T)]

/-- The signed contribution of one genuinely lifted oriented edge. -/
theorem cellCoefficient_liftGerm (i : NonTree T) (g : G) (e : K.E × Bool) :
    cellCoefficient (G := G) i.1 (pathChain [liftGerm T φ g e]) =
      MonoidAlgebra.single g 1 * coefficientMap T φ (fox i (germWord T e)) := by
  obtain ⟨e, b⟩ := e
  by_cases ht : T.isTree e
  · have hne : e ≠ i.1 := fun h => i.2 (h ▸ ht)
    cases b <;>
      simp [liftGerm, germValue, germWord, ht, pathChain, cellCoefficient_single, hne]
  · by_cases hi : e = i.1
    · subst e
      cases b <;>
        simp [liftGerm, germValue, germWord, ht, pathChain, cellCoefficient_single,
          fox_inv, coefficientMap_grp, MonoidAlgebra.single_mul_single]
    · have hni : i ≠ (⟨e, ht⟩ : NonTree T) := fun h => hi (congrArg Subtype.val h).symm
      cases b <;>
        simp [liftGerm, germValue, germWord, ht, pathChain, cellCoefficient_single,
          fox_inv, hni, hi]

/-- The whole lifted marked path has the translated Fox coefficient of its
actual tree word. No quotient of G or augmentation is taken. -/
theorem cellCoefficient_liftPath i g p :
    cellCoefficient (G := G) i.1 (pathChain (liftPath T φ p g)) =
      MonoidAlgebra.single g 1 * coefficientMap T φ (fox i (pathWord T p)) := by
  induction p generalizing g with
  | nil => aesop
  | cons e p ih =>
    rw [liftPath_cons]
    have hc : pathChain (liftGerm T φ g e :: liftPath T φ p (g * germValue T φ e)) =
        pathChain [liftGerm T φ g e] + pathChain (liftPath T φ p (g * germValue T φ e)) :=
      by simp [pathChain]
    rw [hc, map_add, cellCoefficient_liftGerm, ih, pathWord_cons, fox_mul,
      map_add, map_mul, coefficientMap_grp, mul_add, ← mul_assoc,
      MonoidAlgebra.single_mul_single, mul_one]
    rfl

variable [Fintype K.F]

/-- The actual cellular two-boundary has exactly the received Fox coordinates. -/
theorem cellCoefficient_bdry2 (i : NonTree T) (c : (G × K.F) →₀ ℤ) :
    cellCoefficient (G := G) i.1 (bdry2 (cover T φ) c) =
      ∑ t : K.F, cellCoefficient t c * coefficientMap T φ (fox i (treeRel T t)) := by
  induction c using Finsupp.induction_linear with
  | single x n =>
    obtain ⟨g, t⟩ := x
    rw [bdry2_single, map_smul]
    erw [cellCoefficient_liftPath, ← smul_mul_assoc, MonoidAlgebra.smul_single]
    simp [cellCoefficient_single, treeRel]
  | _ => simp_all [map_add, add_mul, Finset.sum_add_distrib]
end

section
open SpanningTree
variable {K : Complex2.{u}} (T : SpanningTree K) {G : Type u} [Group G]
  (φ : PresGroup (treeRel T) →* G)
theorem cover_src x : (cover T φ).src x = (x.1, K.src x.2) := rfl

theorem cover_tgt_of_isTree {e} (h : T.isTree e) g :
    (cover T φ).tgt (g, e) = (g, K.tgt e) := by
  simp [cover, tgt, germValue, germWord, h]

theorem treeChain_eq_zero_off_root {z : (G × K.E) →₀ ℤ}
    (hsupp : ∀ x ∈ z.support, T.isTree x.2)
    (hz : ∀ g v, v ≠ T.root → bdry1 (cover T φ) z (g, v) = 0) : z = 0 :=
  SpanningTree.treeChain_eq_zero_gen (T := T) (cover T φ).tgt
    (fun x h => cover_tgt_of_isTree T φ h x.1) hsupp fun g v hv => by
      have h := hz g v hv; rw [bdry1_apply] at h; convert h using 1; rfl

theorem edgeChain_eq_zero_of_nonTree_coordinates (c : (G × K.E) →₀ ℤ)
    (hc : ∀ i : NonTree T, cellCoefficient i.1 c = 0)
    (hb : ∀ g v, v ≠ T.root → bdry1 (cover T φ) c (g, v) = 0) : c = 0 := by
  apply treeChain_eq_zero_off_root T φ _ hb
  intro x hx
  by_contra ht
  have h := congrArg (fun a : MonoidAlgebra ℤ G => a.coeff x.1) (hc ⟨x.2, ht⟩)
  rw [cellCoefficient_apply] at h
  simp_all

/-- In particular, one-chains with boundary supported over the root are
determined by their non-tree Fox coordinates, even if they are not cycles. -/
theorem edgeChains_eq_of_nonTree_coordinates c d
    (hc : ∀ i : NonTree T, cellCoefficient i.1 c = cellCoefficient i.1 d)
    (hb : ∀ g v, v ≠ T.root →
      bdry1 (cover T φ) c (g, v) = bdry1 (cover T φ) d (g, v)) : c = d := by
  apply sub_eq_zero.mp
  apply edgeChain_eq_zero_of_nonTree_coordinates T φ
  · simp_all
  · simp_all
end

section
open SpanningTree
variable {K : Complex2.{u}} (T : SpanningTree K) {G : Type u} [Group G]
  (φ : PresGroup (treeRel T) →* G) {I : Type u}
def markedChainMap (p : I → List (K.E × Bool)) :
    ((G × I) →₀ ℤ) →ₗ[ℤ] ((G × K.E) →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun x => pathChain (liftPath T φ (p x.2) x.1))

theorem markedChainMap_single (p : I → List (K.E × Bool)) g i n :
    markedChainMap T φ p (Finsupp.single (g, i) n) =
      n • pathChain (liftPath T φ (p i) g) :=
  Finsupp.linearCombination_single ℤ n (g, i)

/-- A lifted root loop may end on another sheet, but its chain boundary is
supported entirely over the root. No closedness assumption is needed. -/
theorem markedChainMap_boundary_off_root (p : I → Loop K T.root)
    (c : (G × I) →₀ ℤ) g v (hv : v ≠ T.root) :
    bdry1 (cover T φ) (markedChainMap T φ (fun i => (p i).1) c) (g, v) = 0 := by
  induction c using Finsupp.induction_linear with
  | single x n =>
    obtain ⟨h, i⟩ := x
    rw [markedChainMap_single, map_smul,
      bdry1_pathChain_of_isPath (liftPath_isPath T φ (p i).2 h)]
    grind [Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single]

  | _ => simp_all
variable [Fintype I] [DecidableEq (NonTree T)]

theorem cellCoefficient_markedChainMap (p : I → List (K.E × Bool))
    (c : (G × I) →₀ ℤ) (z : NonTree T) :
    cellCoefficient z.1 (markedChainMap T φ p c) =
      ∑ i, cellCoefficient i c * coefficientMap T φ (fox z (pathWord T (p i))) := by
  induction c using Finsupp.induction_linear with
  | single x n =>
    obtain ⟨g, i⟩ := x
    rw [markedChainMap_single, map_smul, cellCoefficient_liftPath,
      ← smul_mul_assoc, MonoidAlgebra.smul_single]
    simp [cellCoefficient_single]

  | _ => simp_all [map_add, add_mul, Finset.sum_add_distrib]
/-- Assemble the full group-ring marked coefficients into genuine edge chains. -/
def markedChain (p : I → Loop K T.root) (γ : I → MonoidAlgebra ℤ G) :
    (G × K.E) →₀ ℤ :=
  markedChainMap T φ (fun i => (p i).1) ((cellCoordinates I).symm γ)

theorem cellCoefficient_markedChain (p : I → Loop K T.root)
    (γ : I → MonoidAlgebra ℤ G) z :
    cellCoefficient z.1 (markedChain T φ p γ) =
      ∑ i, γ i * coefficientMap T φ (fox z (pathWord T (p i).1)) := by simp [markedChain, cellCoefficient_markedChainMap, cellCoefficient_coordinates_symm]

theorem markedChain_boundary_off_root (p : I → Loop K T.root)
    (γ : I → MonoidAlgebra ℤ G) g v (hv : v ≠ T.root) :
    bdry1 (cover T φ) (markedChain T φ p γ) (g, v) = 0 :=
  markedChainMap_boundary_off_root T φ p _ g v hv

/-- Equality of the non-tree Fox coordinates of a two-boundary and a marked
chain implies exact equality of the edge chains, including every tree edge. -/
theorem bdry2_eq_markedChain_of_coordinates p
    (γ : I → MonoidAlgebra ℤ G) c
    (hc : ∀ z : NonTree T, cellCoefficient z.1 (bdry2 (cover T φ) c) =
      ∑ i, γ i * coefficientMap T φ (fox z (pathWord T (p i).1))) :
    bdry2 (cover T φ) c = markedChain T φ p γ := by
  apply edgeChains_eq_of_nonTree_coordinates T φ
  · simp_all [cellCoefficient_markedChain]
  · simp_all [bdry1_bdry2, Finsupp.zero_apply, markedChain_boundary_off_root]
end

end FiniteChains.Comb.ReceivedTree

namespace FiniteChains.Comb.SpanningTree
section
variable {K : Complex2.{u}} (T : SpanningTree K)
  (N : Subgroup (FreeGroup (NonTree T))) [N.Normal]
  (hN : ∀ f, treeRel T f ∈ N)
theorem piE_injective_of_same_boundary c d
    (hb : bdry1 (treeCover T N hN) c = bdry1 (treeCover T N hN) d)
    (he : piE T N c = piE T N d) : c = d := by
  apply sub_eq_zero.mp
  apply treeChain_eq_zero (T := T) (N := N) (hN := hN)
  · apply support_isTree_of_piE_eq_zero (T := T) (N := N)
    rw [map_sub, he, sub_self]
  · simp_all

variable [DecidableEq (NonTree T)]
end

section
variable {K : Complex2.{u}} (T : SpanningTree K)
  (N : Subgroup (FreeGroup (NonTree T))) [N.Normal]
  [DecidableEq (NonTree T)] (hN : ∀ f, treeRel T f ∈ N)
theorem piE_sectionE z :
    piE T N (sectionE T N z) = z := by
  induction z using Finsupp.induction_linear with
  | single a n =>
      rcases a with ⟨q, e⟩
      rw [sectionE, Finsupp.linearCombination_single, map_smul, piE_pathChain_liftK]
      have hl :=
        (mk_letters (loopPath T e)).trans (pathWord_loopPath e)
      rw [pathChain_liftPath_congr (T := T) (N := N) hl]
      simp [liftPath, pathChain_cons, pathChain_nil]

  | _ => simp_all
theorem piV_iotaV z : piV T N (iotaV T N z) = z := by
  induction z using Finsupp.induction_linear with
  | single q n => rw [iotaV_single, piV_single]

  | _ => simp_all
theorem coverComplex_isAcyclic_of_treeCover
    (h : IsAcyclic (treeCover T N hN)) : IsAcyclic (coverComplex N (treeRel T) hN) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    apply h.h2
    apply piE_injective_of_same_boundary T N hN
    · rw [bdry1_bdry2, bdry1_bdry2]
    · simp [piE_bdry2, hab]
  · intro z hz
    have hlift : bdry1 (treeCover T N hN) (sectionE T N z) = 0 := by simp_all [bdry1_sectionE, map_zero]
    obtain ⟨a, ha⟩ := h.h1 (sectionE T N z) hlift
    exact ⟨a, by rw [← piE_bdry2 (hN := hN), ha, piE_sectionE]⟩
  · intro z hz
    have hlift : augC (treeCover T N hN) (iotaV T N z) = 0 := by
      rw [← augC_piV (hN := hN), piV_iotaV, hz]
    obtain ⟨a, ha⟩ := h.h0 (iotaV T N z) hlift
    exact ⟨piE T N a, by rw [← piV_bdry1 (hN := hN), ha, piV_iotaV]⟩
end

section
variable {X Y : Complex2.{u}} {TX : SpanningTree X} {TY : SpanningTree Y}
  [DecidableEq (NonTree TX)] [DecidableEq (NonTree TY)]
  {h : Hom X Y} (hiff : ∀ e : X.E, TY.isTree (h.onE e) ↔ TX.isTree e)
  (hE : Function.Injective h.onE)
theorem pi1Trivial_of_pi1Trivial_presInclHom
    (hz : Pi1Trivial (presInclHom (nonTreeIncl hiff) (nonTreeIncl_injective hiff hE)
      (treeRel TX) (treeRel TY) h.onF (treeRel_onF hiff))) : Pi1Trivial h := by
  have hzero := (pi1Trivial_presInclHom_iff (ρ := treeRel TX) (σ := treeRel TY)
    (nonTreeIncl hiff) (nonTreeIncl_injective hiff hE) h.onF (treeRel_onF hiff)).mp hz
  intro a p hp
  have hword : wordClass TY (mapPath h p) = 1 := by
    change (QuotientGroup.mk (pathWord TY (mapPath h p)) : PresGroup (treeRel TY)) = 1
    rw [pathWord_mapPath hiff]
    exact hzero (QuotientGroup.mk (pathWord TX p))
  have hlo : loopOf TY (isPath_mapPath h hp) = 1 := by
    apply (pi1EquivPres TY).injective
    rw [map_one]
    exact (uvQ_conjPath (isPath_mapPath h hp)).trans hword
  have H := Quotient.exact hlo
  have Hnil : Htpy Y TY.root TY.root
      (conjPath TY [] (h.onV a) (h.onV a)) [] := by
    simpa [conjPath, List.append_nil] using htpy_append_revPath (TY.treePath_isPath (h.onV a))
  exact htpy_of_congr_append (TY.treePath_isPath (h.onV a))
    (isPath_revPath (TY.treePath_isPath (h.onV a)))
    (isPath_mapPath h hp) rfl (H.trans Hnil.symm)
theorem zeroPi2_of_zeroPi2_presInclHom
    (hz : ZeroPi2 (presInclHom (nonTreeIncl hiff) (nonTreeIncl_injective hiff hE)
      (treeRel TX) (treeRel TY) h.onF (treeRel_onF hiff))) : ZeroPi2 h := by
  have hzero := (zeroPi2_presInclHom_iff (ρ := treeRel TX) (σ := treeRel TY)
    (nonTreeIncl hiff) (nonTreeIncl_injective hiff hE) h.onF (treeRel_onF hiff)).mp hz
  intro x z hz
  have hcycle := (mem_pi2_iff_bdry2_univCover TX z).mp hz
  have hinj : Function.Injective (chain2 (treeUnivHom TY (h.onV x))) :=
    Finsupp.mapDomain_injective (uvFace_injective TY)
  apply hinj
  rw [map_zero, chain2_treeUnivHom_square hiff hE]
  exact hzero _ hcycle

end

section
variable {K Y : Complex2.{u}} (T : SpanningTree K) (f : Hom K Y)
def mappedTreeReference (a : K.V) : UV Y (f.onV T.root) :=
  extendList (mapPath f (T.treePath a)) (UV.base Y (f.onV T.root))

theorem mappedTreeReference_end a :
    endV (mappedTreeReference T f a) = f.onV a :=
  endV_extendList (isPath_mapPath f (T.treePath_isPath a))

/-- The geometric comparison reference paths have exactly the translation read by the tree. -/
theorem mappedTreeReference_path {a b} {p}
    (hp : IsPath K.src K.tgt p a b) :
    extendList (mapPath f p) (mappedTreeReference T f a) =
      deckV (pi1Map f T.root (freeToPi1 T (pathWord T p)))
        (mappedTreeReference T f b) := by
  rw [freeToPi1_pathWord T hp]
  have h := extendList_reference_gauge
    (isPath_mapPath f (T.treePath_isPath a)) (isPath_mapPath f hp)
    (isPath_mapPath f (T.treePath_isPath b))
  have he : mapPath f (conjPath T p a b) =
      mapPath f (T.treePath a) ++ mapPath f p ++ revPath (mapPath f (T.treePath b)) := by
    rw [conjPath, mapPath_append, mapPath_append, mapPath_revPath]
  have hv : pi1Map f T.root (loopOf T hp) =
      Pi1.mk ⟨mapPath f (T.treePath a) ++ mapPath f p ++ revPath (mapPath f (T.treePath b)),
        ((isPath_mapPath f (T.treePath_isPath a)).append (isPath_mapPath f hp)).append
          (isPath_revPath (isPath_mapPath f (T.treePath_isPath b)))⟩ := by
    apply congrArg Pi1.mk
    apply Subtype.ext
    exact he
  rw [hv]
  exact h
end

end FiniteChains.Comb.SpanningTree

/-! Undo a spanning-tree collapse relative to the original complex.
New generators are actual loops at the original tree root. An old
non-tree generator is read as its edge prefixed and suffixed by tree
paths. Original vertices, edges and two-cells are retained literally.
 -/


namespace FiniteChains.Comb.RelativeTreeExtension
open SpanningTree

variable {D : Complex2} (T : SpanningTree D) {Z S : Type}

def source : D.E ⊕ Z → D.V := Sum.elim D.src (fun _ => T.root)
def target : D.E ⊕ Z → D.V := Sum.elim D.tgt (fun _ => T.root)

def loopGraph : Complex2 where
  V := D.V
  E := D.E ⊕ Z
  F := PEmpty
  src := source T
  tgt := target T
  base := PEmpty.elim
  att := PEmpty.elim
  att_isLoop f := PEmpty.elim f

def oldPath (l : List (D.E × Bool)) : List ((D.E ⊕ Z) × Bool) :=
  l.map (fun e => (Sum.inl e.1, e.2))

theorem oldPath_isPath {l} {a b}
    (hl : IsPath D.src D.tgt l a b) :
    IsPath (source T) (target T) (oldPath (Z := Z) l) a b :=
  FiniteChains.Comb.isPath_map (src := D.src) (tgt := D.tgt)
    (src' := source T) (tgt' := target T) (fun x => x)
    (Sum.inl : D.E → D.E ⊕ Z) (fun _ => rfl) (fun _ => rfl) hl

def generatorLoop : NonTree T ⊕ Z → List ((D.E ⊕ Z) × Bool)
  | Sum.inl e => oldPath (conjPath T [(e.val, true)] (D.src e.val) (D.tgt e.val))
  | Sum.inr z => [(Sum.inr z, true)]

theorem generatorLoop_isPath (a : NonTree T ⊕ Z) :
    IsPath (source T) (target T) (generatorLoop T a) T.root T.root := by
  cases a with
  | inl e => exact oldPath_isPath T (conjPath_isLoop T (isPath_single (e.val, true)))
  | inr z => exact ⟨rfl, rfl⟩

def signedLoop (e : (NonTree T ⊕ Z) × Bool) : List ((D.E ⊕ Z) × Bool) :=
  if e.2 then generatorLoop T e.1 else revPath (X := loopGraph (Z := Z) T) (generatorLoop T e.1)

theorem signedLoop_isPath (e : (NonTree T ⊕ Z) × Bool) :
    IsPath (source T) (target T) (signedLoop T e) T.root T.root := by
  rcases e with ⟨a, b⟩
  cases b
  · exact isPath_revPath (X := loopGraph (Z := Z) T) (generatorLoop_isPath T a)
  · exact generatorLoop_isPath T a

def readWord (l : List ((NonTree T ⊕ Z) × Bool)) : List ((D.E ⊕ Z) × Bool) :=
  l.flatMap (signedLoop T)

theorem readWord_isPath (l : List ((NonTree T ⊕ Z) × Bool)) :
    IsPath (source T) (target T) (readWord T l) T.root T.root := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (signedLoop_isPath T a).append ih

variable (extra : S → FreeGroup (NonTree T ⊕ Z))

def complex : Complex2 where
  V := D.V
  E := D.E ⊕ Z
  F := D.F ⊕ S
  src := source T
  tgt := target T
  base := Sum.elim D.base (fun _ => T.root)
  att := Sum.elim (fun f => oldPath (D.att f)) (fun s => readWord T (extra s).toWord)
  att_isLoop := by
    intro f
    cases f with
    | inl f => exact oldPath_isPath T (D.att_isLoop f)
    | inr s => exact readWord_isPath T (extra s).toWord

def oldInclusion : Hom D (complex T extra) where
  onV := id
  onE := Sum.inl
  onF := Sum.inl
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF _ := rfl
  att_onF _ := rfl

def tree : SpanningTree (complex T extra) where
  root := T.root
  ht := T.ht
  isTree := Sum.elim T.isTree (fun _ => False)
  up a ha := (Sum.inl (T.up a ha).1, (T.up a ha).2)
  ht_root := T.ht_root
  ht_eq_zero := T.ht_eq_zero
  up_src := by
    intro a ha
    cases hb : (T.up a ha).2 <;>
      simpa only [germSrc, hb, Bool.false_eq_true, if_false, if_true, source, target, complex, Sum.elim_inl] using T.up_src a ha
  up_ht := by
    intro a ha
    cases hb : (T.up a ha).2 <;>
      simpa only [germTgt, hb, Bool.false_eq_true, if_false, if_true, target, source, complex, Sum.elim_inl] using T.up_ht a ha
  isTree_iff := by
    intro e
    cases e with
    | inl e =>
        change T.isTree e ↔ ∃ a ha, Sum.inl (T.up a ha).1 = Sum.inl e
        simpa only [Sum.inl.injEq] using T.isTree_iff e
    | inr z =>
        simp

theorem tree_old e :
    (tree T extra).isTree ((oldInclusion T extra).onE e) ↔ T.isTree e := Iff.rfl

def generatorEquiv : NonTree (tree T extra) ≃ NonTree T ⊕ Z where
  toFun e := match e with
    | ⟨Sum.inl e, he⟩ => Sum.inl ⟨e, he⟩
    | ⟨Sum.inr z, _⟩ => Sum.inr z
  invFun a := match a with
    | Sum.inl e => ⟨Sum.inl e.val, e.property⟩
    | Sum.inr z => ⟨Sum.inr z, not_false⟩
  left_inv e := by rcases e with ⟨e | z, he⟩ <;> rfl
  right_inv a := by cases a <;> rfl

theorem oldPath_collapsed l :
    FreeGroup.map (generatorEquiv T extra)
      (pathWord (tree T extra) (oldPath (Z := Z) l)) =
        FreeGroup.map Sum.inl (pathWord T l) := by
  erw [pathWord_mapPath (tree_old T extra), FreeGroup.map.comp]
  rfl

theorem generatorLoop_collapsed a :
    FreeGroup.map (generatorEquiv T extra)
      (pathWord (tree T extra) (generatorLoop T a)) = FreeGroup.of a := by
  cases a with
  | inl e =>
      rw [generatorLoop, oldPath_collapsed]
      simp [conjPath, pathWord_append, pathWord_revPath, pathWord_cons,
        germWord, e.property]
  | inr z =>
      erw [pathWord_cons, pathWord_nil, mul_one]
      simp [germWord, tree, generatorEquiv]

theorem readWord_collapsed l :
    FreeGroup.map (generatorEquiv T extra)
      (pathWord (tree T extra) (readWord T l)) = FreeGroup.mk l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
      rcases e with ⟨a, b⟩
      cases b
      · have happ := pathWord_append (tree T extra)
          (revPath (X := complex T extra) (generatorLoop T a)) (readWord T l)
        have hrev := pathWord_revPath (tree T extra) (generatorLoop T a)
        have hpw : pathWord (tree T extra) (readWord T ((a, false) :: l)) =
            (pathWord (tree T extra) (generatorLoop T a))⁻¹ *
              pathWord (tree T extra) (readWord T l) :=
          happ.trans (congrArg (fun w => w * pathWord (tree T extra) (readWord T l)) hrev)
        rw [hpw, map_mul, map_inv,
          generatorLoop_collapsed, ih, mk_cons_false]
      · change FreeGroup.map (generatorEquiv T extra)
          (pathWord (tree T extra) (generatorLoop T a ++ readWord T l)) = _
        rw [pathWord_append, map_mul, generatorLoop_collapsed, ih, mk_cons_true]

/-- Collapsing the retained tree recovers exactly the prescribed relative
presentation; no homotopy classification assumption occurs here. -/
theorem treeRel_equation f :
    FreeGroup.map (generatorEquiv T extra) (treeRel (tree T extra) f) =
      Sum.elim (fun d => FreeGroup.map Sum.inl (treeRel T d)) extra f := by
  cases f with
  | inl f => exact oldPath_collapsed T extra (D.att f)
  | inr s =>
      change FreeGroup.map (generatorEquiv T extra)
        (pathWord (tree T extra) (readWord T (extra s).toWord)) = extra s
      rw [readWord_collapsed, FreeGroup.mk_toWord]

theorem connected : IsConnected (complex T extra) := by
  intro a b
  exact ⟨oldPath (revPath (T.treePath a) ++ T.treePath b),
    oldPath_isPath T ((isPath_revPath (T.treePath_isPath a)).append (T.treePath_isPath b))⟩

end FiniteChains.Comb.RelativeTreeExtension

/-! Cell inclusions between relative tree extensions with the same
extra generators. Pending final Lean verification. -/

namespace FiniteChains.Comb.RelativeTreeExtension
open SpanningTree
variable {D : Complex2} (T : SpanningTree D) {Z S R : Type}
  (extra : S → FreeGroup (NonTree T ⊕ Z))
  (extra' : R → FreeGroup (NonTree T ⊕ Z))
  (f : S → R) (hf : ∀ s, extra' (f s) = extra s)

def inclusion : Hom (complex T extra) (complex T extra') where
  onV := id
  onE := id
  onF := Sum.map id f
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF := by rintro (d | s) <;> rfl
  att_onF := by
    intro s
    cases s with
    | inl d => simp [complex]
    | inr s => simp [complex, hf]

end FiniteChains.Comb.RelativeTreeExtension

/-! Acyclicity of an arbitrary combinatorial two-complex gives the
bijective exponent boundary of its actual spanning-tree presentation.
The one-sheeted covers identify both original cell complexes exactly.
Pending final Lean verification. -/

namespace FiniteChains.Comb

theorem bdry2_presComplex_eq_expMatrix {A J : Type u} [DecidableEq A]
    (ρ : J → FreeGroup A) : bdry2 (presComplex ρ) = FiniteChains.expMatrix ρ := by
  rw [bdry2_presComplex_eq_expCol]
  apply congrArg (Finsupp.linearCombination ℤ)
  exact funext (expCol_eq_expVec ρ)

theorem oneSheetProjection_bijective {Q B : Type u} [One Q] [Subsingleton Q] :
    Function.Bijective (Prod.snd : Q × B → B) := by
  constructor
  · intro a b h
    exact Prod.ext (Subsingleton.elim _ _) h
  · intro b
    exact ⟨(1, b), rfl⟩

namespace SpanningTree
variable {D : Complex2.{u}} (T : SpanningTree D)

theorem expMatrix_bijective_of_acyclic (hD : IsAcyclic D) :
    Function.Bijective (FiniteChains.expMatrix (treeRel T)) := by
  let N : Subgroup (FreeGroup (NonTree T)) := ⊤
  let hN : ∀ f, treeRel T f ∈ N := fun _ => Subgroup.mem_top _
  letI : Subsingleton (CovQ T N) := QuotientGroup.subsingleton_quotient_top
  have htree :=
    (isAcyclic_iff_of_cell_bijections (treeCoverProj T N hN)
      oneSheetProjection_bijective oneSheetProjection_bijective oneSheetProjection_bijective).mpr hD
  have hcover :=
    coverComplex_isAcyclic_of_treeCover T N hN htree
  have hpres :=
    (isAcyclic_iff_of_cell_bijections (coverProj hN)
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨1, Subsingleton.elim _ _⟩⟩
      oneSheetProjection_bijective oneSheetProjection_bijective).mp hcover
  have hb : Function.Bijective (bdry2 (presComplex (treeRel T))) :=
    ⟨hpres.h2, fun z => hpres.h1 z (bdry1_presComplex (treeRel T) z)⟩
  rwa [bdry2_presComplex_eq_expMatrix] at hb

end SpanningTree
end FiniteChains.Comb

namespace FiniteChains.Comb.ReceivedTree
section
open SpanningTree
variable {K Y : Complex2.{u}} (T : SpanningTree K) (f : Hom K Y)
  {G : Type u} [Group G] (φ : PresGroup (treeRel T) →* G)
  (ψ : G →* Pi1 Y (f.onV T.root))
def receiverVertex (g : G) (a : K.V) : UV Y (f.onV T.root) :=
  deckV (ψ g) (mappedTreeReference T f a)

theorem receiverVertex_end g a :
    endV (receiverVertex T f ψ g a) = f.onV a := by
  rw [receiverVertex, endV_deckV, mappedTreeReference_end]

variable (hψ : ψ.comp φ = (pi1Map f T.root).comp (SpanningTree.presToPi1 T))

include hψ in
theorem receiver_word w :
    ψ (φ (QuotientGroup.mk w)) = pi1Map f T.root (SpanningTree.freeToPi1 T w) :=
  DFunLike.congr_fun hψ (QuotientGroup.mk w)

include hψ in
/-- The actual geometric endpoint changes by exactly the received tree word. -/
theorem receiverVertex_path g {a b} {p}
    (hp : IsPath K.src K.tgt p a b) :
    extendList (mapPath f p) (receiverVertex T f ψ g a) =
      receiverVertex T f ψ (g * wordValue T φ p) b := by
  unfold receiverVertex
  rw [extendList_deckV, mappedTreeReference_path T f hp, map_mul,
    deckV_mul, wordValue, receiver_word T f φ ψ hψ]

def receiverEdge (g : G) (e : K.E) : UE Y (f.onV T.root) :=
  ⟨(receiverVertex T f ψ g (K.src e), f.onE e), by
    rw [receiverVertex_end, f.src_onE]⟩

include hψ in
theorem receiverEdge_tgt g e :
    uTgt (receiverEdge T f ψ g e) =
      receiverVertex T f ψ (g * germValue T φ (e, true)) (K.tgt e) := by
  have h := receiverVertex_path T f φ ψ hψ g (isPath_single (X := K) (e, true))
  simpa [mapPath, List.map_cons, List.map_nil, extendList_cons, extendList_nil,
    wordValue_cons, wordValue_nil, mul_one, receiverEdge, uTgt, germSrc, germTgt, if_true] using h

def receiverFace (g : G) (t : K.F) : UF Y (f.onV T.root) :=
  ⟨(receiverVertex T f ψ g (K.base t), f.onF t), by
    rw [receiverVertex_end, f.base_onF]⟩
end

section
open SpanningTree
variable {K Y : Complex2.{u}} (T : SpanningTree K) (f : Hom K Y)
  {G : Type u} [Group G] (φ : PresGroup (treeRel T) →* G)
  (ψ : G →* Pi1 Y (f.onV T.root))
  (hψ : ψ.comp φ = (pi1Map f T.root).comp (SpanningTree.presToPi1 T))
def receiverGerm (e : (G × K.E) × Bool) : UE Y (f.onV T.root) × Bool :=
  (receiverEdge T f ψ e.1.1 e.1.2, e.2)

include hψ in
theorem comparison_liftGerm g e :
    receiverGerm T f ψ (liftGerm T φ g e) =
      Comb.liftGerm (receiverVertex T f ψ g (germSrc K.src K.tgt e))
        (f.onE e.1, e.2) (by rw [receiverVertex_end, germSrc_onE]) := by
  obtain ⟨e, b⟩ := e
  cases b with
  | true => rfl
  | false =>
    have h := receiverVertex_path T f φ ψ hψ g (isPath_single (X := K) (e, false))
    have he : extend (f.onE e, false) (receiverVertex T f ψ g (K.tgt e)) =
        receiverVertex T f ψ (g * germValue T φ (e, false)) (K.src e) := by
      simpa [mapPath, List.map_cons, List.map_nil, extendList_cons, extendList_nil,
        wordValue_cons, wordValue_nil, mul_one, germSrc, germTgt, Bool.false_eq_true, if_false] using h
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · exact he.symm
      · rfl
    · rfl

include hψ in
/-- Every actual lifted edge path has the claimed geometric image. -/
theorem comparison_liftPath g {a b} {p}
    (hp : IsPath K.src K.tgt p a b) :
    (liftPath T φ p g).map (receiverGerm T f ψ) =
      uLiftPath (mapPath f p) (receiverVertex T f ψ g a) := by
  induction p generalizing a g with
  | nil => rfl
  | cons e p ih =>
    obtain ⟨ha, hp⟩ := hp
    subst a
    have hs : endV (receiverVertex T f ψ g (germSrc K.src K.tgt e)) =
        germSrc Y.src Y.tgt (f.onE e.1, e.2) := by
      rw [receiverVertex_end, germSrc_onE]
    have he : extend (f.onE e.1, e.2)
        (receiverVertex T f ψ g (germSrc K.src K.tgt e)) =
        receiverVertex T f ψ (g * germValue T φ e) (germTgt K.src K.tgt e) := by
      have h := receiverVertex_path T f φ ψ hψ g (isPath_single (X := K) e)
      simpa [mapPath, List.map_cons, List.map_nil, extendList_cons, extendList_nil,
        wordValue_cons, wordValue_nil, mul_one, germSrc, germTgt, Bool.false_eq_true, if_false] using h
    rw [liftPath_cons, List.map_cons]
    erw [uLiftPath_cons hs, he]
    apply congrArg₂ List.cons
    · simp_all [comparison_liftGerm]
    · exact ih _ hp

/-- The comparison is an actual cellular map, not a postulated chain map. -/
def comparison : Hom (cover T φ) (uCover Y (f.onV T.root)) where
  onV x := receiverVertex T f ψ x.1 x.2
  onE x := receiverEdge T f ψ x.1 x.2
  onF x := receiverFace T f ψ x.1 x.2
  src_onE _ := rfl
  tgt_onE x := receiverEdge_tgt T f φ ψ hψ x.1 x.2
  base_onF _ := rfl
  att_onF x := by
    change uLiftPath (Y.att (f.onF x.2)) (receiverVertex T f ψ x.1 (K.base x.2)) =
      (liftPath T φ (K.att x.2) x.1).map (receiverGerm T f ψ)
    rw [f.att_onF]
    exact (comparison_liftPath T f φ ψ hψ x.1 (K.att_isLoop x.2)).symm

theorem comparison_bdry2 c :
    bdry2 (uCover Y (f.onV T.root)) (chain2 (comparison T f φ ψ hψ) c) =
      chain1 (comparison T f φ ψ hψ) (bdry2 (cover T φ) c) :=
  bdry2_chain2 (comparison T f φ ψ hψ) c

/-- For the receiving group pi1(Y), the compatibility triangle is an identity.
This gives the genuine comparison without an extra mathematical assumption. -/
def canonicalReceiver : PresGroup (treeRel T) →* Pi1 Y (f.onV T.root) :=
  (pi1Map f T.root).comp (SpanningTree.presToPi1 T)
end

section
open SpanningTree
variable {K Y : Complex2.{u}} (T : SpanningTree K) (f : Hom K Y)
  {G : Type u} [Group G] (ψ : G →* Pi1 Y (f.onV T.root))
theorem receiverVertex_fiber_surjective (hψ : Function.Surjective ψ)
    a v (hv : endV v = f.onV a) :
    ∃ g, receiverVertex T f ψ g a = v := by
  have he :=
    (mappedTreeReference_end T f a).trans hv.symm
  obtain ⟨d, hd, _⟩ := (isRegular_univProj (X := Y) (x₀ := f.onV T.root)).simply_transitive
    (mappedTreeReference T f a) v he
  obtain ⟨g, rfl⟩ := hψ d
  exact ⟨g, hd⟩

theorem receiverVertex_fiber_injective (hψ : Function.Injective ψ) a :
    Function.Injective (fun g => receiverVertex T f ψ g a) := by
  intro g h hgh
  apply hψ
  obtain ⟨d, _, hd⟩ := (isRegular_univProj (X := Y) (x₀ := f.onV T.root)).simply_transitive
    (mappedTreeReference T f a) (receiverVertex T f ψ g a)
    ((mappedTreeReference_end T f a).trans (receiverVertex_end T f ψ g a).symm)
  exact (hd (ψ g) rfl).trans (hd (ψ h) hgh.symm).symm

/-- The based-face coordinate is also exact, not merely a homology class. -/
theorem receiverFace_fiber_surjective (hψ : Function.Surjective ψ)
    t v (hv : v.1.2 = f.onF t) :
    ∃ g, receiverFace T f ψ g t = v := by
  have he :=
    v.2.trans ((congrArg Y.base hv).trans (f.base_onF t))
  obtain ⟨g, hg⟩ := receiverVertex_fiber_surjective T f ψ hψ (K.base t) v.1.1 he
  refine ⟨g, Subtype.ext ?_⟩
  exact Prod.ext hg hv.symm
end

section
open SpanningTree
variable {K Y : Complex2.{u}} (T : SpanningTree K) (f : Hom K Y)
  {G : Type u} [Group G] (φ : PresGroup (treeRel T) →* G)
  (ψ : G →* Pi1 Y (f.onV T.root))
  (hψ : ψ.comp φ = (pi1Map f T.root).comp (SpanningTree.presToPi1 T))
theorem comparison_pathChain g {a b} {p}
    (hp : IsPath K.src K.tgt p a b) :
    chain1 (comparison T f φ ψ hψ) (pathChain (liftPath T φ p g)) =
      pathChain (uLiftPath (mapPath f p) (receiverVertex T f ψ g a)) := by
  change Finsupp.mapDomain (comparison T f φ ψ hψ).onE
    (pathChain (liftPath T φ p g)) = _
  rw [← pathChain_map (comparison T f φ ψ hψ)]
  exact congrArg pathChain (comparison_liftPath T f φ ψ hψ g hp)

variable {I : Type u}

/-- The translated marked paths in the actual path-class universal cover of Y. -/
def geometricMarkedChainMap (p : I → Loop K T.root) :
    ((G × I) →₀ ℤ) →ₗ[ℤ] ((uCover Y (f.onV T.root)).E →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun x => pathChain
    (uLiftPath (mapPath f (p x.2).1) (receiverVertex T f ψ x.1 T.root)))

theorem comparison_markedChainMap (p : I → Loop K T.root) (c : (G × I) →₀ ℤ) :
    chain1 (comparison T f φ ψ hψ) (markedChainMap T φ (fun i => (p i).1) c) =
      geometricMarkedChainMap T f ψ p c := by
  induction c using Finsupp.induction_linear with
  | single x n =>
    obtain ⟨g, i⟩ := x
    rw [markedChainMap_single, map_smul, comparison_pathChain T f φ ψ hψ g (p i).2,
      geometricMarkedChainMap, Finsupp.linearCombination_single]

  | _ => simp_all
variable [Fintype I] [DecidableEq (NonTree T)]

/-- The coordinate condition alone gives a genuine two-chain with exactly the
specified translated marked boundary in the geometric universal cover. The
receiver compatibility is explicit; injectivity is not inferred from it. -/
theorem comparison_relative_boundary (p : I → Loop K T.root)
    (γ : I → MonoidAlgebra ℤ G) (c : (G × K.F) →₀ ℤ)
    (hc : ∀ z, cellCoefficient z.1 (bdry2 (cover T φ) c) =
      ∑ i, γ i * coefficientMap T φ (fox z (pathWord T (p i).1))) :
    bdry2 (uCover Y (f.onV T.root)) (chain2 (comparison T f φ ψ hψ) c) =
      geometricMarkedChainMap T f ψ p ((cellCoordinates I).symm γ) := by
  rw [comparison_bdry2, bdry2_eq_markedChain_of_coordinates T φ p γ c hc]
  exact comparison_markedChainMap T f φ ψ hψ p _
end

end FiniteChains.Comb.ReceivedTree

/-! Exact coefficient recovery from distinct first edges of actual lifted
marking paths. 
-/
namespace FiniteChains.Comb

theorem pathChain_apply_zero_of_edge_absent {E : Type u} (p : List (E × Bool))
    (e : E) (hp : ∀ b ∈ p, b.1 ≠ e) : pathChain p e = 0 := by
  induction p with
  | nil => simp
  | cons b p ih =>
      have hb := hp b (List.mem_cons_self ..)
      have ht := fun c hc => hp c (List.mem_cons_of_mem b hc)
      rw [pathChain_cons, Finsupp.add_apply, ih ht]
      cases b.2 <;> simp [hb]

variable {X : Complex2.{u}} {a : X.V}

theorem liftedPathChain_apply_zero_of_edge_absent
    (v : UV X a) {p : List (X.E × Bool)} {b : X.V}
    (hp : IsPath X.src X.tgt p (endV v) b) (e : UE X a)
    (he : ∀ c ∈ p, c.1 ≠ e.1.2) : pathChain (uLiftPath p v) e = 0 := by
  apply pathChain_apply_zero_of_edge_absent
  intro c hc hce
  have hm : (c.1.1.2, c.2) ∈ p := by grind [map_uLiftPath, List.mem_map.mpr]
  grind

section Markings
variable {I J : Type u} (b : X.V) (edge : I → X.E)
  (tail : I → List (X.E × Bool))
  (hp : ∀ i, IsPath X.src X.tgt ((edge i, true) :: tail i) b b)
  (v : J → UV X a) (hv : ∀ j, endV (v j) = b)

include hp in
theorem markedFirstEdge_src i : X.src (edge i) = b := (hp i).1.symm

def liftedMarkedFirstEdge (j : J) (i : I) : UE X a :=
  ⟨(v j, edge i), (hv j).trans (markedFirstEdge_src b edge tail hp i).symm⟩

theorem liftedMarkedFirstEdge_injective (he : Function.Injective edge)
    (hv' : Function.Injective v) :
    Function.Injective (fun x : J × I => liftedMarkedFirstEdge b edge tail hp v hv x.1 x.2) := by
  intro x y hxy
  exact Prod.ext (hv' (congrArg (fun e : UE X a => e.1.1) hxy))
    (he (congrArg (fun e : UE X a => e.1.2) hxy))

/-- No occurrence later in any marking contributes to the distinguished
lifted first-edge coefficient, regardless of its sheet. -/
theorem liftedMarking_first_coefficient
    (he : Function.Injective edge) (hv' : Function.Injective v)
    (ht : ∀ i k c, c ∈ tail k → c.1 ≠ edge i) (j k : J) (i l : I) :
    pathChain (uLiftPath ((edge l, true) :: tail l) (v k))
      (liftedMarkedFirstEdge b edge tail hp v hv j i) =
        if (k, l) = (j, i) then 1 else 0 := by
  have hstart :=
    (hv k).trans (markedFirstEdge_src b edge tail hp l).symm
  have hrest : IsPath X.src X.tgt (tail l) (endV (extend (edge l, true) (v k))) b := by
    rw [endV_extend hstart]
    exact (hp l).2
  have hzero := liftedPathChain_apply_zero_of_edge_absent (extend (edge l, true) (v k))
    hrest (liftedMarkedFirstEdge b edge tail hp v hv j i) (ht i l)
  rw [uLiftPath_cons hstart, liftGerm_true, pathChain_cons]
  simp only [↓reduceIte, Finsupp.add_apply, hzero, add_zero]
  have hinj := liftedMarkedFirstEdge_injective b edge tail hp v hv he hv'
  change Finsupp.single (liftedMarkedFirstEdge b edge tail hp v hv k l) (1 : ℤ)
    (liftedMarkedFirstEdge b edge tail hp v hv j i) = _
  have hsame :
      liftedMarkedFirstEdge b edge tail hp v hv k l =
        liftedMarkedFirstEdge b edge tail hp v hv j i ↔ (k, l) = (j, i) :=
    ⟨@hinj (k, l) (j, i),
      fun h => congrArg (fun x : J × I => liftedMarkedFirstEdge b edge tail hp v hv x.1 x.2) h⟩
  grind

def liftedMarkingChainMap : ((J × I) →₀ ℤ) →ₗ[ℤ] (UE X a →₀ ℤ) :=
  Finsupp.linearCombination ℤ
    (fun x => pathChain (uLiftPath ((edge x.2, true) :: tail x.2) (v x.1)))

/-- This recovers the original finite coefficient function, with no
augmentation or sum over sheets. -/
theorem liftedMarkingChainMap_coefficient
    (he : Function.Injective edge) (hv' : Function.Injective v)
    (ht : ∀ i k c, c ∈ tail k → c.1 ≠ edge i)
    c j i :
    liftedMarkingChainMap edge tail v c (liftedMarkedFirstEdge b edge tail hp v hv j i) =
      c (j, i) := by
  induction c using Finsupp.induction_linear with
  | single x n =>
      rw [liftedMarkingChainMap, Finsupp.linearCombination_single, Finsupp.smul_apply,
        liftedMarking_first_coefficient b edge tail hp v hv he hv' ht]
      by_cases h : x = (j, i) <;> simp [h]

  | _ => simp_all
include hp hv in
theorem liftedMarkingChainMap_injective
    (he : Function.Injective edge) (hv' : Function.Injective v)
    (ht : ∀ i k c, c ∈ tail k → c.1 ≠ edge i) :
    Function.Injective (liftedMarkingChainMap edge tail v) := by
  intro c d hcd
  ext x
  have h := congrArg (fun z =>
    z (liftedMarkedFirstEdge b edge tail hp v hv x.1 x.2)) hcd
  grind [liftedMarkingChainMap_coefficient]

end Markings
end FiniteChains.Comb

