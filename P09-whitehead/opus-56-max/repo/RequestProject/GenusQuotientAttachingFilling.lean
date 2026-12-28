module

public import RequestProject.OrderNerveRealizationContraction
public import RequestProject.PresUniversalRelatorGroupCoordinates
public import RequestProject.QCubeCoordinateBoundaryChain

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
universe v w u
namespace FiniteChains.Comb
open CategoryTheory AlgebraicTopology TopologicalSingular SingularSubdivision
variable {P : Type} [PartialOrder P]

def orderRefinementSmall (P : Type) [PartialOrder P] (n : ℕ) :
    Chain (orderNerveRealization P) n →ₗ[ℤ] smallChains (orderNerveRealizationOpenStar P) n :=
  (smallRefinement (orderNerveRealizationOpenStar P) (orderNerveRealizationOpenStar_isOpen P)
    (orderNerveRealizationOpenStar_cover P) n).codRestrict _
      (smallRefinement_mem_small _ _ _ n)

theorem orderRefinementSmall_boundary (n : ℕ) (c : Chain (orderNerveRealization P) (n + 1)) :
    smallBoundary (orderNerveRealizationOpenStar P) n (orderRefinementSmall P (n + 1) c) =
      orderRefinementSmall P n (boundary n c) := by
  apply Subtype.ext
  exact smallRefinement_boundary _ _ _ n c

def orderSingularToNerve (P : Type) [PartialOrder P] (n : ℕ) :
    Chain (orderNerveRealization P) n →ₗ[ℤ] Nerve.Ch P :=
  (orderTightToNerve P n).comp (orderRefinementSmall P n)

theorem orderSingularToNerve_boundary (n : ℕ) (c : Chain (orderNerveRealization P) (n + 1)) :
    Nerve.bdry (orderSingularToNerve P (n + 1) c) =
      orderSingularToNerve P n (boundary n c) := by
  erw [orderTightToNerve_boundary, orderRefinementSmall_boundary]
  rfl

theorem orderSingularToNerve_zero_boundary (c : Chain (orderNerveRealization P) 0) :
    Nerve.bdry (orderSingularToNerve P 0 c) =
      augmentation c • FreeAbelianGroup.of ([] : List P) := by
  erw [orderSmallToNerve0_boundary]
  rfl

theorem orderSingularToNerve_length (n : ℕ) (c : Chain (orderNerveRealization P) n) :
    Nerve.lengthProjection (n + 1) (orderSingularToNerve P n c) = orderSingularToNerve P n c :=
  orderTightToNerve_length n _

theorem orderSingularToNerve_supported (n : ℕ) (A : Set P)
    {c : Chain (orderNerveRealization P) n}
    (hc : c ∈ subChains (orderNerveRealizationSubcomplex P A : Set (orderNerveRealization P)) n) :
    orderSingularToNerve P n c ∈ Nerve.IncOn A :=
  orderTightToNerve_supported n A _ (smallRefinement_support _ _ _ n _ hc)

/-- The return map on the original simplicial chains. -/
def orderNerveRoundTrip (P : Type) [PartialOrder P] (n : ℕ) :
    (ComposableArrows P n →₀ ℤ) →ₗ[ℤ] Nerve.Ch P :=
  (orderSingularToNerve P n).comp ((orderNerveExplicitSingularMap P).f n).hom

theorem orderNerveRoundTrip_boundary (n : ℕ) (c : ComposableArrows P (n + 1) →₀ ℤ) :
    Nerve.bdry (orderNerveRoundTrip P (n + 1) c) =
      orderNerveRoundTrip P n
        ((AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) n).hom c) := by
  have he := congrArg (fun f => f c) ((orderNerveExplicitSingularMap P).comm _ n)
  erw [complex_d, AlternatingFaceMapComplex.obj_d_eq] at he
  erw [orderSingularToNerve_boundary]
  exact congrArg _ he

theorem orderNerveRoundTrip_supported (n : ℕ) (s : ComposableArrows P n) :
    orderNerveRoundTrip P n (Finsupp.single s 1) ∈ Nerve.IncOn (Set.range s.obj) := by
  apply orderSingularToNerve_supported
  erw [orderNerveExplicitSingularMap_single]
  exact single_mem_subChains _ n _ 1 (orderNerveSingularSimplex_supported _ s (fun i => ⟨i, rfl⟩))

theorem orderNerveRoundTrip_zero_boundary (c : ComposableArrows P 0 →₀ ℤ) :
    Nerve.bdry (orderNerveRoundTrip P 0 c) = Nerve.bdry (orderNerveGradedEncode 0 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single s r =>
    change Nerve.bdry (orderSingularToNerve P 0 _) = _
    erw [orderNerveExplicitSingularMap_single, orderSingularToNerve_zero_boundary,
      augmentation_single, orderNerveGradedEncode_single, map_zsmul]
    rfl

end FiniteChains.Comb
namespace FiniteChains.Comb
open CategoryTheory AlgebraicTopology TopologicalSingular
open scoped Simplicial
variable {P : Type} [PartialOrder P]

abbrev orderSimplicialBoundary (P : Type) [PartialOrder P] (n : ℕ) :=
  (AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) n).hom

theorem orderSimplicialBoundary_squared (n : ℕ) (c : ComposableArrows P (n + 2) →₀ ℤ) :
    orderSimplicialBoundary P n (orderSimplicialBoundary P (n + 1) c) = 0 := by
  apply orderNerveGradedEncode_injective n
  erw [orderNerveGradedEncode_boundary, orderNerveGradedEncode_boundary, Nerve.bdry_bdry, map_zero]

theorem orderNerveGradedEncode_length (n : ℕ) (c : ComposableArrows P n →₀ ℤ) :
    Nerve.lengthProjection (n + 1) (orderNerveGradedEncode n c) = orderNerveGradedEncode n c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single s r =>
    erw [orderNerveGradedEncode_single, map_zsmul, Nerve.lengthProjection_of,
      if_pos (orderNerveVertexList_length s)]

theorem orderNerveGradedEncode_single_supported (n : ℕ) (s : ComposableArrows P n) :
    orderNerveGradedEncode n (Finsupp.single s 1) ∈ Nerve.IncOn (Set.range s.obj) := by
  erw [orderNerveGradedEncode_single, one_smul]
  apply Nerve.of_mem_incOn (orderNerveVertexList_chain s)
  intro p hp
  exact List.mem_ofFn.mp hp

theorem orderNerveSimplexCarrier_acyclic {n : ℕ} (s : ComposableArrows P n) :
    Nerve.AcyclicIn (Set.range s.obj) := by
  apply Nerve.acyclicIn_of_subtype _ ⟨s.obj 0, ⟨0, rfl⟩⟩
  intro c hc hz
  apply orderNerve_cycle_bounds_of_comparable ⟨s.obj 0, ⟨0, rfl⟩⟩ ?_ hc hz
  rintro ⟨p, ⟨i, rfl⟩⟩
  exact Or.inr (s.monotone (Fin.zero_le i))

theorem orderNerveSimplexCarrier_face {n : ℕ} (s : ComposableArrows P (n + 1))
    (i : Fin (n + 2)) : Set.range ((nerve P).δ i s).obj ⊆ Set.range s.obj := by
  rintro p ⟨j, rfl⟩
  aesop

end FiniteChains.Comb
namespace FiniteChains.Comb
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

theorem orderNerveCarriedFill {n : ℕ} (s : ComposableArrows P n) (c : Nerve.Ch P)
    (hc : c ∈ Nerve.IncOn (Set.range s.obj)) (hlen : Nerve.lengthProjection (n + 1) c = c)
    (hz : Nerve.bdry c = 0) :
    ∃ b : Nerve.Ch P, b ∈ Nerve.IncOn (Set.range s.obj) ∧
      Nerve.lengthProjection (n + 2) b = b ∧ Nerve.bdry b = c := by
  obtain ⟨b, hb, he⟩ := orderNerveSimplexCarrier_acyclic s c hc hz
  refine ⟨_, Nerve.lengthProjection_mem_incOn _ hb,
    Nerve.lengthProjection_idempotent _ _, ?_⟩
  rw [← Nerve.lengthProjection_bdry, he, hlen]

theorem orderReturnHomotopyZero_fill (s : ComposableArrows P 0) :
    ∃ b : Nerve.Ch P, b ∈ Nerve.IncOn (Set.range s.obj) ∧
      Nerve.lengthProjection 2 b = b ∧ Nerve.bdry b =
        orderNerveGradedEncode 0 (Finsupp.single s 1) - orderNerveRoundTrip P 0 (Finsupp.single s 1) := by
  apply orderNerveCarriedFill s
  · exact AddSubgroup.sub_mem _ (orderNerveGradedEncode_single_supported 0 s)
      (orderNerveRoundTrip_supported 0 s)
  · rw [map_sub, orderNerveGradedEncode_length]
    congr 1
    exact orderSingularToNerve_length 0 _
  · rw [map_sub, orderNerveRoundTrip_zero_boundary, sub_self]

def orderReturnHomotopyZero : (ComposableArrows P 0 →₀ ℤ) →ₗ[ℤ] Nerve.Ch P :=
  Finsupp.linearCombination ℤ (fun s => (orderReturnHomotopyZero_fill s).choose)

theorem orderReturnHomotopyZero_single (s : ComposableArrows P 0) :
    orderReturnHomotopyZero (Finsupp.single s 1) = (orderReturnHomotopyZero_fill s).choose := by
  simp [orderReturnHomotopyZero]

def orderReturnHomotopyStageZero : OrderReturnHomotopyStage P 0 where
  map := orderReturnHomotopyZero
  carrier s := by
    grind [orderReturnHomotopyZero_single]
  homogeneous c := by
    exact DFunLike.congr_fun (by
      apply Finsupp.lhom_ext'
      intro s
      apply LinearMap.ext_ring
      simp  
      grind [orderReturnHomotopyZero_single] : (Nerve.lengthProjection 2).toIntLinearMap.comp orderReturnHomotopyZero =
        (orderReturnHomotopyZero : (ComposableArrows P 0 →₀ ℤ) →ₗ[ℤ] Nerve.Ch P)) c
  on_boundary c := DFunLike.congr_fun (by
      apply Finsupp.lhom_ext'
      intro s
      apply LinearMap.ext_ring
      simp  
      grind [orderReturnHomotopyZero_single] : Nerve.bdry.toIntLinearMap.comp orderReturnHomotopyZero =
        orderNerveGradedEncode 0 - orderNerveRoundTrip P 0) ((orderSimplicialBoundary P 0) c)

theorem orderReturnHomotopyNext_fill {n : ℕ} (H : OrderReturnHomotopyStage P n)
    (s : ComposableArrows P (n + 1)) :
    ∃ b : Nerve.Ch P, b ∈ Nerve.IncOn (Set.range s.obj) ∧
      Nerve.lengthProjection (n + 3) b = b ∧ Nerve.bdry b =
        orderNerveGradedEncode (n + 1) (Finsupp.single s 1) -
          orderNerveRoundTrip P (n + 1) (Finsupp.single s 1) -
            H.map (orderSimplicialBoundary P n (Finsupp.single s 1)) := by
  apply orderNerveCarriedFill s
  · exact AddSubgroup.sub_mem _
      (AddSubgroup.sub_mem _ (orderNerveGradedEncode_single_supported _ s)
        (orderNerveRoundTrip_supported _ s))
      (by
        erw [mathlibOrderNerve_d_single, map_sum]
        apply AddSubgroup.sum_mem
        intro i _
        erw [map_smul]
        apply AddSubgroup.zsmul_mem
        exact Nerve.incOn_mono (fun _ hp => orderNerveSimplexCarrier_face s i hp) (H.carrier _))
  · erw [map_sub, map_sub, orderNerveGradedEncode_length, H.homogeneous]
    congr 2
    exact orderSingularToNerve_length _ _
  · erw [map_sub, map_sub, ← orderNerveGradedEncode_boundary,
      orderNerveRoundTrip_boundary, H.on_boundary, sub_self]

def orderReturnHomotopyNextMap {n : ℕ} (H : OrderReturnHomotopyStage P n) :
    (ComposableArrows P (n + 1) →₀ ℤ) →ₗ[ℤ] Nerve.Ch P :=
  Finsupp.linearCombination ℤ (fun s => (orderReturnHomotopyNext_fill H s).choose)

theorem orderReturnHomotopyNextMap_single {n : ℕ} (H : OrderReturnHomotopyStage P n)
    (s : ComposableArrows P (n + 1)) :
    orderReturnHomotopyNextMap H (Finsupp.single s 1) = (orderReturnHomotopyNext_fill H s).choose := by
  simp [orderReturnHomotopyNextMap]

theorem orderReturnHomotopyNextMap_identity {n : ℕ} (H : OrderReturnHomotopyStage P n)
    (c : ComposableArrows P (n + 1) →₀ ℤ) :
    Nerve.bdry (orderReturnHomotopyNextMap H c) =
      orderNerveGradedEncode (n + 1) c - orderNerveRoundTrip P (n + 1) c -
        H.map (orderSimplicialBoundary P n c) := by
  let D : (ComposableArrows P _ →₀ ℤ) →ₗ[ℤ] _ :=
    orderSimplicialBoundary P n
  exact DFunLike.congr_fun (by
    apply Finsupp.lhom_ext'
    intro s
    apply LinearMap.ext_ring
    simp  
    erw [orderReturnHomotopyNextMap_single]
    exact (orderReturnHomotopyNext_fill H s).choose_spec.2.2 : Nerve.bdry.toIntLinearMap.comp (orderReturnHomotopyNextMap H) =
      orderNerveGradedEncode (n + 1) - orderNerveRoundTrip P (n + 1) -
        H.map.comp D) c

def orderReturnHomotopyStageNext {n : ℕ} (H : OrderReturnHomotopyStage P n) :
    OrderReturnHomotopyStage P (n + 1) where
  map := orderReturnHomotopyNextMap H
  carrier s := by
    grind [orderReturnHomotopyNextMap_single]
  homogeneous c := by
    exact DFunLike.congr_fun (by
      apply Finsupp.lhom_ext'
      intro s
      apply LinearMap.ext_ring
      simp  
      grind [orderReturnHomotopyNextMap_single] : (Nerve.lengthProjection (n + 3)).toIntLinearMap.comp (orderReturnHomotopyNextMap H) =
        orderReturnHomotopyNextMap H) c
  on_boundary c := by
    erw [orderReturnHomotopyNextMap_identity, orderSimplicialBoundary_squared, map_zero, sub_zero]

def orderReturnHomotopyStage (P : Type) [PartialOrder P] :
    (n : ℕ) → OrderReturnHomotopyStage P n
  | 0 => orderReturnHomotopyStageZero
  | n + 1 => orderReturnHomotopyStageNext (orderReturnHomotopyStage P n)

def orderReturnHomotopy (P : Type) [PartialOrder P] (n : ℕ) :
    (ComposableArrows P n →₀ ℤ) →ₗ[ℤ] Nerve.Ch P :=
  (orderReturnHomotopyStage P n).map

/-- Going through actual singular chains and returning to the nerve is
chain homotopic to the original simplicial chain map. -/
theorem orderReturnHomotopy_identity (n : ℕ) (c : ComposableArrows P (n + 1) →₀ ℤ) :
    Nerve.bdry (orderReturnHomotopy P (n + 1) c) =
      orderNerveGradedEncode (n + 1) c - orderNerveRoundTrip P (n + 1) c -
        orderReturnHomotopy P n (orderSimplicialBoundary P n c) :=
  orderReturnHomotopyNextMap_identity _ c

theorem orderReturnHomotopy_mem_inc (n : ℕ) (c : ComposableArrows P n →₀ ℤ) :
    orderReturnHomotopy P n c ∈ Nerve.Inc P :=
  by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => simpa using (Nerve.Inc P).add_mem hc hd
    | single s r =>
      erw [show Finsupp.single s r = r • Finsupp.single s 1 by simp, map_smul]
      exact (Nerve.Inc P).zsmul_mem (Nerve.incOn_le_inc _ ((orderReturnHomotopyStage P n).carrier s)) r

/-- A genuine singular filling of a realized simplicial cycle produces an
actual simplicial filling, in every positive dimension. -/
theorem orderNerveExplicitSingular_reflects_boundaries (n : ℕ)
    (c : ComposableArrows P (n + 1) →₀ ℤ) (hc : orderSimplicialBoundary P n c = 0)
    (b : Chain (orderNerveRealization P) (n + 2))
    (hb : boundary (n + 1) b = (orderNerveExplicitSingularMap P).f (n + 1) c) :
    ∃ a : ComposableArrows P (n + 2) →₀ ℤ, orderSimplicialBoundary P (n + 1) a = c := by
  let w := orderSingularToNerve P _ b + orderReturnHomotopy P _ c
  refine ⟨orderNerveGradedDecode _ w, ?_⟩
  apply orderNerveGradedEncode_injective _
  erw [orderNerveGradedEncode_boundary, orderNerveGradedEncode_decode _ (AddSubgroup.add_mem _
    (orderTightToNerve_mem_inc (n + 2) _) (orderReturnHomotopy_mem_inc _ _)),
    ← Nerve.lengthProjection_bdry, (by
    erw [map_add, orderSingularToNerve_boundary, hb, orderReturnHomotopy_identity,
      hc, map_zero]
    change orderNerveRoundTrip P _ c +
      _ = _
    abel : Nerve.bdry w = orderNerveGradedEncode (n + 1) c), orderNerveGradedEncode_length]

end FiniteChains.Comb
namespace FiniteChains.Comb
open TopologicalSingular
def orderSingularCarrierChains {P : Type} [PartialOrder P] {n : ℕ}
    (σ : Simplex (orderNerveRealization P) n) (k : ℕ) :
    Submodule ℤ (Chain (orderNerveRealization P) k) :=
  subChains (orderNerveRealizationSubcomplex P (orderNerveSingularCarrier σ) :
    Set (orderNerveRealization P)) k

theorem orderSingularCarrierChains_face {P : Type} [PartialOrder P] {n : ℕ}
    (σ : Simplex (orderNerveRealization P) (n + 1)) (i : Fin (n + 2)) (k : ℕ) :
    orderSingularCarrierChains (face i σ) k ≤ orderSingularCarrierChains σ k :=
  subChains_mono (orderNerveRealizationSubcomplex_mono (orderNerveSingularCarrier_face σ i)) k

theorem orderSingularCarrierChains_single {P : Type} [PartialOrder P] {n : ℕ}
    (σ : Simplex (orderNerveRealization P) n) (r : ℤ) :
    Finsupp.single σ r ∈ orderSingularCarrierChains σ n :=
  single_mem_subChains _ n σ r (orderNerveSingularSimplex_mem_carrier σ)

theorem orderSingularCarrierChains_cycle_bounds {P : Type} [PartialOrder P] {n : ℕ}
    (σ : Simplex (orderNerveRealization P) n)
    (hσ : (orderNerveSingularStarIndices σ).Nonempty) (k : ℕ)
    (c : Chain (orderNerveRealization P) (k + 1))
    (hc : c ∈ orderSingularCarrierChains σ (k + 1)) (hz : boundary k c = 0) :
    ∃ b : Chain (orderNerveRealization P) (k + 2),
      b ∈ orderSingularCarrierChains σ (k + 2) ∧ boundary (k + 1) b = c := by
  letI := orderNerveSingularCarrier_subcomplex_contractible σ hσ
  exact contractible_supported_cycle_bounds _ k c hc hz

theorem orderSingularCarrierChains_zero_bounds {P : Type} [PartialOrder P] {n : ℕ}
    (σ : Simplex (orderNerveRealization P) n)
    (hσ : (orderNerveSingularStarIndices σ).Nonempty)
    (c : Chain (orderNerveRealization P) 0)
    (hc : c ∈ orderSingularCarrierChains σ 0) (hz : augmentation c = 0) :
    ∃ b : Chain (orderNerveRealization P) 1,
      b ∈ orderSingularCarrierChains σ 1 ∧ boundary 0 b = c := by
  letI := orderNerveSingularCarrier_subcomplex_contractible σ hσ
  exact connected_supported_zero_bounds _ c hc hz

end FiniteChains.Comb
namespace FiniteChains.Comb
open CategoryTheory Simplicial
open scoped unitInterval Classical
end FiniteChains.Comb
section
/-! The forward comparison with the actual quotient and its reverse reading.

-/

namespace FiniteChains.Comb
theorem pi1Conj_empty_apply {K : Complex2} (a : K.V) (z : Pi1 K a) :
    pi1Conj (show IsPath K.src K.tgt [] a a from rfl) z = z := by
  refine Quotient.inductionOn z ?_
  intro p
  apply Quotient.sound
  simp [conjLoop]
end FiniteChains.Comb

namespace FiniteChains.Comb.OrdCocycle
variable {P : Type} [Preorder P] {G : Type v} [Group G] {H : Type w} [Group H]

theorem monodromy_baseEq (c : OrdCocycle P G) {a b : P} (h : a = b)
    (z : Pi1 (orderCx P) a) :
    c.monodromy b (pi1BaseEqEquiv h z) = c.monodromy a z := by
  subst b
  rfl

theorem postcompose_monodromy (c : OrdCocycle P G) (φ : G →* H) (a : P) :
    (c.postcompose φ).monodromy a = φ.comp (c.monodromy a) := by
  ext z
  refine Quotient.inductionOn z ?_
  intro p
  exact postcompose_readPath c φ p.1

end FiniteChains.Comb.OrdCocycle

namespace FiniteChains.Davis
open RACG Mirror Comb
variable {V : Type} [DecidableEq V] {A : CommRel V}
  {X : Type} [Preorder X] {att : NeSpx A →o X}

theorem quotientOldBasedInclusion_surface (s : NeSpx A)
    (p : Loop (orderCx (NeSpx A)) s) :
    quotientOldBasedInclusion (att := att) s
      (Pi1.mk ⟨mapPath (surfCx A) p.1, isPath_mapPath (surfCx A) p.2⟩) =
      pi1Map (orderCxMap (qNew (att := att)) qNew_monotone) (att s)
        (Pi1.mk ⟨mapPath (orderCxMap att att.monotone) p.1,
          isPath_mapPath _ p.2⟩) := by
  let z := pi1Map (orderCxMap (qNew (att := att)) qNew_monotone) (att s)
    (Pi1.mk ⟨mapPath (orderCxMap att att.monotone) p.1, isPath_mapPath _ p.2⟩)
  have he : pi1Map (orderCxMap (qOldIncl (att := att)) qOldIncl_monotone) (posQCube s)
      (Pi1.mk ⟨mapPath (surfCx A) p.1, isPath_mapPath (surfCx A) p.2⟩) =
        pi1Conj (isPath_ordNeg (qNew_att_le_qOldIncl (att := att) s)) z := by
    apply Quotient.sound
    change Htpy _ _
      _ _ _
    convert (htpy_loop_mapPath_le
    (qNew_monotone.comp att.monotone)
    (qOldIncl_monotone.comp posQCube_monotone)
    (fun t => qNew_att_le_qOldIncl  t) p.2) using 1 <;>
      simp [conjLoop, mapPath, surfCx, orderCxMap]
  erw [(congrArg (pi1Conj _) he), pi1Conj_pi1Conj]
  calc
    _ = _ :=
      pi1Conj_congr _ _ (htpy_ordPos_ordNeg _) z
    _ = z := pi1Conj_empty_apply _ z

end FiniteChains.Davis

namespace FiniteChains.Davis.Genus
open RACG Mirror Comb PresModel BlockFamily
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (q : ℕ) [NeZero q] (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

abbrev namedBasePos :=
  PresPos (genusNonemptyW (namedPres ρ q u) (namedA (α := α) q) (namedB (α := α) q) q)

abbrev namedAtt : NeSpx (cmpRel (GenusVertex q)) →o namedBasePos ρ q u :=
  genusNonemptyAtt (namedPres ρ q u) (namedA (α := α) q) (namedB (α := α) q) q

theorem namedBasePos_isConnected : IsConnected (orderCx (namedBasePos ρ q u)) :=
  by simp [genusNonemptyW_isConnected, namedB]

def namedBaseAlpha : PresGroup (namedPres ρ q u) →*
    Pi1 (orderCx (namedBasePos ρ q u)) (namedAtt ρ q u (gBase q)) :=
  (pi1BaseEqEquiv (genusNonemptyAtt_base (namedPres ρ q u)
    (namedA (α := α) q) (namedB (α := α) q) q).symm).toMonoidHom.comp
      (alphaHomW (namedPres ρ q u)
        (genusNonemptyW (namedPres ρ q u) (namedA (α := α) q) (namedB (α := α) q) q)
        (mk_genusNonemptyW _ _ _ _ (namedPres_surface ρ q u)))

def namedBaseIntoQuotient : PresGroup (namedPres ρ q u) →*
    Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u) :=
  (pi1Map (orderCxMap (qNew (att := namedAtt ρ q u)) qNew_monotone)
    (namedAtt ρ q u (gBase q))).comp (namedBaseAlpha ρ q u)

def sourceIntoNamedQuotient : PresGroup ρ →*
    Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u) :=
  (namedBaseIntoQuotient ρ q u).comp
    (SurfaceWordExpansion.inclusion ρ u (finitePairs q) hrho)

theorem namedBaseAlpha_marked (x : Fin q × Bool) :
    namedBaseAlpha ρ q u (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) =
      Pi1.mk ⟨mapPath (orderCxMap (namedAtt ρ q u) (namedAtt ρ q u).monotone)
        (gSig q (x.1.val, x.2)),
        isPath_mapPath _ (isPath_gSig q (x.1.val, x.2))⟩ := by
  let w := genusNonemptyW (namedPres ρ q u) (namedA (α := α) q) (namedB (α := α) q) q
  let p : Loop (orderCx (namedBasePos ρ q u)) (namedAtt ρ q u (gBase q)) :=
    ⟨genLoop w (Sum.inr x), by
      erw [show namedAtt ρ q u (gBase q) = ptBase w from genusNonemptyAtt_base _ _ _ _]
      exact isPath_genLoop w (Sum.inr x)⟩
  have hp : namedBaseAlpha ρ q u (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) =
      Pi1.mk p := by
    erw [namedBaseAlpha, MonoidHom.comp_apply, alphaHomW_gen]
    exact pi1BaseEqEquiv_mk _ ⟨genLoop w (Sum.inr x), isPath_genLoop w (Sum.inr x)⟩ p rfl
  erw [hp]
  apply Quotient.sound
  have hh := genusNonempty_hread (namedPres ρ q u) (namedA (α := α) q)
    (namedB (α := α) q) q PUnit.unit.{1} (x.1.val, x.2)
  simp only [List.nil_append, revPath_nil, List.append_nil] at hh
  have hl : genusLw (namedA (α := α) q) (namedB (α := α) q) q
      PUnit.unit.{1} (x.1.val, x.2) = [(Sum.inr x, true)] := namedLw_eq q PUnit.unit x
  erw [hl] at hh
  change Htpy (orderCx (namedBasePos ρ q u)) (namedAtt ρ q u (gBase q))
    (namedAtt ρ q u (gBase q)) (genLoop w (Sum.inr x))
    (mapPath (orderCxMap (namedAtt ρ q u) (namedAtt ρ q u).monotone)
      (gSig q (x.1.val, x.2)))
  simpa [namedAtt, genusNonemptyAtt_base, wordLoop, letterLoop] using hh.symm

theorem namedSpineIntoQuotient_marked (x : Fin q × Bool) :
    namedSpineIntoQuotient ρ q u (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) =
      sourceIntoNamedQuotient ρ q u hrho (QuotientGroup.mk (u x)) := by
  change quotientOldBasedInclusion (att := namedAtt ρ q u) (gBase q)
    (namedSpineToOldEquiv q _) = _
  erw [namedSpineToOld_marked, spineMarkedLoop_toOld_class,
    quotientOldBasedInclusion_surface (att := namedAtt ρ q u) _
      ⟨_, isPath_gSig q (x.1.val, x.2)⟩]
  erw [← namedBaseAlpha_marked]
  change namedBaseIntoQuotient ρ q u _ =
    _
  exact congrArg _
    (SurfaceWordExpansion.name_eq_word ρ u _ x)

theorem namedBaseCocycle_alpha {G : Type} [Group G] (j : PresGroup ρ →* G)
    (z : PresGroup (namedPres ρ q u)) :
    (namedBaseCocycle ρ q u hrho j).monodromy (namedAtt ρ q u (gBase q))
      (namedBaseAlpha ρ q u z) = namedBaseReceiver ρ q u hrho j z := by
  erw [OrdCocycle.monodromy_baseEq]
  erw [OrdCocycle.postcompose_monodromy,
    MonoidHom.comp_apply, readingPresW_alphaHomW]

/-- The reverse receiver constructed on Q is a left inverse on the whole
source presentation group, not just on its chosen generators. -/
theorem exists_namedQuotientReading_both {G : Type} [Group G]
    (j : PresGroup ρ →* G) (φ : PresGroup (namedSpinePresentation q) →* G)
    (hm : ∀ x : Fin q × Bool,
      φ (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) = j (QuotientGroup.mk (u x))) :
    ∃ ψ : Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u) →* G,
      ψ.comp (namedSpineIntoQuotient ρ q u) = φ ∧
      ψ.comp (sourceIntoNamedQuotient ρ q u hrho) = j := by
  obtain ⟨ψ, ho, hb⟩ := exists_namedQuotientReading ρ q u hrho j φ hm
  refine ⟨ψ, ho, ?_⟩
  apply MonoidHom.ext
  intro z
  erw [show _ =
    (namedBaseCocycle ρ q u hrho j).monodromy _
      (namedBaseAlpha ρ q u _)
      from (DFunLike.congr_fun hb
    (namedBaseAlpha ρ q u (SurfaceWordExpansion.inclusion ρ u _ hrho z)))]
  erw [namedBaseCocycle_alpha]
  change j _ = j z
  erw [SurfaceWordExpansion.elimination_inclusion]

section ComparisonMaps
variable {H : Type} [Group H] (j : PresGroup ρ →* H)
  (φ : PresGroup (namedSpinePresentation q) →* H)
  (hm : ∀ x : Fin q × Bool,
    φ (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) = j (QuotientGroup.mk (u x)))

def finiteSpineComparisonFree : FreeGroup (α ⊕ SpinePresentationGen q) →* H :=
  FreeGroup.lift (Sum.elim (fun a => j (QuotientGroup.mk (FreeGroup.of a)))
    (fun z => φ (QuotientGroup.mk (FreeGroup.of (Sum.inl z)))))

theorem finiteSpineComparisonFree_old (w : FreeGroup α) :
    finiteSpineComparisonFree ρ q j φ (FreeGroup.map Sum.inl w) =
      j (QuotientGroup.mk w) := DFunLike.congr_fun (by
    ext a
    simp [finiteSpineComparisonFree] : (finiteSpineComparisonFree ρ q j φ).comp _ =
      j.comp (QuotientGroup.mk' _)) w

def finiteSpineComparisonMaps :
    BlockMaps ρ (finiteSpineWordBlock q u) j where
  b _ := finiteSpineComparisonFree ρ q j φ
  mark _ a := by simp [finiteSpineComparisonFree]
  rel s m := by
    erw [(DFunLike.congr_fun
      (by
        apply FreeGroup.ext_hom
        rintro (z | x)
        · simp [finiteSpineComparisonFree]
        · simp  
          erw [finiteSpineComparisonFree_old]
          exact (hm x).symm : ((finiteSpineComparisonFree ρ q j φ).comp
      (blockSubst (Zt := fun _ : PUnit.{1} => SpinePresentationGen q) (fun _ => u) s)).comp
      (FreeGroup.map Sum.swap) = φ.comp (QuotientGroup.mk' (relSub (namedSpinePresentation q)))) (namedSpinePresentation q m))]
    have hz : (_ :
        PresGroup (namedSpinePresentation q)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨m, rfl⟩)
    change φ (QuotientGroup.mk _) = 1
    grind

end ComparisonMaps

def finiteSpineToQuotient :
    PresGroup (substPresF ρ (finiteSpineWordBlock q u)) →*
      Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u) :=
  (finiteSpineComparisonMaps ρ q u (sourceIntoNamedQuotient ρ q u hrho)
    (namedSpineIntoQuotient ρ q u) (namedSpineIntoQuotient_marked ρ q u hrho)).psi

def singleSpineNamedReceiver : PresGroup (namedSpinePresentation q) →*
    PresGroup (substPresF ρ (finiteSpineWordBlock q u)) :=
  familySpineHom ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit

theorem singleSpineNamedReceiver_marked (x : Fin q × Bool) :
    singleSpineNamedReceiver ρ q u (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) =
      substHomF ρ (finiteSpineWordBlock q u) (finiteSpineWordBlock_filled ρ q u hrho)
        (QuotientGroup.mk (u x)) := familySpineHom_marked ρ _ (fun _ => u) PUnit.unit x

theorem finiteSpineToQuotient_source :
    (finiteSpineToQuotient ρ q u hrho).comp
      (substHomF ρ (finiteSpineWordBlock q u) (finiteSpineWordBlock_filled ρ q u hrho)) =
        sourceIntoNamedQuotient ρ q u hrho :=
  BlockMaps.psi_comp_substHomF _ _

theorem finiteSpineToQuotient_internal (z : SpinePresentationGen q) :
    finiteSpineToQuotient ρ q u hrho
      (QuotientGroup.mk (FreeGroup.of (Sum.inr ⟨PUnit.unit, z⟩))) =
      namedSpineIntoQuotient ρ q u (QuotientGroup.mk (FreeGroup.of (Sum.inl z))) := by
  simp [finiteSpineToQuotient, finiteSpineComparisonMaps, finiteSpineComparisonFree]

def finiteSpineCoefficientMap :
    MonoidAlgebra ℤ (PresGroup (substPresF ρ (finiteSpineWordBlock q u))) →+*
      MonoidAlgebra ℤ (Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)) :=
  MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineToQuotient ρ q u hrho)

/-- A polygon multiple found in the geometric group ring reflects back to
the original substituted group ring. The proved reverse group homomorphism
supplies the coefficient retraction; no flatness of coinvariants is assumed. -/
theorem finiteSpineCoefficientMap_reflect_multiple {I : Type}
    (β γ : I → MonoidAlgebra ℤ (PresGroup (substPresF ρ (finiteSpineWordBlock q u))))
    (w : MonoidAlgebra ℤ
      (Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)))
    (hβ : ∀ i, finiteSpineCoefficientMap ρ q u hrho (β i) =
      w * finiteSpineCoefficientMap ρ q u hrho (γ i)) :
    ∃ a : MonoidAlgebra ℤ (PresGroup (substPresF ρ (finiteSpineWordBlock q u))),
      ∀ i, β i = a * γ i := by
  obtain ⟨ψ, hψ⟩ := (by
    let j := substHomF ρ (finiteSpineWordBlock q u) (finiteSpineWordBlock_filled ρ q u hrho)
    let φ := singleSpineNamedReceiver ρ q u
    obtain ⟨ψ, ho, hb⟩ := exists_namedQuotientReading_both ρ q u hrho j φ
      (singleSpineNamedReceiver_marked ρ q u hrho)
    refine ⟨ψ, ?_⟩
    have hfree : ((ψ.comp (finiteSpineToQuotient ρ q u hrho)).comp
        (QuotientGroup.mk' (relSub (substPresF ρ (finiteSpineWordBlock q u))))) =
        QuotientGroup.mk' (relSub (substPresF ρ (finiteSpineWordBlock q u))) := by
      apply FreeGroup.ext_hom
      rintro (a | ⟨s, z⟩)
      · have hs := DFunLike.congr_fun (finiteSpineToQuotient_source ρ q u hrho)
          (QuotientGroup.mk (FreeGroup.of a))
        change ψ (finiteSpineToQuotient ρ q u hrho
          (j (QuotientGroup.mk (FreeGroup.of a)))) = j (QuotientGroup.mk (FreeGroup.of a))
        erw [show finiteSpineToQuotient ρ q u hrho
          (j (QuotientGroup.mk (FreeGroup.of a))) =
          sourceIntoNamedQuotient ρ q u hrho (QuotientGroup.mk (FreeGroup.of a)) from hs]
        exact DFunLike.congr_fun hb (QuotientGroup.mk (FreeGroup.of a))
      · cases s
        change ψ (finiteSpineToQuotient ρ q u hrho
          (QuotientGroup.mk (FreeGroup.of (Sum.inr ⟨PUnit.unit, z⟩)))) = _
        erw [finiteSpineToQuotient_internal]
        change ψ (namedSpineIntoQuotient ρ q u
          (QuotientGroup.mk (FreeGroup.of (Sum.inl z)))) =
            QuotientGroup.mk (FreeGroup.of (Sum.inr ⟨PUnit.unit, z⟩))
        calc
          _ = φ (QuotientGroup.mk (FreeGroup.of (Sum.inl z))) :=
            DFunLike.congr_fun ho _
          _ = _ := by
            rfl
    apply MonoidHom.ext
    intro z
    refine QuotientGroup.induction_on z ?_
    intro w
    exact DFunLike.congr_fun hfree w : ∃ ψ : Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u) →*
        PresGroup (substPresF ρ (finiteSpineWordBlock q u)),
      ψ.comp (finiteSpineToQuotient ρ q u hrho) = MonoidHom.id _)
  let r := MonoidAlgebra.mapDomainRingHom ℤ ψ
  have hr : ∀ z, r (finiteSpineCoefficientMap ρ q u hrho z) = z := by
    intro z
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp  [hx, hy]
    | single g n =>
      apply MonoidAlgebra.coeff_injective
      change Finsupp.mapDomain ψ
        (Finsupp.mapDomain (finiteSpineToQuotient ρ q u hrho) (Finsupp.single g n)) = _
      have hg := DFunLike.congr_fun hψ g
      change ψ _ = g at hg
      simp_all
  refine ⟨r w, ?_⟩
  intro i
  have h := congrArg r (hβ i)
  erw [hr, map_mul, hr] at h
  exact h

end FiniteChains.Davis.Genus

end
section
/-! The received spine cover mapped to the actual named quotient.

-/

namespace FiniteChains.Comb
variable {K Y Z : Complex2}

theorem pi1Map_comp_apply (f : Hom K Y) (g : Hom Y Z) (a : K.V)
    (z : Pi1 K a) :
    pi1Map (g.comp f) a z = pi1Map g (f.onV a) (pi1Map f a z) := by
  refine Quotient.inductionOn z ?_
  intro p
  apply congrArg Pi1.mk
  simp [mapPath, Hom.comp, Loop]

theorem pi1Map_baseEq_apply (f : Hom K Y) {a b : K.V} (h : a = b)
    (z : Pi1 K a) :
    pi1Map f b (pi1BaseEqEquiv h z) =
      pi1BaseEqEquiv (congrArg f.onV h) (pi1Map f a z) := by
  subst b
  rfl

theorem pi1Conj_baseEq_end {a b c : K.V} {p : List (K.E × Bool)}
    (hp : IsPath K.src K.tgt p a c) (h : b = c)
    (hp' : IsPath K.src K.tgt p a b) (z : Pi1 K b) :
    pi1Conj hp (pi1BaseEqEquiv h z) = pi1Conj hp' z := by
  subst c
  rfl

theorem pi1Conj_reverse_cancel {a b : K.V} {p : List (K.E × Bool)}
    (hp : IsPath K.src K.tgt p a b) (z : Pi1 K b) :
    pi1Conj (isPath_revPath hp) (pi1Conj hp z) = z := by
  erw [pi1Conj_pi1Conj]
  exact (pi1Conj_congr _ _
    (htpy_revPath_append hp) z).trans
    (pi1Conj_empty_apply b z)

theorem pi1Conj_cancel_reverse {a b : K.V} {p : List (K.E × Bool)}
    (hp : IsPath K.src K.tgt p a b) (z : Pi1 K a) :
    pi1Conj hp (pi1Conj (isPath_revPath hp) z) = z := by
  erw [pi1Conj_pi1Conj]
  exact (pi1Conj_congr _ _
    (htpy_append_revPath hp) z).trans
    (pi1Conj_empty_apply a z)

theorem chain1_comp_apply (f : Hom K Y) (g : Hom Y Z) (c : K.E →₀ ℤ) :
    chain1 (g.comp f) c = chain1 g (chain1 f c) := by
  change Finsupp.mapDomain (g.onE ∘ f.onE) c =
    Finsupp.mapDomain g.onE (Finsupp.mapDomain f.onE c)
  erw [Finsupp.mapDomain_comp]

theorem chain2_comp_apply (f : Hom K Y) (g : Hom Y Z) (c : K.F →₀ ℤ) :
    chain2 (g.comp f) c = chain2 g (chain2 f c) := by
  change Finsupp.mapDomain (g.onF ∘ f.onF) c =
    Finsupp.mapDomain g.onF (Finsupp.mapDomain f.onF c)
  erw [Finsupp.mapDomain_comp]

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus
open RACG Mirror Comb PresModel BlockFamily
open scoped Classical

variable (q : ℕ) [NeZero q]

def markedSpineToOld : Hom (markedSpineCx q)
    (orderCx (QOld (cmpRel (GenusVertex q)))) :=
  (genusSpineToOld q).comp (componentIncl (genusSpineCx q) (spineBase q))

theorem markedSpineToOld_root :
    (markedSpineToOld q).onV (markedSpineTree q).root = posQCube (gBase q) := by
  erw [markedSpineTree_root]
  rfl

/-- Naming the marked words does not change the geometric map from the
tree presentation of the connected spine. This identity holds on every word. -/
theorem namedSpineToOld_inclusion (z : PresGroup (spinePresentation q)) :
    namedSpineToOldEquiv q
      (NamedPresentation.inclusion (spinePresentation q) (spinePresentationMarkedWord q) z) =
    pi1BaseEqEquiv (markedSpineToOld_root q)
      (pi1Map (markedSpineToOld q) (markedSpineTree q).root
        (SpanningTree.presToPi1 (markedSpineTree q) z)) := by
  change pi1Map _ (spineBase q)
    (pi1Map (componentIncl _ _) _
      (pi1BaseEqEquiv (markedSpineTree_root q)
        ((namedSpinePi1Equiv q).symm
          _))) = _
  erw [(by
    change (spinePresentationPi1Equiv q).symm
      ((namedSpineGroupEquiv q).symm ((namedSpineGroupEquiv q) z)) = _
    aesop : (namedSpinePi1Equiv q).symm
      _ =
      _)]
  erw [← pi1Map_comp_apply (componentIncl _ _)
    _ (markedSpineBase q)]
  exact pi1Map_baseEq_apply _ _ _

variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

def markedSpineToNamedQuotient : Hom (markedSpineCx q)
    (orderCx (namedQuotientPos ρ q u)) :=
  (orderCxMap (qOldIncl (att := namedAtt ρ q u)) qOldIncl_monotone).comp
    (markedSpineToOld q)

theorem markedSpineToNamedQuotient_root :
    (markedSpineToNamedQuotient q ρ u).onV (markedSpineTree q).root =
      qOldIncl (att := namedAtt ρ q u) (posQCube (gBase q)) :=
  congrArg _ (markedSpineToOld_root q)

def spineQuotientCylinderPath :
    List ((orderCx (namedQuotientPos ρ q u)).E × Bool) :=
  [ordPos (qNew_att_le_qOldIncl (att := namedAtt ρ q u) (gBase q))]

theorem spineQuotientCylinderPath_isPath :
    IsPath (orderCx (namedQuotientPos ρ q u)).src
      (orderCx (namedQuotientPos ρ q u)).tgt (spineQuotientCylinderPath q ρ u)
      (namedQuotientBase ρ q u)
      ((markedSpineToNamedQuotient q ρ u).onV (markedSpineTree q).root) := by
  erw [markedSpineToNamedQuotient_root]
  exact isPath_ordPos _

/-- The geometric map on all spine words, with the actual cylinder path
accounting for the two different base vertices. -/
theorem namedSpineIntoQuotient_inclusion (z : PresGroup (spinePresentation q)) :
    namedSpineIntoQuotient ρ q u
      (NamedPresentation.inclusion (spinePresentation q) (spinePresentationMarkedWord q) z) =
      pi1Conj (spineQuotientCylinderPath_isPath q ρ u)
        (pi1Map (markedSpineToNamedQuotient q ρ u) (markedSpineTree q).root
          (SpanningTree.presToPi1 (markedSpineTree q) z)) := by
  change pi1Conj (isPath_ordPos
      (qNew_att_le_qOldIncl  _))
    (pi1Map (orderCxMap (qOldIncl (att := namedAtt ρ q u)) qOldIncl_monotone)
      (posQCube (gBase q))
      (namedSpineToOldEquiv q
        _)) = _
  erw [namedSpineToOld_inclusion, pi1Map_baseEq_apply]
  erw [pi1Conj_baseEq_end
    _
    _
    _]
  erw [← pi1Map_comp_apply]
  rfl

abbrev singleReceivedSpineCover : Complex2 :=
  receivedSpineCover ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit

/-- The proved faithful comparison expressed at the old spine base vertex. -/
def finiteSpineOldRootReceiver :
    PresGroup (substPresF ρ (finiteSpineWordBlock q u)) →*
      Pi1 (orderCx (namedQuotientPos ρ q u))
        ((markedSpineToNamedQuotient q ρ u).onV (markedSpineTree q).root) :=
  (pi1Conj (isPath_revPath (spineQuotientCylinderPath_isPath q ρ u))).comp
    (finiteSpineToQuotient ρ q u hrho)

theorem finiteSpineOldRootReceiver_compatible :
    (finiteSpineOldRootReceiver q ρ u hrho).comp
      (receivedSpineWordReceiver ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit) =
      (pi1Map (markedSpineToNamedQuotient q ρ u) (markedSpineTree q).root).comp
        (SpanningTree.presToPi1 (markedSpineTree q)) := by
  apply MonoidHom.ext
  intro z
  change pi1Conj (isPath_revPath (spineQuotientCylinderPath_isPath q ρ u))
    (finiteSpineToQuotient ρ q u hrho
      (singleSpineNamedReceiver ρ q u
        (NamedPresentation.inclusion _
          _ z))) = _
  erw [(DFunLike.congr_fun (by
    apply MonoidHom.ext
    intro z
    refine QuotientGroup.induction_on z ?_
    intro w
    exact DFunLike.congr_fun (by
      apply FreeGroup.ext_hom
      rintro (z | x)
      · erw [finiteSpineToQuotient_internal]
        rfl
      · change finiteSpineToQuotient ρ q u hrho
          (singleSpineNamedReceiver ρ q u (QuotientGroup.mk _)) = _
        erw [singleSpineNamedReceiver_marked ρ q u hrho]
        exact (DFunLike.congr_fun (finiteSpineToQuotient_source ρ q u hrho)
          _).trans (namedSpineIntoQuotient_marked ρ q u hrho x).symm : ((finiteSpineToQuotient ρ q u hrho).comp (singleSpineNamedReceiver ρ q u)).comp
        (QuotientGroup.mk' (relSub (namedSpinePresentation q))) =
        (namedSpineIntoQuotient ρ q u).comp
          (QuotientGroup.mk' (relSub (namedSpinePresentation q)))) w : (finiteSpineToQuotient ρ q u hrho).comp (singleSpineNamedReceiver ρ q u) =
      namedSpineIntoQuotient ρ q u)
    _)]
  erw [namedSpineIntoQuotient_inclusion, pi1Conj_reverse_cancel]
  rfl

/-- A genuine cellular comparison, with compatibility now proved from the
actual substituted presentation instead of required as an extra hypothesis. -/
def receivedSpineToQuotientOldRoot :
    Hom (singleReceivedSpineCover q ρ u)
      (uCover (orderCx (namedQuotientPos ρ q u))
        ((markedSpineToNamedQuotient q ρ u).onV (markedSpineTree q).root)) :=
  ReceivedTree.comparison (markedSpineTree q) (markedSpineToNamedQuotient q ρ u)
    (receivedSpineWordReceiver ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit)
    (finiteSpineOldRootReceiver q ρ u hrho)
    (finiteSpineOldRootReceiver_compatible q ρ u hrho)

/-- The comparison now lands at the base vertex used by the old/star
relative filling theorem. The change of base is the actual cylinder path. -/
def receivedSpineToQuotient :
    Hom (singleReceivedSpineCover q ρ u)
      (uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)) :=
  (uCoverPathTransport (spineQuotientCylinderPath_isPath q ρ u)).comp
    (receivedSpineToQuotientOldRoot q ρ u hrho)

end FiniteChains.Davis.Genus

end
section
/-! The full pulled-back spine in the universal old cover has actual named
tree-cover coordinates before substitution. Pending final Lean verification.
-/

namespace FiniteChains.Comb
variable {K Y Z : Complex2.{u}}

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus
open RACG Mirror Comb
open scoped Classical
variable (q : ℕ) [NeZero q]

def universalSpineToOld :
    Hom (markedSpineCx q) (orderCx (QOld (cmpRel (GenusVertex q)))) :=
  (genusSpineToOld q).comp (componentIncl (genusSpineCx q) (spineBase q))

abbrev universalSpineOldBase :=
  (universalSpineToOld q).onV (markedSpineTree q).root

/-- The receiver is the actual geometric fundamental-group equivalence,
with named generators folded back to the tree presentation. -/
def universalSpineOldReceiver :
    PresGroup (namedSpinePresentation q) →*
      Pi1 (orderCx (QOld (cmpRel (GenusVertex q)))) (universalSpineOldBase q) :=
  (ReceivedTree.canonicalReceiver (markedSpineTree q) (universalSpineToOld q)).comp
    (namedSpineGroupEquiv q).symm.toMonoidHom

theorem universalSpineOldReceiver_bijective :
    Function.Bijective (universalSpineOldReceiver q) :=
  (by
    erw [markedSpineTree_root]
    erw [(by
      ext z
      exact Comb.pi1Map_comp_apply _
        _ _ z : pi1Map _ _ =
        (genusSpineToOldPi1Equiv q).toMonoidHom.comp (markedSpinePi1Equiv q).toMonoidHom)]
    exact (genusSpineToOldPi1Equiv q).bijective.comp (markedSpinePi1Equiv q).bijective : Function.Bijective (pi1Map (universalSpineToOld q) (markedSpineTree q).root)).comp
    ((spinePresentationPi1Equiv q).symm.bijective.comp (namedSpineGroupEquiv q).symm.bijective)

def universalSpineWordReceiver :
    PresGroup (spinePresentation q) →* PresGroup (namedSpinePresentation q) :=
  (namedSpineGroupEquiv q).toMonoidHom

theorem universalSpineOldReceiver_compatible :
    (universalSpineOldReceiver q).comp (universalSpineWordReceiver q) =
      (pi1Map (universalSpineToOld q) (markedSpineTree q).root).comp
        (SpanningTree.presToPi1 (markedSpineTree q)) := by
  apply MonoidHom.ext
  intro z
  change (ReceivedTree.canonicalReceiver _ _)
    ((namedSpineGroupEquiv q).symm ((namedSpineGroupEquiv q) z)) = _
  aesop

abbrev universalNamedSpineCover :=
  ReceivedTree.cover (markedSpineTree q) (universalSpineWordReceiver q)

def universalNamedSpineComparison :
    Hom (universalNamedSpineCover q)
      (uCover (orderCx (QOld (cmpRel (GenusVertex q)))) (universalSpineOldBase q)) :=
  ReceivedTree.comparison (markedSpineTree q) (universalSpineToOld q)
    (universalSpineWordReceiver q) (universalSpineOldReceiver q)
    (universalSpineOldReceiver_compatible q)

abbrev universalOldOrder :=
  UOrder (QOld (cmpRel (GenusVertex q))) (universalSpineOldBase q)

theorem universalOldEnd_isPosetCover :
    IsPosetCover (uOrderEnd (P := QOld (cmpRel (GenusVertex q)))
      (a := universalSpineOldBase q)) := by
  letI : Nonempty _ := ⟨cV (gc q) (cyc _ 0)⟩
  exact uOrderEnd_isPosetCover isConnected_orderCx_qOld

def universalReceivedOrderMap :
    Hom (universalNamedSpineCover q) (orderCx (universalOldOrder q)) :=
  uOrderHomInv.comp (universalNamedSpineComparison q)

def universalReceivedStrictSpine :
    Hom (universalNamedSpineCover q) (strictOrderCx (GenusSpineCell q)) :=
  (componentIncl (genusSpineCx q) (spineBase q)).comp
    (ReceivedTree.projection (markedSpineTree q) (universalSpineWordReceiver q))

abbrev universalSpinePullback :=
  PosetCoverPullback (uOrderEnd (P := QOld (cmpRel (GenusVertex q)))
    (a := universalSpineOldBase q)) (genusSpineCellToOld q)

def universalReceivedToPullback :
    Hom (universalNamedSpineCover q) (strictOrderCx (universalSpinePullback q)) :=
  strictOrderPullbackHom uOrderEnd (universalOldEnd_isPosetCover q)
    (genusSpineCellToOld q) (genusSpineCellToOld_monotone q)
    (universalReceivedOrderMap q) (universalReceivedStrictSpine q)
    (by
      apply Hom.ext'
      · funext a
        change uOrderEnd (uOrderHomInv.onV
          (ReceivedTree.receiverVertex _ _
            (universalSpineOldReceiver q) a.1 a.2)) = _
        erw [uOrderHomInv_vertex]
        exact ReceivedTree.receiverVertex_end _ _ _ _ _
      · funext e
        exact uOrderHomInv_edge_projection
          _
      · funext t
        exact uOrderHomInv_face_projection
          _)

theorem universalPullbackFace_ext
    (t s : StrictOrdTri (universalSpinePullback q))
    (hp : (strictPullbackOriginal uOrderEnd (genusSpineCellToOld q)).onF t =
      (strictPullbackOriginal uOrderEnd (genusSpineCellToOld q)).onF s)
    (hs : (strictPullbackProjection uOrderEnd (universalOldEnd_isPosetCover q)
        (genusSpineCellToOld q) (genusSpineCellToOld_monotone q)).onF t =
      (strictPullbackProjection uOrderEnd (universalOldEnd_isPosetCover q)
        (genusSpineCellToOld q) (genusSpineCellToOld_monotone q)).onF s) : t = s := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact Prod.ext (congrArg (fun t => t.1.1) hp) (congrArg (fun t => t.1.1) hs)
  · apply Prod.ext
    · apply Subtype.ext
      exact Prod.ext (congrArg (fun t => t.1.2.1) hp) (congrArg (fun t => t.1.2.1) hs)
    · apply Subtype.ext
      exact Prod.ext (congrArg (fun t => t.1.2.2) hp) (congrArg (fun t => t.1.2.2) hs)

/-- Every actual pulled-back spine face has named tree-cover coordinates.
The two ingredients are full-spine connectivity and the pre-substitution
geometric receiver equivalence. -/
theorem universalReceivedToPullback_onF_surjective :
    Function.Surjective (universalReceivedToPullback q).onF := by
  intro t
  let original := strictPullbackOriginal
    (uOrderEnd (P := QOld _) (a := universalSpineOldBase q))
    (genusSpineCellToOld q)
  let projection := strictPullbackProjection
    _
    (universalOldEnd_isPosetCover q) _ (genusSpineCellToOld_monotone q)
  obtain ⟨s, hs⟩ := markedSpine_component_onF_surjective q (projection.onF t)
  obtain ⟨g, hg⟩ := ReceivedTree.receiverFace_fiber_surjective
    _ _ _
    (universalSpineOldReceiver_bijective q).2 s (uOrderFace _) (by
    exact (by
      apply Subtype.ext
      exact Prod.ext t.1.1.2 (Prod.ext t.1.2.1.2 t.1.2.2.2) : (uOrderFace (original.onF t)).1.2 =
        (genusSpineToOld q).onF _).trans (congrArg _ hs).symm)
  refine ⟨(g, s), universalPullbackFace_ext q _ t ?_ ?_⟩
  · apply uOrderFace_injective
    exact (homInv_onF_apply uOrderHom Function.bijective_id
      ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
      ⟨uOrderFace_injective, uOrderFace_surjective⟩ _).trans hg
  trivial

def universalSpinePullbackOldOrderIso :
    universalSpinePullback q ≃o OldCoveredSpine q
      (uOrderEnd (P := QOld (cmpRel (GenusVertex q))) (a := universalSpineOldBase q)) where
  toFun x := ⟨⟨(x.1.1, x.1.2.1), x.2⟩, x.1.2.2⟩
  invFun x := ⟨(x.1.1.1, ⟨x.1.1.2, x.2⟩), x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

def universalReceivedToCoveredSpine :
    Hom (universalNamedSpineCover q)
      (strictOrderCx (OldCoveredSpine q
        (uOrderEnd (P := QOld (cmpRel (GenusVertex q))) (a := universalSpineOldBase q)))) :=
  (strictOrderCxMap (universalSpinePullbackOldOrderIso q)
    (universalSpinePullbackOldOrderIso q).strictMono).comp (universalReceivedToPullback q)

/-- This is the concrete pre-substitution chain lift needed for the normalized
marked reference filling. It applies to every finite chain on the full geometric spine. -/
theorem universalReceivedToCoveredSpine_chain2_surjective :
    Function.Surjective (chain2 (universalReceivedToCoveredSpine q)) :=
  Finsupp.mapDomain_surjective (by
    intro t
    obtain ⟨c, hc⟩ := universalReceivedToPullback_onF_surjective q
      ((strictOrderCxMap (universalSpinePullbackOldOrderIso q).symm
        (universalSpinePullbackOldOrderIso q).symm.strictMono).onF t)
    refine ⟨c, ?_⟩
    change (strictOrderCxMap _
      (universalSpinePullbackOldOrderIso q).strictMono).onF
        _ = t
    aesop)

/-- Keeping the underlying spine edge and its actual initial lift retains
both coordinates of a received edge. -/
def universalCoveredSpineToStrictSpine :
    Hom (strictOrderCx (OldCoveredSpine q
      (uOrderEnd (P := QOld (cmpRel (GenusVertex q)))
        (a := universalSpineOldBase q)))) (strictOrderCx (GenusSpineCell q)) :=
  (strictPullbackProjection uOrderEnd (universalOldEnd_isPosetCover q)
    (genusSpineCellToOld q) (genusSpineCellToOld_monotone q)).comp
      (strictOrderCxMap (universalSpinePullbackOldOrderIso q).symm
        (universalSpinePullbackOldOrderIso q).symm.strictMono)

theorem universalReceivedToCoveredSpine_vertex_old
    (a : (universalNamedSpineCover q).V) :
    oldCoveredSpineToOld q uOrderEnd ((universalReceivedToCoveredSpine q).onV a) =
      (universalNamedSpineComparison q).onV a := uOrderHomInv_vertex _

theorem universalReceivedCoveredChain_nerve_image
    (d : (universalNamedSpineCover q).F →₀ ℤ) :
    Nerve.cmap (oldCoveredSpineToOld q uOrderEnd)
      (ordNerveChain2 (ordStrictInclusion2
        (chain2 (universalReceivedToCoveredSpine q) d))) =
      universalNerveChain2 (chain2 (universalNamedSpineComparison q) d) := by
  change Nerve.cmap _ (ordNerveChain2 (chain2 (strictOrderIncl _)
    _)) =
    ordNerveChain2 (chain2 uOrderHomInv _)
  erw [← ordNerveChain2_chain2 _ _]
  apply congrArg ordNerveChain2
  simpa only [Comb.chain2_comp_apply, universalReceivedOrderMap] using (congrArg (fun k => chain2 k d) (by
    rfl : (orderCxMap _
        (oldCoveredSpineToOld_monotone q uOrderEnd)).comp
        ((strictOrderIncl _).comp _) =
        universalReceivedOrderMap q))

/-- Cellular form of the actual geometric adjustment: equality of the
specified old-cover boundaries is sufficient, with no support premise added. -/
theorem universalSpine_adjust_to_chain
    (d : (universalNamedSpineCover q).F →₀ ℤ)
    (z : (uCover (orderCx (QOld (cmpRel (GenusVertex q))))
      (universalSpineOldBase q)).F →₀ ℤ)
    (hz : Comb.bdry2 _ z = chain1 (universalNamedSpineComparison q)
      (Comb.bdry2 (universalNamedSpineCover q) d)) :
    ∃ d' : (universalNamedSpineCover q).F →₀ ℤ,
      Comb.bdry2 (universalNamedSpineCover q) d' = Comb.bdry2 (universalNamedSpineCover q) d ∧
      ∃ y ∈ Nerve.Inc (universalOldOrder q),
        universalNerveChain2 z = universalNerveChain2
          (chain2 (universalNamedSpineComparison q) d') + Nerve.bdry y := by
  obtain ⟨d', hbd, y, hy, hzy⟩ := (by
    obtain ⟨c, hcb, y, hy, hzy⟩ := genus_old_cover_spine_adjust_filling q
      (uOrderEnd (P := QOld (cmpRel (GenusVertex q)))
        (a := universalSpineOldBase q)) (universalOldEnd_isPosetCover q)
      (chain2 (universalReceivedToCoveredSpine q) d) (universalNerveChain2 z) (universalNerveChain2_mem_inc z) (universalNerveChain2_lengthProjection z) (by
        erw [universalReceivedCoveredChain_nerve_image, universalNerveChain2_bdry,
          universalNerveChain2_bdry, bdry2_chain2, hz])
    obtain ⟨d', hd'⟩ := universalReceivedToCoveredSpine_chain2_surjective q c
    refine ⟨d', ?_, y, hy, ?_⟩
    · apply (show Function.Injective (chain1 (universalReceivedToCoveredSpine q)) from Finsupp.mapDomain_injective (by
        rintro ⟨g, e⟩ ⟨h, d⟩ he
        have hed : e = d := Subtype.ext
          (congrArg (universalCoveredSpineToStrictSpine q).onE he)
        subst d
        have hv' := congrArg (oldCoveredSpineToOld q uOrderEnd) (by
          erw [← (universalReceivedToCoveredSpine q).src_onE,
            ← (universalReceivedToCoveredSpine q).src_onE, he] : (universalReceivedToCoveredSpine q).onV
            ((universalNamedSpineCover q).src (g, e)) =
            (universalReceivedToCoveredSpine q).onV
              ((universalNamedSpineCover q).src (h, e)))
        erw [universalReceivedToCoveredSpine_vertex_old,
          universalReceivedToCoveredSpine_vertex_old] at hv'
        have hg : g = h := ReceivedTree.receiverVertex_fiber_injective
          _ _ _
          (universalSpineOldReceiver_bijective q).1 _ hv'
        grind))
      erw [← bdry2_chain2, ← bdry2_chain2, hd']
      exact hcb
    · erw [hd']
      exact hzy : ∃ d' : (universalNamedSpineCover q).F →₀ ℤ,
      Comb.bdry2 (universalNamedSpineCover q) d' = Comb.bdry2 (universalNamedSpineCover q) d ∧
      ∃ y ∈ Nerve.Inc (universalOldOrder q),
        (universalNerveChain2 z) = Nerve.cmap (oldCoveredSpineToOld q uOrderEnd)
          (ordNerveChain2 (ordStrictInclusion2
            (chain2 (universalReceivedToCoveredSpine q) d'))) + Nerve.bdry y)
  refine ⟨d', hbd, y, hy, ?_⟩
  rwa [universalReceivedCoveredChain_nerve_image] at hzy

end FiniteChains.Davis.Genus

end
namespace FiniteChains.Davis.Genus
open RACG Mirror Comb Cell
open scoped Classical
section
/-! An explicit degree-one polygon in actual pre-substitution old-cover
sheets. No arbitrary surface nullhomotopy is used to select its class.
Pending final Lean verification. -/

variable (q : ℕ) [NeZero q]

local instance : Nonempty (GenusVertex q) := ⟨cV (gc q) (cyc (8 * q) 0)⟩

def universalSpineOldReceiverEquiv :
    PresGroup (namedSpinePresentation q) ≃*
      Pi1 (orderCx (QOld (cmpRel (GenusVertex q)))) (universalSpineOldBase q) :=
  MulEquiv.ofBijective (universalSpineOldReceiver q) (universalSpineOldReceiver_bijective q)

theorem universalSpineOldBase_eq : universalSpineOldBase q = posQCube (gBase q) := by
  change (genusSpineToOld q).onV _ = _
  erw [markedSpineTree_root]
  rfl

theorem exists_universalOldCocycle :
    ∃ c : OrdCocycle (QOld (cmpRel (GenusVertex q))) (PresGroup (namedSpinePresentation q)),
      ∀ p : Loop (orderCx (QOld (cmpRel (GenusVertex q)))) (universalSpineOldBase q),
        c.readPath p.1 = (universalSpineOldReceiverEquiv q).symm (Pi1.mk p) :=
  OrdCocycle.exists_of_monodromy _
    (universalSpineOldReceiverEquiv q).symm.toMonoidHom

def universalOldCocycle := Classical.choose (exists_universalOldCocycle q)

theorem universalOldCocycle_monodromy_bijective :
    Function.Bijective ((universalOldCocycle q).monodromy (universalSpineOldBase q)) := by
  erw [(by
    ext z
    induction z using Quotient.inductionOn with
    | h p => exact Classical.choose_spec (exists_universalOldCocycle q) p : (universalOldCocycle q).monodromy (universalSpineOldBase q) =
      (universalSpineOldReceiverEquiv q).symm.toMonoidHom)]
  exact (universalSpineOldReceiverEquiv q).symm.bijective

abbrev UniversalPolygonCover :=
  DescendedSurfaceCover (posQCube (A := cmpRel (GenusVertex q)))
    posQCube_monotone (universalOldCocycle q)

def universalPolygonProjection : UniversalPolygonCover q → GenusVertex q :=
  descendedSurfaceProjection posQCube posQCube_monotone (universalOldCocycle q)

theorem universalPolygonProjection_isPosetCover : IsPosetCover (universalPolygonProjection q) :=
  descendedSurfaceProjection_isPosetCover posQCube posQCube_monotone _

def universalPolygonRawPole : PolygonCoverPole (gc q) (universalPolygonProjection q) :=
  ⟨⟨cC (gc q), 1⟩, rfl⟩

def universalPolygonRaw := coveredPolygon (gc q) (universalPolygonProjection q)
  (universalPolygonProjection_isPosetCover q) (universalPolygonRawPole q)

def universalPolygonShift : UniversalPolygonCover q ≃o UniversalPolygonCover q :=
  (descendedSurfaceCocycle posQCube posQCube_monotone (universalOldCocycle q)).coverDeck
    ((universalPolygonRaw q).V (cyc (8 * q) 0)).sheet⁻¹

def universalPolygonPole : PolygonCoverPole (gc q) (universalPolygonProjection q) :=
  CoveredPolygon.mapPole (gc q) (universalPolygonProjection q) (universalPolygonProjection q)
    (universalPolygonShift q) (fun _ => rfl) (v := universalPolygonRawPole q)

/-- All polygon positions are translated together so the first boundary
vertex is in the identity sheet. The actual polygon orientation is retained. -/
def universalPolygon : CoveredPolygon (gc q) (universalPolygonProjection q)
    (universalPolygonPole q) :=
  (universalPolygonRaw q).map (gc q) (universalPolygonProjection q)
    (universalPolygonProjection q) (universalPolygonShift q)
    (universalPolygonShift q).monotone (fun _ => rfl)

def universalPolygonRealization :
    NeSpx (cmpRel (UniversalPolygonCover q)) → universalOldOrder q :=
  barycentricCoverRealization posQCube posQCube_monotone (universalOldCocycle q)
    (universalSpineOldBase q) isConnected_orderCx_qOld
    (universalOldCocycle_monodromy_bijective q)

theorem universalPolygonRealization_monotone : Monotone (universalPolygonRealization q) :=
  barycentricCoverRealization_monotone posQCube posQCube_monotone _
    _ isConnected_orderCx_qOld
    _

def universalPolygonLift :
    Hom (orderCx (NeSpx (cmpRel (UniversalPolygonCover q))))
      (uCover (orderCx (QOld (cmpRel (GenusVertex q)))) (universalSpineOldBase q)) :=
  uOrderHom.comp (orderCxMap (universalPolygonRealization q) (universalPolygonRealization_monotone q))

theorem universalPolygonRealization_end (σ : NeSpx (cmpRel (UniversalPolygonCover q))) :
    uOrderEnd (universalPolygonRealization q σ) =
      posQCube (barycentricMap (universalPolygonProjection q)
        (universalPolygonProjection_isPosetCover q).mono σ) :=
  barycentricCoverRealization_end posQCube posQCube_monotone _
    _ isConnected_orderCx_qOld
    _ σ

/-- The subdivided source polygon, now in actual old universal-cover cells. -/
def universalOldPolygonChain :
    (uCover (orderCx (QOld (cmpRel (GenusVertex q)))) (universalSpineOldBase q)).F →₀ ℤ :=
  chain2 (universalPolygonLift q)
    (barycentricChain2 (decodeOrdNerve2 (universalPolygon q).fundamental))

theorem universalOldPolygonChain_boundary :
    Comb.bdry2 _ (universalOldPolygonChain q) =
      pathChain (uLiftPath (mapPath (surfCx (cmpRel (GenusVertex q))) (bdPath (gc q) (8 * q)))
        (UV.base _ (universalSpineOldBase q))) := by
  erw [bdry2_chain2,
    (universalPolygon q).subdivisionFundamental_boundary _ _]
  change Finsupp.mapDomain _ _ = _
  erw [← pathChain_map]
  apply congrArg pathChain
  have hp := isPath_mapPath (universalPolygonLift q)
    ((universalPolygon q).subdivisionBoundaryPath_isPath _ _ (8 * q))
  erw [(by
    apply (universalOldCocycle q).readVertex_fibre_injective _
      (universalOldCocycle_monodromy_bijective q).1
    · change uOrderEnd (universalPolygonRealization q _) = _
      erw [universalPolygonRealization_end, barycentricMap_spx1,
        (universalPolygon q).projV, universalSpineOldBase_eq]
      rfl
    · change (universalOldCocycle q).readVertex _
        (barycentricCoverRealization posQCube posQCube_monotone _
          _ isConnected_orderCx_qOld
          (universalOldCocycle_monodromy_bijective q) _) = _
      erw [barycentricCoverRealization_read]
      simp [barycentricCoverReading, descendedSurfaceSimplex, descendedSurfaceProjection, (by
        change _ *
          _ = 1
        simp : ((universalPolygon q).V (cyc (8 * q) 0)).sheet = 1)] : (universalPolygonLift q).onV (spx1 ((universalPolygon q).V (cyc (8 * q) 0))) =
      UV.base _ (universalSpineOldBase q))] at hp
  have he := eq_uLiftPath_of_isPath _ _ _ hp
  erw [(by
    erw [mapPath_comp, (by
      apply Hom.ext'
      · funext σ
        exact universalPolygonRealization_end q σ
      · funext e
        apply Subtype.ext
        exact Prod.ext (universalPolygonRealization_end q e.1.1)
          (universalPolygonRealization_end q e.1.2)
      · funext t
        apply Subtype.ext
        exact Prod.ext (universalPolygonRealization_end q t.1.1)
          (Prod.ext (universalPolygonRealization_end q t.1.2.1)
            (universalPolygonRealization_end q t.1.2.2)) : (univProj (orderCx (QOld (cmpRel (GenusVertex q)))) (universalSpineOldBase q)).comp
      (universalPolygonLift q) =
      (surfCx (cmpRel (GenusVertex q))).comp
        (orderCxMap (barycentricMap (universalPolygonProjection q)
          (universalPolygonProjection_isPosetCover q).mono)
          (barycentricMap_monotone _ (universalPolygonProjection_isPosetCover q).mono))), ← mapPath_comp,
      (universalPolygon q).subdivisionBoundaryPath_projection _
        _ (universalPolygonProjection_isPosetCover q)]
    congr 2 <;> exact Subsingleton.elim _ _ : mapPath _
      _ =
      mapPath (surfCx _) (bdPath (gc q) (8 * q)))] at he
  exact he

end
end FiniteChains.Davis.Genus
namespace FiniteChains.Davis.Genus
open RACG Mirror Comb BlockFamily
open scoped Classical
/-! Convert a geometrically normalized pre-substitution spine filling to the
full named Fox filling, preserving the marked coefficients and the original
face coordinates. The geometric choice is made by the surface construction;
this file supplies its exact algebraic interface. Awaiting Lean verification. -/
variable (q : ℕ) [NeZero q]

theorem sum_namedSpineRel {M : Type*} [AddCommMonoid M]
    (f : NamedSpineRel q → M) :
    (∑ m, f m) = (∑ j : SpinePresentationRel q, f (Sum.inl j)) +
      ∑ i : Fin q × Bool, f (Sum.inr i) := by
  have hu : Finset.univ =
      @Finset.univ _
        (instFintypeSum _ _) :=
    congrArg (@Finset.univ (NamedSpineRel q)) (Subsingleton.elim _ _)
  simp_all

def namedSpineSurfaceWord : FreeGroup (NamedSpineGen q) :=
  commWord (fun i : Fin q × Bool => FreeGroup.of (Sum.inr i)) (finitePairs q)

def namedSpineSurfaceMarkingCoefficient (i : Fin q × Bool) :
    MonoidAlgebra ℤ (PresGroup (namedSpinePresentation q)) :=
  quotRingHom ℤ (relSub (namedSpinePresentation q))
    (fox (Sum.inr i) (namedSpineSurfaceWord q))

def normalizedNamedSpineVector (d : (universalNamedSpineCover q).F →₀ ℤ) :
    NamedSpineRel q → MonoidAlgebra ℤ (PresGroup (namedSpinePresentation q)) :=
  Sum.elim (fun j => ReceivedTree.cellCoefficient j d) (namedSpineSurfaceMarkingCoefficient q)

theorem universalSpineWordCoefficient (x : FreeGroupRing (SpinePresentationGen q)) :
    ReceivedTree.coefficientMap (markedSpineTree q) (universalSpineWordReceiver q) x =
      NamedPresentation.wordCoefficientMap (spinePresentation q) (spinePresentationMarkedWord q) x := by
  change MonoidAlgebra.mapDomainRingHom ℤ _
      (MonoidAlgebra.mapDomainRingHom ℤ _ x) =
    MonoidAlgebra.mapDomainRingHom ℤ _
      (MonoidAlgebra.mapDomainRingHom ℤ _ x)
  simp only [mapDomainRingHom_comp_apply]
  congr 1

theorem namedSpineSurfaceWord_fox_internal (z : SpinePresentationGen q) :
    fox (Sum.inl z) (namedSpineSurfaceWord q) = 0 := by
  erw [(by
    simp  [namedSpineSurfaceWord, map_commWord] : namedSpineSurfaceWord q = FreeGroup.map Sum.inr
      (commWord (fun i  => FreeGroup.of i) (finitePairs q)))]
  exact fox_map_of_not_mem_range Sum.inr (fun _ => Sum.inl_ne_inr) _

/-- An initial filling with this exact boundary exists before geometric
normalization. Its arbitrary homology class will subsequently be adjusted to
the explicitly constructed degree-one polygon. -/
theorem exists_universalNamedSpine_markedFilling :
    ∃ d : (universalNamedSpineCover q).F →₀ ℤ,
      Comb.bdry2 (universalNamedSpineCover q) d =
        ReceivedTree.markedChain (markedSpineTree q) (universalSpineWordReceiver q)
          (treeMarkedSpineLoop q) (namedSpineSurfaceMarkingCoefficient q) := by
  obtain ⟨c, hc⟩ := exists_coverSecondBoundary_of_mem_normalClosure
    (N := relSub _) (ρ := namedSpinePresentation q)
    (fun m => Subgroup.subset_normalClosure ⟨m, rfl⟩) (by
    apply (QuotientGroup.eq_one_iff _).mp
    change (QuotientGroup.mk' _) _ = 1
    erw [map_commWord]
    exact namedSpine_surface_filling q)
  have hrow a :
      (∑ m, c m * foxMatrixPres (namedSpinePresentation q) a m) =
        quotRingHom ℤ _ (fox a (namedSpineSurfaceWord q)) := by
    have h := congrArg (fun x => x a) hc
    erw [fsCoverSecondBoundary_apply, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)] at h
    exact h
  have hm i : c (Sum.inr i) = namedSpineSurfaceMarkingCoefficient q i := by
    have h := hrow (Sum.inr i)
    erw [sum_namedSpineRel] at h
    simpa [namedSpinePresentation,
      NamedPresentation.matrix_marked_relator, NamedPresentation.matrix_marked_name,
      namedSpineSurfaceMarkingCoefficient] using h
  let d : (universalNamedSpineCover q).F →₀ ℤ :=
    (ReceivedTree.cellCoordinates (SpinePresentationRel q)).symm (fun j => c (Sum.inl j))
  refine ⟨d, ?_⟩
  apply ReceivedTree.bdry2_eq_markedChain_of_coordinates
    _ _
    _ _ d
  intro z
  erw [ReceivedTree.cellCoefficient_bdry2]
  simp  [d, ReceivedTree.cellCoefficient_coordinates_symm,
    universalSpineWordCoefficient, treeMarkedSpineLoop]
  have hz := hrow (Sum.inl z)
  erw [namedSpineSurfaceWord_fox_internal, map_zero] at hz
  erw [sum_namedSpineRel] at hz
  simp  [namedSpinePresentation, NamedPresentation.matrix_internal_relator,
    NamedPresentation.matrix_internal_name, ← sub_eq_add_neg] at hz
  refine (sub_eq_zero.mp hz).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun x => x * _) (hm i)

theorem spineReorderHom_fox (a : NamedSpineGen q) (w : FreeGroup (NamedSpineGen q)) :
    MonoidAlgebra.mapDomainRingHom ℤ (spineReorderHom q)
      (quotRingHom ℤ (relSub (namedSpinePresentation q)) (fox a w)) =
    quotRingHom ℤ (relSub (markedSpineBeta q))
      (fox (Sum.swap a) (FreeGroup.map Sum.swap w)) := by
  simpa  [fox_map Sum.swap (Equiv.sumComm _ _).injective] using
    spineReorderHom_coeff q _

theorem spineReorderHom_matrix (a : NamedSpineGen q) (m : NamedSpineRel q) :
    MonoidAlgebra.mapDomainRingHom ℤ (spineReorderHom q)
      (foxMatrixPres (namedSpinePresentation q) a m) =
    foxMatrixPres (markedSpineBeta q) (Sum.swap a) m :=
  spineReorderHom_fox q a _

def normalizedMarkedSpineFilling (d : (universalNamedSpineCover q).F →₀ ℤ) :
    NamedSpineRel q →₀ MonoidAlgebra ℤ (PresGroup (markedSpineBeta q)) :=
  Finsupp.equivFunOnFinite.symm (fun m =>
    MonoidAlgebra.mapDomainRingHom ℤ (spineReorderHom q) (normalizedNamedSpineVector q d m))

@[simp] theorem normalizedMarkedSpineFilling_apply
    (d : (universalNamedSpineCover q).F →₀ ℤ) (m : NamedSpineRel q) :
    normalizedMarkedSpineFilling q d m =
      MonoidAlgebra.mapDomainRingHom ℤ (spineReorderHom q) (normalizedNamedSpineVector q d m) := by
  rfl

/-- This is the full pre-substitution B1 certificate for the normalized
reference; it can replace the arbitrary Crowell choice without changing any
of the later substitution or family arguments. -/
theorem normalizedMarkedSpineFilling_boundary
    (d : (universalNamedSpineCover q).F →₀ ℤ)
    (hd : Comb.bdry2 (universalNamedSpineCover q) d =
      ReceivedTree.markedChain (markedSpineTree q) (universalSpineWordReceiver q)
        (treeMarkedSpineLoop q) (namedSpineSurfaceMarkingCoefficient q))
    (a : MarkedSpineGen q) :
    (∑ m, normalizedMarkedSpineFilling q d m * foxMatrixPres (markedSpineBeta q) a m) =
      quotRingHom ℤ (relSub (markedSpineBeta q))
        (fox a (commWord (fun i : Fin q × Bool => FreeGroup.of (Sum.inl i)) (finitePairs q))) := by
  have h := congrArg (MonoidAlgebra.mapDomainRingHom ℤ (spineReorderHom q))
    (by
      cases (Sum.swap a) with
      | inl z =>
          have h := congrArg (ReceivedTree.cellCoefficient z.1) hd
          erw [ReceivedTree.cellCoefficient_bdry2, ReceivedTree.cellCoefficient_markedChain] at h
          simp  [universalSpineWordCoefficient, treeMarkedSpineLoop] at h
          erw [namedSpineSurfaceWord_fox_internal, map_zero]
          erw [sum_namedSpineRel]
          simp  [namedSpinePresentation, NamedPresentation.matrix_internal_relator,
            NamedPresentation.matrix_internal_name]
          convert sub_eq_zero.mpr h using 1 <;>
            simp  [sub_eq_add_neg] <;> rfl
      | inr i =>
          erw [sum_namedSpineRel]
          simp [namedSpinePresentation, NamedPresentation.matrix_marked_relator,
            NamedPresentation.matrix_marked_name, normalizedNamedSpineVector,
            namedSpineSurfaceMarkingCoefficient] : (∑ m, normalizedNamedSpineVector q d m * foxMatrixPres (namedSpinePresentation q) (Sum.swap a) m) =
      quotRingHom ℤ (relSub (namedSpinePresentation q)) (fox (Sum.swap a) (namedSpineSurfaceWord q)))
  simp only [map_sum, map_mul, spineReorderHom_matrix, spineReorderHom_fox] at h
  have hw : FreeGroup.map Sum.swap (namedSpineSurfaceWord q) =
      commWord (fun i : Fin q × Bool => FreeGroup.of (Sum.inl i)) (finitePairs q) := by
    simp  [namedSpineSurfaceWord, map_commWord]
  simp_all

end FiniteChains.Davis.Genus
namespace FiniteChains.Davis.Genus
open RACG Mirror Comb
/-! Concrete cap fillings split into an old-block marking correction and a positive cone fan. -/
variable (q : ℕ) [NeZero q]

/-- Restoring the corner does not turn an old face's first vertex into that corner. -/
theorem oldToFullCube_face_ne_corner
    (f : (orderCx (QOld (cmpRel (GenusVertex q)))).F) :
    ((oldToFullCube q).onF f).1.1 ≠ positiveCorner (cmpRel (GenusVertex q)) := by
  intro h
  apply f.1.1.2
  exact ⟨congrArg QCube.spx h, congrArg QCube.sgn h⟩

end FiniteChains.Davis.Genus
section
/-! The actual old-cell correction from spine markings to attaching-surface
markings. 
-/

namespace FiniteChains.Comb
variable {K Y : Complex2}

theorem univLift_pathChain (a : K.V) (f : Hom K Y) (v : UV K a)
    {p : List (K.E × Bool)} {b : K.V}
    (hp : IsPath K.src K.tgt p (endV v) b) :
    chain1 (univLift K f a) (pathChain (uLiftPath p v)) =
      pathChain (uLiftPath (mapPath f p) (univLiftV a f v)) := by
  change Finsupp.mapDomain _ _ = _
  erw [← pathChain_map]
  exact congrArg pathChain (uLiftPath_univLiftV a f p v b hp).symm

theorem uCoverPathTransport_pathChain {a b : K.V} {c : List (K.E × Bool)}
    (hc : IsPath K.src K.tgt c a b) (v : UV K b)
    {p : List (K.E × Bool)} {d : K.V}
    (hp : IsPath K.src K.tgt p (endV v) d) :
    chain1 (uCoverPathTransport hc) (pathChain (uLiftPath p v)) =
      pathChain (uLiftPath p ((uCoverPathTransport hc).onV v)) := by
  change Finsupp.mapDomain _ _ = _
  erw [← pathChain_map]
  exact congrArg pathChain (uLiftPath_pathTransportV hc p v d hp).symm

theorem univDeck_pathChain (a : K.V) (g : Pi1 K a) (v : UV K a)
    {p : List (K.E × Bool)} {b : K.V}
    (hp : IsPath K.src K.tgt p (endV v) b) :
    chain1 ((univDeck K a).cellHom g) (pathChain (uLiftPath p v)) =
      pathChain (uLiftPath p (deckV g v)) := by
  change Finsupp.mapDomain _ _ = _
  erw [← pathChain_map _]
  exact congrArg pathChain (uLiftPath_deckV g p v b hp).symm

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus
open RACG Mirror Comb PresModel BlockFamily
open scoped Classical
variable (q : ℕ) [NeZero q]

abbrev spineOldBase := posQCube (gBase q)
abbrev spineOldCx := orderCx (QOld (cmpRel (GenusVertex q)))

def spineOldMarking (i : Fin q × Bool) : List ((spineOldCx q).E × Bool) :=
  mapPath (genusSpineToOld q) (spineMarkedLoop q i).1

def surfaceOldMarking (i : Fin q × Bool) : List ((spineOldCx q).E × Bool) :=
  mapPath (surfCx (cmpRel (GenusVertex q))) (gSig q (i.1.val, i.2))

theorem spineOldMarking_isPath (i : Fin q × Bool) :
    IsPath (spineOldCx q).src (spineOldCx q).tgt (spineOldMarking q i)
      (spineOldBase q) (spineOldBase q) :=
  isPath_mapPath _ (spineMarkedLoop q i).2

theorem surfaceOldMarking_isPath (i : Fin q × Bool) :
    IsPath (spineOldCx q).src (spineOldCx q).tgt (surfaceOldMarking q i)
      (spineOldBase q) (spineOldBase q) :=
  isPath_mapPath _ (isPath_gSig q (i.1.val, i.2))

theorem exists_spineOldMarkingCorrection (i : Fin q × Bool) :
    ∃ d : (uCover (spineOldCx q) (spineOldBase q)).F →₀ ℤ,
      Comb.bdry2 _ d =
        pathChain (uLiftPath (spineOldMarking q i) (UV.base _ (spineOldBase q))) -
          pathChain (uLiftPath (surfaceOldMarking q i) (UV.base _ (spineOldBase q))) := (htpy_uLiftPath 
    (spineOldMarking_isPath q i) (spineMarkedLoop_toOld_htpy q i)).exists_boundary

def spineOldMarkingCorrection (i : Fin q × Bool) :
    (uCover (spineOldCx q) (spineOldBase q)).F →₀ ℤ :=
  Classical.choose (exists_spineOldMarkingCorrection q i)

theorem spineOldMarkingCorrection_boundary (i : Fin q × Bool) :
    Comb.bdry2 _ (spineOldMarkingCorrection q i) =
      pathChain (uLiftPath (spineOldMarking q i) (UV.base _ (spineOldBase q))) -
        pathChain (uLiftPath (surfaceOldMarking q i) (UV.base _ (spineOldBase q))) :=
  Classical.choose_spec (exists_spineOldMarkingCorrection q i)

variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

def oldIntoNamedQuotient :
    Hom (spineOldCx q) (orderCx (namedQuotientPos ρ q u)) :=
  orderCxMap (qOldIncl (att := namedAtt ρ q u)) qOldIncl_monotone

theorem oldCylinderPath_isPath :
    IsPath (orderCx (namedQuotientPos ρ q u)).src
      (orderCx (namedQuotientPos ρ q u)).tgt (spineQuotientCylinderPath q ρ u)
      (namedQuotientBase ρ q u) ((oldIntoNamedQuotient q ρ u).onV (spineOldBase q)) :=
  isPath_ordPos _

def quotientCylinderVertex :
    UV (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u) :=
  UV.mk ⟨spineQuotientCylinderPath q ρ u, by
    exact oldCylinderPath_isPath q ρ u⟩

theorem quotientCylinderVertex_end :
    endV (quotientCylinderVertex q ρ u) =
      (oldIntoNamedQuotient q ρ u).onV (spineOldBase q) :=
  rfl

/-- Every face of this lift is an actual old face of the quotient. -/
def oldCoverToNamedQuotient :
    Hom (uCover (spineOldCx q) (spineOldBase q))
      (uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)) :=
  (uCoverPathTransport (oldCylinderPath_isPath q ρ u)).comp
    (univLift (spineOldCx q) (oldIntoNamedQuotient q ρ u) (spineOldBase q))

theorem oldCoverToNamedQuotient_pathChain
    {p : List ((spineOldCx q).E × Bool)} (b : (spineOldCx q).V)
    (hp : IsPath (spineOldCx q).src (spineOldCx q).tgt p (spineOldBase q) b) :
    chain1 (oldCoverToNamedQuotient q ρ u)
      (pathChain (uLiftPath p (UV.base (spineOldCx q) (spineOldBase q)))) =
      pathChain (uLiftPath (mapPath (oldIntoNamedQuotient q ρ u) p)
        (quotientCylinderVertex q ρ u)) := by
  erw [oldCoverToNamedQuotient, chain1_comp_apply, univLift_pathChain _ _ _ hp]
  erw [uCoverPathTransport_pathChain _ _ (isPath_mapPath _ hp)]
  congr 2

theorem receivedSpineToQuotient_root
    (g : PresGroup (substPresF ρ (finiteSpineWordBlock q u))) :
    (receivedSpineToQuotient q ρ u hrho).onV (g, (markedSpineTree q).root) =
      deckV (finiteSpineToQuotient ρ q u hrho g) (quotientCylinderVertex q ρ u) := by
  change (uCoverPathTransport _).onV
    (deckV (finiteSpineOldRootReceiver q ρ u hrho g)
      (SpanningTree.mappedTreeReference _
        _ (markedSpineTree q).root)) = _
  simp  [SpanningTree.mappedTreeReference]
  erw [uCoverPathTransport_deckV]
  change deckV _ (quotientCylinderVertex q ρ u) = _
  erw [pi1Conj_cancel_reverse]

def quotientMarkingCorrection
    (g : PresGroup (substPresF ρ (finiteSpineWordBlock q u))) (i : Fin q × Bool) :
    (uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).F →₀ ℤ :=
  (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains
    (finiteSpineToQuotient ρ q u hrho g)
    (chain2 (oldCoverToNamedQuotient q ρ u) (spineOldMarkingCorrection q i))

/-- The correction is lifted in the old subcomplex before translation;
its boundary changes exactly the two chosen marking paths. -/
theorem quotientMarkingCorrection_boundary
    (g : PresGroup (substPresF ρ (finiteSpineWordBlock q u))) (i : Fin q × Bool) :
    Comb.bdry2 _ (quotientMarkingCorrection q ρ u hrho g i) =
      pathChain (uLiftPath
        (mapPath (oldIntoNamedQuotient q ρ u) (spineOldMarking q i))
        (deckV (finiteSpineToQuotient ρ q u hrho g) (quotientCylinderVertex q ρ u))) -
      pathChain (uLiftPath
        (mapPath (oldIntoNamedQuotient q ρ u) (surfaceOldMarking q i))
        (deckV (finiteSpineToQuotient ρ q u hrho g) (quotientCylinderVertex q ρ u))) := by
  erw [DeckAction.faceChains_boundary, bdry2_chain2,
    spineOldMarkingCorrection_boundary, map_sub, map_sub]
  erw [oldCoverToNamedQuotient_pathChain q ρ u _ (spineOldMarking_isPath q i),
    oldCoverToNamedQuotient_pathChain q ρ u _ (surfaceOldMarking_isPath q i)]
  erw [univDeck_pathChain _ _ _ (by
    exact isPath_mapPath _ (spineOldMarking_isPath q i)), univDeck_pathChain _ _ _ (by
    exact isPath_mapPath _ (surfaceOldMarking_isPath q i))]

def quotientMarkingCorrections :
    ((PresGroup (substPresF ρ (finiteSpineWordBlock q u)) × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      ((uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).F →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun x => quotientMarkingCorrection q ρ u hrho x.1 x.2)

def quotientSpineMarkingChains :
    ((PresGroup (substPresF ρ (finiteSpineWordBlock q u)) × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      ((uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).E →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun x => pathChain (uLiftPath
    (mapPath (oldIntoNamedQuotient q ρ u) (spineOldMarking q x.2))
    (deckV (finiteSpineToQuotient ρ q u hrho x.1) (quotientCylinderVertex q ρ u))))

def quotientSurfaceMarkingChains :
    ((PresGroup (substPresF ρ (finiteSpineWordBlock q u)) × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      ((uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).E →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun x => pathChain (uLiftPath
    (mapPath (oldIntoNamedQuotient q ρ u) (surfaceOldMarking q x.2))
    (deckV (finiteSpineToQuotient ρ q u hrho x.1) (quotientCylinderVertex q ρ u))))

theorem quotientMarkingCorrections_boundary
    (c : (PresGroup (substPresF ρ (finiteSpineWordBlock q u)) × (Fin q × Bool)) →₀ ℤ) :
    Comb.bdry2 _ (quotientMarkingCorrections q ρ u hrho c) =
      quotientSpineMarkingChains q ρ u hrho c - quotientSurfaceMarkingChains q ρ u hrho c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
      erw [map_add, map_add, hc, hd, map_add, map_add]
      abel
  | single x n =>
      simp  [quotientMarkingCorrections, quotientSpineMarkingChains,
        quotientSurfaceMarkingChains, quotientMarkingCorrection_boundary, smul_sub]

theorem markedSpineToNamedQuotient_marking_path (i : Fin q × Bool) :
    mapPath (markedSpineToNamedQuotient q ρ u) (treeMarkedSpineLoop q i).1 =
      mapPath (oldIntoNamedQuotient q ρ u) (spineOldMarking q i) := by
  erw [← mapPath_comp, ← mapPath_comp, markedSpineLoop_inclusion]
  rfl

/-- The abstractly indexed marked chain map agrees exactly with the actual
translated lifted marking paths at the cylinder endpoint. -/
theorem quotientSpineMarkingChains_eq
    (c : (PresGroup (substPresF ρ (finiteSpineWordBlock q u)) × (Fin q × Bool)) →₀ ℤ) :
    chain1 (uCoverPathTransport (spineQuotientCylinderPath_isPath q ρ u))
      (ReceivedTree.geometricMarkedChainMap (markedSpineTree q)
        (markedSpineToNamedQuotient q ρ u) (finiteSpineOldRootReceiver q ρ u hrho)
        (treeMarkedSpineLoop q) c) = quotientSpineMarkingChains q ρ u hrho c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single x n =>
      obtain ⟨g, i⟩ := x
      erw [ReceivedTree.geometricMarkedChainMap, Finsupp.linearCombination_single,
        map_smul, quotientSpineMarkingChains, Finsupp.linearCombination_single]
      apply congrArg _
      erw [uCoverPathTransport_pathChain _ _ (by
        erw [ReceivedTree.receiverVertex_end]
        exact isPath_mapPath _ (treeMarkedSpineLoop q i).2), markedSpineToNamedQuotient_marking_path]
      change pathChain (uLiftPath _
        ((receivedSpineToQuotient q ρ u hrho).onV (g, _))) = _
      simp [receivedSpineToQuotient_root]

def quotientCorrectedRelativeChain
    (β : NamedSpineRel q → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (finiteSpineWordBlock q u)))) :
    (uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).F →₀ ℤ :=
  chain2 (receivedSpineToQuotient q ρ u hrho)
    (receivedSpineFaceChain ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit β) -
      quotientMarkingCorrections q ρ u hrho
        ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm (fun i => β (Sum.inr i)))

/-- Starting with the actual B2 coordinate equation now gives an actual
old two-chain whose boundary lies on the attaching surface with exactly the
original marked coefficients. No absolute-cycle assumption is added. -/
theorem quotientCorrectedRelativeChain_boundary
    (β : NamedSpineRel q → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (finiteSpineWordBlock q u))))
    (hβ : ∀ z : SpinePresentationGen q,
      (∑ m, β m * foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0) :
    Comb.bdry2 _ (quotientCorrectedRelativeChain q ρ u hrho β) =
      quotientSurfaceMarkingChains q ρ u hrho
        ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm (fun i => β (Sum.inr i))) := by
  erw [map_sub,
    (by
      erw [chain2_comp_apply, bdry2_chain2]
      apply congrArg _
      apply ReceivedTree.comparison_relative_boundary
        _ _
        (receivedSpineWordReceiver ρ _ _ PUnit.unit)
        _
        _
        _ _
        (receivedSpineFaceChain ρ _ (fun _ => u) PUnit.unit β)
      intro z
      let βF : NamedSpineRel q → MonoidAlgebra ℤ
          (PresGroup (substPresF ρ
            (familyFiniteSpineWordBlock _ _))) := β
      refine ((receivedSpineFaceChain_relative_boundary ρ _
        (fun _ => u) PUnit.unit βF) (by
          intro t
          with_reducible
            convert hβ t using 1
            congr
          all_goals first
            | exact Subsingleton.elim _ _
            | (funext m
               with_reducible congr 2
               all_goals first | exact Subsingleton.elim _ _ | rfl)) z).trans ?_
      apply Finset.sum_congr rfl
      intro i _
      apply congrArg _
      exact (receivedSpineWordReceiver_coeff ρ _
        (fun _ => u) PUnit.unit _).symm : Comb.bdry2 (uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u))
      (chain2 (receivedSpineToQuotient q ρ u hrho)
      (receivedSpineFaceChain ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit β)) =
      chain1 (uCoverPathTransport (spineQuotientCylinderPath_isPath q ρ u))
        (ReceivedTree.geometricMarkedChainMap (markedSpineTree q)
          (markedSpineToNamedQuotient q ρ u) (finiteSpineOldRootReceiver q ρ u hrho)
          (treeMarkedSpineLoop q)
          ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm (fun i => β (Sum.inr i))))),
    quotientSpineMarkingChains_eq, quotientMarkingCorrections_boundary]
  abel

end FiniteChains.Davis.Genus

end
section
/-! The actual quotient correction stays over the old subposet, before and after
deck translation and conversion to nerve chains. Pending final Lean verification.
-/

namespace FiniteChains.Comb
variable {P : Type u} [PartialOrder P] {a : P}

/-- Actual cover faces whose projected triangle lies in the chosen subposet. -/
def supportedUniversalFaces (S : P → Prop) :
    Submodule ℤ (UF (orderCx P) a →₀ ℤ) :=
  Finsupp.supported ℤ ℤ {t | t.1.2 ∈ ordTriOn S}

theorem chain2_mem_supportedUniversalFaces {K : Complex2.{u}}
    (S : P → Prop) (f : Hom K (uCover (orderCx P) a))
    (hf : ∀ t, (f.onF t).1.2 ∈ ordTriOn S) (c : K.F →₀ ℤ) :
    chain2 f c ∈ supportedUniversalFaces S := by
  apply Finsupp.supported_comap_lmapDomain ℤ ℤ f.onF {t | t.1.2 ∈ ordTriOn S}
  simp_all

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus
open RACG Mirror Comb PresModel BlockFamily Nerve
open scoped Classical
variable (q : ℕ) [NeZero q] {α Jr : Type}
  (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

theorem receivedSpineToQuotient_face_old (t : (singleReceivedSpineCover q ρ u).F) :
    ((receivedSpineToQuotient q ρ u hrho).onF t).1.2 ∈ ordTriOn InQOld := ⟨trivial, trivial, trivial⟩

theorem oldCoverToNamedQuotient_face_old
    (t : (uCover (spineOldCx q) (spineOldBase q)).F) :
    ((oldCoverToNamedQuotient q ρ u).onF t).1.2 ∈ ordTriOn InQOld := ⟨trivial, trivial, trivial⟩

theorem quotientMarkingCorrections_old
    (c : (PresGroup (substPresF ρ (finiteSpineWordBlock q u)) × (Fin q × Bool)) →₀ ℤ) :
    quotientMarkingCorrections q ρ u hrho c ∈ supportedUniversalFaces InQOld := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => aesop
  | single x n =>
      erw [Finsupp.linearCombination_single]
      exact Submodule.smul_mem _ n (Finsupp.supported_comap_lmapDomain ℤ ℤ (deckF ((finiteSpineToQuotient ρ q u hrho) x.1)) {t | t.1.2 ∈ ordTriOn InQOld} (chain2_mem_supportedUniversalFaces InQOld _
                (oldCoverToNamedQuotient_face_old q ρ u) (spineOldMarkingCorrection q x.2)))

def quotientCorrectedRelativeNerveChain
    (β : NamedSpineRel q → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (finiteSpineWordBlock q u)))) :
    Ch (UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u)) :=
  universalNerveChain2 (quotientCorrectedRelativeChain q ρ u hrho β)

theorem quotientCorrectedRelativeNerveChain_boundary
    (β : NamedSpineRel q → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (finiteSpineWordBlock q u))))
    (hβ : ∀ z : SpinePresentationGen q,
      (∑ m, β m * foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0) :
    Nerve.bdry (quotientCorrectedRelativeNerveChain q ρ u hrho β) =
      universalNerveChain1 (quotientSurfaceMarkingChains q ρ u hrho
        ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm (fun i => β (Sum.inr i)))) := by
  erw [universalNerveChain2_bdry,
    quotientCorrectedRelativeChain_boundary q ρ u hrho β hβ]

end FiniteChains.Davis.Genus

end
section
/-! Lift the actual surface markings to the genuine attaching cover and apply
the relative old-chain filling theorem. Pending final Lean verification.
-/

namespace FiniteChains.Comb
variable {P : Type u} [PartialOrder P] {a : P}

theorem universalNerveChain1_uOrderHom (c : OrdEdge (UOrder P a) →₀ ℤ) :
    universalNerveChain1 (chain1 uOrderHom c) = ordNerveChain1 c := by
  change ordNerveChain1
    (Finsupp.mapDomain uOrderHomInv.onE (Finsupp.mapDomain uOrderHom.onE c)) = _
  erw [← Finsupp.mapDomain_comp]
  have h : (uOrderHomInv  (a := a)).onE ∘ uOrderHom.onE = id := by
    funext e
    exact homInv_onE_comp uOrderHom Function.bijective_id
      ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
      ⟨uOrderFace_injective, uOrderFace_surjective⟩ e
  erw [h, Finsupp.mapDomain_id]

end FiniteChains.Comb

namespace FiniteChains.Davis
open RACG Mirror Comb
variable {V : Type u} [DecidableEq V] {A : CommRel V}
  {X : Type u} [PartialOrder X] {att : NeSpx A →o X}

/-- The attaching-cover projection reconstructs its actual endpoint in the quotient. -/
theorem qAttachingCoverEnd_spec (a : Qpos A X att) (p : QLiftedAttaching a) :
    qOldIncl (att := att) (posQCube (qAttachingCoverEnd a p)) = uOrderEnd p.1 := congrArg Subtype.val
    ((qPositiveOldOrderIso ).symm_apply_apply ⟨uOrderEnd p.1, p.2⟩)

end FiniteChains.Davis

namespace FiniteChains.Davis.Genus
open RACG Mirror Comb PresModel BlockFamily Nerve
open scoped Classical
variable (q : ℕ) [NeZero q] {α Jr : Type}
  (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

abbrev namedAttachingCover := QLiftedAttaching (namedQuotientBase ρ q u)

theorem namedAttachingEnd_isPosetCover :
    IsPosetCover (qAttachingCoverEnd (namedQuotientBase ρ q u)) :=
  qAttachingCoverEnd_isPosetCover _
    (namedBasePos_isConnected ρ q u)

def namedAttachingProjection :
    Hom (orderCx (namedAttachingCover q ρ u))
      (orderCx (NeSpx (cmpRel (GenusVertex q)))) :=
  orderCxMap (qAttachingCoverEnd (namedQuotientBase ρ q u))
    (namedAttachingEnd_isPosetCover q ρ u).mono

def namedAttachingIntoUniversal :
    Hom (orderCx (namedAttachingCover q ρ u))
      (uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)) :=
  uOrderHom.comp (orderCxMap Subtype.val (fun _ _ h => h))

def namedSurfaceIntoQuotient :
    Hom (orderCx (NeSpx (cmpRel (GenusVertex q)))) (orderCx (namedQuotientPos ρ q u)) :=
  (oldIntoNamedQuotient q ρ u).comp (surfCx (cmpRel (GenusVertex q)))

def namedAttachingReference
    (g : PresGroup (substPresF ρ (finiteSpineWordBlock q u))) :
    namedAttachingCover q ρ u :=
  ⟨deckV (finiteSpineToQuotient ρ q u hrho g) (quotientCylinderVertex q ρ u), by
    change InQOld (endV (deckV _
        (quotientCylinderVertex q ρ u))) ∧
      InQBaseStar (endV (deckV _
        (quotientCylinderVertex q ρ u)))
    simp  
    exact ⟨trivial, rfl⟩⟩

theorem namedAttachingReference_projects
    (g : PresGroup (substPresF ρ (finiteSpineWordBlock q u))) :
    (namedAttachingProjection q ρ u).onV (namedAttachingReference q ρ u hrho g) =
      gBase q := by
  apply (qPositiveOldOrderIso (att := namedAtt ρ q u)).symm.injective
  apply Subtype.ext
  change qOldIncl 
    (posQCube (qAttachingCoverEnd _
      _)) =
    qOldIncl (att := namedAtt ρ q u) (posQCube _)
  erw [qAttachingCoverEnd_spec]
  change endV (deckV _ _) = _
  aesop

theorem exists_namedAttachingMarkingPath
    (g : PresGroup (substPresF ρ (finiteSpineWordBlock q u))) (i : Fin q × Bool) :
    ∃ p : List ((orderCx (namedAttachingCover q ρ u)).E × Bool),
      ∃ b : namedAttachingCover q ρ u,
        IsPath (orderCx (namedAttachingCover q ρ u)).src
          (orderCx (namedAttachingCover q ρ u)).tgt p
          (namedAttachingReference q ρ u hrho g) b ∧
        mapPath (namedAttachingProjection q ρ u) p = gSig q (i.1.val, i.2) := by
  apply exists_liftPathAt (isCovering_orderCxMap (namedAttachingEnd_isPosetCover q ρ u))
    _ _ _
  erw [namedAttachingReference_projects]
  exact isPath_gSig q (i.1.val, i.2)

def namedAttachingMarkingPath
    (g : PresGroup (substPresF ρ (finiteSpineWordBlock q u))) (i : Fin q × Bool) :
    List ((orderCx (namedAttachingCover q ρ u)).E × Bool) :=
  Classical.choose (exists_namedAttachingMarkingPath q ρ u hrho g i)

def namedAttachingMarkingEnd
    (g : PresGroup (substPresF ρ (finiteSpineWordBlock q u))) (i : Fin q × Bool) :
    namedAttachingCover q ρ u :=
  Classical.choose (Classical.choose_spec (exists_namedAttachingMarkingPath q ρ u hrho g i))

theorem namedAttachingMarkingPath_spec
    (g : PresGroup (substPresF ρ (finiteSpineWordBlock q u))) (i : Fin q × Bool) :
    IsPath (orderCx (namedAttachingCover q ρ u)).src
      (orderCx (namedAttachingCover q ρ u)).tgt (namedAttachingMarkingPath q ρ u hrho g i)
      (namedAttachingReference q ρ u hrho g) (namedAttachingMarkingEnd q ρ u hrho g i) ∧
    mapPath (namedAttachingProjection q ρ u) (namedAttachingMarkingPath q ρ u hrho g i) =
      gSig q (i.1.val, i.2) :=
  Classical.choose_spec (Classical.choose_spec (exists_namedAttachingMarkingPath q ρ u hrho g i))

/-- The image of the path lifted in the attaching cover is the actual universal-cover lift. -/
theorem namedAttachingMarkingPath_image
    (g : PresGroup (substPresF ρ (finiteSpineWordBlock q u))) (i : Fin q × Bool) :
    mapPath (namedAttachingIntoUniversal q ρ u) (namedAttachingMarkingPath q ρ u hrho g i) =
      uLiftPath (mapPath (oldIntoNamedQuotient q ρ u) (surfaceOldMarking q i))
        (deckV (finiteSpineToQuotient ρ q u hrho g) (quotientCylinderVertex q ρ u)) := by
  have he := eq_uLiftPath_of_isPath _ _ _ (isPath_mapPath (namedAttachingIntoUniversal q ρ u)
    (namedAttachingMarkingPath_spec q ρ u hrho g i).1)
  erw [(by
    calc
      _ = _ := mapPath_comp _ _ _
      _ = _ :=
        congrArg (fun f => mapPath f _)
          (by
            apply Hom.ext'
            · funext p
              exact (qAttachingCoverEnd_spec _ p).symm
            · funext e
              apply Subtype.ext
              exact Prod.ext
                (qAttachingCoverEnd_spec _ e.1.1).symm
                (qAttachingCoverEnd_spec _ e.1.2).symm
            · funext t
              apply Subtype.ext
              exact Prod.ext
                (qAttachingCoverEnd_spec _ t.1.1).symm
                (Prod.ext
                  (qAttachingCoverEnd_spec _ t.1.2.1).symm
                  (qAttachingCoverEnd_spec _ t.1.2.2).symm))
      _ = _ := (mapPath_comp _ _ _).symm
      _ = _ := congrArg _
        (namedAttachingMarkingPath_spec q ρ u hrho g i).2 : mapPath
      (univProj (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u))
      (mapPath (namedAttachingIntoUniversal q ρ u)
        (namedAttachingMarkingPath q ρ u hrho g i)) =
      mapPath (namedSurfaceIntoQuotient q ρ u) (gSig q (i.1.val, i.2)))] at he
  exact he

def namedAttachingMarkingChains :
    ((PresGroup (substPresF ρ (finiteSpineWordBlock q u)) × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      (OrdEdge (namedAttachingCover q ρ u) →₀ ℤ) :=
  Finsupp.linearCombination ℤ
    (fun x => pathChain (namedAttachingMarkingPath q ρ u hrho x.1 x.2))

theorem namedAttachingMarkingChains_image
    (c : (PresGroup (substPresF ρ (finiteSpineWordBlock q u)) × (Fin q × Bool)) →₀ ℤ) :
    chain1 (namedAttachingIntoUniversal q ρ u) (namedAttachingMarkingChains q ρ u hrho c) =
      quotientSurfaceMarkingChains q ρ u hrho c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single x n =>
      erw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul]
      apply congrArg _
      change Finsupp.mapDomain _
        _ = _
      erw [← pathChain_map]
      exact congrArg pathChain (namedAttachingMarkingPath_image q ρ u hrho x.1 x.2)

def namedAttachingNerveBoundary :
    ((PresGroup (substPresF ρ (finiteSpineWordBlock q u)) × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      Ch (namedAttachingCover q ρ u) :=
  ordNerveChain1.comp (namedAttachingMarkingChains q ρ u hrho)

theorem namedAttachingNerveBoundary_image
    (c : (PresGroup (substPresF ρ (finiteSpineWordBlock q u)) × (Fin q × Bool)) →₀ ℤ) :
    universalNerveChain1 (quotientSurfaceMarkingChains q ρ u hrho c) =
      cmap Subtype.val (namedAttachingNerveBoundary q ρ u hrho c) := by
  erw [← namedAttachingMarkingChains_image q ρ u hrho c]
  change _ =
    cmap Subtype.val (ordNerveChain1 _)
  erw [chain1_comp_apply, universalNerveChain1_uOrderHom, ordNerveChain1_chain1]

/-- The actual B2 coordinate equation supplies an actual attaching-cover two-chain
with the original marked boundary, and an old three-chain correcting its image. -/
theorem quotientCorrectedRelative_attaching_filling
    (β : NamedSpineRel q → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (finiteSpineWordBlock q u))))
    (hβ : ∀ z : SpinePresentationGen q,
      (∑ m, β m * foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0) :
    ∃ c : Ch (namedAttachingCover q ρ u),
      c ∈ Inc _ ∧ lengthProjection 3 c = c ∧
      Nerve.bdry c = namedAttachingNerveBoundary q ρ u hrho
        ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm (fun i => β (Sum.inr i))) ∧
      ∃ y ∈ IncOn (fun p => InQOld (uOrderEnd p)),
        lengthProjection 4 y = y ∧
        quotientCorrectedRelativeNerveChain q ρ u hrho β =
          cmap Subtype.val c + Nerve.bdry y := by
  apply qUniversal_old_cellular_relative_chain_from_attaching
    _ (namedBasePos_isConnected ρ q u) (gBase q)
    _
    (Iff.rfl.mp
        (Submodule.sub_mem _
            (chain2_mem_supportedUniversalFaces InQOld _
                (receivedSpineToQuotient_face_old q ρ u hrho) (receivedSpineFaceChain ρ (fun x => q) (fun x => u) PUnit.unit β))
            (quotientMarkingCorrections_old q ρ u hrho _)))
    _
    (show namedAttachingNerveBoundary q ρ u hrho ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm fun i => β (Sum.inr i)) ∈ Inc (namedAttachingCover q ρ u) from ordNerveChain1_mem_inc _)
  erw [quotientCorrectedRelativeChain_boundary q ρ u hrho β hβ,
    namedAttachingNerveBoundary_image]

end FiniteChains.Davis.Genus

end
section
/-!
The genuine surface cover under the lifted attaching locus of the named
quotient. Since its attaching map is `gHom ∘ chainMax`, the surface cover is
an actual pullback of the quotient's universal order cover. A unique lower
interval lift gives the sheet-preserving map from the subdivided attaching
locus. Its normalized finite-chain map commutes with the boundary and
preserves the required support on the polygon marking.

Written proof terms; not compiled under the current workflow. This constructs
the forward chain transfer, not an unproved inverse subdivision equivalence.
-/

noncomputable section
open scoped Classical

namespace FiniteChains.Comb

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

/-- The normalized one-chain map of a monotone map between different posets. -/
def normalizedChain1To (f : P → Q) (hf : Monotone f) :
    (StrictOrdEdge P →₀ ℤ) →ₗ[ℤ] (StrictOrdEdge Q →₀ ℤ) :=
  normalizeOrdChain1.comp ((chain1 (orderCxMap f hf)).comp (chain1 (strictOrderIncl P)))

end FiniteChains.Comb

namespace FiniteChains.Davis
open RACG Mirror Comb

variable {P X : Type u} [PartialOrder P] [DecidableEq P]
  [PartialOrder X] (g : P →o X)
  (a : Qpos (cmpRel P) X (nerveAtt g))
  (hc : IsConnected (orderCx (Qpos (cmpRel P) X (nerveAtt g))))

/-- The cover of the original cell poset retains actual universal-cover sheets. -/
abbrev AttachingSurfaceCover := PosetCoverPullback
  (uOrderEnd (P := Qpos (cmpRel P) X (nerveAtt g)) (a := a))
  (fun p : P => qNew (att := nerveAtt g) (g p))

abbrev attachingSurfaceProjection : AttachingSurfaceCover g a → P :=
  posetPullbackProjection _ _

include hc in
theorem attachingSurfaceProjection_isPosetCover :
    IsPosetCover (attachingSurfaceProjection g a) :=
  (uOrderEnd_isPosetCover hc).pullback _ (qNew_monotone.comp g.monotone)

theorem qAttachingCoverEnd_monotone :
    Monotone (qAttachingCoverEnd a) := fun p r hpr => qPositiveOldOrderIso.monotone
    (show (⟨uOrderEnd p.1, p.2⟩ : QPositiveOld) ≤ ⟨uOrderEnd r.1, r.2⟩ from
      uOrderEnd_monotone hpr)

theorem attachingSurface_lower_comparison (p : QLiftedAttaching a) :
    qNew (att := nerveAtt g) (nerveAtt g (qAttachingCoverEnd a p)) ≤ uOrderEnd p.1 := by
  erw [← Davis.qAttachingCoverEnd_spec a p]
  exact qNew_att_le_qOldIncl _

/-- Move to the actual lower base lift in the same universal-cover sheet. -/
def attachingSurfaceLowerLift (p : QLiftedAttaching a) :
    UOrder (Qpos (cmpRel P) X (nerveAtt g)) a :=
  (uOrderEnd_isPosetCover hc).lowerMapLift Subtype.val
    (fun p => qNew (att := nerveAtt g) (nerveAtt g (qAttachingCoverEnd a p)))
    (attachingSurface_lower_comparison g a) p

theorem attachingSurfaceLowerLift_spec (p : QLiftedAttaching a) :
    attachingSurfaceLowerLift g a hc p ≤ p.1 ∧
      uOrderEnd (attachingSurfaceLowerLift g a hc p) =
        qNew (att := nerveAtt g) (nerveAtt g (qAttachingCoverEnd a p)) :=
  (uOrderEnd_isPosetCover hc).lowerMapLift_spec _ _ _ p

theorem attachingSurfaceLowerLift_monotone :
    Monotone (attachingSurfaceLowerLift g a hc) :=
  (uOrderEnd_isPosetCover hc).lowerMapLift_monotone
    Subtype.val
    _
    (fun _ _ h => h)
    (qNew_monotone.comp ((nerveAtt g).monotone.comp (qAttachingCoverEnd_monotone g a)))
    (attachingSurface_lower_comparison g a)

/-- The actual lifted last-vertex map from the subdivided attaching locus. -/
def attachingToSurfaceCover (p : QLiftedAttaching a) : AttachingSurfaceCover g a :=
  ⟨(attachingSurfaceLowerLift g a hc p, chainMax (qAttachingCoverEnd a p)),
    (attachingSurfaceLowerLift_spec g a hc p).2⟩

theorem attachingToSurfaceCover_monotone :
    Monotone (attachingToSurfaceCover g a hc) := fun p r hpr => ⟨attachingSurfaceLowerLift_monotone g a hc hpr,
    chainMax_monotone (qAttachingCoverEnd_monotone g a hpr)⟩

@[simp] theorem attachingToSurfaceCover_projection (p : QLiftedAttaching a) :
    attachingSurfaceProjection g a (attachingToSurfaceCover g a hc p) =
      chainMax (qAttachingCoverEnd a p) := rfl

def attachingSurfaceChain1 : (StrictOrdEdge (QLiftedAttaching a) →₀ ℤ) →ₗ[ℤ]
    (StrictOrdEdge (AttachingSurfaceCover g a) →₀ ℤ) :=
  normalizedChain1To (attachingToSurfaceCover g a hc)
    (attachingToSurfaceCover_monotone g a hc)

/-- The barycentric pullback cover, before applying its last-vertex map. -/
abbrev AttachingSurfaceSubdivision := PosetCoverPullback
  (uOrderEnd (P := Qpos (cmpRel P) X (nerveAtt g)) (a := a))
  (fun σ : NeSpx (cmpRel P) => qNew (att := nerveAtt g) (nerveAtt g σ))

theorem surfaceSubdivision_upper_comparison (p : AttachingSurfaceSubdivision g a) :
    uOrderEnd p.1.1 ≤ qOldIncl (att := nerveAtt g) (posQCube p.1.2) := by
  erw [p.2]
  exact qNew_att_le_qOldIncl p.1.2

/-- The inverse cover comparison is an actual upper interval lift in the
same sheet, rather than a selected homotopy equivalence of presentations. -/
def surfaceSubdivisionUpperLift (p : AttachingSurfaceSubdivision g a) :
    UOrder (Qpos (cmpRel P) X (nerveAtt g)) a :=
  (uOrderEnd_isPosetCover hc).upperMapLift (fun p => p.1.1)
    (fun p => qOldIncl (att := nerveAtt g) (posQCube p.1.2))
    (surfaceSubdivision_upper_comparison g a) p

theorem surfaceSubdivisionUpperLift_spec (p : AttachingSurfaceSubdivision g a) :
    p.1.1 ≤ surfaceSubdivisionUpperLift g a hc p ∧
      uOrderEnd (surfaceSubdivisionUpperLift g a hc p) =
        qOldIncl (att := nerveAtt g) (posQCube p.1.2) :=
  (uOrderEnd_isPosetCover hc).upperMapLift_spec
    _
    _
    (surfaceSubdivision_upper_comparison g a) p

def surfaceSubdivisionToAttaching (p : AttachingSurfaceSubdivision g a) :
    QLiftedAttaching a :=
  ⟨surfaceSubdivisionUpperLift g a hc p, by
    erw [(surfaceSubdivisionUpperLift_spec g a hc p).2]
    exact ⟨trivial, rfl⟩⟩

theorem surfaceSubdivisionToAttaching_monotone :
    Monotone (surfaceSubdivisionToAttaching g a hc) :=
  by
    apply (uOrderEnd_isPosetCover hc).upperMapLift_monotone
      _
      _
      ?_ ?_ (surfaceSubdivision_upper_comparison g a)
    · exact fun _ _ h => h.1
    · intro p r hpr
      exact qOldIncl_monotone (⟨hpr.2, fun _ _ => rfl⟩)

@[simp] theorem surfaceSubdivisionToAttaching_endpoint (p : AttachingSurfaceSubdivision g a) :
    qAttachingCoverEnd a (surfaceSubdivisionToAttaching g a hc p) = p.1.2 := by
  apply (qPositiveOldOrderIso (att := nerveAtt g)).symm.injective
  apply Subtype.ext
  change qOldIncl 
      (posQCube _) =
    _
  erw [Davis.qAttachingCoverEnd_spec]
  exact (surfaceSubdivisionUpperLift_spec g a hc p).2

end FiniteChains.Davis

namespace FiniteChains.Davis.Genus
open RACG Mirror Comb PresModel BlockFamily

variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (q : ℕ) [NeZero q] (u : Fin q × Bool → FreeGroup α)

def namedSurfaceLabel : GenusVertex q →o namedBasePos ρ q u :=
  gHom (w := genusNonemptyW (namedPres ρ q u)
      (namedA (α := α) q) (namedB (α := α) q) q) (j₀ := Sum.inr PUnit.unit)
    (genus_hM (namedA (α := α) q) (namedB (α := α) q) q)
    (genus_hvlab (namedA (α := α) q) (namedB (α := α) q) q)
    (genus_helb (namedA (α := α) q) (namedB (α := α) q) q) (gc q)

@[simp] theorem namedAtt_eq_nerveAtt :
    namedAtt ρ q u = nerveAtt (namedSurfaceLabel ρ q u) := rfl

theorem namedQuotientPos_isConnected : IsConnected (orderCx (namedQuotientPos ρ q u)) := by
  letI : Nonempty _ := ⟨namedAtt ρ q u (gBase q)⟩
  exact qpos_isConnected_of_zpos (zpos_isConnected (namedBasePos_isConnected ρ q u))

abbrev NamedSurfaceCover :=
  AttachingSurfaceCover (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)

abbrev namedSurfaceProjection : NamedSurfaceCover ρ q u → GenusVertex q :=
  attachingSurfaceProjection (namedSurfaceLabel ρ q u) (namedQuotientBase ρ q u)

theorem namedSurfaceProjection_isPosetCover : IsPosetCover (namedSurfaceProjection ρ q u) :=
  attachingSurfaceProjection_isPosetCover _
    _ (namedQuotientPos_isConnected ρ q u)

end FiniteChains.Davis.Genus

end
end
section
/-! The received spine is mapped into the genuine pulled-back old-cover spine.

-/
namespace FiniteChains.Comb
variable {K Y Z : Complex2}

theorem Hom.comp_left_cancel_of_injective (f : Hom Y Z)
    (hv : Function.Injective f.onV) (he : Function.Injective f.onE)
    (hf : Function.Injective f.onF) (r s : Hom K Y)
    (h : f.comp r = f.comp s) : r = s := by
  apply Hom.ext'
  · funext a
    exact hv (congrArg (fun k  => k.onV a) h)
  · funext e
    exact he (congrArg (fun k  => k.onE e) h)
  · funext t
    exact hf (congrArg (fun k  => k.onF t) h)

theorem uOrderHomInv_projection_square {P : Type} [PartialOrder P] (a : P) :
    (orderCxMap uOrderEnd (uOrderEnd_monotone (P := P) (a := a))).comp uOrderHomInv =
      univProj (orderCx P) a := by
  apply Hom.ext'
  · funext x
    change uOrderEnd (uOrderHomInv.onV x) = endV x
    erw [uOrderHomInv_vertex]
    rfl
  · funext e
    exact uOrderHomInv_edge_projection e
  · funext t
    exact uOrderHomInv_face_projection t

theorem deckV_injective_in_group {X : Complex2} (a : X.V) (v : UV X a) :
    Function.Injective (fun g : Pi1 X a => deckV g v) := by
  intro g h he
  obtain ⟨d, _, hu⟩ := (isRegular_univProj (X := X) (x₀ := a)).simply_transitive
    v (deckV g v) (endV_deckV g v).symm
  exact (hu g rfl).trans (hu h he.symm).symm

end FiniteChains.Comb

namespace FiniteChains.Davis
open RACG Mirror Comb
variable {V : Type} [DecidableEq V] {A : CommRel V}
  {X : Type} [PartialOrder X] {att : NeSpx A →o X}

theorem qOldCover_projection_square (a : Qpos A X att)
    (hf : Monotone (qOldCoverEnd a)) :
    (orderCxMap (qOldIncl (att := att)) qOldIncl_monotone).comp
      (orderCxMap (qOldCoverEnd a) hf) =
      (orderCxMap uOrderEnd uOrderEnd_monotone).comp
        (orderCxMap (Subtype.val : QLiftedOld a → UOrder (Qpos A X att) a)
          (fun _ _ h => h)) := by
  apply Hom.ext'
  · funext p
    exact qOldCoverEnd_spec a p
  · funext e
    apply Subtype.ext
    exact Prod.ext (qOldCoverEnd_spec a e.1.1) (qOldCoverEnd_spec a e.1.2)
  · funext t
    apply Subtype.ext
    exact Prod.ext (qOldCoverEnd_spec a t.1.1)
      (Prod.ext (qOldCoverEnd_spec a t.1.2.1) (qOldCoverEnd_spec a t.1.2.2))

end FiniteChains.Davis

namespace FiniteChains.Davis.Genus
open RACG Mirror Comb PresModel BlockFamily Nerve
open scoped Classical
variable (q : ℕ) [NeZero q] {α Jr : Type}
  (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

abbrev namedOldCover := QLiftedOld (namedQuotientBase ρ q u)

def namedOldCoverProjection :
    namedOldCover q ρ u → QOld (cmpRel (GenusVertex q)) :=
  qOldCoverEnd (namedQuotientBase ρ q u)

theorem namedOldCoverProjection_isPosetCover : IsPosetCover (namedOldCoverProjection q ρ u) :=
  qOldCoverEnd_isPosetCover _ (namedBasePos_isConnected ρ q u)

variable {P : Type} [PartialOrder P] (f : P → QOld (cmpRel (GenusVertex q)))

/-- The fibre product over the surviving spine is precisely the old-cover
spine used by the proved chain-faithfulness theorem. -/
def spinePullbackOldCoverOrderIso :
    PosetCoverPullback f (genusSpineCellToOld q) ≃o OldCoveredSpine q f where
  toFun x := ⟨⟨(x.1.1, x.1.2.1), x.2⟩, x.1.2.2⟩
  invFun x := ⟨(x.1.1.1, ⟨x.1.1.2, x.2⟩), x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end FiniteChains.Davis.Genus

namespace FiniteChains.Davis.Genus
open RACG Mirror Comb PresModel BlockFamily Nerve
open scoped Classical
variable (q : ℕ) [NeZero q] {α Jr : Type}
  (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

def coveredSpineToStrictSpine :
    Hom (strictOrderCx (OldCoveredSpine q (namedOldCoverProjection q ρ u)))
      (strictOrderCx (GenusSpineCell q)) :=
  (strictPullbackProjection (namedOldCoverProjection q ρ u)
    (namedOldCoverProjection_isPosetCover q ρ u) (genusSpineCellToOld q)
    (genusSpineCellToOld_monotone q)).comp
      (strictOrderCxMap (spinePullbackOldCoverOrderIso q (namedOldCoverProjection q ρ u)).symm
        (spinePullbackOldCoverOrderIso q (namedOldCoverProjection q ρ u)).symm.strictMono)

end FiniteChains.Davis.Genus

end
section
/-! Exact group-ring coefficient recovery from the original lifted surface
markings in the actual quotient.  -/
noncomputable section
open scoped Classical

namespace FiniteChains.Comb.ReceivedTree
variable {G H I : Type} [Group G] [Group H]

def translateCellChain (g : G) (c : (G × I) →₀ ℤ) : (G × I) →₀ ℤ :=
  Finsupp.mapDomain (fun x : G × I => (g * x.1, x.2)) c

def multiplyCellChain (c : (G × I) →₀ ℤ) :
    MonoidAlgebra ℤ G →ₗ[ℤ] ((G × I) →₀ ℤ) :=
  (Finsupp.linearCombination ℤ (fun g => translateCellChain g c)).comp
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

theorem cellCoefficient_translate (g : G) (c : (G × I) →₀ ℤ) (i : I) :
    cellCoefficient i (translateCellChain g c) =
      MonoidAlgebra.single g 1 * cellCoefficient i c := by
  induction c using Finsupp.induction_linear with
  | zero => aesop
  | add c d hc hd =>
      simp  [translateCellChain, Finsupp.mapDomain_add] at hc hd ⊢
      aesop
  | single x n =>
      simp [translateCellChain, cellCoefficient]

theorem cellCoefficient_multiply (w : MonoidAlgebra ℤ G)
    (c : (G × I) →₀ ℤ) (i : I) :
    cellCoefficient i (multiplyCellChain c w) = w * cellCoefficient i c := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add w z hw hz => simp  [hw, hz, add_mul]
  | single g n =>
      erw [Finsupp.linearCombination_single]
      erw [map_smul, cellCoefficient_translate]
      erw [← smul_mul_assoc]
      simp

theorem cellCoefficient_map_group (f : G →* H) (c : (G × I) →₀ ℤ) (i : I) :
    cellCoefficient i (Finsupp.mapDomain (fun x : G × I => (f x.1, x.2)) c) =
      MonoidAlgebra.mapDomainRingHom ℤ f (cellCoefficient i c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp  [Finsupp.mapDomain_add, map_add, hc, hd]
  | single x n =>
      erw [Finsupp.mapDomain_single, cellCoefficient_single, cellCoefficient_single]
      aesop

end FiniteChains.Comb.ReceivedTree

namespace FiniteChains.Davis.Genus
open RACG Mirror Comb PresModel BlockFamily
variable (q : ℕ) [NeZero q] {α Jr : Type}
  (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

theorem namedSurfaceIntoQuotient_onV_injective :
    Function.Injective (namedSurfaceIntoQuotient q ρ u).onV := fun σ τ h => Subtype.ext (congrArg (fun c  => c.1.spx) (Sum.inl.inj h))

theorem namedSurfaceIntoQuotient_onE_injective :
    Function.Injective (namedSurfaceIntoQuotient q ρ u).onE := by
  intro e f h
  apply Subtype.ext
  exact Prod.ext
    (namedSurfaceIntoQuotient_onV_injective q ρ u (congrArg (fun e => e.1.1) h))
    (namedSurfaceIntoQuotient_onV_injective q ρ u (congrArg (fun e => e.1.2) h))

def quotientMarkingFirstEdge (i : Fin q × Bool) : (orderCx (namedQuotientPos ρ q u)).E :=
  (namedSurfaceIntoQuotient q ρ u).onE (markingFirstEdge q i)

def quotientMarkingTail (i : Fin q × Bool) : List ((orderCx (namedQuotientPos ρ q u)).E × Bool) :=
  mapPath (namedSurfaceIntoQuotient q ρ u) (markingTail q i)

theorem quotientSurfaceMarking_first_edge (i : Fin q × Bool) :
    mapPath (oldIntoNamedQuotient q ρ u) (surfaceOldMarking q i) =
      (quotientMarkingFirstEdge q ρ u i, true) :: quotientMarkingTail q ρ u i := (mapPath_comp _ _ _).trans (congrArg _ (gSig_first_edge q i))

def allQuotientMarkingVertex
    (g : Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)) :=
  deckV g (quotientCylinderVertex q ρ u)

theorem allQuotientMarkingVertex_end (g) :
    endV (allQuotientMarkingVertex q ρ u g) =
      (oldIntoNamedQuotient q ρ u).onV (spineOldBase q) := by
  erw [endV_deckV, quotientCylinderVertex_end]

theorem quotientSurfaceMarking_isPath (i : Fin q × Bool) :
    IsPath (orderCx (namedQuotientPos ρ q u)).src (orderCx (namedQuotientPos ρ q u)).tgt
      ((quotientMarkingFirstEdge q ρ u i, true) :: quotientMarkingTail q ρ u i)
      ((oldIntoNamedQuotient q ρ u).onV (spineOldBase q))
      ((oldIntoNamedQuotient q ρ u).onV (spineOldBase q)) := by
  erw [← quotientSurfaceMarking_first_edge]
  exact isPath_mapPath _ (surfaceOldMarking_isPath q i)

def allQuotientSurfaceMarkingChains :
    ((Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u) × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      ((uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).E →₀ ℤ) :=
  liftedMarkingChainMap (quotientMarkingFirstEdge q ρ u) (quotientMarkingTail q ρ u)
    (allQuotientMarkingVertex q ρ u)

/-- Every individual sheet coefficient is retained by the actual geometric
marking chains. -/
theorem allQuotientSurfaceMarkingChains_injective :
    Function.Injective (allQuotientSurfaceMarkingChains q ρ u) := liftedMarkingChainMap_injective _ _ _ (quotientSurfaceMarking_isPath q ρ u)
    _ (allQuotientMarkingVertex_end q ρ u) ((namedSurfaceIntoQuotient_onE_injective q ρ u).comp (markingFirstEdge_injective q))
    (deckV_injective_in_group _ _)
    fun i j c hc => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      intro h
      exact markingTail_avoids_firstEdge q i j d hd
        (namedSurfaceIntoQuotient_onE_injective q ρ u h)

theorem quotientSurfaceMarkingChains_factor
    (c : (PresGroup (substPresF ρ (finiteSpineWordBlock q u)) × (Fin q × Bool)) →₀ ℤ) :
    quotientSurfaceMarkingChains q ρ u hrho c =
      allQuotientSurfaceMarkingChains q ρ u
        (Finsupp.mapDomain (fun x => (finiteSpineToQuotient ρ q u hrho x.1, x.2)) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp  [Finsupp.mapDomain_add, hc, hd]
  | single x n =>
      simp [quotientSurfaceMarkingChains, allQuotientSurfaceMarkingChains, liftedMarkingChainMap, quotientSurfaceMarking_first_edge, allQuotientMarkingVertex, uCover]

theorem allQuotientSurfaceMarkingChains_translate
    (g : Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)) (c) :
    allQuotientSurfaceMarkingChains q ρ u (ReceivedTree.translateCellChain g c) =
      chain1 ((univDeck (orderCx (namedQuotientPos ρ q u))
        (namedQuotientBase ρ q u)).cellHom g) (allQuotientSurfaceMarkingChains q ρ u c) := by
  induction c using Finsupp.induction_linear with
  | zero => rfl
  | add c d hc hd =>
      simp  [ReceivedTree.translateCellChain, Finsupp.mapDomain_add] at hc hd ⊢
      grind
  | single x n =>
      erw [ReceivedTree.translateCellChain, Finsupp.mapDomain_single]
      erw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul]
      apply congrArg _
      have hp := quotientSurfaceMarking_isPath q ρ u x.2
      erw [← allQuotientMarkingVertex_end q ρ u x.1] at hp
      erw [univDeck_pathChain _ _ _ hp]
      simp  [allQuotientMarkingVertex, deckV_mul]

theorem allQuotientSurfaceMarkingChains_multiply
    (w : MonoidAlgebra ℤ (Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u))) (c) :
    allQuotientSurfaceMarkingChains q ρ u (ReceivedTree.multiplyCellChain c w) =
      Finsupp.linearCombination ℤ (fun g =>
        chain1 ((univDeck (orderCx (namedQuotientPos ρ q u))
          (namedQuotientBase ρ q u)).cellHom g) (allQuotientSurfaceMarkingChains q ρ u c)) w.coeff := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add w z hw hz => simp_all
  | single g n =>
      simp only [ReceivedTree.multiplyCellChain, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, MonoidAlgebra.coeffLinearEquiv_apply,
        MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]
      erw [map_smul,
        allQuotientSurfaceMarkingChains_translate]

end FiniteChains.Davis.Genus

end
end
section
/-! The received spine on every sheet of the actual quotient group.
The change of coefficient group is a cellular map, and old-cover
three-boundaries are reflected before restricting coefficients again.
 -/

noncomputable section
open scoped Classical

namespace FiniteChains.Comb.ReceivedTree
variable {K : Complex2.{u}} (T : SpanningTree K)
  {G H : Type u} [Group G] [Group H]
  (φ : PresGroup (SpanningTree.treeRel T) →* G) (η : G →* H)

/-- Changing the sheet group commutes with every lifted attaching path. -/
theorem liftPath_map_group (p : List (K.E × Bool)) (g : G) :
    (liftPath T φ p g).map (fun eb => ((η eb.1.1, eb.1.2), eb.2)) =
      liftPath T (η.comp φ) p (η g) := by
  induction p generalizing g with
  | nil => rfl
  | cons e p ih =>
      have he : ((η (liftGerm T φ g e).1.1, (liftGerm T φ g e).1.2),
          (liftGerm T φ g e).2) = liftGerm T (η.comp φ) (η g) e := by
        obtain ⟨e, b⟩ := e
        cases b <;> simp [liftGerm, germValue]
      aesop

/-- An actual cellular map, retaining the original cell in each dimension. -/
def changeGroup : Hom (cover T φ) (cover T (η.comp φ)) where
  onV x := (η x.1, x.2)
  onE x := (η x.1, x.2)
  onF x := (η x.1, x.2)
  src_onE _ := rfl
  tgt_onE x := by
    change (_, _) =
      (η (x.1 * _), _)
    aesop
  base_onF _ := rfl
  att_onF x := (liftPath_map_group T φ η (K.att x.2) x.1).symm

end FiniteChains.Comb.ReceivedTree

namespace FiniteChains.Davis.Genus
open RACG Mirror Comb PresModel BlockFamily Nerve
variable (q : ℕ) [NeZero q] {α Jr : Type}
  (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

def allQuotientSpineReceiver : PresGroup (spinePresentation q) →*
    Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u) :=
  (finiteSpineToQuotient ρ q u hrho).comp
    (receivedSpineWordReceiver ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit)

abbrev allQuotientReceivedSpineCover : Complex2 :=
  ReceivedTree.cover (markedSpineTree q) (allQuotientSpineReceiver q ρ u hrho)

def allQuotientReceivedSpineProjection :
    Hom (allQuotientReceivedSpineCover q ρ u hrho) (markedSpineCx q) :=
  ReceivedTree.projection (markedSpineTree q) (allQuotientSpineReceiver q ρ u hrho)

def receivedSpineChangeToAllQuotient :
    Hom (singleReceivedSpineCover q ρ u) (allQuotientReceivedSpineCover q ρ u hrho) :=
  ReceivedTree.changeGroup (markedSpineTree q)
    (receivedSpineWordReceiver ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit)
    (finiteSpineToQuotient ρ q u hrho)

def allQuotientSpineOldRootReceiver :
    Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u) →*
      Pi1 (orderCx (namedQuotientPos ρ q u))
        ((markedSpineToNamedQuotient q ρ u).onV (markedSpineTree q).root) :=
  pi1Conj (isPath_revPath (spineQuotientCylinderPath_isPath q ρ u))

def allQuotientReceivedSpineToQuotientOldRoot :
    Hom (allQuotientReceivedSpineCover q ρ u hrho)
      (uCover (orderCx (namedQuotientPos ρ q u))
        ((markedSpineToNamedQuotient q ρ u).onV (markedSpineTree q).root)) :=
  ReceivedTree.comparison (markedSpineTree q) (markedSpineToNamedQuotient q ρ u)
    (allQuotientSpineReceiver q ρ u hrho) (allQuotientSpineOldRootReceiver q ρ u)
    (finiteSpineOldRootReceiver_compatible q ρ u hrho)

def allQuotientReceivedSpineToQuotient :
    Hom (allQuotientReceivedSpineCover q ρ u hrho)
      (uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)) :=
  (uCoverPathTransport (spineQuotientCylinderPath_isPath q ρ u)).comp
    (allQuotientReceivedSpineToQuotientOldRoot q ρ u hrho)

theorem allQuotientReceivedSpineToQuotient_projects :
    (univProj (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).comp
      (allQuotientReceivedSpineToQuotient q ρ u hrho) =
      (markedSpineToNamedQuotient q ρ u).comp
        (allQuotientReceivedSpineProjection q ρ u hrho) := by
  apply Hom.ext'
  · funext x
    change endV _ = _
    erw [endV_pathTransportV, ReceivedTree.receiverVertex_end]
    rfl
  all_goals rfl

theorem allQuotientReceivedSpineToQuotient_chain2_changeGroup
    (c : (singleReceivedSpineCover q ρ u).F →₀ ℤ) :
    chain2 (allQuotientReceivedSpineToQuotient q ρ u hrho)
      (Finsupp.mapDomain (fun x =>
        (finiteSpineToQuotient ρ q u hrho x.1, x.2)) c) =
      chain2 (receivedSpineToQuotient q ρ u hrho) c := by
  change chain2 _
    (chain2 (receivedSpineChangeToAllQuotient q ρ u hrho) c) = _
  erw [← chain2_comp_apply, (by
    rfl : (allQuotientReceivedSpineToQuotient q ρ u hrho).comp
      (receivedSpineChangeToAllQuotient q ρ u hrho) =
      receivedSpineToQuotient q ρ u hrho)]

theorem allQuotientReceivedSpineToQuotient_deckV
    (g h : Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u))
    (a : (markedSpineCx q).V) :
    (allQuotientReceivedSpineToQuotient q ρ u hrho).onV (g * h, a) =
      deckV g ((allQuotientReceivedSpineToQuotient q ρ u hrho).onV (h, a)) := by
  change (uCoverPathTransport _).onV
    (ReceivedTree.receiverVertex _ _
      _ (g * h) a) = _
  erw [(by
    simp  [ReceivedTree.receiverVertex, deckV_mul] : ReceivedTree.receiverVertex _
      _ _ _ a =
      deckV (allQuotientSpineOldRootReceiver q ρ u g)
        (ReceivedTree.receiverVertex _
          _ (allQuotientSpineOldRootReceiver q ρ u) h a)), uCoverPathTransport_deckV]
  erw [pi1Conj_cancel_reverse]
  rfl

theorem allQuotientReceivedSpineToQuotient_deckF
    (g h : Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u))
    (f : (markedSpineCx q).F) :
    (allQuotientReceivedSpineToQuotient q ρ u hrho).onF (g * h, f) =
      deckF g ((allQuotientReceivedSpineToQuotient q ρ u hrho).onF (h, f)) := by
  apply Subtype.ext
  exact Prod.ext (allQuotientReceivedSpineToQuotient_deckV q ρ u hrho g h _) rfl

def allQuotientReceivedSpineOrderMap :
    Hom (allQuotientReceivedSpineCover q ρ u hrho)
      (orderCx (UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u))) :=
  uOrderHomInv.comp (allQuotientReceivedSpineToQuotient q ρ u hrho)

theorem allQuotientReceivedSpineOrderMap_old (a : (allQuotientReceivedSpineCover q ρ u hrho).V) :
    InQOld (uOrderEnd ((allQuotientReceivedSpineOrderMap q ρ u hrho).onV a)) := by
  change InQOld (endV (uOrderHomInv.onV ((allQuotientReceivedSpineToQuotient q ρ u hrho).onV a)))
  erw [uOrderHomInv_vertex]
  have h := congrArg
    (fun k  => k.onV a)
    (allQuotientReceivedSpineToQuotient_projects q ρ u hrho)
  change endV _ =
    _ at h
  erw [h]
  trivial

def allQuotientReceivedSpineToOldCover :
    Hom (allQuotientReceivedSpineCover q ρ u hrho) (orderCx (namedOldCover q ρ u)) :=
  orderCxRestrict (allQuotientReceivedSpineOrderMap q ρ u hrho)
    (fun p => InQOld (uOrderEnd p)) (allQuotientReceivedSpineOrderMap_old q ρ u hrho)

def allQuotientReceivedSpineToStrictSpine :
    Hom (allQuotientReceivedSpineCover q ρ u hrho) (strictOrderCx (GenusSpineCell q)) :=
  (componentIncl (genusSpineCx q) (spineBase q)).comp
    (allQuotientReceivedSpineProjection q ρ u hrho)

def allQuotientReceivedSpineToPullback :
    Hom (allQuotientReceivedSpineCover q ρ u hrho)
      (strictOrderCx (PosetCoverPullback (namedOldCoverProjection q ρ u) (genusSpineCellToOld q))) :=
  strictOrderPullbackHom (namedOldCoverProjection q ρ u)
    (namedOldCoverProjection_isPosetCover q ρ u) (genusSpineCellToOld q)
    (genusSpineCellToOld_monotone q) (allQuotientReceivedSpineToOldCover q ρ u hrho)
    (allQuotientReceivedSpineToStrictSpine q ρ u hrho) (by
      let j := orderCxMap (qOldIncl (att := namedAtt ρ q u)) qOldIncl_monotone
      apply Hom.comp_left_cancel_of_injective j (fun _ _ h => Sum.inl.inj h) (by
        intro e f h
        apply Subtype.ext
        exact Prod.ext (Sum.inl.inj (congrArg (fun t  => t.1.1) h))
          (Sum.inl.inj (congrArg (fun t  => t.1.2) h))) (by
        intro e f h
        apply Subtype.ext
        exact Prod.ext (Sum.inl.inj (congrArg (fun t  => t.1.1) h))
          (Prod.ext (Sum.inl.inj (congrArg (fun t  => t.1.2.1) h))
            (Sum.inl.inj (congrArg (fun t  => t.1.2.2) h))))
      calc
        _ = (orderCxMap uOrderEnd uOrderEnd_monotone).comp
            ((orderCxMap Subtype.val (fun _ _ h => h)).comp
              (allQuotientReceivedSpineToOldCover q ρ u hrho)) := by
          change (j.comp (orderCxMap _
            (namedOldCoverProjection_isPosetCover q ρ u).mono)).comp _ = _
          erw [qOldCover_projection_square]
          rfl
        _ = _ := by
          rfl
        _ = _ := by
          change ((orderCxMap uOrderEnd uOrderEnd_monotone).comp uOrderHomInv).comp _ = _
          erw [uOrderHomInv_projection_square]
        _ = _ := allQuotientReceivedSpineToQuotient_projects q ρ u hrho)

def allQuotientReceivedSpineToCoveredSpine :
    Hom (allQuotientReceivedSpineCover q ρ u hrho)
      (strictOrderCx (OldCoveredSpine q (namedOldCoverProjection q ρ u))) :=
  (strictOrderCxMap (spinePullbackOldCoverOrderIso q (namedOldCoverProjection q ρ u))
    (spinePullbackOldCoverOrderIso q (namedOldCoverProjection q ρ u)).strictMono).comp
      (allQuotientReceivedSpineToPullback q ρ u hrho)

theorem allQuotientReceivedSpineToCoveredSpine_vertex_old (a : (allQuotientReceivedSpineCover q ρ u hrho).V) :
    (oldCoveredSpineToOld q (namedOldCoverProjection q ρ u)
      ((allQuotientReceivedSpineToCoveredSpine q ρ u hrho).onV a)).1 =
      (allQuotientReceivedSpineToQuotient q ρ u hrho).onV a := uOrderHomInv_vertex _

/-- Faithfulness of the group receiver preserves the individual sheets over
every spine vertex, including vertices away from the chosen root. -/
theorem allQuotientReceivedSpineToQuotient_sheet_injective (a : (markedSpineCx q).V) :
    Function.Injective (fun g : Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u) =>
      (allQuotientReceivedSpineToQuotient q ρ u hrho).onV (g, a)) := by
  intro g h hgh
  apply deckV_injective_in_group 
    _
    ((allQuotientReceivedSpineToQuotient q ρ u hrho).onV (1, a))
  have hg := allQuotientReceivedSpineToQuotient_deckV q ρ u hrho g 1 a
  have hh := allQuotientReceivedSpineToQuotient_deckV q ρ u hrho h 1 a
  grind

/-- A received spine cycle which bounds in the actual old cover is zero
already in the original group-indexed face chain. No abstract identification
of covered chains or extra injectivity hypothesis is used. -/
theorem allQuotientReceivedSpine_cycle_zero_of_old_boundary
    (c : (allQuotientReceivedSpineCover q ρ u hrho).F →₀ ℤ)
    (hc : Comb.bdry2 (allQuotientReceivedSpineCover q ρ u hrho) c = 0)
    (hbound : ∃ y ∈ Inc (namedOldCover q ρ u), Nerve.bdry y =
      cmap (oldCoveredSpineToOld q (namedOldCoverProjection q ρ u))
        (ordNerveChain2 (ordStrictInclusion2
          (chain2 (allQuotientReceivedSpineToCoveredSpine q ρ u hrho) c)))) : c = 0 := by
  have hz  := by
    apply genus_old_cover_spine_chain_zero_of_boundary q _
      (namedOldCoverProjection_isPosetCover q ρ u) _ _ hbound
    erw [bdry2_chain2, hc, map_zero]
  apply (Finsupp.mapDomain_injective (by
      rintro ⟨g, t⟩ ⟨h, s⟩ he
      have hts : t = s := Subtype.ext (congrArg (coveredSpineToStrictSpine q ρ u).onF he)
      subst s
      have hv' := congrArg (fun a =>
        (oldCoveredSpineToOld q _ a).1) (by
        erw [← (allQuotientReceivedSpineToCoveredSpine q ρ u hrho).base_onF,
          ← (allQuotientReceivedSpineToCoveredSpine q ρ u hrho).base_onF, he] : (allQuotientReceivedSpineToCoveredSpine q ρ u hrho).onV
          ((allQuotientReceivedSpineCover q ρ u hrho).base (g, t)) =
          (allQuotientReceivedSpineToCoveredSpine q ρ u hrho).onV
            ((allQuotientReceivedSpineCover q ρ u hrho).base (h, t)))
      erw [allQuotientReceivedSpineToCoveredSpine_vertex_old, allQuotientReceivedSpineToCoveredSpine_vertex_old] at hv'
      have hg  := allQuotientReceivedSpineToQuotient_sheet_injective q ρ u hrho
        _ hv'
      grind) : Function.Injective (chain2 (allQuotientReceivedSpineToCoveredSpine q ρ u hrho)))
  simp_all

/-- This is the precise reflection needed after the old/star relative
filling: a three-boundary supported on actual old cells forces the original
received two-cycle, with its individual sheet coefficients, to vanish. -/
theorem allQuotientReceivedSpine_cycle_zero_of_quotient_old_boundary
    (c : (allQuotientReceivedSpineCover q ρ u hrho).F →₀ ℤ)
    (hc : Comb.bdry2 (allQuotientReceivedSpineCover q ρ u hrho) c = 0)
    (hbound : ∃ y ∈ IncOn (fun p : UOrder (namedQuotientPos ρ q u)
        (namedQuotientBase ρ q u) => InQOld (uOrderEnd p)),
      Nerve.bdry y = universalNerveChain2 (chain2 (allQuotientReceivedSpineToQuotient q ρ u hrho) c)) :
    c = 0 := by
  obtain ⟨y, hy, hdy⟩ := hbound
  obtain ⟨b, hb, hby⟩ := exists_preimage_of_mem_incOn
    _ hy
  apply allQuotientReceivedSpine_cycle_zero_of_old_boundary q ρ u hrho c hc
  refine ⟨b, hb, ?_⟩
  apply cmap_val_injective _ (⟨(allQuotientReceivedSpineOrderMap q ρ u hrho).onV (1, (markedSpineTree q).root),
      allQuotientReceivedSpineOrderMap_old q ρ u hrho _⟩)
  erw [cmap_bdry, hby, hdy]
  exact (by
    change cmap Subtype.val
      (cmap (oldCoveredSpineToOld q (namedOldCoverProjection q ρ u))
        (ordNerveChain2 (chain2 (strictOrderIncl _)
          _))) =
      ordNerveChain2 (chain2 uOrderHomInv
        (chain2 (allQuotientReceivedSpineToQuotient q ρ u hrho) c))
    erw [← ordNerveChain2_chain2 _ (oldCoveredSpineToOld_monotone q
      _)]
    erw [← ordNerveChain2_chain2
      Subtype.val
      (fun _ _ h => h)]
    apply congrArg ordNerveChain2
    have hfirst := congrArg (fun k => chain2 k c)
      (by
        rfl : (orderCxMap (oldCoveredSpineToOld q (namedOldCoverProjection q ρ u))
        (oldCoveredSpineToOld_monotone q (namedOldCoverProjection q ρ u))).comp
        ((strictOrderIncl _).comp (allQuotientReceivedSpineToCoveredSpine q ρ u hrho)) =
        allQuotientReceivedSpineToOldCover q ρ u hrho)
    simp only [chain2_comp_apply] at hfirst
    erw [hfirst]
    have hrestrict := congrArg (fun k => chain2 k c)
      (orderCxRestrict_projects _
        (fun p => InQOld _) (allQuotientReceivedSpineOrderMap_old q ρ u hrho))
    simp only [allQuotientReceivedSpineOrderMap, chain2_comp_apply] at hrestrict
    exact hrestrict : cmap (Subtype.val : namedOldCover q ρ u →
      UOrder (namedQuotientPos ρ q u) (namedQuotientBase ρ q u))
      (cmap (oldCoveredSpineToOld q (namedOldCoverProjection q ρ u))
        (ordNerveChain2 (ordStrictInclusion2
          (chain2 (allQuotientReceivedSpineToCoveredSpine q ρ u hrho) c)))) =
      universalNerveChain2 (chain2 (allQuotientReceivedSpineToQuotient q ρ u hrho) c)).symm

end FiniteChains.Davis.Genus

end
end
namespace FiniteChains.Comb
open scoped Classical
/-! Exact first-edge coefficients after a monotone map and order-chain
normalization. Degenerate tail edges are allowed. Written, unverified proofs. -/
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

def normalizedWeakChain1To (f : P → Q) (hf : Monotone f) :
    (OrdEdge P →₀ ℤ) →ₗ[ℤ] (StrictOrdEdge Q →₀ ℤ) :=
  normalizeOrdChain1.comp (chain1 (orderCxMap f hf))

theorem normalizeOrdEdge_apply_zero_of_endpoints_ne
    (d : OrdEdge Q) (e : StrictOrdEdge Q) (h : d.1 ≠ e.1) :
    normalizeOrdEdge d e = 0 := by
  grind [normalizeOrdEdge]

theorem normalizedWeakChain1To_single (f : P → Q) (hf : Monotone f)
    (d : OrdEdge P) (n : ℤ) :
    normalizedWeakChain1To f hf (Finsupp.single d n) =
      n • normalizeOrdEdge ((orderCxMap f hf).onE d) := by
  change normalizeOrdChain1 (Finsupp.mapDomain _
    _) = _
  simp

theorem normalizedWeakChain1To_path_apply_zero
    (f : P → Q) (hf : Monotone f) (p : List (OrdEdge P × Bool))
    (e : StrictOrdEdge Q)
    (hp : ∀ a ∈ p, (f a.1.1.1, f a.1.1.2) ≠ e.1) :
    normalizedWeakChain1To f hf (pathChain p) e = 0 := by
  induction p with
  | nil => simp
  | cons a p ih =>
      have hs : normalizedWeakChain1To f hf (Finsupp.single a.1 1) e = 0 := by
        erw [normalizedWeakChain1To_single, one_smul]
        exact normalizeOrdEdge_apply_zero_of_endpoints_ne _ e (hp a (List.mem_cons_self ..))
      erw [pathChain_cons]
      cases a.2 <;> simp_all

theorem normalizedWeakChain1To_positive_first_coefficient
    (f : P → Q) (hf : Monotone f) (d : OrdEdge P)
    (p : List (OrdEdge P × Bool)) (e₀ e : StrictOrdEdge Q)
    (hfirst : e₀.1 = (f d.1.1, f d.1.2))
    (htail : ∀ a ∈ p, (f a.1.1.1, f a.1.1.2) ≠ e.1) :
    normalizedWeakChain1To f hf (pathChain ((d, true) :: p)) e =
      if e₀ = e then 1 else 0 := by
  erw [pathChain_cons]
  simp  [normalizedWeakChain1To_single, (by
    unfold normalizeOrdEdge
    erw [dif_neg (by
    grind : f d.1.1 ≠ f d.1.2)]
    congr 1
    exact Subtype.ext hfirst.symm : normalizeOrdEdge ((orderCxMap f hf).onE d) = Finsupp.single e₀ 1),
    normalizedWeakChain1To_path_apply_zero f hf p e htail, Finsupp.single_apply]

theorem normalizedWeakChain1To_normalize (f : P → Q) (hf : Monotone f)
    (c : OrdEdge P →₀ ℤ) :
    normalizedWeakChain1To f hf c =
      normalizedChain1To f hf (normalizeOrdChain1 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => grind
  | single e n =>
      rw [normalizedWeakChain1To_single, normalizeOrdChain1_single, map_smul]
      congr 1
      obtain ⟨⟨a, b⟩, hab⟩ := e
      by_cases he : a = b
      · grind [normalizeOrdEdge, orderCxMap]
      · have hn : normalizeOrdEdge ⟨(a, b), hab⟩ =
            Finsupp.single ⟨(a, b), (lt_of_le_of_ne hab he)⟩ 1 := by
          simp_all [normalizeOrdEdge]
        change _ =
          normalizeOrdChain1 (Finsupp.mapDomain _
            (Finsupp.mapDomain _
              _))
        aesop

theorem normalizeOrdChain1_strict_map (f : P → Q) (hf : StrictMono f)
    (c : OrdEdge P →₀ ℤ) :
    normalizeOrdChain1 (chain1 (orderCxMap f hf.monotone) c) =
      chain1 (strictOrderCxMap f hf) (normalizeOrdChain1 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single e n =>
      obtain ⟨⟨a, b⟩, hab⟩ := e
      by_cases he : a = b
      · simp_all [chain1, normalizeOrdChain1, normalizeOrdEdge, orderCxMap]
      · simp [chain1, normalizeOrdChain1, normalizeOrdEdge, orderCxMap,
          strictOrderCxMap, he, (hf (lt_of_le_of_ne hab he)).ne]

end FiniteChains.Comb
