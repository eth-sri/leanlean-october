module

public import RequestProject.CellularCarriers
public import RequestProject.Horns

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open scoped Classical

namespace FiniteChains.Comb

section

open TopologicalSingular SingularSubdivision

def orderSmallSingularApproximation1 {P : Type} [PartialOrder P] :
    smallChains (orderNerveRealizationOpenStar P) 1 →ₗ[ℤ] Chain (orderNerveRealization P) 1 :=
  orderCellSingularChain1.comp orderSmallCellularApproximation1

def orderSmallSingularApproximation2 {P : Type} [PartialOrder P] :
    smallChains (orderNerveRealizationOpenStar P) 2 →ₗ[ℤ] Chain (orderNerveRealization P) 2 :=
  orderCellSingularChain2.comp orderSmallCellularApproximation2

theorem orderSmallSingularApproximation1_boundary {P : Type} [PartialOrder P]
    c :
    boundary 0 (orderSmallSingularApproximation1 c) =
      orderSmallSingularApproximation0 (smallBoundary (orderNerveRealizationOpenStar P) 0 c) := by
  erw [orderCellSingularChain1_boundary, orderSmallCellularApproximation1_boundary,
    orderSmallSingularApproximation0_realization]

theorem orderSmallSingularApproximation2_boundary {P : Type} [PartialOrder P]
    c :
    boundary 1 (orderSmallSingularApproximation2 c) =
      orderSmallSingularApproximation1 (smallBoundary (orderNerveRealizationOpenStar P) 1 c) := by
  erw [orderCellSingularChain2_boundary, orderSmallCellularApproximation2_boundary]
  rfl

theorem orderSmallSingularApproximation1_carrier {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 1) :
    orderSmallSingularApproximation1 (orderSmallSingle σ 1) ∈
      orderSingularCarrierChains σ.val 1 := orderCellSingularDecode1_supported _ (orderSmallToNerve1_single_carrier σ)

theorem orderSmallSingularApproximation2_carrier {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 2) :
    orderSmallSingularApproximation2 (orderSmallSingle σ 1) ∈
      orderSingularCarrierChains σ.val 2 := orderCellSingularDecode2_supported _ (orderSmallToNerve2_single_carrier σ)

/-- A carried linear map sends every simplex boundary into the parent carrier. -/
theorem orderSmallBoundary_map_carrier {P : Type} [PartialOrder P] {n k : ℕ}
    (H : smallChains (orderNerveRealizationOpenStar P) n →ₗ[ℤ] Chain (orderNerveRealization P) k)
    (hH : ∀ τ : OrderSmallSimplex P n,
      H (orderSmallSingle τ 1) ∈ orderSingularCarrierChains τ.val k)
    σ :
    H (smallBoundary (orderNerveRealizationOpenStar P) n (orderSmallSingle σ 1)) ∈
      orderSingularCarrierChains σ.val k := by
  rw [orderSmallSingle_boundary, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  apply Submodule.smul_mem
  exact orderSingularCarrierChains_face σ.val i k (hH (orderSmallSimplexFace i σ))

variable {P : Type} [PartialOrder P]

/-- Carried homotopy data, with the identity on boundaries needed for extension. -/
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

theorem orderSmallHomotopyStage_fill {n : ℕ} (s : OrderSmallHomotopyStage P n)
    σ :
    ∃ b : Chain (orderNerveRealization P) (n + 2),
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

def orderSmallHomotopyStageNextMap {n : ℕ} s :=
  (Finsupp.linearCombination ℤ fun σ => (orderSmallHomotopyStage_fill s σ).choose).comp
    (orderSmallChainEquiv P (n + 1)).toLinearMap

theorem orderSmallHomotopyStageNextMap_single {n : ℕ} (s : OrderSmallHomotopyStage P n)
    σ :
    orderSmallHomotopyStageNextMap s (orderSmallSingle σ 1) =
      (orderSmallHomotopyStage_fill s σ).choose := by
  have he := (orderSmallChainEquiv P (n + 1)).apply_symm_apply (Finsupp.single σ 1)
  rw [orderSmallChainEquiv_symm_single] at he
  change (Finsupp.linearCombination ℤ fun τ : OrderSmallSimplex P (n + 1) =>
    (orderSmallHomotopyStage_fill s τ).choose)
      ((orderSmallChainEquiv P (n + 1)) (orderSmallSingle σ 1)) = _
  simp_all

theorem orderSmallHomotopyStageNextMap_boundary {n : ℕ} s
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
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, orderSmallHomotopyStageNextMap_single]
    exact (orderSmallHomotopyStage_fill s σ).choose_spec.2
  exact DFunLike.congr_fun he c

def orderSmallHomotopyStageNext {n : ℕ} (s : OrderSmallHomotopyStage P n) :
    OrderSmallHomotopyStage P (n + 1) where
  map := orderSmallHomotopyStageNextMap s
  carrier σ := by
    grind [orderSmallHomotopyStageNextMap_single]
  on_boundary c := by
    rw [orderSmallHomotopyStageNextMap_boundary]
    have hd := DFunLike.congr_fun (smallBoundary_squared (orderNerveRealizationOpenStar P) n) c
    erw [hd, map_zero, sub_zero]
    rfl

def orderSmallHomotopyStage P [PartialOrder P] :
    (n : ℕ) → OrderSmallHomotopyStage P n
  | 0 => orderSmallHomotopyStageZero
  | n + 1 => orderSmallHomotopyStageNext (orderSmallHomotopyStage P n)

def orderSmallHomotopy P [PartialOrder P] n :=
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
    ∃ b : Chain (orderNerveRealization P) (n + 2),
      boundary (n + 1) b = c.val - orderSmallSingularApproximation P (n + 1) c := by
  refine ⟨orderSmallHomotopy P (n + 1) c, ?_⟩
  simp_all [orderSmallHomotopy_boundary]

end

open CategoryTheory TopologicalSingular SingularSubdivision in
variable {P : Type} [PartialOrder P] in
/-- Every positive-degree singular cycle has a homogeneous order-chain representative. -/
theorem orderNerveRealization_cycle_nerveRepresentative n
    c (hc : boundary n c = 0) :
    ∃ z : Nerve.Ch P, z ∈ Nerve.Inc P ∧ Nerve.lengthProjection (n + 2) z = z ∧
      Nerve.bdry z = 0 ∧ ∃ b : Chain (orderNerveRealization P) (n + 2),
        boundary (n + 1) b = c - orderNerveGradedRealize P (n + 1) z := by
  obtain ⟨d, hd, hz, a, ha⟩ := orderNerveRealization_exists_small_cycle P n c hc
  let d' : smallChains (orderNerveRealizationOpenStar P) (n + 1) := ⟨d, hd⟩
  have hd' : smallBoundary (orderNerveRealizationOpenStar P) n d' = 0 := Subtype.ext hz
  obtain ⟨b, hb⟩ := orderSmallSingularApproximation_homologous n d' hd'
  refine ⟨orderSmallToNerve P (n + 1) d', orderSmallToNerve_mem_inc _ _,
    orderSmallToNerve_length .., ?_, b - a, ?_⟩
  · rw [orderSmallToNerve_boundary, hd', map_zero]
  · rw [map_sub, hb, ha]
    change d - orderNerveGradedRealize P (n + 1) (orderSmallToNerve P (n + 1) d') - (d - c) = _
    abel

section

open TopologicalSingular SingularSubdivision

/-- Fill the comparison discrepancy on a one-simplex after correcting its endpoints. -/
theorem orderSmallHomotopyOneFill_exists {P : Type} [PartialOrder P]
    σ :
    ∃ b : Chain (orderNerveRealization P) 2, b ∈ orderSingularCarrierChains σ.val 2 ∧
      boundary 1 b = Finsupp.single σ.val 1 -
        orderSmallSingularApproximation1 (orderSmallSingle σ 1) -
        orderSmallHomotopy0 (smallBoundary (orderNerveRealizationOpenStar P) 0 (orderSmallSingle σ 1)) := by
  apply orderSingularCarrierChains_cycle_bounds σ.val σ.property 0
  · exact Submodule.sub_mem _
      (Submodule.sub_mem _ (orderSingularCarrierChains_single σ.val 1)
        (orderSmallSingularApproximation1_carrier σ))
      (orderSmallBoundary_map_carrier orderSmallHomotopy0 orderSmallHomotopy0_carrier σ)
  · rw [map_sub, map_sub, orderSmallSingularApproximation1_boundary, orderSmallHomotopy0_boundary]
    exact sub_self _

def orderSmallHomotopy1 {P : Type} [PartialOrder P] :=
  (Finsupp.linearCombination ℤ fun σ => (orderSmallHomotopyOneFill_exists σ).choose).comp
    (orderSmallChainEquiv P 1).toLinearMap

theorem orderSmallHomotopy1_single {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 1) :
    orderSmallHomotopy1 (orderSmallSingle σ 1) = (orderSmallHomotopyOneFill_exists σ).choose := by
  have he := (orderSmallChainEquiv P 1).apply_symm_apply (Finsupp.single σ 1)
  rw [orderSmallChainEquiv_symm_single] at he
  change (Finsupp.linearCombination ℤ fun τ : OrderSmallSimplex P 1 =>
    (orderSmallHomotopyOneFill_exists τ).choose)
      ((orderSmallChainEquiv P 1) (orderSmallSingle σ 1)) = _
  simp_all

theorem orderSmallHomotopy1_carrier {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 1) :
    orderSmallHomotopy1 (orderSmallSingle σ 1) ∈ orderSingularCarrierChains σ.val 2 := by
  rw [orderSmallHomotopy1_single]
  grind

theorem orderSmallHomotopy1_boundary {P : Type} [PartialOrder P]
    c :
    boundary 1 (orderSmallHomotopy1 c) = c.val - orderSmallSingularApproximation1 c -
      orderSmallHomotopy0 (smallBoundary (orderNerveRealizationOpenStar P) 0 c) := by
  have he : (boundary 1).comp orderSmallHomotopy1 =
      (smallChains (orderNerveRealizationOpenStar P) 1).subtype - orderSmallSingularApproximation1 -
        orderSmallHomotopy0.comp (smallBoundary (orderNerveRealizationOpenStar P) 0) := by
    apply orderSmallSingle_spans
    intro σ
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, orderSmallHomotopy1_single]
    exact (orderSmallHomotopyOneFill_exists σ).choose_spec.2
  exact DFunLike.congr_fun he c

/-- Fill the comparison discrepancy on a two-simplex after correcting its edges. -/
theorem orderSmallHomotopyTwoFill_exists {P : Type} [PartialOrder P]
    σ :
    ∃ b : Chain (orderNerveRealization P) 3, b ∈ orderSingularCarrierChains σ.val 3 ∧
      boundary 2 b = Finsupp.single σ.val 1 -
        orderSmallSingularApproximation2 (orderSmallSingle σ 1) -
        orderSmallHomotopy1 (smallBoundary (orderNerveRealizationOpenStar P) 1 (orderSmallSingle σ 1)) := by
  apply orderSingularCarrierChains_cycle_bounds σ.val σ.property 1
  · exact Submodule.sub_mem _
      (Submodule.sub_mem _ (orderSingularCarrierChains_single σ.val 1)
        (orderSmallSingularApproximation2_carrier σ))
      (orderSmallBoundary_map_carrier orderSmallHomotopy1 orderSmallHomotopy1_carrier σ)
  · rw [map_sub, map_sub, orderSmallSingularApproximation2_boundary, orderSmallHomotopy1_boundary]
    have hd : smallBoundary (orderNerveRealizationOpenStar P) 0
        (smallBoundary (orderNerveRealizationOpenStar P) 1 (orderSmallSingle σ 1)) = 0 :=
      DFunLike.congr_fun (smallBoundary_squared (orderNerveRealizationOpenStar P) 0)
        (orderSmallSingle σ 1)
    rw [hd, map_zero, sub_zero]
    exact sub_self _

def orderSmallHomotopy2 {P : Type} [PartialOrder P] :=
  (Finsupp.linearCombination ℤ fun σ => (orderSmallHomotopyTwoFill_exists σ).choose).comp
    (orderSmallChainEquiv P 2).toLinearMap

theorem orderSmallHomotopy2_single {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 2) :
    orderSmallHomotopy2 (orderSmallSingle σ 1) = (orderSmallHomotopyTwoFill_exists σ).choose := by
  have he := (orderSmallChainEquiv P 2).apply_symm_apply (Finsupp.single σ 1)
  rw [orderSmallChainEquiv_symm_single] at he
  change (Finsupp.linearCombination ℤ fun τ : OrderSmallSimplex P 2 =>
    (orderSmallHomotopyTwoFill_exists τ).choose)
      ((orderSmallChainEquiv P 2) (orderSmallSingle σ 1)) = _
  simp_all

theorem orderSmallHomotopy2_boundary {P : Type} [PartialOrder P]
    c :
    boundary 2 (orderSmallHomotopy2 c) = c.val - orderSmallSingularApproximation2 c -
      orderSmallHomotopy1 (smallBoundary (orderNerveRealizationOpenStar P) 1 c) := by
  have he : (boundary 2).comp orderSmallHomotopy2 =
      (smallChains (orderNerveRealizationOpenStar P) 2).subtype - orderSmallSingularApproximation2 -
        orderSmallHomotopy1.comp (smallBoundary (orderNerveRealizationOpenStar P) 1) := by
    apply orderSmallSingle_spans
    intro σ
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, orderSmallHomotopy2_single]
    exact (orderSmallHomotopyTwoFill_exists σ).choose_spec.2
  exact DFunLike.congr_fun he c

/-- Realizing the cellular approximation preserves the actual singular class
of every star-small two-cycle. -/
theorem orderSmallCellularApproximation2_homologous {P : Type} [PartialOrder P]
    c
    (hc : smallBoundary (orderNerveRealizationOpenStar P) 1 c = 0) :
    ∃ b : Chain (orderNerveRealization P) 3,
      boundary 2 b = c.val - orderCellSingularChain2 (orderSmallCellularApproximation2 c) := by
  refine ⟨orderSmallHomotopy2 c, ?_⟩
  rw [orderSmallHomotopy2_boundary, hc, map_zero, sub_zero]
  rfl

/-- Every actual singular two-cycle in an arbitrary order realization is
homologous to a realized finite cellular two-cycle. No local finiteness is used. -/
theorem orderNerveRealization_twoCycle_cellularRepresentative {P : Type} [PartialOrder P]
    c (hc : boundary 1 c = 0) :
    ∃ z : OrdTri P →₀ ℤ, bdry2 (orderCx P) z = 0 ∧
      ∃ b : Chain (orderNerveRealization P) 3, boundary 2 b = c - orderCellSingularChain2 z := by
  obtain ⟨d, hd, hz, a, ha⟩ := orderNerveRealization_exists_small_cycle P 1 c hc
  let d' : smallChains (orderNerveRealizationOpenStar P) 2 := ⟨d, hd⟩
  have hd' : smallBoundary (orderNerveRealizationOpenStar P) 1 d' = 0 := Subtype.ext hz
  obtain ⟨b, hb⟩ := orderSmallCellularApproximation2_homologous d' hd'
  refine ⟨orderSmallCellularApproximation2 d', orderSmallCellularApproximation2_cycle d' hd',
    b - a, ?_⟩
  rw [map_sub, hb, ha]
  change d - orderCellSingularChain2 (orderSmallCellularApproximation2 d') - (d - c) = _
  abel

end

section

open CategoryTheory

/-- The realization unit induces an actual map to Mathlib integral singular homology.
This definition makes no claim that the map is an isomorphism. -/
def orderNerveSingularH2Comparison P [PartialOrder P] :=
  orderNerveRealizationH2Comparison P ≫
    (FiniteChains.freeSingularHomologyIso (orderNerveRealization P) 2).hom

/-- The actual singular-homology comparison is natural for monotone maps. -/
theorem orderNerveSingularH2Comparison_natural {P Q : Type}
    [PartialOrder P] [PartialOrder Q] f hf :
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 2).map
      (mathlibOrderNerveChainMap f hf) ≫ orderNerveSingularH2Comparison Q =
    orderNerveSingularH2Comparison P ≫
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).map (orderNerveRealizationMap f hf)) := by
  unfold orderNerveSingularH2Comparison
  rw [← Category.assoc, orderNerveRealizationH2Comparison_natural, Category.assoc]
  change _ ≫ ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 2).map
      (AlgebraicTopology.AlternatingFaceMapComplex.map
        (Functor.whiskerRight (TopCat.toSSet.map (orderNerveRealizationMap f hf))
          (ModuleCat.free ℤ))) ≫ _) = _
  rw [FiniteChains.freeSingularHomologyIso_natural, Category.assoc]

/-- A zero order-homology pushdown annihilates all singular classes in the comparison image. -/
theorem orderNerveSingularH2Comparison_pushdown_zero {P Q : Type}
    [PartialOrder P] [PartialOrder Q] (f : P → Q) hf
    (hzero : orderNerveH2Map f hf = 0) :
    orderNerveSingularH2Comparison P ≫
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).map (orderNerveRealizationMap f hf)) = 0 := by
  rw [← orderNerveSingularH2Comparison_natural,
    mathlibOrderNerveComplex_homologyMap_zero f hf hzero]
  exact CategoryTheory.Limits.zero_comp

/-- The actual order-cell second-homology classes map to genuine singular classes. -/
def orderCellSingularH2Map P [PartialOrder P] :=
  (orderNerveSingularH2Comparison P).hom.comp
    (mathlibOrderNerveComplexH2Equiv P).toLinearMap

/-- Naturality of the comparison from actual order-cell classes to singular classes. -/
theorem orderCellSingularH2Map_natural {P Q : Type} [PartialOrder P] [PartialOrder Q]
    f hf z :
    ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).map (orderNerveRealizationMap f hf)).hom
        (orderCellSingularH2Map P z)) = orderCellSingularH2Map Q (orderNerveH2Map f hf z) := by
  have h := congrArg (fun k :
      (AlgebraicTopology.AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P)).homology 2 ⟶
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).obj (orderNerveRealization Q)) =>
      k (mathlibOrderNerveComplexH2Equiv P z))
    (orderNerveSingularH2Comparison_natural f hf)
  change (orderNerveSingularH2Comparison Q).hom
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 2).map
        (mathlibOrderNerveChainMap f hf)).hom (mathlibOrderNerveComplexH2Equiv P z)) =
    ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).map (orderNerveRealizationMap f hf)).hom
        (orderCellSingularH2Map P z)) at h
  rw [mathlibOrderNerveComplexH2Equiv_natural] at h
  exact h.symm

end

section

open CategoryTheory AlgebraicTopology TopologicalSingular

/-- The actual realization unit is surjective on second singular homology. -/
theorem orderNerveExplicitSingularH2_epi P [PartialOrder P] :
    Epi (HomologicalComplex.homologyMap (orderNerveExplicitSingularMap P) 2) := by
  unfold HomologicalComplex.homologyMap HomologicalComplex.shortComplexFunctor
  apply shortComplex_homologyMap_epi_of_representatives
  intro c hc
  change Chain (orderNerveRealization P) 2 at c
  change ((complex (orderNerveRealization P)).d 2 ((ComplexShape.down ℕ).next 2)) c = 0 at hc
  erw [ChainComplex.next_nat_succ, complex_d] at hc
  obtain ⟨z, hz, b, hb⟩ := orderNerveRealization_twoCycle_cellularRepresentative c hc
  refine ⟨Finsupp.mapDomain (ordTriNerveEquiv P) z, ?_, ?_⟩
  · change (AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P)).d 2
      ((ComplexShape.down ℕ).next 2) _ = 0
    erw [ChainComplex.next_nat_succ, AlternatingFaceMapComplex.obj_d_eq]
    change (AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) 1).hom
      (Finsupp.mapDomain (ordTriNerveEquiv P) z) = 0
    erw [mathlibOrderNerve_d2, hz, Finsupp.mapDomain_zero]
  · change ∃ a : (complex (orderNerveRealization P)).X ((ComplexShape.down ℕ).prev 2),
      (complex (orderNerveRealization P)).d ((ComplexShape.down ℕ).prev 2) 2 a = _
    erw [ChainComplex.prev]
    refine ⟨b, ?_⟩
    erw [complex_d]
    exact hb

theorem orderNerveSingularH2Comparison_factor P [PartialOrder P] :
    orderNerveSingularH2Comparison P =
      HomologicalComplex.homologyMap (orderNerveExplicitSingularMap P) 2 ≫
        (homologyMathlibIso (orderNerveRealization P) 2).hom := by
  have he : orderNerveExplicitSingularMap P ≫ (complexMathlibIso (orderNerveRealization P)).hom =
      orderNerveRealizationChainComparison P ≫
        (FiniteChains.freeSingularChainComplexIso (orderNerveRealization P)).hom := by
    simp [orderNerveExplicitSingularMap, complexMathlibIso, Category.assoc]
  change (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
      (orderNerveRealizationChainComparison P) ≫
      (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
        (FiniteChains.freeSingularChainComplexIso (orderNerveRealization P)).hom =
    (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
      (orderNerveExplicitSingularMap P) ≫
      (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 2).map
        (complexMathlibIso (orderNerveRealization P)).hom
  erw [← Functor.map_comp, ← Functor.map_comp, he]

theorem orderNerveSingularH2Comparison_epi P [PartialOrder P] :
    Epi (orderNerveSingularH2Comparison P) := by
  erw [orderNerveSingularH2Comparison_factor]
  letI := orderNerveExplicitSingularH2_epi P
  infer_instance

theorem orderCellSingularH2Map_surjective P [PartialOrder P] :
    Function.Surjective (orderCellSingularH2Map P) := by
  intro x
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective _).mp (orderNerveSingularH2Comparison_epi P) x
  obtain ⟨z, rfl⟩ := (mathlibOrderNerveComplexH2Equiv P).surjective y
  exact ⟨z, hy⟩

/-- A zero cellular pushdown annihilates every actual singular second-homology
class, without any remaining comparison-image hypothesis. -/
theorem orderNerveSingularH2Map_zero_of_orderH2Map_zero {P Q : Type}
    [PartialOrder P] [PartialOrder Q] (f : P → Q) hf
    (hzero : orderNerveH2Map f hf = 0) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (orderNerveRealizationMap f hf)) = 0 := by
  letI := orderNerveSingularH2Comparison_epi P
  apply (cancel_epi (orderNerveSingularH2Comparison P)).mp
  simp_all [orderNerveSingularH2Comparison_pushdown_zero, Limits.comp_zero]

/-- The canonical realization comparison is injective on every positive
singular homology group. -/
theorem orderNerveExplicitSingularHomology_mono P [PartialOrder P] n :
    Mono (HomologicalComplex.homologyMap (orderNerveExplicitSingularMap P) (n + 1)) := by
  unfold HomologicalComplex.homologyMap HomologicalComplex.shortComplexFunctor
  apply shortComplex_homologyMap_mono_of_reflects_boundaries
  intro c hc hb
  change ComposableArrows P (n + 1) →₀ ℤ at c
  change (AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P)).d (n + 1)
    ((ComplexShape.down ℕ).next (n + 1)) c = 0 at hc
  rw [ChainComplex.next_nat_succ, AlternatingFaceMapComplex.obj_d_eq] at hc
  change ∃ b : (complex (orderNerveRealization P)).X ((ComplexShape.down ℕ).prev (n + 1)),
    (complex (orderNerveRealization P)).d ((ComplexShape.down ℕ).prev (n + 1)) (n + 1) b = _ at hb
  rw [ChainComplex.prev] at hb
  obtain ⟨b, hb⟩ := hb
  rw [complex_d] at hb
  obtain ⟨a, ha⟩ := orderNerveExplicitSingular_reflects_boundaries n c hc b hb
  change ∃ a : (AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P)).X
    ((ComplexShape.down ℕ).prev (n + 1)),
    (AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P)).d
      ((ComplexShape.down ℕ).prev (n + 1)) (n + 1) a = c
  rw [ChainComplex.prev]
  refine ⟨a, ?_⟩
  rw [AlternatingFaceMapComplex.obj_d_eq]
  exact ha

theorem orderNerveSingularH2Comparison_mono P [PartialOrder P] :
    Mono (orderNerveSingularH2Comparison P) := by
  rw [orderNerveSingularH2Comparison_factor]
  letI := orderNerveExplicitSingularHomology_mono P 1
  infer_instance

theorem orderCellSingularH2Map_injective P [PartialOrder P] :
    Function.Injective (orderCellSingularH2Map P) := by
  have h := (ModuleCat.mono_iff_injective _).mp (orderNerveSingularH2Comparison_mono P)
  exact h.comp (mathlibOrderNerveComplexH2Equiv P).injective

/-- An actual isomorphism, with the original natural comparison as forward map. -/
def orderCellSingularH2Equiv P [PartialOrder P] :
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

theorem orderNerveExplicitSingularHomology_epi P [PartialOrder P] n :
    Epi (HomologicalComplex.homologyMap (orderNerveExplicitSingularMap P) (n + 1)) := by
  unfold HomologicalComplex.homologyMap HomologicalComplex.shortComplexFunctor
  apply shortComplex_homologyMap_epi_of_representatives
  intro c hc
  change Chain (orderNerveRealization P) (n + 1) at c
  change (complex (orderNerveRealization P)).d (n + 1)
    ((ComplexShape.down ℕ).next (n + 1)) c = 0 at hc
  erw [ChainComplex.next_nat_succ, complex_d] at hc
  obtain ⟨z, hz, _, hz0, b, hb⟩ := orderNerveRealization_cycle_nerveRepresentative n c hc
  refine ⟨orderNerveGradedDecode (n + 1) z, ?_, ?_⟩
  · change (AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P)).d (n + 1)
      ((ComplexShape.down ℕ).next (n + 1)) _ = 0
    erw [ChainComplex.next_nat_succ, AlternatingFaceMapComplex.obj_d_eq]
    change (AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) n).hom
      (orderNerveGradedDecode (n + 1) z) = 0
    apply orderNerveGradedEncode_injective n
    erw [orderNerveGradedEncode_boundary, orderNerveGradedEncode_decode _ hz,
      ← Nerve.lengthProjection_bdry, hz0, map_zero]
  · change ∃ a : (complex (orderNerveRealization P)).X ((ComplexShape.down ℕ).prev (n + 1)),
      (complex (orderNerveRealization P)).d ((ComplexShape.down ℕ).prev (n + 1)) (n + 1) a = _
    erw [ChainComplex.prev]
    refine ⟨b, ?_⟩
    erw [complex_d]
    exact hb

/-- The canonical realized-simplex map computes the actual positive integral
singular homology of every order-nerve realization, without finiteness assumptions. -/
theorem orderNerveExplicitSingularHomology_isIso P [PartialOrder P] n :
    IsIso (HomologicalComplex.homologyMap (orderNerveExplicitSingularMap P) (n + 1)) := by
  letI := orderNerveExplicitSingularHomology_mono P n
  letI := orderNerveExplicitSingularHomology_epi P n
  exact isIso_of_mono_of_epi _

def orderNervePositiveSingularHomologyIso P [PartialOrder P] n :
    (AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P)).homology (n + 1) ≅
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj (ModuleCat.of ℤ ℤ)).obj
        (orderNerveRealization P)) := by
  letI := orderNerveExplicitSingularHomology_isIso P n
  exact asIso (HomologicalComplex.homologyMap (orderNerveExplicitSingularMap P) (n + 1)) ≪≫
    homologyMathlibIso (orderNerveRealization P) (n + 1)

end

section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
  AlgebraicTopology Simplicial

/-! Actual singular homology vanishes above the dimension of the order nerve. -/

/-- The normalization projector annihilates every degree in which all simplices
are degenerate. This is a statement about the actual free simplicial module. -/
theorem freeSSet_PInfty_eq_zero (X : SSet) d n
    [X.HasDimensionLT d] (hn : d ≤ n) :
    (DoldKan.PInfty (X := X ⋙ ModuleCat.free ℤ)).f n = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  change ((DoldKan.PInfty (X := X ⋙ ModuleCat.free ℤ)).f n).hom c = 0
  induction c using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add c e hc he => erw [map_add, hc, he, add_zero]
  | single s r =>
    have hs : s ∈ X.degenerate n := by
      erw [X.degenerate_eq_top_of_hasDimensionLT d n hn]
      trivial
    obtain ⟨m, hm, θ, y, rfl⟩ := hs
    have hθ : ¬ Mono θ := fun hθ => (not_le_of_gt hm) (SimplexCategory.len_le_of_mono θ)
    have h := DoldKan.degeneracy_comp_PInfty (X ⋙ ModuleCat.free ℤ) n θ hθ
    have hv := congrArg (fun f => f.hom (Finsupp.single y r)) h
    simpa [ModuleCat.free] using hv

/-- Homology of the alternating-face complex vanishes above simplicial dimension. -/
theorem freeSSet_homology_isZero_of_dimension (X : SSet) d n
    [X.HasDimensionLT d] (hn : d ≤ n) :
    Limits.IsZero ((AlternatingFaceMapComplex.obj (X ⋙ ModuleCat.free ℤ)).homology n) := by
  let K := AlternatingFaceMapComplex.obj (X ⋙ ModuleCat.free ℤ)
  let p : K ⟶ K := DoldKan.PInfty
  have hp := freeSSet_PInfty_eq_zero X d n hn
  have hz : HomologicalComplex.homologyMap p n = 0 := by
    erw [← cancel_epi (K.homologyπ n), HomologicalComplex.homologyπ_naturality,
      comp_zero]
    have hc : HomologicalComplex.cyclesMap p n = 0 := by
      erw [← cancel_mono (K.iCycles n), HomologicalComplex.cyclesMap_i, hp,
        zero_comp, comp_zero]
    simp_all
  apply (IsZero.iff_id_eq_zero _).mpr
  have hh := (DoldKan.homotopyPInftyToId (X ⋙ ModuleCat.free ℤ)).homologyMap_eq n
  simpa using hh.symm.trans hz

/-- The dimension bound controls the precise singular homology used in Challenge. -/
theorem orderNerve_singularHomology_isZero_of_dimension P [PartialOrder P]
    d n [(nerve P).HasDimensionLE d] (hn : d < n) :
    Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ ℤ)).obj (orderNerveRealization P)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (Nat.zero_le d |>.trans_lt hn))
  exact (freeSSet_homology_isZero_of_dimension (nerve P) (d + 1) (k + 1) hn).of_iso
    (orderNervePositiveSingularHomologyIso P k).symm

end

section

open CategoryTheory AlgebraicTopology TopologicalSingular
variable (P : Type) [PartialOrder P]

/-- In dimension two the first and second actual singular homology groups
are the only positive-degree obstructions to the acyclicity in Challenge. -/
theorem orderRealization_acyclic_iff_homology_one_two [(nerve P).HasDimensionLE 2] :
    Whitehead.Acyclic (orderNerveRealization P) ↔
      Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).obj (orderNerveRealization P)) ∧
      Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (orderNerveRealization P)) := by
  constructor
  · aesop
  · rintro ⟨h1, h2⟩ n hn
    by_cases he1 : n = 1
    · simp_all
    by_cases he2 : n = 2
    · simp_all
    exact orderNerve_singularHomology_isZero_of_dimension P 2 n (by omega)

/-- Genuine finite fillings in the order nerve annihilate actual singular H2. -/
theorem orderRealization_homology_two_isZero_of_fillings
    (hfill : ∀ c : OrdTri P →₀ ℤ, bdry2 (orderCx P) c = 0 →
      ∃ b : OrdTet P →₀ ℤ, ordBoundary3 b = c) :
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
    (hz : ∀ c : StrictOrdTri P →₀ ℤ, bdry2 (strictOrderCx P) c = 0 → c = 0) :
    Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (orderNerveRealization P)) := by
  apply orderRealization_homology_two_isZero_of_fillings P
  apply weak_twoCycle_filling_of_strict
  intro c hc
  exact ⟨0, by simp_all⟩

end

open CategoryTheory AlgebraicTopology in
theorem orderH2Map_zero_of_orderNerveSingularH2Map_zero {P Q : Type}
    [PartialOrder P] [PartialOrder Q] (f : P → Q) hf
    (hz : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (orderNerveRealizationMap f hf)) = 0) : orderNerveH2Map f hf = 0 := by
  apply LinearMap.ext
  intro z
  apply (orderCellSingularH2Equiv Q).injective
  rw [← orderCellSingularH2Equiv_natural f hf, hz]
  exact (orderCellSingularH2Equiv Q).map_zero.symm

open CategoryTheory Topology in
/-- The actual realized poset nerve, with its proved topology, CW structure,
connectedness and dimension, is a genuine two-complex of the submission statement. -/
def orderNerveTwoComplex P [PartialOrder P] [Nonempty P]
    [(nerve P).HasDimensionLE 2] (hP : IsConnected (orderCx P)) : Whitehead.TwoComplex := by
  letI := orderNerveRealization_pathConnectedSpace P hP
  exact
    { space := orderNerveRealization P
      topology := inferInstance
      hausdorff := inferInstance
      cw := inferInstance
      connected := inferInstance
      dimension := fun n hn => orderNerveRealization_cell_isEmpty P 2 n hn }

open Topology
variable {P : Type} [PartialOrder P] (a : P)

/-! Genuine regular topological covers from the constructed path-class order cover. -/

/-- The actual endpoint projection on geometric realizations. -/
def uOrderRealizationProjection :
    C(orderNerveRealization (UOrder P a), orderNerveRealization P) :=
  ⟨orderNerveRealizationMap uOrderEnd uOrderEnd_monotone,
    (orderNerveRealizationMap uOrderEnd uOrderEnd_monotone).hom.continuous⟩

theorem uOrderRealizationProjection_isCoveringMap (hc : IsConnected (orderCx P)) :
    IsCoveringMap (uOrderRealizationProjection a) :=
  (uOrderEnd_isPosetCover hc).realizationMap_isCoveringMap

theorem uOrderRealizationProjection_surjective (hc : IsConnected (orderCx P)) :
    Function.Surjective (uOrderRealizationProjection a) :=
  (uOrderEnd_isPosetCover hc).realizationMap_surjective

end FiniteChains.Comb

namespace FiniteChains.Comb.IsPosetCover

open Topology
variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {f : P → Q}

/-! Regularity on actual topological fibers, deduced from order deck transformations. -/

/-- The realized projection is injective on each of its open-star sheets. -/
theorem realizationMap_injOn_openStar (hf : IsPosetCover f) v :
    (orderNerveRealizationOpenStar P v).InjOn (orderNerveRealizationMap f hf.mono) := by
  intro x hx y hy hxy
  have hh : hf.vertexOpenStarHomeomorph v ⟨x, hx⟩ =
      hf.vertexOpenStarHomeomorph v ⟨y, hy⟩ := by
    apply Subtype.ext <;> simp_all [hf.vertexOpenStarHomeomorph_coe]
  simp_all

/-- An order deck transformation realizes to a genuine topological deck transformation. -/
theorem realization_deck_commutes (hf : IsPosetCover f) e
    (he : ∀ p, f (e p) = f p) x :
    orderNerveRealizationMap f hf.mono (orderNerveRealizationOrderIso e x) =
      orderNerveRealizationMap f hf.mono x := by
  erw [orderNerveRealizationMap_comp]
  have h : (f ∘ e : P → Q) = f := funext he
  simp only [h]

/-- Transitivity of order deck transformations on vertex fibers implies regularity
of the actual covering, on all points of all topological fibers. -/
theorem realizationMap_regular (hf : IsPosetCover f)
    (hdeck : ∀ v w : P, f v = f w →
      ∃ e : P ≃o P, (∀ p, f (e p) = f p) ∧ e v = w) :
    Whitehead.Regular
      ⟨orderNerveRealizationMap f hf.mono,
        (orderNerveRealizationMap f hf.mono).hom.continuous⟩ := by
  intro x y hxy
  obtain ⟨v, hxv⟩ := orderNerveRealizationOpenStar_cover P x
  have hx :=
    (orderNerveRealizationMap_mem_openStar_iff f hf.mono x (f v)).mpr ⟨v, rfl, hxv⟩
  have hy := hxy ▸ hx
  obtain ⟨w, hw, hyw⟩ :=
    (orderNerveRealizationMap_mem_openStar_iff f hf.mono y (f v)).mp hy
  obtain ⟨e, he, hev⟩ := hdeck v w hw.symm
  refine ⟨orderNerveRealizationOrderIso e, hf.realization_deck_commutes e he, ?_⟩
  have hxe : orderNerveRealizationOrderIso e x ∈ orderNerveRealizationOpenStar P w := by
    rw [← hev]
    change 0 < orderNerveRealizationCoordinates P
      (orderNerveRealizationMap e e.monotone x) (e v)
    rw [orderNerveRealizationCoordinates_map_injective e e.monotone e.injective]
    exact hxv
  exact hf.realizationMap_injOn_openStar w hxe hyw
    ((hf.realization_deck_commutes e he x).trans hxy)

end FiniteChains.Comb.IsPosetCover

namespace FiniteChains.Comb

section

open CategoryTheory AlgebraicTopology TopologicalSingular Topology
variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

/-- Actual strict edge-cycle fillings give genuine singular one-cycle fillings. -/
theorem orderRealization_oneCycle_bounds_of_strict_fillings
    (hfill : ∀ c : StrictOrdEdge P →₀ ℤ, bdry1 (strictOrderCx P) c = 0 →
      ∃ b : StrictOrdTri P →₀ ℤ, bdry2 (strictOrderCx P) b = c)
    c (hc : boundary 0 c = 0) :
    ∃ b : Chain (orderNerveRealization P) 2, boundary 1 b = c := by
  obtain ⟨z, hz, hd, hz0, b, hb⟩ := orderNerveRealization_cycle_nerveRepresentative 0 c hc
  obtain ⟨a, ha, ha0⟩ := nerve_oneCycle_filling_of_strict hfill z hz hd hz0
  refine ⟨b + orderNerveGradedRealize P 2 a, ?_⟩
  simp_all [orderNerveGradedRealize_boundary]

theorem orderRealization_homology_one_isZero_of_strict_fillings
    (hfill : ∀ c : StrictOrdEdge P →₀ ℤ, bdry1 (strictOrderCx P) c = 0 →
      ∃ b : StrictOrdTri P →₀ ℤ, bdry2 (strictOrderCx P) b = c) :
    Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (orderNerveRealization P)) := by
  have he : (complex (orderNerveRealization P)).ExactAt 1 := by
    rw [HomologicalComplex.exactAt_iff' (K := complex (orderNerveRealization P))
      (i := 2) (j := 1) (k := 0) (ChainComplex.prev ℕ 1) (ChainComplex.next_nat_succ 0)]
    apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro c hc <;> exact orderRealization_oneCycle_bounds_of_strict_fillings hfill c hc
  exact he.isZero_homology.of_iso (homologyMathlibIso (orderNerveRealization P) 1).symm

/-- Acyclicity of the actual strict cellular complex implies the exact singular
acyclicity of Challenge, for every two-dimensional order realization. -/
theorem orderRealization_acyclic_of_strict_isAcyclic [(nerve P).HasDimensionLE 2]
    (hP : IsAcyclic (strictOrderCx P)) : Whitehead.Acyclic (orderNerveRealization P) := by
  apply (orderRealization_acyclic_iff_homology_one_two P).mpr
  refine ⟨orderRealization_homology_one_isZero_of_strict_fillings hP.h1,
    orderRealization_homology_two_isZero_of_strict_cycles_zero P ?_⟩
  intro c hc
  exact hP.h2 (hc.trans (map_zero _).symm)

namespace IsPosetCover

/-- A connected acyclic strict cellular cover with transitive order deck maps
realizes to a genuine acyclic regular cover. The cover need not be universal. -/
theorem hasAcyclicRegularCover [Nonempty Q] [(nerve Q).HasDimensionLE 2]
    {f : P → Q} (hf : IsPosetCover f)
    (hP : IsConnected (orderCx P)) hQ
    (hdeck : ∀ v w : P, f v = f w →
      ∃ e : P ≃o P, (∀ p, f (e p) = f p) ∧ e v = w)
    (hacyc : IsAcyclic (strictOrderCx P)) :
    Whitehead.HasAcyclicRegularCover (orderNerveTwoComplex Q hQ) := by
  obtain ⟨q⟩ := (inferInstance : Nonempty Q)
  obtain ⟨p, _⟩ := hf.surj q
  letI : Nonempty P := ⟨p⟩
  letI := hf.realization_hasDimensionLE 2
  letI := orderNerveRealization_pathConnectedSpace P hP
  exact ⟨orderNerveRealization P, inferInstance,
    ⟨orderNerveRealizationMap f hf.mono, (orderNerveRealizationMap f hf.mono).hom.continuous⟩,
    hf.realizationMap_isCoveringMap, hf.realizationMap_surjective,
    inferInstance, hf.realizationMap_regular hdeck,
    orderRealization_acyclic_of_strict_isAcyclic hacyc⟩

end IsPosetCover

end

section

open CategoryTheory AlgebraicTopology
variable {P : Type} [PartialOrder P]

/-- Zero actual singular H1 produces finite weak order-chain fillings. -/
theorem weak_oneCycle_filling_of_singular_homology_zero
    (hH : Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (orderNerveRealization P)))
    c (hc : bdry1 (orderCx P) c = 0) :
    ∃ b : OrdTri P →₀ ℤ, bdry2 (orderCx P) b = c := by
  let K := AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P)
  have he : K.ExactAt 1 := by
    apply (HomologicalComplex.exactAt_iff_isZero_homology K 1).mpr
    exact hH.of_iso (orderNervePositiveSingularHomologyIso P 0)
  rw [HomologicalComplex.exactAt_iff' (K := K) (i := 2) (j := 1) (k := 0)
    (ChainComplex.prev ℕ 1) (ChainComplex.next_nat_succ 0)] at he
  have hex := (ShortComplex.moduleCat_exact_iff _).mp he
  let z := ordNerveChain1 c
  have hz : z ∈ Nerve.Inc P := ordNerveChain1_mem_inc c
  have hlen : Nerve.lengthProjection 2 z = z := ordNerveChain1_lengthProjection c
  have hz0 : Nerve.bdry z = 0 := (ordNerveChain1_cycle_iff c).mpr hc
  have hd : K.d 1 0 (orderNerveGradedDecode 1 z) = 0 := by
    erw [AlternatingFaceMapComplex.obj_d_eq]
    change (AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) 0).hom
      (orderNerveGradedDecode 1 z) = 0
    apply orderNerveGradedEncode_injective 0
    erw [map_zero, orderNerveGradedEncode_boundary,
      orderNerveGradedEncode_decode 1 hz, hlen, hz0]
  obtain ⟨a, ha⟩ := hex (orderNerveGradedDecode 1 z) hd
  change K.d 2 1 a = orderNerveGradedDecode 1 z at ha
  erw [AlternatingFaceMapComplex.obj_d_eq] at ha
  change (AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) 1).hom a =
    orderNerveGradedDecode 1 z at ha
  have haInc : orderNerveGradedEncode 2 a ∈ Nerve.Inc P := by
    clear ha
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simpa only [map_add] using AddSubgroup.add_mem _ hx hy
    | single s r =>
      erw [orderNerveGradedEncode_single]
      exact AddSubgroup.zsmul_mem _ (Nerve.of_mem_inc (orderNerveVertexList_chain s)) r
  refine ⟨decodeOrdNerve2 (orderNerveGradedEncode 2 a), ?_⟩
  apply ordNerveChain1_injective
  erw [ordNerveChain1_bdry2,
    ordNerveChain2_decode haInc,
    orderNerveGradedEncode_length, ← orderNerveGradedEncode_boundary, ha,
    orderNerveGradedEncode_decode 1 hz, hlen]

/-- The genuine H1-zero condition is equivalent to strict cellular one-cycle
fillability; all maps between weak, normalized and singular chains are proved. -/
theorem orderRealization_homology_one_isZero_iff_strict_fillings :
    Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (orderNerveRealization P)) ↔
      ∀ c : StrictOrdEdge P →₀ ℤ, bdry1 (strictOrderCx P) c = 0 →
        ∃ b : StrictOrdTri P →₀ ℤ, bdry2 (strictOrderCx P) b = c := by
  constructor
  · intro hH c hc
    have hd : bdry1 (orderCx P) (chain1 (strictOrderIncl P) c) = 0 := by
      simp_all [bdry1_chain1]
    obtain ⟨b, hb⟩ := weak_oneCycle_filling_of_singular_homology_zero hH _ hd
    refine ⟨normalizeOrdChain2 b, ?_⟩
    erw [bdry2_normalizeOrdChain2, hb]
    exact normalizeOrdChain1_inclusion c
  · exact orderRealization_homology_one_isZero_of_strict_fillings

/-- In dimension two a strict two-cycle can be zero in actual singular
homology only if every coefficient is zero. -/
theorem strict_twoCycle_eq_zero_of_singular_homology_zero [(nerve P).HasDimensionLE 2]
    (hH : Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (orderNerveRealization P)))
    c (hc : bdry2 (strictOrderCx P) c = 0) : c = 0 := by
  letI := ModuleCat.subsingleton_of_isZero hH
  have hi : bdry2 (orderCx P) (chain2 (strictOrderIncl P) c) = 0 := by
    erw [bdry2_chain2, hc, map_zero]
  have hz : orderNerveH2Class P (chain2 (strictOrderIncl P) c) hi = 0 := by
    apply (orderCellSingularH2Equiv P).injective
    exact Subsingleton.elim _ _
  obtain ⟨b, hb⟩ := (orderNerveH2Class_eq_zero_iff P _ hi).mp hz
  have hn := congrArg normalizeOrdChain2 hb
  erw [normalizeOrdBoundary3_eq_zero_of_dimension_two] at hn
  have he : normalizeOrdChain2 (chain2 (strictOrderIncl P) c) = c :=
    normalizeOrdChain2_inclusion c
  exact (hn.trans he).symm

end

open CategoryTheory in
variable (P : Type) [PartialOrder P] [Nonempty P] [(nerve P).HasDimensionLE 2] in
/-- Exact comparison of actual singular acyclicity and the strict cellular
acyclicity predicate, for every connected two-dimensional order realization. -/
theorem orderRealization_acyclic_iff_strict_isAcyclic (hP : IsConnected (orderCx P)) :
    Whitehead.Acyclic (orderNerveRealization P) ↔ IsAcyclic (strictOrderCx P) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · apply (injective_iff_map_eq_zero (bdry2 (strictOrderCx P))).mpr
      exact strict_twoCycle_eq_zero_of_singular_homology_zero (h 2 (by decide))
    · exact orderRealization_homology_one_isZero_iff_strict_fillings.mp (h 1 (by decide))
    · exact strict_order_zeroCycle_filling_of_connected (P := P)
        (Classical.choice ‹Nonempty P›) hP
  · exact orderRealization_acyclic_of_strict_isAcyclic

end FiniteChains.Comb
