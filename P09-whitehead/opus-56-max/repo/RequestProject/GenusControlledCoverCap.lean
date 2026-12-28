module

public import RequestProject.GenusQuotientAttachingFilling
public import RequestProject.ClassicalCWWordDiskModel
public import RequestProject.FinitePosetCycleNaturality

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
universe u v
namespace FiniteChains.Comb
open CategoryTheory TopologicalSingular

open SingularSubdivision
def orderSmallVertexSimplex {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 0) : Simplex (orderNerveRealization P) 0 :=
  orderNerveSingularSimplex (ComposableArrows.mk₀ (orderSmallChosenVertex σ))

def orderSmallSingularApproximation0 {P : Type} [PartialOrder P] :
    smallChains (orderNerveRealizationOpenStar P) 0 →ₗ[ℤ] Chain (orderNerveRealization P) 0 :=
  (Finsupp.linearCombination ℤ (fun σ => Finsupp.single (orderSmallVertexSimplex σ) 1)).comp
    (orderSmallChainEquiv P 0).toLinearMap

theorem orderSmallSingularApproximation0_single {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 0) :
    orderSmallSingularApproximation0 (orderSmallSingle σ 1) =
      Finsupp.single (orderSmallVertexSimplex σ) 1 := by
  rw [← orderSmallChainEquiv_symm_single]
  simp  [orderSmallSingularApproximation0]

/-- The first comparison homotopy stays inside the simplex's actual CW carrier. -/
theorem orderSmallHomotopyZeroFill_exists {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 0) :
    ∃ b : Chain (orderNerveRealization P) 1, b ∈ orderSingularCarrierChains σ.val 1 ∧
      boundary 0 b = Finsupp.single σ.val 1 - Finsupp.single (orderSmallVertexSimplex σ) 1 := by
  apply orderSingularCarrierChains_zero_bounds σ.val σ.property
  · exact Submodule.sub_mem _ (orderSingularCarrierChains_single σ.val 1)
      (by
        apply single_mem_subChains
        intro z
        apply orderNerveSingularSimplex_supported
        intro i
        fin_cases i
        exact orderSmallChosenVertex_mem σ)
  simp

def orderSmallHomotopy0 {P : Type} [PartialOrder P] :
    smallChains (orderNerveRealizationOpenStar P) 0 →ₗ[ℤ] Chain (orderNerveRealization P) 1 :=
  (Finsupp.linearCombination ℤ (fun σ => (orderSmallHomotopyZeroFill_exists σ).choose)).comp
    (orderSmallChainEquiv P 0).toLinearMap

theorem orderSmallHomotopy0_single {P : Type} [PartialOrder P]
    (σ : OrderSmallSimplex P 0) :
    orderSmallHomotopy0 (orderSmallSingle σ 1) = (orderSmallHomotopyZeroFill_exists σ).choose := by
  rw [← orderSmallChainEquiv_symm_single]
  simp  [orderSmallHomotopy0]

theorem orderSmallHomotopy0_boundary {P : Type} [PartialOrder P]
    (c : smallChains (orderNerveRealizationOpenStar P) 0) :
    boundary 0 (orderSmallHomotopy0 c) = c.val - orderSmallSingularApproximation0 c := DFunLike.congr_fun (by
    apply orderSmallSingle_spans
    intro σ
    simp  [orderSmallHomotopy0_single,
      orderSmallSingularApproximation0_single]
    exact (orderSmallHomotopyZeroFill_exists σ).choose_spec.2 : (boundary 0).comp orderSmallHomotopy0 =
      (smallChains _ 0).subtype - orderSmallSingularApproximation0) c

end FiniteChains.Comb
namespace FiniteChains.Comb
open TopologicalSingular SingularSubdivision

open CategoryTheory
variable {P : Type} [PartialOrder P]

/-- Realization of the carried small-chain approximation in every degree. -/
def orderSmallSingularApproximation (P : Type) [PartialOrder P] (n : ℕ) :
    smallChains (orderNerveRealizationOpenStar P) n →ₗ[ℤ] Chain (orderNerveRealization P) n :=
  (orderNerveGradedRealize P n).comp (orderTightToNerve P n)

theorem orderSmallSingularApproximation_boundary (n : ℕ)
    (c : smallChains (orderNerveRealizationOpenStar P) (n + 1)) :
    boundary n (orderSmallSingularApproximation P (n + 1) c) =
      orderSmallSingularApproximation P n (smallBoundary (orderNerveRealizationOpenStar P) n c) := by
  change boundary n (orderNerveGradedRealize P (n + 1) (orderTightToNerve P (n + 1) c)) = _
  erw [orderNerveGradedRealize_boundary n (orderTightToNerve_mem_inc (n + 1) c),
    orderTightToNerve_boundary]
  rfl

theorem orderSmallSingularApproximation_zero :
    orderSmallSingularApproximation P 0 = orderSmallSingularApproximation0 := by
  apply orderSmallSingle_spans
  intro σ
  change orderNerveGradedRealize P 0 (orderSmallToNerve0 (orderSmallSingle σ 1)) = _
  erw [orderSmallToNerve0_single, one_smul, orderSmallSingularApproximation0_single]
  have hl : orderNerveVertexList (ComposableArrows.mk₀ (orderSmallChosenVertex σ)) =
      [orderSmallChosenVertex σ] := by simp [orderNerveVertexList, List.ofFn_succ]
  change (orderNerveExplicitSingularMap P).f 0
    (orderNerveGradedDecode 0 (FreeAbelianGroup.of [orderSmallChosenVertex σ])) = _
  erw [orderNerveGradedDecode_of, ← hl, orderNerveGradedDecodeList_vertexList,
    orderNerveExplicitSingularMap_single]
  rfl

end FiniteChains.Comb
namespace FiniteChains.Comb
open TopologicalSingular SingularSubdivision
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
  carrier := fun σ => by
    grind [orderSmallHomotopy0_single]
  on_boundary c := by
    rw [orderSmallHomotopy0_boundary, orderSmallSingularApproximation_zero]
    rfl

theorem orderSmallHomotopyStage_fill {n : ℕ} (s : OrderSmallHomotopyStage P n)
    (σ : OrderSmallSimplex P (n + 1)) :
    ∃ b : Chain (orderNerveRealization P) (n + 2),
      b ∈ orderSingularCarrierChains σ.val (n + 2) ∧
      boundary (n + 1) b = Finsupp.single σ.val 1 -
        orderSmallSingularApproximation P (n + 1) (orderSmallSingle σ 1) -
        s.map (smallBoundary (orderNerveRealizationOpenStar P) n (orderSmallSingle σ 1)) := by
  apply orderSingularCarrierChains_cycle_bounds σ.val σ.property n
  · exact Submodule.sub_mem _
      (Submodule.sub_mem _ (orderSingularCarrierChains_single σ.val 1)
        (orderNerveGradedRealize_supported (n + 1) _ (Nerve.incOn_mono (fun _ h => h.2) (orderTightToNerve_carrier (n + 1) σ))))
      (by
        rw [orderSmallSingle_boundary, map_sum]
        apply Submodule.sum_mem
        intro i _
        rw [map_smul]
        apply Submodule.smul_mem
        exact orderSingularCarrierChains_face σ.val i (n + 1) (s.carrier (orderSmallSimplexFace i σ)))
  · rw [map_sub, map_sub, orderSmallSingularApproximation_boundary, s.on_boundary]
    exact sub_self _

def orderSmallHomotopyStageNextMap {n : ℕ} (s : OrderSmallHomotopyStage P n) :
    smallChains (orderNerveRealizationOpenStar P) (n + 1) →ₗ[ℤ]
      Chain (orderNerveRealization P) (n + 2) :=
  (Finsupp.linearCombination ℤ (fun σ => (orderSmallHomotopyStage_fill s σ).choose)).comp
    (orderSmallChainEquiv P (n + 1)).toLinearMap

theorem orderSmallHomotopyStageNextMap_single {n : ℕ} (s : OrderSmallHomotopyStage P n)
    (σ : OrderSmallSimplex P (n + 1)) :
    orderSmallHomotopyStageNextMap s (orderSmallSingle σ 1) =
      (orderSmallHomotopyStage_fill s σ).choose := by
  have he := (orderSmallChainEquiv P _).apply_symm_apply (Finsupp.single σ 1)
  rw [orderSmallChainEquiv_symm_single] at he
  change (Finsupp.linearCombination ℤ _)
      _ = _
  simp_all

theorem orderSmallHomotopyStageNextMap_boundary {n : ℕ} (s : OrderSmallHomotopyStage P n)
    (c : smallChains (orderNerveRealizationOpenStar P) (n + 1)) :
    boundary (n + 1) (orderSmallHomotopyStageNextMap s c) =
      c.val - orderSmallSingularApproximation P (n + 1) c -
        s.map (smallBoundary (orderNerveRealizationOpenStar P) n c) := DFunLike.congr_fun (by
    apply orderSmallSingle_spans
    intro σ
    simp  [orderSmallHomotopyStageNextMap_single]
    exact (orderSmallHomotopyStage_fill s σ).choose_spec.2 : (boundary _).comp _ =
      (smallChains (orderNerveRealizationOpenStar P) (n + 1)).subtype -
        orderSmallSingularApproximation P (n + 1) -
        s.map.comp (smallBoundary (orderNerveRealizationOpenStar P) n)) c

def orderSmallHomotopyStageNext {n : ℕ} (s : OrderSmallHomotopyStage P n) :
    OrderSmallHomotopyStage P (n + 1) where
  map := orderSmallHomotopyStageNextMap s
  carrier σ := by
    grind [orderSmallHomotopyStageNextMap_single]
  on_boundary c := by
    rw [orderSmallHomotopyStageNextMap_boundary]
    have hd := DFunLike.congr_fun (smallBoundary_squared _ n) c
    aesop

def orderSmallHomotopyStage (P : Type) [PartialOrder P] :
    (n : ℕ) → OrderSmallHomotopyStage P n
  | 0 => orderSmallHomotopyStageZero
  | n + 1 => orderSmallHomotopyStageNext (orderSmallHomotopyStage P n)

def orderSmallHomotopy (P : Type) [PartialOrder P] (n : ℕ) :
    smallChains (orderNerveRealizationOpenStar P) n →ₗ[ℤ]
      Chain (orderNerveRealization P) (n + 1) :=
  (orderSmallHomotopyStage P n).map

/-- A carried chain homotopy from the realized approximation to inclusion, in every degree. -/
theorem orderSmallHomotopy_boundary (n : ℕ)
    (c : smallChains (orderNerveRealizationOpenStar P) (n + 1)) :
    boundary (n + 1) (orderSmallHomotopy P (n + 1) c) =
      c.val - orderSmallSingularApproximation P (n + 1) c -
        orderSmallHomotopy P n (smallBoundary (orderNerveRealizationOpenStar P) n c) :=
  orderSmallHomotopyStageNextMap_boundary _ c

open CategoryTheory
/-- Every positive-degree singular cycle has a homogeneous order-chain representative. -/
theorem orderNerveRealization_cycle_nerveRepresentative (n : ℕ)
    (c : Chain (orderNerveRealization P) (n + 1)) (hc : boundary n c = 0) :
    ∃ z : Nerve.Ch P, z ∈ Nerve.Inc P ∧ Nerve.lengthProjection (n + 2) z = z ∧
      Nerve.bdry z = 0 ∧ ∃ b : Chain (orderNerveRealization P) (n + 2),
        boundary (n + 1) b = c - orderNerveGradedRealize P (n + 1) z := by
  obtain ⟨d, hd, hz, a, ha⟩ := orderNerveRealization_exists_small_cycle P n c hc
  let d' : smallChains (orderNerveRealizationOpenStar P) (n + 1) := ⟨d, hd⟩
  have hd' : smallBoundary (orderNerveRealizationOpenStar P) n d' = 0 := Subtype.ext hz
  obtain ⟨b, hb⟩ := (by
    refine ⟨orderSmallHomotopy P _ d', ?_⟩
    rw [orderSmallHomotopy_boundary, hd', map_zero, sub_zero] : ∃ b : Chain (orderNerveRealization P) (n + 2),
      boundary (n + 1) b = d'.val - orderSmallSingularApproximation P (n + 1) d')
  refine ⟨orderTightToNerve P (n + 1) d', orderTightToNerve_mem_inc _ _,
    orderTightToNerve_length _ _, ?_, b - a, ?_⟩
  · rw [orderTightToNerve_boundary, hd', map_zero]
  · rw [map_sub, hb, ha]
    change d - orderNerveGradedRealize P (n + 1) (orderTightToNerve P (n + 1) d') - (d - c) = _
    abel

end FiniteChains.Comb
namespace FiniteChains.Comb
open CategoryTheory AlgebraicTopology TopologicalSingular
/-- The realization unit is surjective on every positive singular homology group. -/
theorem orderNerveExplicitSingularHomology_epi (P : Type) [PartialOrder P] (n : ℕ) :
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

theorem orderNerveSingularH2Comparison_factor (P : Type) [PartialOrder P] :
    orderNerveSingularH2Comparison P =
      HomologicalComplex.homologyMap (orderNerveExplicitSingularMap P) 2 ≫
        (homologyMathlibIso (orderNerveRealization P) 2).hom := by
  have he : orderNerveExplicitSingularMap P ≫ (complexMathlibIso (orderNerveRealization P)).hom =
      orderNerveRealizationChainComparison P ≫
        (FiniteChains.freeSingularChainComplexIso (orderNerveRealization P)).hom := by
    simp [orderNerveExplicitSingularMap, complexMathlibIso, Category.assoc]
  change (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 2).map
      (orderNerveRealizationChainComparison P) ≫
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 2).map
        (FiniteChains.freeSingularChainComplexIso (orderNerveRealization P)).hom =
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 2).map
      (orderNerveExplicitSingularMap P) ≫
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 2).map
        (complexMathlibIso (orderNerveRealization P)).hom
  erw [← Functor.map_comp, ← Functor.map_comp, he]

theorem orderNerveSingularH2Comparison_epi (P : Type) [PartialOrder P] :
    Epi (orderNerveSingularH2Comparison P) := by
  erw [orderNerveSingularH2Comparison_factor]
  letI := orderNerveExplicitSingularHomology_epi P 1
  infer_instance

/-- A zero cellular pushdown annihilates every actual singular second-homology
class, without any remaining comparison-image hypothesis. -/
theorem orderNerveSingularH2Map_zero_of_orderH2Map_zero {P Q : Type}
    [PartialOrder P] [PartialOrder Q] (f : P → Q) (hf : Monotone f)
    (hzero : orderNerveH2Map f hf = 0) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (orderNerveRealizationMap f hf)) = 0 := by
  letI := orderNerveSingularH2Comparison_epi P
  apply (cancel_epi (orderNerveSingularH2Comparison P)).mp
  erw [orderNerveSingularH2Comparison_pushdown_zero f hf hzero, Limits.comp_zero]

/-- The canonical realization comparison is injective on every positive
singular homology group. -/
theorem orderNerveExplicitSingularHomology_mono (P : Type) [PartialOrder P] (n : ℕ) :
    Mono (HomologicalComplex.homologyMap (orderNerveExplicitSingularMap P) (n + 1)) := by
  unfold HomologicalComplex.homologyMap HomologicalComplex.shortComplexFunctor
  apply shortComplex_homologyMap_mono_of_reflects_boundaries
  intro c hc hb
  change ComposableArrows P (n + 1) →₀ ℤ at c
  change (AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P)).d _
    ((ComplexShape.down ℕ).next _) c = 0 at hc
  rw [ChainComplex.next_nat_succ, AlternatingFaceMapComplex.obj_d_eq] at hc
  change ∃ b : _,
    (complex _).d ((ComplexShape.down ℕ).prev _) _ b = _ at hb
  rw [ChainComplex.prev] at hb
  obtain ⟨b, hb⟩ := hb
  rw [complex_d] at hb
  obtain ⟨a, ha⟩ := orderNerveExplicitSingular_reflects_boundaries n c hc b hb
  change ∃ a : _,
    (AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P)).d
      ((ComplexShape.down ℕ).prev _) _ a = c
  rw [ChainComplex.prev]
  refine ⟨a, ?_⟩
  rwa [AlternatingFaceMapComplex.obj_d_eq]

/-- An actual isomorphism, with the original natural comparison as forward map. -/
def orderCellSingularH2Equiv (P : Type) [PartialOrder P] :
    OrderNerveH2 P ≃ₗ[ℤ]
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
        (orderNerveRealization P)) :=
  LinearEquiv.ofBijective (orderCellSingularH2Map P)
    ⟨((ModuleCat.mono_iff_injective _).mp (by
          rw [orderNerveSingularH2Comparison_factor]
          letI := orderNerveExplicitSingularHomology_mono P 1
          infer_instance : Mono (orderNerveSingularH2Comparison P))).comp (mathlibOrderNerveComplexH2Equiv P).injective, by
            intro x
            obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective _).mp (orderNerveSingularH2Comparison_epi P) x
            obtain ⟨z, rfl⟩ := (mathlibOrderNerveComplexH2Equiv P).surjective y
            exact ⟨z, hy⟩⟩

theorem orderCellSingularH2Equiv_natural {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (f : P → Q) (hf : Monotone f) (z : OrderNerveH2 P) :
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (orderNerveRealizationMap f hf)).hom (orderCellSingularH2Equiv P z)) =
        orderCellSingularH2Equiv Q (orderNerveH2Map f hf z) :=
  orderCellSingularH2Map_natural f hf z

def orderNervePositiveSingularHomologyIso (P : Type) [PartialOrder P] (n : ℕ) :
    (AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P)).homology (n + 1) ≅
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj (ModuleCat.of ℤ ℤ)).obj
        (orderNerveRealization P)) := by
  letI := (by
    letI := orderNerveExplicitSingularHomology_mono P n
    letI := orderNerveExplicitSingularHomology_epi P n
    exact isIso_of_mono_of_epi _ : IsIso (HomologicalComplex.homologyMap (orderNerveExplicitSingularMap P) (n + 1)))
  exact asIso (HomologicalComplex.homologyMap (orderNerveExplicitSingularMap P) (n + 1)) ≪≫
    homologyMathlibIso (orderNerveRealization P) (n + 1)

end FiniteChains.Comb
namespace FiniteChains.Comb
open CategoryTheory AlgebraicTopology
theorem orderH2Map_zero_of_orderNerveSingularH2Map_zero {P Q : Type}
    [PartialOrder P] [PartialOrder Q] (f : P → Q) (hf : Monotone f)
    (hz : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (orderNerveRealizationMap f hf)) = 0) : orderNerveH2Map f hf = 0 := by
  apply LinearMap.ext
  intro z
  apply (orderCellSingularH2Equiv Q).injective
  rw [← orderCellSingularH2Equiv_natural f hf, hz]
  exact (orderCellSingularH2Equiv Q).map_zero.symm

open CategoryTheory.Category CategoryTheory.Limits Simplicial
/-! Actual singular homology vanishes above the dimension of the order nerve. -/

/-- The dimension bound controls the precise singular homology used in Challenge. -/
theorem orderNerve_singularHomology_isZero_of_dimension (P : Type) [PartialOrder P]
    (d n : ℕ) [(nerve P).HasDimensionLE d] (hn : d < n) :
    Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ ℤ)).obj (orderNerveRealization P)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (Nat.zero_le d |>.trans_lt hn))
  exact (by
    let K := AlternatingFaceMapComplex.obj ((nerve P) ⋙ ModuleCat.free ℤ)
    let p : K ⟶ K := DoldKan.PInfty
    have hz : HomologicalComplex.homologyMap p k.succ = 0 := by
      erw [← cancel_epi (K.homologyπ k.succ)]
      have hc : HomologicalComplex.cyclesMap p k.succ = 0 := by
        erw [← cancel_mono (K.iCycles k.succ), HomologicalComplex.cyclesMap_i, (by
          apply ModuleCat.hom_ext
          ext c
          change _ = 0
          induction c using Finsupp.induction_linear with
          | zero => exact map_zero _
          | add c e hc he => erw [map_add, hc, he, add_zero]
          | single s r =>
            obtain ⟨m, hm, θ, y, rfl⟩ := (by
              erw [(nerve P).degenerate_eq_top_of_hasDimensionLT d.succ k.succ hn]
              trivial : s ∈ (nerve P).degenerate k.succ)
            simpa [ModuleCat.free] using (congrArg (fun f => f.hom (Finsupp.single y r)) (DoldKan.degeneracy_comp_PInfty ((nerve P) ⋙ ModuleCat.free ℤ) k.succ θ (fun hθ => (not_le_of_gt hm) (SimplexCategory.len_le_of_mono θ)))) : (DoldKan.PInfty (X := (nerve P) ⋙ ModuleCat.free ℤ)).f k.succ = 0),
          zero_comp, comp_zero]
      simp_all
    apply (IsZero.iff_id_eq_zero _).mpr
    have hh := (DoldKan.homotopyPInftyToId ((nerve P) ⋙ ModuleCat.free ℤ)).homologyMap_eq k.succ
    aesop : Limits.IsZero ((AlternatingFaceMapComplex.obj ((nerve P) ⋙ ModuleCat.free ℤ)).homology k.succ)).of_iso
    (orderNervePositiveSingularHomologyIso P k).symm

end FiniteChains.Comb
namespace FiniteChains.Davis.Genus
open RACG Mirror Comb PresModel BlockFamily
open scoped Classical
/-!
Actual group-ring polygon coefficients for the named quotient's surface cover.
The pole-fibre parametrization is proved from regularity of the genuine
universal cover. No group-faithfulness or sheet-parametrization premise is used.

Written proof terms; no Lean verification has been run.
-/
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (q : ℕ) [NeZero q] (u : Fin q × Bool → FreeGroup α)

abbrev NamedPolygonDeckGroup :=
  Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)

/-- The genuine deck action on the first coordinate of the actual surface
pullback cover; the surface cell itself remains fixed. -/
def namedSurfaceDeck (g : NamedPolygonDeckGroup ρ q u) :
    NamedSurfaceCover ρ q u ≃o NamedSurfaceCover ρ q u where
  toFun p := ⟨(uOrderDeck g p.1.1, p.1.2), (uOrderDeck_end g p.1.1).trans p.2⟩
  invFun p := ⟨(uOrderDeck g⁻¹ p.1.1, p.1.2), (uOrderDeck_end g⁻¹ p.1.1).trans p.2⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change deckV g⁻¹ (deckV g p.1.1) = p.1.1
      rw [← deckV_mul, inv_mul_cancel, deckV_one]
    · rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change deckV g (deckV g⁻¹ p.1.1) = p.1.1
      rw [← deckV_mul, mul_inv_cancel, deckV_one]
    · rfl
  map_rel_iff' {p r} := by
    exact and_congr (uOrderDeckOrderIso g).map_rel_iff Iff.rfl

@[simp] theorem namedSurfaceDeck_projection (g : NamedPolygonDeckGroup ρ q u)
    (p : NamedSurfaceCover ρ q u) :
    namedSurfaceProjection ρ q u (namedSurfaceDeck ρ q u g p) =
      namedSurfaceProjection ρ q u p := rfl

@[simp] theorem namedSurfaceDeck_one (p : NamedSurfaceCover ρ q u) :
    namedSurfaceDeck ρ q u 1 p = p := by
  apply Subtype.ext
  exact Prod.ext (deckV_one p.1.1) rfl

theorem namedSurfaceDeck_mul (g h : NamedPolygonDeckGroup ρ q u)
    (p : NamedSurfaceCover ρ q u) :
    namedSurfaceDeck ρ q u (g * h) p =
      namedSurfaceDeck ρ q u g (namedSurfaceDeck ρ q u h p) := by
  apply Subtype.ext
  exact Prod.ext (deckV_mul g h p.1.1) rfl

abbrev NamedPolygonPole := PolygonCoverPole (gc q) (namedSurfaceProjection ρ q u)

/-- One actual pole lift, chosen from the proved surjectivity of the actual
surface projection. -/
def namedPolygonPole : NamedPolygonPole ρ q u :=
  ⟨Classical.choose ((namedSurfaceProjection_isPosetCover ρ q u).surj (cC (gc q))),
    Classical.choose_spec ((namedSurfaceProjection_isPosetCover ρ q u).surj (cC (gc q)))⟩

def namedPolygonPoleOrbit (g : NamedPolygonDeckGroup ρ q u) : NamedPolygonPole ρ q u :=
  ⟨namedSurfaceDeck ρ q u g (namedPolygonPole ρ q u).1, (namedPolygonPole ρ q u).2⟩

/-- The actual quotient fundamental group, rather than any hypothesized block
embedding, indexes the complete pole fibre. -/
def namedPolygonPoleEquiv : NamedPolygonDeckGroup ρ q u ≃ NamedPolygonPole ρ q u :=
  Equiv.ofBijective (namedPolygonPoleOrbit ρ q u) (by
    constructor
    · intro g h he
      have hfirst := congrArg (fun p : NamedPolygonPole ρ q u => p.1.1.1) he
      change deckV g (namedPolygonPole ρ q u).1.1.1 =
        deckV h (namedPolygonPole ρ q u).1.1.1 at hfirst
      obtain ⟨d, _, hd⟩ := (isRegular_univProj
        (X := orderCx (namedQuotientPos ρ q u)) (x₀ := namedQuotientBase ρ q u)).simply_transitive
        (namedPolygonPole ρ q u).1.1.1
        (deckV g (namedPolygonPole ρ q u).1.1.1)
        (endV_deckV g (namedPolygonPole ρ q u).1.1.1).symm
      exact (hd g rfl).trans (hd h hfirst.symm).symm
    · intro v
      let v₀ := namedPolygonPole ρ q u
      have hcell : v₀.1.1.2 = v.1.1.2 := v₀.2.trans v.2.symm
      have hend : uOrderEnd v₀.1.1.1 = uOrderEnd v.1.1.1 :=
        v₀.1.2.trans ((congrArg (fun x =>
          qNew (att := namedAtt ρ q u) (namedSurfaceLabel ρ q u x)) hcell).trans v.1.2.symm)
      obtain ⟨g, hg, _⟩ := (isRegular_univProj
        (X := orderCx (namedQuotientPos ρ q u)) (x₀ := namedQuotientBase ρ q u)).simply_transitive
        v₀.1.1.1 v.1.1.1 hend
      refine ⟨g, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext hg hcell)

@[simp] theorem namedPolygonPoleEquiv_apply (g : NamedPolygonDeckGroup ρ q u) :
    (namedPolygonPoleEquiv ρ q u g).1 =
      namedSurfaceDeck ρ q u g (namedPolygonPole ρ q u).1 := rfl

@[simp] theorem namedPolygonPoleEquiv_one :
    namedPolygonPoleEquiv ρ q u 1 = namedPolygonPole ρ q u := by
  aesop

/-- Rebase the actual sheet coordinates at any prescribed actual pole. This
allows the reference pole to be transported from the pre-substitution cover. -/
def namedPolygonPoleEquivAt (v : NamedPolygonPole ρ q u) :
    NamedPolygonDeckGroup ρ q u ≃ NamedPolygonPole ρ q u :=
  (Equiv.mulRight ((namedPolygonPoleEquiv ρ q u).symm v)).trans
    (namedPolygonPoleEquiv ρ q u)

@[simp] theorem namedPolygonPoleEquivAt_one (v : NamedPolygonPole ρ q u) :
    namedPolygonPoleEquivAt ρ q u v 1 = v := by
  simp [namedPolygonPoleEquivAt]

def namedPolygonCoefficientAt (v : NamedPolygonPole ρ q u)
    (c : StrictOrdTri (NamedSurfaceCover ρ q u) →₀ ℤ) :
    MonoidAlgebra ℤ (NamedPolygonDeckGroup ρ q u) :=
  polygonCoverGroupCoefficient (gc q) (namedSurfaceProjection ρ q u)
    (namedSurfaceProjection_isPosetCover ρ q u) (namedPolygonPoleEquivAt ρ q u v).symm c

def namedPolygonFillingAt (v : NamedPolygonPole ρ q u) :
    StrictOrdTri (NamedSurfaceCover ρ q u) →₀ ℤ :=
  polygonCoverFilling (gc q) (namedSurfaceProjection ρ q u)
    (namedSurfaceProjection_isPosetCover ρ q u) v

def namedPolygonMultipleAt (v : NamedPolygonPole ρ q u) :
    MonoidAlgebra ℤ (NamedPolygonDeckGroup ρ q u) →ₗ[ℤ]
      (StrictOrdTri (NamedSurfaceCover ρ q u) →₀ ℤ) :=
  (Finsupp.linearCombination ℤ (fun g => chain2
    (strictOrderCxMap (namedSurfaceDeck ρ q u g) (namedSurfaceDeck ρ q u g).strictMono)
    (namedPolygonFillingAt ρ q u v))).comp (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

/-- The actual scalar reconstruction can be based at the particular pole
arising from the chosen pre-substitution geometric reference. -/
theorem namedPolygon_reconstruct_at_pole (v : NamedPolygonPole ρ q u)
    (c : StrictOrdTri (NamedSurfaceCover ρ q u) →₀ ℤ)
    (hrel : PolygonRelativeChain (gc q) (namedSurfaceProjection ρ q u) c) :
    c = namedPolygonMultipleAt ρ q u v (namedPolygonCoefficientAt ρ q u v c) :=
  polygonRelative_eq_deck_sum _ _
    _ (genus_polygonData q)
    _ (namedSurfaceDeck_projection ρ q u)
    v _ fun g => by
      change (namedPolygonPoleEquiv ρ q u (g * (namedPolygonPoleEquiv ρ q u).symm v)).1 = _
      rw [namedPolygonPoleEquiv_apply, namedSurfaceDeck_mul]
      have he := congrArg Subtype.val ((namedPolygonPoleEquiv ρ q u).apply_symm_apply v)
      rw [namedPolygonPoleEquiv_apply] at he
      grind c hrel

end FiniteChains.Davis.Genus
namespace FiniteChains.Davis.Genus
open RACG Mirror Comb PresModel BlockFamily Nerve
open scoped Classical
/-! Old-chain corrections with coefficients in the entire quotient deck
group. This keeps the polygon scalar in its original ring until every
spine and marking coordinate has been recovered. Awaiting Lean verification. -/
variable (q : ℕ) [NeZero q] {α Jr : Type}
  (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (u : Fin q × Bool → FreeGroup α)

abbrev QuotientMarkingGroup :=
  Pi1 (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)

def allQuotientMarkingCorrection (g : QuotientMarkingGroup q ρ u) (i : Fin q × Bool) :
    (uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).F →₀ ℤ :=
  (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
    (chain2 (oldCoverToNamedQuotient q ρ u) (spineOldMarkingCorrection q i))

def allQuotientMarkingCorrections :
    ((QuotientMarkingGroup q ρ u × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      ((uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).F →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun x => allQuotientMarkingCorrection q ρ u x.1 x.2)

theorem allQuotientMarkingCorrections_translate (g : QuotientMarkingGroup q ρ u)
    (c : (QuotientMarkingGroup q ρ u × (Fin q × Bool)) →₀ ℤ) :
    allQuotientMarkingCorrections q ρ u (ReceivedTree.translateCellChain g c) =
      (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
        (allQuotientMarkingCorrections q ρ u c) := by
  induction c using Finsupp.induction_linear with
  | zero => rfl
  | add c d hc hd =>
      simp  [ReceivedTree.translateCellChain, Finsupp.mapDomain_add] at hc hd ⊢
      grind
  | single x n =>
      erw [ReceivedTree.translateCellChain]
      simp  [allQuotientMarkingCorrections, allQuotientMarkingCorrection, DeckAction.faceChains_mul]

theorem allQuotientMarkingCorrections_multiply
    (w : MonoidAlgebra ℤ (QuotientMarkingGroup q ρ u))
    (c : (QuotientMarkingGroup q ρ u × (Fin q × Bool)) →₀ ℤ) :
    allQuotientMarkingCorrections q ρ u (ReceivedTree.multiplyCellChain c w) =
      Finsupp.linearCombination ℤ (fun g =>
        (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
          (allQuotientMarkingCorrections q ρ u c)) w.coeff := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add w z hw hz => simp_all
  | single g n =>
      simp only [ReceivedTree.multiplyCellChain, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, MonoidAlgebra.coeffLinearEquiv_apply,
        MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]
      erw [map_smul,
        allQuotientMarkingCorrections_translate]

/-- Consequently the correction cancels from the relative difference as an
equality of actual two-chains, before applying old-cover faithfulness. -/
theorem allQuotientCorrection_cancel_difference
    (w : MonoidAlgebra ℤ (QuotientMarkingGroup q ρ u))
    (c d : (QuotientMarkingGroup q ρ u × (Fin q × Bool)) →₀ ℤ)
    (x y : (uCover (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).F →₀ ℤ)
    (h : allQuotientSurfaceMarkingChains q ρ u c =
      Finsupp.linearCombination ℤ (fun g => chain1
        ((univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).cellHom g)
        (allQuotientSurfaceMarkingChains q ρ u d)) w.coeff) :
    (x - allQuotientMarkingCorrections q ρ u c) -
      Finsupp.linearCombination ℤ (fun g =>
        (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
          (y - allQuotientMarkingCorrections q ρ u d)) w.coeff =
    x - Finsupp.linearCombination ℤ (fun g =>
      (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g y) w.coeff := by
  erw [(by
    clear h
    induction w using MonoidAlgebra.induction_linear with
    | zero => simp
    | add w z hw hz => erw [MonoidAlgebra.coeff_add, map_add, map_add, map_add, hw, hz]; abel
    | single g n => simp  [smul_sub] : Finsupp.linearCombination ℤ _ w.coeff =
      Finsupp.linearCombination ℤ (fun g =>
        (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g y) w.coeff -
      Finsupp.linearCombination ℤ (fun g =>
        (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
          (allQuotientMarkingCorrections q ρ u d)) w.coeff), ← (by
            erw [← allQuotientSurfaceMarkingChains_multiply] at h
            erw [allQuotientSurfaceMarkingChains_injective q ρ u h,
              allQuotientMarkingCorrections_multiply] : allQuotientMarkingCorrections q ρ u c =
      Finsupp.linearCombination ℤ (fun g =>
        (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
          (allQuotientMarkingCorrections q ρ u d)) w.coeff)]
  abel

variable (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

theorem quotientMarkingCorrections_factor
    (c : (PresGroup (substPresF ρ (finiteSpineWordBlock q u)) × (Fin q × Bool)) →₀ ℤ) :
    quotientMarkingCorrections q ρ u hrho c =
      allQuotientMarkingCorrections q ρ u
        (Finsupp.mapDomain (fun x => (finiteSpineToQuotient ρ q u hrho x.1, x.2)) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp  [Finsupp.mapDomain_add, hc, hd]
  | single x n =>
      simp [quotientMarkingCorrections, allQuotientMarkingCorrections, quotientMarkingCorrection, allQuotientMarkingCorrection]

/-- Reflect the same polygon scalar on both parts of the named relation
vector at once. This avoids choosing unrelated scalars for faces and markings. -/
theorem quotientNamedCoefficients_reflect_multiple
    (β γ : NamedSpineRel q → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (finiteSpineWordBlock q u))))
    (w : MonoidAlgebra ℤ (QuotientMarkingGroup q ρ u))
    (hf : Finsupp.mapDomain (fun x => (finiteSpineToQuotient ρ q u hrho x.1, x.2))
        ((ReceivedTree.cellCoordinates (SpinePresentationRel q)).symm (fun j => β (Sum.inl j))) =
      ReceivedTree.multiplyCellChain
        (Finsupp.mapDomain (fun x => (finiteSpineToQuotient ρ q u hrho x.1, x.2))
          ((ReceivedTree.cellCoordinates (SpinePresentationRel q)).symm (fun j => γ (Sum.inl j)))) w)
    (hm : Finsupp.mapDomain (fun x => (finiteSpineToQuotient ρ q u hrho x.1, x.2))
        ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm (fun i => β (Sum.inr i))) =
      ReceivedTree.multiplyCellChain
        (Finsupp.mapDomain (fun x => (finiteSpineToQuotient ρ q u hrho x.1, x.2))
          ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm (fun i => γ (Sum.inr i)))) w) :
    ∃ a : MonoidAlgebra ℤ (PresGroup (substPresF ρ (finiteSpineWordBlock q u))),
      ∀ m, β m = a * γ m := by
  apply finiteSpineCoefficientMap_reflect_multiple ρ q u hrho β γ w
  intro m
  cases m with
  | inl j =>
      simpa  [ReceivedTree.cellCoefficient_map_group,
        ReceivedTree.cellCoefficient_multiply, ReceivedTree.cellCoefficient_coordinates_symm,
        finiteSpineCoefficientMap] using (congrArg (ReceivedTree.cellCoefficient j) hf)
  | inr i =>
      simpa  [ReceivedTree.cellCoefficient_map_group,
        ReceivedTree.cellCoefficient_multiply, ReceivedTree.cellCoefficient_coordinates_symm,
        finiteSpineCoefficientMap] using (congrArg (ReceivedTree.cellCoefficient i) hm)

end FiniteChains.Davis.Genus
namespace FiniteChains.Davis.Genus
open RACG Mirror Comb
open scoped Classical
/-! The pre-substitution correction uses precisely the old marking corrections
already used after substitution. Pending final Lean verification. -/
variable (q : ℕ) [NeZero q]

theorem universalOldBasePath :
    IsPath (spineOldCx q).src (spineOldCx q).tgt []
      (universalSpineOldBase q) (spineOldBase q) := universalSpineOldBase_eq q

def universalOldBaseTransport :
    Hom (uCover (spineOldCx q) (spineOldBase q))
      (uCover (spineOldCx q) (universalSpineOldBase q)) :=
  uCoverPathTransport (universalOldBasePath q)

def universalSpineMarkingChains :
    ((PresGroup (namedSpinePresentation q) × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      ((uCover (spineOldCx q) (universalSpineOldBase q)).E →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun x => pathChain (uLiftPath (spineOldMarking q x.2)
    (deckV (universalSpineOldReceiver q x.1) (UV.base (spineOldCx q) (universalSpineOldBase q)))))

def universalSurfaceMarkingChains :
    ((PresGroup (namedSpinePresentation q) × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      ((uCover (spineOldCx q) (universalSpineOldBase q)).E →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun x => pathChain (uLiftPath (surfaceOldMarking q x.2)
    (deckV (universalSpineOldReceiver q x.1) (UV.base (spineOldCx q) (universalSpineOldBase q)))))

def universalOldMarkingCorrection (g : PresGroup (namedSpinePresentation q)) (i : Fin q × Bool) :
    (uCover (spineOldCx q) (universalSpineOldBase q)).F →₀ ℤ :=
  (univDeck (spineOldCx q) (universalSpineOldBase q)).faceChains
    (universalSpineOldReceiver q g)
    (chain2 (universalOldBaseTransport q) (spineOldMarkingCorrection q i))

theorem universalOldMarkingCorrection_boundary
    (g : PresGroup (namedSpinePresentation q)) (i : Fin q × Bool) :
    Comb.bdry2 _ (universalOldMarkingCorrection q g i) =
      pathChain (uLiftPath (spineOldMarking q i)
        (deckV (universalSpineOldReceiver q g) (UV.base (spineOldCx q) (universalSpineOldBase q)))) -
      pathChain (uLiftPath (surfaceOldMarking q i)
        (deckV (universalSpineOldReceiver q g) (UV.base (spineOldCx q) (universalSpineOldBase q)))) := by
  erw [DeckAction.faceChains_boundary, bdry2_chain2,
    spineOldMarkingCorrection_boundary, map_sub, map_sub]
  have hp : IsPath (spineOldCx q).src (spineOldCx q).tgt (spineOldMarking q i)
      (endV (UV.base (spineOldCx q) (universalSpineOldBase q))) (universalSpineOldBase q) := by
    erw [endV_base, universalSpineOldBase_eq]
    exact spineOldMarking_isPath q i
  have hs : IsPath (spineOldCx q).src (spineOldCx q).tgt (surfaceOldMarking q i)
      (endV (UV.base (spineOldCx q) (universalSpineOldBase q))) (universalSpineOldBase q) := by
    erw [endV_base, universalSpineOldBase_eq]
    exact surfaceOldMarking_isPath q i
  erw [universalOldBaseTransport,
    uCoverPathTransport_pathChain _ _ (spineOldMarking_isPath q i),
    uCoverPathTransport_pathChain _ _ (surfaceOldMarking_isPath q i)]
  erw [univDeck_pathChain _ _ _ hp,
    univDeck_pathChain _ _ _ hs]

def universalOldMarkingCorrections :
    ((PresGroup (namedSpinePresentation q) × (Fin q × Bool)) →₀ ℤ) →ₗ[ℤ]
      ((uCover (spineOldCx q) (universalSpineOldBase q)).F →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun x => universalOldMarkingCorrection q x.1 x.2)

theorem universalOldMarkingCorrections_boundary
    (c : (PresGroup (namedSpinePresentation q) × (Fin q × Bool)) →₀ ℤ) :
    Comb.bdry2 _ (universalOldMarkingCorrections q c) =
      universalSpineMarkingChains q c - universalSurfaceMarkingChains q c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    erw [map_add, map_add, hc, hd, map_add, map_add]
    abel
  | single x n =>
    simp  [universalOldMarkingCorrections, universalSpineMarkingChains,
      universalSurfaceMarkingChains, universalOldMarkingCorrection_boundary, smul_sub]

theorem universalSpine_marking_path (i : Fin q × Bool) :
    mapPath (universalSpineToOld q) (treeMarkedSpineLoop q i).1 = spineOldMarking q i := by
  erw [← mapPath_comp, markedSpineLoop_inclusion]
  rfl

theorem universalSpine_receiver_root (g : PresGroup (namedSpinePresentation q)) :
    ReceivedTree.receiverVertex (markedSpineTree q) (universalSpineToOld q)
      (universalSpineOldReceiver q) g (markedSpineTree q).root =
        deckV (universalSpineOldReceiver q g) (UV.base (spineOldCx q) (universalSpineOldBase q)) := by
  simp  [ReceivedTree.receiverVertex, SpanningTree.mappedTreeReference]

theorem universalSpineMarkingChains_eq
    (c : (PresGroup (namedSpinePresentation q) × (Fin q × Bool)) →₀ ℤ) :
    chain1 (universalNamedSpineComparison q)
      (ReceivedTree.markedChainMap (markedSpineTree q) (universalSpineWordReceiver q)
        (fun i => (treeMarkedSpineLoop q i).1) c) = universalSpineMarkingChains q c := by
  erw [ReceivedTree.comparison_markedChainMap]
  simp [ReceivedTree.geometricMarkedChainMap, universalSpineMarkingChains, universalSpine_marking_path, universalSpine_receiver_root]

def universalReferenceMarkingCoefficients :
    (PresGroup (namedSpinePresentation q) × (Fin q × Bool)) →₀ ℤ :=
  (ReceivedTree.cellCoordinates (Fin q × Bool)).symm (namedSpineSurfaceMarkingCoefficient q)

def universalReferenceOldChain :
    (uCover (spineOldCx q) (universalSpineOldBase q)).F →₀ ℤ :=
  universalOldPolygonChain q + universalOldMarkingCorrections q (universalReferenceMarkingCoefficients q)

/-- Once the exact polygon boundary is read in marked Fox coordinates, the
prescribed old class has precisely the original received-spine boundary. -/
theorem universalReferenceOldChain_boundary
    (hpolygon : Comb.bdry2 _ (universalOldPolygonChain q) =
      universalSurfaceMarkingChains q (universalReferenceMarkingCoefficients q)) :
    Comb.bdry2 _ (universalReferenceOldChain q) =
      chain1 (universalNamedSpineComparison q)
        (ReceivedTree.markedChain (markedSpineTree q) (universalSpineWordReceiver q)
          (treeMarkedSpineLoop q) (namedSpineSurfaceMarkingCoefficient q)) := by
  erw [universalSpineMarkingChains_eq]
  erw [map_add, hpolygon, universalOldMarkingCorrections_boundary]
  aesop

/-! Genuine old-block cover chains correcting the surviving-spine marking to its surface loop. -/
abbrev markingOldCover :=
  uCover (orderCx (QOld (cmpRel (GenusVertex q)))) (posQCube (gBase q))

/-- The marking correction is supported on actual old-block cover faces. -/
theorem exists_lifted_marking_correction (x : Fin q × Bool) :
    ∃ d : (markingOldCover q).F →₀ ℤ,
      Comb.bdry2 (fullCubeMarkCover q)
        (chain2 (univLift _ (oldToFullCube q) (posQCube (gBase q))) d) =
      pathChain (uLiftPath (mapPath (markedSpineToFullCube q) (markedSpineLoop q x).1)
        (UV.base _ (fullCubeMarkBase q))) -
      pathChain (uLiftPath (mapPath (orderCxMap (surfaceFullCube (cmpRel (GenusVertex q)))
        (surfaceFullCube_monotone _)) (gSig q (x.1.val, x.2)))
        (UV.base _ (fullCubeMarkBase q))) := by
  obtain ⟨d, hd⟩ := @exists_mapped_lifted_homotopy_chain
    _ _
    _ (oldToFullCube q)
    (UV.base (orderCx (QOld _)) (posQCube _))
    _
    _
    (posQCube (gBase q)) ((spineMarkedLoop_toOld_htpy q x).symm.isPath
    (isPath_mapPath _ (isPath_gSig q (x.1.val, x.2)))) (spineMarkedLoop_toOld_htpy q x)
  refine ⟨d, ?_⟩
  have he1 : mapPath (oldToFullCube q)
      (mapPath (genusSpineToOld q) (spineMarkedLoop q x).1) =
      mapPath (markedSpineToFullCube q) (markedSpineLoop q x).1 := by
    convert congrArg (fun p => mapPath _
      (mapPath (genusSpineToOld q) p)) (markedSpineLoop_inclusion q x).symm using 1 <;>
      simp  [markedSpineToFullCube, mapPath, Hom.comp, Function.comp_def]
  aesop

def liftedMarkingCorrection (x : Fin q × Bool) :
    (markingOldCover q).F →₀ ℤ :=
  Classical.choose (exists_lifted_marking_correction q x)

theorem liftedMarkingCorrection_boundary (x : Fin q × Bool) :
    Comb.bdry2 (fullCubeMarkCover q)
      (chain2 (univLift _ (oldToFullCube q) (posQCube (gBase q)))
        (liftedMarkingCorrection q x)) =
    pathChain (uLiftPath (mapPath (markedSpineToFullCube q) (markedSpineLoop q x).1)
      (UV.base _ (fullCubeMarkBase q))) -
    pathChain (uLiftPath (mapPath (orderCxMap (surfaceFullCube (cmpRel (GenusVertex q)))
      (surfaceFullCube_monotone _)) (gSig q (x.1.val, x.2)))
      (UV.base _ (fullCubeMarkBase q))) :=
  Classical.choose_spec (exists_lifted_marking_correction q x)

/-! Controlled cap fillings in the actual full cube universal cover. -/
def markingCornerLift :
    UV (orderCx (QCube (cmpRel (GenusVertex q)))) (fullCubeMarkBase q) :=
  extend (coneRadial (surfaceFullCube (cmpRel (GenusVertex q)))
    (positiveCorner _) (positiveCorner_le_surface _) (gBase q), false)
    (UV.base _ (fullCubeMarkBase q))

theorem markingCornerLift_end : endV (markingCornerLift q) =
    positiveCorner (cmpRel (GenusVertex q)) :=
  endV_extend (by rfl)

theorem markingCornerLift_reference_base :
    coneCoverReference (surfaceFullCube (cmpRel (GenusVertex q)))
      (positiveCorner _) (positiveCorner_le_surface _) (markingCornerLift q) (gBase q) =
      UV.base _ (fullCubeMarkBase q) := (extend_revGerm 
    
    (eb := (_, false)) (by rfl))

def markingCoverConeFan (x : Fin q × Bool) : (fullCubeMarkCover q).F →₀ ℤ :=
  coneCoverFan (surfaceFullCube (cmpRel (GenusVertex q))) (surfaceFullCube_monotone _)
    (positiveCorner _) (positiveCorner_le_surface _) (markingCornerLift q)
    (markingCornerLift_end q) (pathChain (gSig q (x.1.val, x.2)))

theorem markingCoverConeFan_boundary (x : Fin q × Bool) :
    Comb.bdry2 (fullCubeMarkCover q) (markingCoverConeFan q x) =
      pathChain (uLiftPath (mapPath (orderCxMap (surfaceFullCube (cmpRel (GenusVertex q)))
        (surfaceFullCube_monotone _)) (gSig q (x.1.val, x.2)))
        (UV.base _ (fullCubeMarkBase q))) := by
  erw [coneCoverFan_loop_lift_boundary _ _ _ _ _ _
    (isPath_gSig q (x.1.val, x.2)), markingCornerLift_reference_base]

def markingOldImage (x : Fin q × Bool) : (fullCubeMarkCover q).F →₀ ℤ :=
  chain2 (univLift _ (oldToFullCube q) (posQCube (gBase q))) (liftedMarkingCorrection q x)

def controlledCoverCap (x : Fin q × Bool) : (fullCubeMarkCover q).F →₀ ℤ :=
  markingOldImage q x + markingCoverConeFan q x

/-- The old-cover correction and the controlled cone fan fill the exact lifted cap loop. -/
theorem controlledCoverCap_boundary (x : Fin q × Bool) :
    Comb.bdry2 (fullCubeMarkCover q) (controlledCoverCap q x) =
      pathChain (uLiftPath (mapPath (markedSpineToFullCube q) (markedSpineLoop q x).1)
        (UV.base _ (fullCubeMarkBase q))) := by
  erw [map_add, liftedMarkingCorrection_boundary, markingCoverConeFan_boundary]
  abel

/-- Its projection splits into old-block faces and the explicit positive-corner cone fan. -/
theorem controlledCoverCap_hurewicz (x : Fin q × Bool) :
    hurewicz _ (fullCubeMarkBase q) (controlledCoverCap q x) =
      chain2 (oldToFullCube q) (hurewicz _ (posQCube (gBase q)) (liftedMarkingCorrection q x)) +
        surfaceCornerFan (cmpRel (GenusVertex q)) (pathChain (gSig q (x.1.val, x.2))) := by
  erw [map_add]
  apply congrArg₂ _
  · exact hurewicz_univLift_chain2 _ _
      _
  · erw [coneCoverFan_hurewicz]
    rfl

end FiniteChains.Davis.Genus
section
/-! Recover the entire named relation vector from its genuine geometric
relative class. The scalar remains in the full quotient group until the last
coefficient-retraction step. These proof terms are not yet Lean-verified. -/
noncomputable section
open scoped Classical

namespace FiniteChains.Comb.ReceivedTree
open SpanningTree
variable {K : Complex2} (T : SpanningTree K) {G H I : Type} [Group G] [Group H]
  (φ : PresGroup (treeRel T) →* G)

theorem bdry2_translateCellChain (g : G) (c : (G × K.F) →₀ ℤ) :
    Comb.bdry2 (cover T φ) (translateCellChain g c) =
      translateCellChain g (Comb.bdry2 (cover T φ) c) :=
  DeckAction.faceChains_boundary (deck T φ) g c

theorem bdry2_multiplyCellChain (w : MonoidAlgebra ℤ G) (c : (G × K.F) →₀ ℤ) :
    Comb.bdry2 (cover T φ) (multiplyCellChain c w) =
      multiplyCellChain (Comb.bdry2 (cover T φ) c) w := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add w z hw hz => simp_all
  | single g n =>
      erw [Finsupp.linearCombination_single]
      erw [map_smul, bdry2_translateCellChain, multiplyCellChain]
      simp

theorem markedChainMap_translate (p : I → List (K.E × Bool))
    (g : G) (c : (G × I) →₀ ℤ) :
    markedChainMap T φ p (translateCellChain g c) =
      translateCellChain g (markedChainMap T φ p c) := by
  change _ =
    chain1 ((deck T φ).cellHom g) _
  induction c using Finsupp.induction_linear with
  | zero => rfl
  | add c d hc hd =>
      simp  [translateCellChain, Finsupp.mapDomain_add] at hc hd ⊢
      simp_all
  | single x n =>
      erw [translateCellChain, Finsupp.mapDomain_single, markedChainMap_single,
        markedChainMap_single, map_smul]
      congr 1
      erw [liftPath_translate]
      exact pathChain_map ((deck T φ).cellHom g).onE _

theorem markedChainMap_multiply (p : I → List (K.E × Bool))
    (w : MonoidAlgebra ℤ G) (c : (G × I) →₀ ℤ) :
    markedChainMap T φ p (multiplyCellChain c w) =
      multiplyCellChain (markedChainMap T φ p c) w := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add w z hw hz => grind
  | single g n =>
      erw [Finsupp.linearCombination_single]
      erw [map_smul, markedChainMap_translate, multiplyCellChain]
      simp

theorem markedChainMap_changeGroup (η : G →* H) (p : I → List (K.E × Bool))
    (c : (G × I) →₀ ℤ) :
    chain1 (changeGroup T φ η) (markedChainMap T φ p c) =
      markedChainMap T (η.comp φ) p
        (Finsupp.mapDomain (fun x : G × I => (η x.1, x.2)) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp  [Finsupp.mapDomain_add, hc, hd]
  | single x n =>
      erw [Finsupp.mapDomain_single, markedChainMap_single, markedChainMap_single, map_smul]
      congr 1
      change Finsupp.mapDomain _ _ = _
      erw [← pathChain_map]
      exact congrArg pathChain (liftPath_map_group T φ η _ x.1)

end FiniteChains.Comb.ReceivedTree

namespace FiniteChains.Davis.Genus
open RACG Mirror Comb PresModel BlockFamily Nerve
variable (q : ℕ) [NeZero q] {α Jr : Type}
  (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

theorem receivedSpineFaceChain_marked_boundary
    (β : NamedSpineRel q → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (finiteSpineWordBlock q u))))
    (hβ : ∀ z : SpinePresentationGen q,
      (∑ m, β m * foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0) :
    Comb.bdry2 (singleReceivedSpineCover q ρ u)
      (receivedSpineFaceChain ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit β) =
      ReceivedTree.markedChainMap (markedSpineTree q)
        (receivedSpineWordReceiver ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit)
        (fun i => (treeMarkedSpineLoop q i).1)
        ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm (fun i => β (Sum.inr i))) := by
  apply ReceivedTree.bdry2_eq_markedChain_of_coordinates
    _
    (receivedSpineWordReceiver ρ _ _ PUnit.unit)
    _ _
    _
  intro z
  let βF : NamedSpineRel q → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ
        (familyFiniteSpineWordBlock _ _))) := β
  have hwords : familyFiniteSpineWordBlock _ (fun _ => u) =
      finiteSpineWordBlock q u := by
    rfl
  refine ((receivedSpineFaceChain_relative_boundary ρ _
    (fun _ => u) PUnit.unit βF) (by
    intro t
    with_reducible
      convert hβ t using 1
      apply Finset.sum_congr rfl
      intro m hm
      congr 2
      all_goals grind) z).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg _
  exact (receivedSpineWordReceiver_coeff ρ _
    _ PUnit.unit _).symm

theorem allQuotientReceivedSpineToQuotient_chain2_translate
    (g : QuotientMarkingGroup q ρ u)
    (c : (allQuotientReceivedSpineCover q ρ u hrho).F →₀ ℤ) :
    chain2 (allQuotientReceivedSpineToQuotient q ρ u hrho)
      (ReceivedTree.translateCellChain g c) =
      (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
        (chain2 (allQuotientReceivedSpineToQuotient q ρ u hrho) c) := by
  change Finsupp.mapDomain _ (Finsupp.mapDomain _ c) =
    Finsupp.mapDomain _ (Finsupp.mapDomain _ c)
  erw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  apply congrArg (fun f => Finsupp.mapDomain f c)
  funext x
  exact allQuotientReceivedSpineToQuotient_deckF q ρ u hrho g x.1 x.2

theorem allQuotientReceivedSpineToQuotient_chain2_multiply
    (w : MonoidAlgebra ℤ (QuotientMarkingGroup q ρ u))
    (c : (allQuotientReceivedSpineCover q ρ u hrho).F →₀ ℤ) :
    chain2 (allQuotientReceivedSpineToQuotient q ρ u hrho)
      (ReceivedTree.multiplyCellChain c w) =
      Finsupp.linearCombination ℤ (fun g =>
        (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
          (chain2 (allQuotientReceivedSpineToQuotient q ρ u hrho) c)) w.coeff := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add w z hw hz => simp  [map_add, hw, hz]
  | single g n =>
      simp only [ReceivedTree.multiplyCellChain, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, MonoidAlgebra.coeffLinearEquiv_apply,
        MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]
      erw [map_smul,
        allQuotientReceivedSpineToQuotient_chain2_translate]

/-- Once polygon reconstruction identifies the genuine relative geometric
class, all named coefficients are a single multiple of the reference vector.
The only remaining inputs are explicit geometric equalities of actual chains. -/
theorem finiteSpine_relative_class_principal
    (β γ : NamedSpineRel q → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (finiteSpineWordBlock q u))))
    (hβ : ∀ z : SpinePresentationGen q,
      (∑ m, β m * foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0)
    (hγ : ∀ z : SpinePresentationGen q,
      (∑ m, γ m * foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0)
    (w : MonoidAlgebra ℤ (QuotientMarkingGroup q ρ u))
    (hmark : quotientSurfaceMarkingChains q ρ u hrho
        ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm (fun i => β (Sum.inr i))) =
      Finsupp.linearCombination ℤ (fun g => chain1
        ((univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).cellHom g)
        (quotientSurfaceMarkingChains q ρ u hrho
          ((ReceivedTree.cellCoordinates (Fin q × Bool)).symm (fun i => γ (Sum.inr i))))) w.coeff)
    (hrel : ∃ y ∈ IncOn (fun p : UOrder (namedQuotientPos ρ q u)
        (namedQuotientBase ρ q u) => InQOld (uOrderEnd p)),
      Nerve.bdry y = universalNerveChain2
        (quotientCorrectedRelativeChain q ρ u hrho β -
          Finsupp.linearCombination ℤ (fun g =>
            (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
              (quotientCorrectedRelativeChain q ρ u hrho γ)) w.coeff)) :
    ∃ a : MonoidAlgebra ℤ (PresGroup (substPresF ρ (finiteSpineWordBlock q u))),
      ∀ m, β m = a * γ m := by
  let F : _ →*
      QuotientMarkingGroup q ρ u := finiteSpineToQuotient ρ q u hrho
  let cβ : (singleReceivedSpineCover q ρ u).F →₀ ℤ :=
    receivedSpineFaceChain ρ _ _ PUnit.unit β
  let cγ : (singleReceivedSpineCover q ρ u).F →₀ ℤ :=
    receivedSpineFaceChain ρ _ _ PUnit.unit γ
  let c : (QuotientMarkingGroup q ρ u × (markedSpineCx q).F) →₀ ℤ :=
    Finsupp.mapDomain (fun x => (F x.1, x.2)) cβ
  let d : (QuotientMarkingGroup q ρ u × (markedSpineCx q).F) →₀ ℤ :=
    Finsupp.mapDomain (fun x => (F x.1, x.2)) cγ
  let m : _ →₀ ℤ :=
    Finsupp.mapDomain (fun x => (F x.1, x.2))
    ((ReceivedTree.cellCoordinates _).symm (fun i => β (Sum.inr i)))
  let n : _ →₀ ℤ :=
    Finsupp.mapDomain (fun x => (F x.1, x.2))
    ((ReceivedTree.cellCoordinates _).symm (fun i => γ (Sum.inr i)))
  have hm : allQuotientSurfaceMarkingChains q ρ u m =
      Finsupp.linearCombination ℤ (fun g => chain1
        ((univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).cellHom g)
        (allQuotientSurfaceMarkingChains q ρ u n)) w.coeff := by
    simpa  [quotientSurfaceMarkingChains_factor] using hmark
  have hmn : m = ReceivedTree.multiplyCellChain n w := by
    erw [← allQuotientSurfaceMarkingChains_multiply] at hm
    exact allQuotientSurfaceMarkingChains_injective q ρ u hm
  let M := ReceivedTree.markedChainMap _
    (allQuotientSpineReceiver q ρ u hrho) (fun i => (treeMarkedSpineLoop q i).1)
  have hcorr : quotientCorrectedRelativeChain q ρ u hrho β -
      Finsupp.linearCombination ℤ (fun g =>
        (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains g
          (quotientCorrectedRelativeChain q ρ u hrho γ)) w.coeff =
      chain2 (allQuotientReceivedSpineToQuotient q ρ u hrho)
        (c - ReceivedTree.multiplyCellChain d w) := by
    erw [map_sub, allQuotientReceivedSpineToQuotient_chain2_multiply, (allQuotientReceivedSpineToQuotient_chain2_changeGroup q ρ u hrho cβ), (allQuotientReceivedSpineToQuotient_chain2_changeGroup q ρ u hrho cγ)]
    simp only [quotientCorrectedRelativeChain, quotientMarkingCorrections_factor]
    exact allQuotientCorrection_cancel_difference q ρ u w m n
      _
      _ hm
  apply quotientNamedCoefficients_reflect_multiple q ρ u hrho β γ w
  · convert (by
    apply sub_eq_zero.mp
    apply allQuotientReceivedSpine_cycle_zero_of_quotient_old_boundary q ρ u hrho _ (by
    erw [map_sub, (by
    change Comb.bdry2 _ (chain2 (receivedSpineChangeToAllQuotient q ρ u hrho) cβ) = _
    erw [bdry2_chain2, receivedSpineFaceChain_marked_boundary q ρ u β hβ]
    exact ReceivedTree.markedChainMap_changeGroup _ _ F _ _ : Comb.bdry2 (allQuotientReceivedSpineCover q ρ u hrho) c = M m), ReceivedTree.bdry2_multiplyCellChain, (by
    change Comb.bdry2 _ (chain2 (receivedSpineChangeToAllQuotient q ρ u hrho) cγ) = _
    erw [bdry2_chain2, receivedSpineFaceChain_marked_boundary q ρ u γ hγ]
    exact ReceivedTree.markedChainMap_changeGroup _ _ F _ _ : Comb.bdry2 (allQuotientReceivedSpineCover q ρ u hrho) d = M n), hmn]
    erw [ReceivedTree.markedChainMap_multiply, sub_self])
    simp_all : c = ReceivedTree.multiplyCellChain d w) using 1 <;> rfl
  omega

end FiniteChains.Davis.Genus

end
end
section
/-! The explicit degree-one polygon has exactly the prescribed named Fox
boundary in the original universal old cover. Awaiting Lean verification. -/
noncomputable section
open scoped Classical
namespace FiniteChains.Comb
theorem wordPath_map_values {X Y : Complex2.{u}} {a : X.V} {b : Y.V} {I : Type v}
    (f : Hom X Y) (p : I → Loop X a) (r : I → Loop Y b)
    (hr : ∀ i, (r i).1 = mapPath f (p i).1) (l : List (I × Bool)) :
    wordPath r l = mapPath f (wordPath p l) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      obtain ⟨i, t⟩ := x
      cases t <;> simp  [hr, ih, mapPath_revPath]

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus
open RACG Mirror Comb
variable (q : ℕ) [NeZero q]

def universalOldSurfaceLoop (i : Fin q × Bool) :
    Loop (spineOldCx q) (universalSpineOldBase q) :=
  ⟨surfaceOldMarking q i, by
    erw [universalSpineOldBase_eq]
    exact surfaceOldMarking_isPath q i⟩

/-- Internal generators do not occur in the polygon word. Representatives
are chosen only to apply the general word-chain dictionary on the full named
alphabet; the marked loops remain the original explicit surface paths. -/
def universalOldNamedLoop : NamedSpineGen q → Loop (spineOldCx q) (universalSpineOldBase q)
  | .inl z => Classical.choose (Quotient.exists_rep
      (universalSpineOldReceiver q (QuotientGroup.mk (FreeGroup.of (Sum.inl z)))))
  | .inr i => universalOldSurfaceLoop q i

theorem universalOldNamedLoop_chainMap_marked
    (c : PresGroup (namedSpinePresentation q) × (Fin q × Bool) →₀ ℤ) :
    loopCoefficientChainMap (relSub (namedSpinePresentation q))
      (universalOldNamedLoop q) (universalSpineOldReceiver q)
      (Finsupp.mapDomain (fun x => (x.1, Sum.inr x.2)) c) =
    universalSurfaceMarkingChains q c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp  [Finsupp.mapDomain_add, hc, hd]
  | single x n =>
      simp [loopCoefficientChainMap, universalSurfaceMarkingChains, universalOldNamedLoop, universalOldSurfaceLoop, loopCoefficientVertex]

end FiniteChains.Davis.Genus

end
end
namespace FiniteChains.Davis.Genus
open RACG Mirror Comb
open scoped Classical
/-! The marked filling is selected before substitution with the geometric
class of the explicit degree-one polygon. Pending final Lean verification. -/
variable (q : ℕ) [NeZero q]

theorem normalizedSpineReference_exists :
    ∃ d : (universalNamedSpineCover q).F →₀ ℤ,
      Comb.bdry2 (universalNamedSpineCover q) d =
        ReceivedTree.markedChain (markedSpineTree q) (universalSpineWordReceiver q)
          (treeMarkedSpineLoop q) (namedSpineSurfaceMarkingCoefficient q) ∧
      ∃ y ∈ Nerve.Inc (universalOldOrder q),
        universalNerveChain2 (universalReferenceOldChain q) =
          universalNerveChain2 (chain2 (universalNamedSpineComparison q) d) + Nerve.bdry y := by
  obtain ⟨d, hd⟩ := exists_universalNamedSpine_markedFilling q
  obtain ⟨d', hd', y, hy, hzy⟩ := universalSpine_adjust_to_chain q d _ (by
    rw [hd]
    exact universalReferenceOldChain_boundary q (by
      erw [universalOldPolygonChain_boundary, ← (by
        erw [wordPath_map_letters]
        erw [wordPath_map_values _ (finiteMarkedLoops q)
          _ (fun _ => rfl)]
        erw [genusSurfaceLetters_wordPath] : wordPath (universalOldNamedLoop q)
          (genusNamedSurfaceLetters (I := SpinePresentationGen q) q) =
        mapPath (surfCx (cmpRel (GenusVertex q))) (bdPath (gc q) (8 * q)))]
      erw [lifted_wordPath_fox _
        _ _ fun a => by
          cases a with
          | inl z => exact (Classical.choose_spec (Quotient.exists_rep
              _)).symm
          | inr i => exact (by
            erw [← namedSpinePi1Equiv_marked q i]
            change pi1Map _ _
              ((namedSpinePi1Equiv q).symm
                ((namedSpinePi1Equiv q) (Pi1.mk _))) = _
            erw [MulEquiv.symm_apply_apply]
            apply Quotient.sound
            change Htpy _ (universalSpineOldBase q) (universalSpineOldBase q)
              (mapPath _ _) _
            erw [universalSpine_marking_path, universalSpineOldBase_eq]
            exact spineMarkedLoop_toOld_htpy q i : universalSpineOldReceiver q (QuotientGroup.mk (FreeGroup.of (Sum.inr i))) =
              Pi1.mk (universalOldSurfaceLoop q i))]
      erw [genusNamedSurfaceLetters_mk]
      erw [(by
        apply (coords _ _).injective
        erw [LinearEquiv.apply_symm_apply]
        funext a
        ext g
        cases a with
        | inl z =>
            erw [namedSpineSurfaceWord_fox_internal, Finsupp.zero_apply,
              Finsupp.mapDomain_notin_range]
            grind
        | inr i =>
            have hinj : Function.Injective
                (fun x : PresGroup (namedSpinePresentation q) × (Fin q × Bool) =>
                  (x.1, Sum.inr (α := SpinePresentationGen q) x.2)) := by
              intro x y h
              grind
            erw [Finsupp.mapDomain_apply_of_injective hinj (a := (g, i))]
            rfl : (coords (relSub (namedSpinePresentation q)) (NamedSpineGen q)).symm
          (fun a => proj (relSub (namedSpinePresentation q)) (fox a (namedSpineSurfaceWord q))) =
        Finsupp.mapDomain
          (fun x : PresGroup (namedSpinePresentation q) × (Fin q × Bool) => (x.1, Sum.inr x.2))
          (universalReferenceMarkingCoefficients q)), universalOldNamedLoop_chainMap_marked]))
  exact ⟨d', hd'.trans hd, y, hy, hzy⟩

/-- Genuine received-spine coordinates of the geometrically normalized
surface filling. This choice uses no core or substituted word. -/
def normalizedSpineReference : (universalNamedSpineCover q).F →₀ ℤ :=
  Classical.choose (normalizedSpineReference_exists q)

theorem normalizedSpineReference_boundary :
    Comb.bdry2 (universalNamedSpineCover q) (normalizedSpineReference q) =
      ReceivedTree.markedChain (markedSpineTree q) (universalSpineWordReceiver q)
        (treeMarkedSpineLoop q) (namedSpineSurfaceMarkingCoefficient q) :=
  (Classical.choose_spec (normalizedSpineReference_exists q)).1

/-- After removing the exact old marking correction, the chosen chain
represents the actual degree-one source polygon modulo an old three-boundary. -/
theorem normalizedSpineReference_corrected_geometry :
    ∃ y ∈ Nerve.Inc (universalOldOrder q),
      universalNerveChain2
        (chain2 (universalNamedSpineComparison q) (normalizedSpineReference q) -
          universalOldMarkingCorrections q (universalReferenceMarkingCoefficients q)) =
        universalNerveChain2 (universalOldPolygonChain q) + Nerve.bdry y := by
  obtain ⟨y, hy, hzy⟩ := (show ∃ y ∈ Nerve.Inc (universalOldOrder q),
      universalNerveChain2 (universalReferenceOldChain q) =
        universalNerveChain2 (chain2 (universalNamedSpineComparison q) (normalizedSpineReference q)) +
          Nerve.bdry y from (Classical.choose_spec (normalizedSpineReference_exists q)).2)
  refine ⟨-y, (Nerve.Inc _).neg_mem hy, ?_⟩
  rw [universalReferenceOldChain] at hzy
  rw [map_sub, map_neg, (by
    simp_all : Nerve.bdry y =
      universalNerveChain2 (universalOldPolygonChain q) +
        universalNerveChain2 (universalOldMarkingCorrections q (universalReferenceMarkingCoefficients q)) -
        universalNerveChain2 (chain2 (universalNamedSpineComparison q) (normalizedSpineReference q)))]
  abel

end FiniteChains.Davis.Genus
