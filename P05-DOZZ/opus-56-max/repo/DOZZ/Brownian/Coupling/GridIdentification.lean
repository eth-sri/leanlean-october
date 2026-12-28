module

public import DOZZ.Brownian.Coupling.RadialTiltDensity
public import DOZZ.Brownian.Coupling.GridConvergence
public import DOZZ.Brownian.Coupling.RationalExtension
import DOZZ.Brownian.Coupling.CountableLimit
import DOZZ.Brownian.Coupling.Interpolation
import DOZZ.Brownian.LateralUnitBlock.LateralInverse
import Mathlib.Data.Rat.Denumerable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformEmbedding
import DOZZ.Brownian.Lateral.UpperConditionedBlocks
import Mathlib.MeasureTheory.Constructions.Pi
public import DOZZ.Brownian.ConditionedKernelProbability
public import DOZZ.Brownian.ReflectionJointInputLaw
public import DOZZ.Brownian.Coupling.FiniteGrid
public import DOZZ.Brownian.Coupling.SkeletonDensity
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Classical

namespace DOZZ.Proofs

/-- Forget the positive subtypes in a finite sampled path. -/
def couplingGridRealCoords (n : ℕ) (x : ConditionedEntranceGridPath n) : Fin (n + 1) → ℝ :=
  fun i => (x i).1

variable {a : ℝ} (ha : 0 ≤ a) {δ : ℝ} (hδ : 0 < δ) (n : ℕ)

theorem measurable_couplingGridRealCoords : Measurable (couplingGridRealCoords n) :=
  measurable_pi_iff.mpr fun i => measurable_subtype_coe.comp (measurable_pi_apply i)

/-- The scalar entrance quantile chain is an actual probability law. -/
theorem coupling_scalarGrid_isProbability :
    IsProbabilityMeasure (conditionedPositiveEntranceGridMeasure a δ (fun _ => δ) ha hδ
      (fun _ => hδ) n) := by
  let v : Unit → ℝ≥0 := fun _ => ⟨a, ha⟩
  let _ := coupledEntranceGridMeasure_isProbabilityMeasure v δ (fun _ => δ) hδ (fun _ => hδ) n
  have h := coupledEntranceGridMeasure_coordinate_map v δ _ hδ (fun _ => hδ) () n
  change _ = conditionedPositiveEntranceGridMeasure a δ _ ha hδ .. at h
  rw [← h]
  infer_instance

/-- The full real-coordinate past and next quantile state have the literal density kernel. -/
theorem coupling_scalarGrid_next_joint :
    (conditionedPositiveEntranceGridMeasure a δ (fun _ => δ) ha hδ (fun _ => hδ) (n + 1)).map
      (fun x => (couplingGridRealCoords n (Fin.init x), (x (Fin.last (n + 1))).1)) =
      ((conditionedPositiveEntranceGridMeasure a δ (fun _ => δ) ha hδ (fun _ => hδ) n).map
        (couplingGridRealCoords n)).compProd
          ((radialSkeletonTransitionDensityKernel a δ).comap (fun x => x (Fin.last n))
            (measurable_pi_apply _)) := by
  let J := fun x : ConditionedEntranceGridPath (n + 1) =>
    (couplingGridRealCoords n (Fin.init x), (x (Fin.last (n + 1))).1)
  have hmJ : Measurable J :=
    ((measurable_couplingGridRealCoords n).comp (by fun_prop)).prodMk (by fun_prop)
  let _ := coupling_scalarGrid_isProbability ha hδ (n + 1)
  let _ := coupling_scalarGrid_isProbability ha hδ n
  apply Measure.ext_prod
  intro A B hA hB
  let A' := couplingGridRealCoords n ⁻¹' A
  let B' := (Subtype.val : ConditionedPositiveState → ℝ) ⁻¹' B
  have hA' : MeasurableSet A' := hA.preimage (measurable_couplingGridRealCoords n)
  have hB' : MeasurableSet B' := hB.preimage measurable_subtype_coe
  have hrect := conditionedPositiveEntranceGridMeasure_markov_rect a δ _
    ha hδ (fun _ => hδ) n A' B' hA' hB'
  rw [Measure.map_apply (by fun_prop) (hA'.prod hB')] at hrect
  rw [Measure.map_apply hmJ (hA.prod hB), Measure.compProd_apply_prod hA hB]
  have he : J ⁻¹' (A ×ˢ B) = (fun x  =>
      (Fin.init x, x _)) ⁻¹' (A' ×ˢ B') := rfl
  rw [he, hrect, setLIntegral_map hA (Kernel.measurable_coe _ hB) (measurable_couplingGridRealCoords n)]
  apply setLIntegral_congr_fun hA'
  intro x hx
  have hmap := congrArg (fun μ  => μ B)
    (show (conditionedPositiveTransitionSubtypeMeasure a δ ha hδ _).map Subtype.val = conditionedPositiveTransitionMeasure a δ (x (Fin.last n)).1 by
      have hq : Measurable  fun u : ConditionedUnitInput =>
          conditionedPositiveTransitionQuantilePairOnSubtype a δ ha hδ ((x (Fin.last n)), u)  :=
        (measurable_conditionedPositiveTransitionQuantilePairOnSubtype a δ ha hδ).comp
          (measurable_const.prodMk measurable_id)
      rw [conditionedPositiveTransitionSubtypeMeasure,
        Measure.map_map measurable_subtype_coe
          (by assumption)]
      apply conditionedPositiveTransitionQuantile_map_uniformSubtype <;> assumption)
  rw [Measure.map_apply measurable_subtype_coe hB] at hmap
  dsimp only
  rw [hmap, Kernel.comap_apply, radialSkeletonTransitionDensityKernel_apply]
  rfl

/-- The common-quantile scalar grid is exactly the sampled unconditional Rogers--Pitman path law. -/
theorem conditionedPositiveEntranceGridMeasure_eq_radial_samples :
    conditionedPositiveEntranceGridMeasure a δ (fun _ => δ) ha hδ (fun _ => hδ) n =
      (rogersPitmanWienerProbability a : Measure BrownianPath).map (couplingPositivePathSamples δ hδ n) := by
  apply (show MeasurableEmbedding (couplingGridRealCoords n) by
      have hS : MeasurableSet {x : Fin (n + 1) → ℝ | ∀ i, 0 < x i} := by
        measurability
      exact (MeasurableEmbedding.subtype_coe hS).comp (MeasurableEquiv.subtypePiEquivPi
                                                ).symm.measurableEmbedding).map_injective
  rw [(show ∀ n : ℕ, (conditionedPositiveEntranceGridMeasure a δ _ ha hδ (fun _ => hδ) n).map _ = radialSkeletonDensityMeasure a  fun i  => ((i.val : ℝ) + 1) * δ  by
      intro n
      induction n with
      | zero =>
        let e := MeasurableEquiv.funUnique (Fin 1) ℝ
        apply e.measurableEmbedding.map_injective
        rw [Measure.map_map e.measurable (measurable_couplingGridRealCoords 0),
          radialSkeletonDensityMeasure_one_map a ha (by positivity)]
        simpa [e, couplingGridRealCoords, Function.comp_def] using
          conditionedPositiveEntranceGridMeasure_initial_law a δ _ ha hδ fun _ => hδ
      | succ n ih =>
        let e := radialSkeletonLastSplit (n + 1)
        apply e.measurableEmbedding.map_injective
        rw [Measure.map_map e.measurable (measurable_couplingGridRealCoords _)]
        change (conditionedPositiveEntranceGridMeasure a δ _ ha hδ ..).map
          (fun x => e (couplingGridRealCoords (n + 1) x)) = _
        rw [show (fun x  => e _) =
             fun x => (couplingGridRealCoords n (Fin.init x), (x (Fin.last (n + 1))).1)  by
            funext x
            apply Prod.ext
            · rw [radialSkeletonLastSplit_fst]; rfl
            rfl, coupling_scalarGrid_next_joint ha hδ n, ih,
          radialSkeletonDensityMeasure_last_compProd a n ha, show (((Fin.last _).val : ℝ) + 1) * δ -
            (((Fin.last n).castSucc.val : ℝ) + 1) * δ = δ by
            simp
            ring]
        rfl) n,
    show ((rogersPitmanWienerProbability a : Measure BrownianPath).map _).map _ = radialSkeletonDensityMeasure a  fun i : Fin (n + 1) => ((i.val : ℝ) + 1) * δ  by
      rw [Measure.map_map (measurable_couplingGridRealCoords n) (measurable_couplingPositivePathSamples n hδ)]
      change (_ : Measure BrownianPath).map
        _ = _
      rw [Measure.map_congr (by
          filter_upwards [rogersPitmanWienerProbability_samples_positive_ae a (fun _ => hδ) fun _ => n] with p hp
          funext i
          exact couplingPositivePathSamples_eq n hδ (hp 0 i))]
      exact rogersPitmanWienerMeasure_fdd n a ha (show ∀ (i : Fin _), 0 < couplingGridSampleTime δ hδ i.val by
      intro i
      change 0 < _ * δ
      positivity) (show StrictMono _ by
      intro i j hij
      change _ * δ < _ * δ
      simp_all)]

/-- The negative radial probability law is the same concrete measure for which
`DOZZ.IsNegativeConditionedBrownianLaw` is proved. -/
theorem negativeRogersPitmanWienerProbability_isConditioned (a : ℝ) (ha : 0 ≤ a) :
    IsNegativeConditionedBrownianLaw a (negativeRogersPitmanWienerProbability a) := negativeRogersPitmanWienerMeasure_isConditioned a ha

/-- Rational reindexing of the actual joint limit retains every marginal and simultaneous order bound. -/
theorem exists_ordered_rational_radial_family :
    ∃ Q : ProbabilityMeasure (ℚ → BrownianPath),
      (∀ q , 0 ≤ q → Q.map (fun F => F q) = negativeRogersPitmanWienerProbability q) ∧
      ∀ᵐ F ∂(Q : Measure (ℚ → BrownianPath)), F ∈ negativeEntranceOrderSet  (↑)  := by
  let v : ℕ → ℝ≥0 := fun j => ⟨couplingEnumeratedDrift j, le_max_right _ _⟩
  obtain ⟨Q, hQlaw, hQorder⟩ := (show ∃ Q : ProbabilityMeasure (ℕ → BrownianPath), (∀ j, Q.map (fun F => F j) = negativeRogersPitmanWienerProbability (v j)) ∧ ∀ᵐ F ∂(Q : Measure (ℕ → BrownianPath)), F ∈ negativeEntranceOrderSet (fun j => (v j : ℝ)) by
      apply (show ∀ (hsampled : ∀ m j, conditionedPositiveEntranceGridMeasure (v j) (couplingDyadicMesh m) (fun _ => couplingDyadicMesh m) (by positivity) (couplingDyadicMesh_pos m) (fun _ => couplingDyadicMesh_pos m) (couplingDyadicLastIndex m) = (rogersPitmanWienerProbability (v j) : Measure BrownianPath).map (couplingPositivePathSamples (couplingDyadicMesh m) (couplingDyadicMesh_pos m) (couplingDyadicLastIndex m))), ∃ Q : ProbabilityMeasure (ℕ → BrownianPath), (∀ j, Q.map (fun F => F j) = negativeRogersPitmanWienerProbability (v j)) ∧ ∀ᵐ F ∂(Q : Measure (ℕ → BrownianPath)), F ∈ negativeEntranceOrderSet (fun j => (v j : ℝ)) by
          intro hsampled
          apply conditioned_countable_ordered_path_limit fun m => couplingInterpolatedGridProbability v (couplingDyadicMesh m) (couplingDyadicMesh_pos m) (couplingDyadicLastIndex m)
          · have hmesh : Tendsto couplingDyadicMesh atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
            have hhorizon : Tendsto (fun m => ((couplingDyadicLastIndex m : ℝ) + 1) * couplingDyadicMesh m) atTop atTop := by
                simp_rw [couplingDyadicHorizon]
                exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
            intro j
            have heq m :
                (couplingInterpolatedGridProbability v (couplingDyadicMesh m) (couplingDyadicMesh_pos m) (couplingDyadicLastIndex m)).map (fun F => F j) =
                (rogersPitmanWienerProbability (v j)).map  fun p =>
                  - couplingGridInterpolant (couplingDyadicMesh m) (couplingDyadicLastIndex m)
                    (couplingPositivePathSamples (couplingDyadicMesh m) (couplingDyadicMesh_pos m) (couplingDyadicLastIndex m) p)   := by
              apply Subtype.ext
              change (couplingInterpolatedGridMeasure v _ (couplingDyadicMesh_pos m) _).map _ = _
              rw [couplingInterpolatedGridMeasure_coordinate_map, hsampled m j]
              have hnegative : Measurable  fun x : _ =>
                  - couplingGridInterpolant (couplingDyadicMesh m) (couplingDyadicLastIndex m) x   :=
                (measurable_couplingGridInterpolant _).neg
              rw [Measure.map_map hnegative (measurable_couplingPositivePathSamples _ (couplingDyadicMesh_pos m))]
              rfl
            simp_rw [heq]
            have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
              (show Tendsto (fun m => ((rogersPitmanWienerProbability ↑(v j)) : ProbabilityMeasure BrownianPath).map fun p => couplingGridInterpolant (couplingDyadicMesh m) (couplingDyadicLastIndex m) (couplingPositivePathSamples (couplingDyadicMesh m) (couplingDyadicMesh_pos m) (couplingDyadicLastIndex m) p)) atTop (𝓝 ((rogersPitmanWienerProbability ↑(v j)) : ProbabilityMeasure BrownianPath)) by
                have hlim := coupling_probabilityMap_tendsto_of_ae ((rogersPitmanWienerProbability ↑(v j)) : ProbabilityMeasure BrownianPath) (fun m => measurable_couplingSampledInterpolant _ (couplingDyadicMesh_pos m)) measurable_id (by
                    filter_upwards [(rogersPitmanWienerMeasure_zero_ae ((↑(v j)) : ℝ)), (rogersPitmanWienerProbability_samples_positive_ae ((↑(v j)) : ℝ) couplingDyadicMesh_pos couplingDyadicLastIndex)] with p hp0 hp
                    apply (show ∀ (x : ∀ m, ConditionedEntranceGridPath (couplingDyadicLastIndex m)) (hsample : ∀ m (i : Fin (couplingDyadicLastIndex m + 1)), (x m i).1 = p (couplingGridSampleTime (couplingDyadicMesh m) (couplingDyadicMesh_pos m) i.val)), Tendsto (fun m => couplingGridInterpolant (couplingDyadicMesh m) (couplingDyadicLastIndex m) (x m)) atTop (𝓝 p) by
                        intro x hsample
                        apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
                        intro K hK
                        obtain ⟨T, hTpos, hT⟩ := compact_nonnegative_times_bounded hK
                        let B : ℝ≥0 := ⟨T + 1, by positivity⟩
                        apply Metric.tendstoUniformlyOn_iff.mpr
                        intro ε hε
                        obtain ⟨η, hηpos, hη⟩ := Metric.uniformContinuousOn_iff_le.mp (isCompact_Icc.uniformContinuousOn_of_continuous p.continuous.continuousOn) (ε / 2) (by positivity)
                        filter_upwards [ hmesh.eventually (gt_mem_nhds hηpos) ,  hmesh.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)) ,  (tendsto_atTop.1 hhorizon) T ] with m hm hm1 hmT
                        intro t ht
                        have htT := hT t ht
                        have htB : t ∈ Icc 0 B := ⟨zero_le, by change (t : ℝ) ≤ T + 1; linarith⟩
                        have herror := couplingGridInterpolant_error _ (couplingDyadicMesh_pos m) hp0 (hsample m) (htT.trans hmT) (by
                            intro s hs
                            have hsB : s ∈ Icc 0 B := by
                              refine ⟨zero_le, ?_⟩
                              change (s : ℝ) ≤ T + 1
                              grind
                            have hdist : dist s t ≤ η := by
                              change |(s : ℝ) - (t : ℝ)| ≤ η
                              linarith
                            bound)
                        grind [Real.dist_eq])
                    grind [couplingPositivePathSamples_eq])
                have hid : ((rogersPitmanWienerProbability ↑(v j)) : ProbabilityMeasure BrownianPath).map id = ((rogersPitmanWienerProbability ↑(v j)) : ProbabilityMeasure BrownianPath) := by
                  apply Subtype.ext
                  simp
                grind)
              continuous_neg
            rw [rogersPitmanWienerProbability_map_neg] at hlim
            have hcomp m : ((rogersPitmanWienerProbability ((↑(v j)) : ℝ)).map fun p =>
               couplingGridInterpolant (couplingDyadicMesh m) (couplingDyadicLastIndex m) (couplingPositivePathSamples (couplingDyadicMesh m) (couplingDyadicMesh_pos m) (couplingDyadicLastIndex m) p)).map
                (fun p => -p) = (rogersPitmanWienerProbability ((↑(v j)) : ℝ)).map  fun p =>
                  - couplingGridInterpolant (couplingDyadicMesh m) (couplingDyadicLastIndex m) (couplingPositivePathSamples (couplingDyadicMesh m) (couplingDyadicMesh_pos m) (couplingDyadicLastIndex m) p)   := by
              apply Subtype.ext
              exact Measure.map_map measurable_neg (measurable_couplingSampledInterpolant _ (couplingDyadicMesh_pos m))
            simp_all
          · intro m
            apply couplingInterpolatedGridMeasure_order_ae <;> assumption)
      intro m j
      apply conditionedPositiveEntranceGridMeasure_eq_radial_samples <;> assumption)
  refine ⟨Q.map couplingRationalReindex, ?_, ?_⟩
  · intro q hq
    apply Subtype.ext
    change ((Q : Measure _).map couplingRationalReindex).map _ =
      (negativeRogersPitmanWienerProbability q : Measure BrownianPath)
    rw [Measure.map_map (measurable_pi_apply q) measurable_couplingRationalReindex]
    have h := congrArg (fun R : ProbabilityMeasure BrownianPath => (R : Measure BrownianPath))
      (hQlaw (couplingRationalEnumeration q))
    change (Q : Measure (ℕ → BrownianPath)).map _ = _ at h
    change (Q : Measure (ℕ → BrownianPath)).map (fun x => x (couplingRationalEnumeration q)) = _
    rw [h]
    have hdrift : (v (couplingRationalEnumeration q) : ℝ) = (q : ℝ) := by
      have hqR : 0 ≤ (q : ℝ) := by positivity
      change couplingEnumeratedDrift _ = _
      simp [couplingEnumeratedDrift, max_eq_left hqR]
    grind
  · apply (ae_map_iff measurable_couplingRationalReindex.aemeasurable
      (isClosed_negativeEntranceOrderSet _).measurableSet).mpr
    exact hQorder.mono fun F => (show ∀ (hx : F ∈ negativeEntranceOrderSet couplingEnumeratedDrift), couplingRationalReindex F ∈ negativeEntranceOrderSet ((↑)) by
        intro hx q r hq hqr t
        have hq' : couplingEnumeratedDrift (couplingRationalEnumeration q) = q := by
          grind [couplingEnumeratedDrift]
        have hr' : couplingEnumeratedDrift (couplingRationalEnumeration r) = r := by
          grind [couplingEnumeratedDrift]
        have h := hx (couplingRationalEnumeration q) _
          (by linarith) (by linarith) t
        grind [couplingRationalReindex])

/-- Fix the proved rational joint law for the concrete two-sided realization. -/
def orderedRationalWienerProbability : ProbabilityMeasure (ℚ → BrownianPath) :=
  Classical.choose exists_ordered_rational_radial_family

/-- Every nonnegative rational coordinate has its actual conditioned Wiener marginal. -/
theorem orderedRationalWienerProbability_marginal (q : ℚ) (hq : 0 ≤ q) :
    orderedRationalWienerProbability.map (fun F => F q) = negativeRogersPitmanWienerProbability q :=
  (Classical.choose_spec exists_ordered_rational_radial_family).1 q hq

/-- Two independent copies of the entire rational family form the concrete two-sided source. -/
def orderedWienerCouplingMeasure :
    Measure ((ℚ → BrownianPath) × (ℚ → BrownianPath)) :=
  (orderedRationalWienerProbability : Measure (ℚ → BrownianPath)).prod
    (orderedRationalWienerProbability : Measure (ℚ → BrownianPath))

instance isProbabilityMeasure_orderedWienerCouplingMeasure :
    IsProbabilityMeasure orderedWienerCouplingMeasure := by
  unfold orderedWienerCouplingMeasure
  infer_instance

end DOZZ.Proofs
