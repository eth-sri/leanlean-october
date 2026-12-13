/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Coupling.RadialTiltDensity
public import DOZZ.Brownian.Coupling.GridConvergence
public import DOZZ.Brownian.Coupling.RationalExtension

/-! # Exact common-grid marginals and the ordered two-sided coupling -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Topology Classical

namespace DOZZ.Proofs

/-- The comparison theorem supplies a common coupling on a suitable measurable carrier. -/
theorem twoSidedConditionedBrownian_orderedCoupling_exists :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (B : ℝ → Ω → BrownianPath × BrownianPath),
      IsProbabilityMeasure P ∧ IsOrderedTwoSidedConditionedCoupling P B := by
  let coords (n : ℕ) (x : ConditionedEntranceGridPath n) : Fin (n + 1) → ℝ := fun i => (x i).1
  have hmCoords (n : ℕ) : Measurable (coords n) :=
    measurable_pi_iff.mpr fun i => measurable_subtype_coe.comp (measurable_pi_apply i)
  have hemb (n : ℕ) : MeasurableEmbedding (coords n) := by
    have hS : MeasurableSet {x : Fin (n + 1) → ℝ | ∀ i, 0 < x i} := by
      rw [show {x : Fin (n + 1) → ℝ | ∀ i, 0 < x i} = ⋂ i : Fin (n + 1), {x | 0 < x i} by ext x; simp]
      exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
    exact (MeasurableEmbedding.subtype_coe hS).comp
      (MeasurableEquiv.subtypePiEquivPi (p := fun (_ : Fin (n + 1)) (r : ℝ) => 0 < r)).symm.measurableEmbedding
  have hgridProb (a : ℝ) (ha : 0 ≤ a) (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
      IsProbabilityMeasure (conditionedPositiveEntranceGridMeasure a δ (fun _ => δ) ha hδ (fun _ => hδ) n) := by
    let v : Unit → ℝ≥0 := fun _ => ⟨a, ha⟩
    let _ := coupledEntranceGridMeasure_isProbabilityMeasure v δ (fun _ => δ) hδ (fun _ => hδ) n
    have h := coupledEntranceGridMeasure_coordinate_map v δ (fun _ => δ) hδ (fun _ => hδ) () n
    change (coupledEntranceGridMeasure v δ (fun _ => δ) hδ (fun _ => hδ) n).map (fun x => x ()) = _ at h
    rw [← h]; exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply ()).aemeasurable).mpr inferInstance
  have hgridEq (a : ℝ) (ha : 0 ≤ a) (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
      conditionedPositiveEntranceGridMeasure a δ (fun _ => δ) ha hδ (fun _ => hδ) n =
        (rogersPitmanWienerProbability a : Measure BrownianPath).map (couplingPositivePathSamples δ hδ n) := by
    refine (hemb n).map_injective ?_
    have hleft : (conditionedPositiveEntranceGridMeasure a δ (fun _ => δ) ha hδ (fun _ => hδ) n).map (coords n) =
        radialSkeletonDensityMeasure a (fun i : Fin (n + 1) => ((i.val : ℝ) + 1) * δ) := by
      induction n with
      | zero =>
        let e := MeasurableEquiv.funUnique (Fin 1) ℝ
        refine e.measurableEmbedding.map_injective ?_
        rw [Measure.map_map e.measurable (hmCoords 0), radialSkeletonDensityMeasure_one_map a ha _ (by simpa using hδ)]
        simpa [e, coords, Function.comp_def] using
          conditionedPositiveEntranceGridMeasure_initial_law a δ (fun _ => δ) ha hδ (fun _ => hδ)
      | succ n ih =>
        let e := radialSkeletonLastSplit (n + 1)
        refine e.measurableEmbedding.map_injective ?_
        rw [Measure.map_map e.measurable (hmCoords (n + 1))]
        let J : ConditionedEntranceGridPath (n + 1) → (Fin (n + 1) → ℝ) × ℝ :=
          fun x => (coords n (Fin.init x), (x (Fin.last (n + 1))).1)
        have heq : (fun x => e (coords (n + 1) x)) = J := funext fun x => Prod.ext
          (by rw [radialSkeletonLastSplit_fst]; rfl) (by rw [radialSkeletonLastSplit_snd]; rfl)
        have hmJ : Measurable J :=
          ((hmCoords n).comp (measurable_pi_iff.mpr fun i => measurable_pi_apply i.castSucc)).prodMk
            (measurable_subtype_coe.comp (measurable_pi_apply _))
        let _ := hgridProb a ha δ hδ (n + 1); let _ := hgridProb a ha δ hδ n
        let _ : IsProbabilityMeasure ((conditionedPositiveEntranceGridMeasure a δ (fun _ => δ) ha hδ (fun _ => hδ) (n + 1)).map J) :=
          (Measure.isProbabilityMeasure_map_iff hmJ.aemeasurable).mpr inferInstance
        have hjoint : (conditionedPositiveEntranceGridMeasure a δ (fun _ => δ) ha hδ (fun _ => hδ) (n + 1)).map J =
            ((conditionedPositiveEntranceGridMeasure a δ (fun _ => δ) ha hδ (fun _ => hδ) n).map (coords n)).compProd
              ((radialSkeletonTransitionDensityKernel a δ).comap (fun x => x (Fin.last n)) (measurable_pi_apply _)) := by
          refine Measure.ext_prod fun A B hA hB => ?_
          have hA' : MeasurableSet (coords n ⁻¹' A) := hA.preimage (hmCoords n)
          have hB' : MeasurableSet ((Subtype.val : ConditionedPositiveState → ℝ) ⁻¹' B) := hB.preimage measurable_subtype_coe
          have hrect := conditionedPositiveEntranceGridMeasure_markov_rect a δ (fun _ => δ) ha hδ (fun _ => hδ) n _ _ hA' hB'
          have hmP : Measurable (fun x : ConditionedEntranceGridPath (n + 1) => (Fin.init x, x (Fin.last (n + 1)))) :=
            (measurable_pi_iff.mpr fun i => measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply _)
          rw [Measure.map_apply hmP (hA'.prod hB')] at hrect
          rw [Measure.map_apply hmJ (hA.prod hB), Measure.compProd_apply_prod hA hB]
          change conditionedPositiveEntranceGridMeasure a δ (fun _ => δ) ha hδ (fun _ => hδ) (n + 1) (J ⁻¹' (A ×ˢ B)) = _
          rw [show J ⁻¹' (A ×ˢ B) = (fun x : ConditionedEntranceGridPath (n + 1) => (Fin.init x, x (Fin.last (n + 1)))) ⁻¹'
              ((coords n ⁻¹' A) ×ˢ ((Subtype.val : ConditionedPositiveState → ℝ) ⁻¹' B)) from rfl,
            hrect, setLIntegral_map hA (Kernel.measurable_coe _ hB) (hmCoords n)]
          refine setLIntegral_congr_fun hA' fun x _ => ?_
          have hmap := congrArg (fun μ : Measure ℝ => μ B) (conditionedPositiveTransitionSubtypeMeasure_map_coe a δ ha hδ (x (Fin.last n)))
          rw [Measure.map_apply measurable_subtype_coe hB] at hmap
          dsimp only; rw [hmap, Kernel.comap_apply, radialSkeletonTransitionDensityKernel_apply]; rfl
        change (conditionedPositiveEntranceGridMeasure a δ (fun _ => δ) ha hδ (fun _ => hδ) (n + 1)).map
          (fun x => e (coords (n + 1) x)) = _
        rw [heq, hjoint, ih, radialSkeletonDensityMeasure_last_compProd a ha n]
        rw [show (((Fin.last (n + 1)).val : ℝ) + 1) * δ - (((Fin.last n).castSucc.val : ℝ) + 1) * δ = δ by
          simp only [Fin.val_last, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring]; rfl
    rw [hleft, Measure.map_map (hmCoords n) (measurable_couplingPositivePathSamples hδ n)]
    have hae : (fun p : BrownianPath => coords n (couplingPositivePathSamples δ hδ n p)) =ᵐ[(rogersPitmanWienerProbability a : Measure BrownianPath)]
        (fun p i => p (couplingGridSampleTime δ hδ i.val)) :=
      (rogersPitmanWienerProbability_samples_positive_ae a (fun _ => δ) (fun _ => hδ) (fun _ => n)).mono fun p hp =>
        funext fun i => couplingPositivePathSamples_eq hδ n p i (hp 0 i)
    change _ = (rogersPitmanWienerProbability a : Measure BrownianPath).map
      (fun p => coords n (couplingPositivePathSamples δ hδ n p))
    rw [Measure.map_congr hae]
    have h := rogersPitmanWienerMeasure_fdd n a ha (fun i => couplingGridSampleTime δ hδ i.val)
      (fun i => mul_pos (by positivity) hδ)
      (fun i j hij => mul_lt_mul_of_pos_right (by have : (i.val : ℝ) < j.val := by exact_mod_cast hij; linarith) hδ)
    change _ = (wienerTripleMeasure.map (rogersPitmanPath a)).map (fun p i => p (couplingGridSampleTime δ hδ i.val))
    simpa only [couplingGridSampleTime_coe, rogersPitmanWienerMeasure, rogersPitmanEntranceMeasure, wienerTripleMeasure] using h.symm
  let v : ℕ → ℝ≥0 := fun j => ⟨couplingEnumeratedDrift j, le_max_right _ _⟩
  obtain ⟨Q₀, hQ₀law, hQ₀ord⟩ := exists_ordered_radial_countable_family_of_sample_law v
    couplingDyadicMesh couplingDyadicMesh_pos couplingDyadicLastIndex couplingDyadicMesh_tendsto couplingDyadicHorizon_tendsto
    fun m j => hgridEq (v j) (v j).coe_nonneg (couplingDyadicMesh m) (couplingDyadicMesh_pos m) (couplingDyadicLastIndex m)
  let Q : ProbabilityMeasure (ℚ → BrownianPath) := Q₀.map couplingRationalReindex
  have hQlaw (q : ℚ) (hq : 0 ≤ q) : Q.map (fun F => F q) = negativeRogersPitmanWienerProbability q := by
    apply Subtype.ext
    change ((Q₀ : Measure (ℕ → BrownianPath)).map couplingRationalReindex).map (fun F => F q) = _
    rw [Measure.map_map (measurable_pi_apply q) measurable_couplingRationalReindex]
    have h := congrArg (fun R : ProbabilityMeasure BrownianPath => (R : Measure BrownianPath)) (hQ₀law (couplingRationalEnumeration q))
    change (Q₀ : Measure (ℕ → BrownianPath)).map (fun x => x (couplingRationalEnumeration q)) = _ at h ⊢
    rw [h]
    exact congrArg (fun a : ℝ => (negativeRogersPitmanWienerProbability a : Measure BrownianPath))
      (by have hqR : 0 ≤ (q : ℝ) := by exact_mod_cast hq
          change couplingEnumeratedDrift (couplingRationalEnumeration q) = (q : ℝ)
          simp only [couplingEnumeratedDrift, Equiv.symm_apply_apply, max_eq_left hqR])
  have hQord : ∀ᵐ F ∂(Q : Measure (ℚ → BrownianPath)), F ∈ negativeEntranceOrderSet ((↑) : ℚ → ℝ) :=
    (ae_map_iff measurable_couplingRationalReindex.aemeasurable
      (isClosed_negativeEntranceOrderSet ((↑) : ℚ → ℝ)).measurableSet).mpr
      (hQ₀ord.mono fun F hF => couplingRationalReindex_mem_orderSet F hF)
  exact ⟨(ℚ → BrownianPath) × (ℚ → BrownianPath), inferInstance,
    (Q : Measure (ℚ → BrownianPath)).prod (Q : Measure (ℚ → BrownianPath)),
    realDriftCouplingOfRationalPaths, inferInstance,
    realDriftCouplingOfRationalPaths_isOrdered_of_marginals (Q : Measure (ℚ → BrownianPath)) fun a ha =>
      orderedRationalPathExtension_real_law_of_radial Q hQord hQlaw
        (fun b hb => negativeRogersPitmanWienerMeasure_isConditioned b hb) a ha⟩

end DOZZ.Proofs
