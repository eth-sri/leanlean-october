module

public import DOZZ.Brownian.ReflectionJointInputLaw
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Metrizable.ContinuousMap
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The summable probability budget used for the compact coordinate sets. -/
def couplingCompactBudget (ε : ℝ≥0∞) (j : ℕ) : ℝ≥0∞ :=
  ε * 2 ^ (-1 - j : ℤ)

/-- Joint tightness on a countable product follows from tightness of each marginal family. -/
theorem isTightMeasureSet_countable_product_of_marginals
    {E : ℕ → Type*} [∀ j, TopologicalSpace (E j)] [∀ j, T2Space (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    (S : Set (Measure (∀ j, E j)))
    (hmarginal : ∀ j, IsTightMeasureSet ((fun μ => μ.map  fun x => x j ) '' S)) :
    IsTightMeasureSet S := by
  classical
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  have hchoice j : ∃ K , IsCompact K ∧
      ∀ μ ∈ S, (μ.map fun x => x j) Kᶜ ≤ couplingCompactBudget ε j := by
    obtain ⟨K, hK, htail⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (hmarginal j)
        _ (show 0 < couplingCompactBudget ε j from ENNReal.mul_pos hε.ne' (ENNReal.zpow_pos (by norm_num) (by norm_num) _).ne')
    grind
  choose K hK htail using hchoice
  refine ⟨Set.pi univ K, ?_, ?_⟩
  · rw [show Set.pi univ K = {x | ∀ j, x j ∈ K j} by grind]
    exact isCompact_pi_infinite hK
  intro μ hμ
  exact ((show μ _ ≤ ∑' j, μ _ by
      rw [show ∀ (K : ∀ j, Set _), (Set.pi univ K)ᶜ = ⋃ j, (fun x  => x j) ⁻¹' (K j)ᶜ by
          intro K
          ext x
          simp]
      exact measure_iUnion_le _).trans_eq (by
apply tsum_congr
intro j
exact (Measure.map_apply (measurable_pi_apply j) ((fun j => (hK j).measurableSet) j).compl).symm)).trans ((ENNReal.tsum_le_tsum fun j => htail j μ hμ).trans_eq (by
      simp [couplingCompactBudget, ENNReal.tsum_mul_left, ENNReal.tsum_two_zpow_neg_add_one]))

/-- Prokhorov supplies a joint probability limit along one subsequence on a Polish carrier. -/
theorem coupling_subsequence_of_tight
    {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : ℕ → ProbabilityMeasure E)
    (htight : IsTightMeasureSet {Q  | ∃ n, Q = (μ n : Measure E)}) :
    ∃ Q , ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 Q) := by
  let _ := upgradeIsCompletelyMetrizable E
  obtain ⟨Q, _, φ, hφ, hQ⟩ := (show IsCompact (closure (range μ)) by
      apply isCompact_closure_of_isTightMeasureSet
      grind).tendsto_subseq
    fun n => subset_closure (mem_range_self n)
  grind

/-- The countable continuous-path coupling limit. Each prescribed marginal is a
whole continuous-path probability law, and every all-time order constraint survives. -/
theorem conditioned_countable_ordered_path_limit {v : ℕ → ℝ} (μ : ℕ → ProbabilityMeasure (ℕ → BrownianPath)) {R : ℕ → ProbabilityMeasure BrownianPath} (hmarginal : ∀ j, Tendsto (fun n => (μ n).map (fun x => x j)) atTop (𝓝 (R j))) (horder : ∀ n, ∀ᵐ x ∂(μ n : Measure (ℕ → BrownianPath)),
      x ∈ negativeEntranceOrderSet v) :
    ∃ Q : ProbabilityMeasure (ℕ → BrownianPath),
      (∀ j, Q.map (fun x => x j) = R j) ∧
        ∀ᵐ x ∂(Q : Measure (ℕ → BrownianPath)), x ∈ negativeEntranceOrderSet v := by
  obtain ⟨Q, _, _, _, hQR, hQorder⟩ :=
     show ∃ Q , ∃ φ , StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 Q) ∧ (∀ j, Q.map _ = R j) ∧ ∀ᵐ x ∂(Q : Measure _), x ∈ ( negativeEntranceOrderSet v  : Set _) by
      have hS :=  isClosed_negativeEntranceOrderSet v 
      obtain ⟨Q, φ, hφ, hQ, hmarginalQ⟩ :=
         show ∃ Q , ∃ φ , StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 Q) ∧ ∀ j, Q.map _ = R j by
          obtain ⟨Q, φ, hφ, hQ⟩ := coupling_subsequence_of_tight μ (by
              apply isTightMeasureSet_countable_product_of_marginals
              intro j
              convert   show IsTightMeasureSet {R  | ∃ n, R = ((fun n => (μ n).map fun x => x j) n : Measure  BrownianPath )} by
                  have hμQ :=  hmarginal j 
                  let _ := upgradeIsCompletelyMetrizable  BrownianPath 
                  have htight := isTightMeasureSet_of_isCompact_closure (hμQ.isCompact_insert_range.of_isClosed_subset isClosed_closure
                                                                           (hμQ.isCompact_insert_range.isClosed.closure_subset_iff.mpr (subset_insert (R j) _)))
                  grind   using 1
              aesop)
          refine ⟨Q, φ, hφ, hQ, ?_⟩
          intro j
          exact tendsto_nhds_unique (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ Q hQ (continuous_apply j)) ((hmarginal j).comp hφ.tendsto_atTop) 
      exact ⟨Q, φ, hφ, hQ, hmarginalQ, by
          have hμS n : ∀ᵐ x ∂((μ ∘ φ) n : Measure (ℕ → BrownianPath)), x ∈  negativeEntranceOrderSet v  := horder _
          let _ := upgradeIsCompletelyMetrizable (ℕ → BrownianPath)
          have hmass n : ((μ ∘ φ) n : Measure (ℕ → BrownianPath)) (negativeEntranceOrderSet v) = 1 := by
            have := (ae_mem_iff_measure_eq hS.measurableSet.nullMeasurableSet).mp (hμS n)
            simpa using this
          have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hQ hS
          apply (ae_mem_iff_measure_eq hS.measurableSet.nullMeasurableSet).mpr
          simp_all⟩ 
  grind

end DOZZ.Proofs
