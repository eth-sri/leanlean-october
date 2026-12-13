/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Coupling.Assembly
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Metrizable.ContinuousMap

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set
open scoped ENNReal NNReal Topology

namespace DOZZ.Proofs

/-- The countable continuous-path coupling limit. Each prescribed marginal is a
whole continuous-path probability law, and every all-time order constraint survives. -/
theorem conditioned_countable_ordered_path_limit
    (v : ℕ → ℝ) (μ : ℕ → ProbabilityMeasure (ℕ → BrownianPath))
    (R : ℕ → ProbabilityMeasure BrownianPath)
    (hmarginal : ∀ j, Tendsto (fun n => (μ n).map (fun x => x j)) atTop (𝓝 (R j)))
    (horder : ∀ n, ∀ᵐ x ∂(μ n : Measure (ℕ → BrownianPath)),
      x ∈ negativeEntranceOrderSet v) :
    ∃ Q : ProbabilityMeasure (ℕ → BrownianPath),
      (∀ j, Q.map (fun x => x j) = R j) ∧
        ∀ᵐ x ∂(Q : Measure (ℕ → BrownianPath)), x ∈ negativeEntranceOrderSet v := by
  classical
  let _ := upgradeIsCompletelyMetrizable BrownianPath
  let _ := upgradeIsCompletelyMetrizable (ℕ → BrownianPath)
  have htight : IsTightMeasureSet ((fun P : ProbabilityMeasure (ℕ → BrownianPath) => (P : Measure (ℕ → BrownianPath))) '' range μ) := by
    refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
    have hchoice : ∀ j, ∃ K : Set BrownianPath, IsCompact K ∧
        ∀ n, (((μ n).map (fun x => x j) : ProbabilityMeasure BrownianPath) : Measure BrownianPath) Kᶜ ≤
          ε * 2 ^ (-1 - j : ℤ) := fun j => by
      have hc := (hmarginal j).isCompact_insert_range.of_isClosed_subset isClosed_closure
        ((hmarginal j).isCompact_insert_range.isClosed.closure_subset_iff.mpr (subset_insert _ _))
      obtain ⟨K, hK, htail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
        (isTightMeasureSet_of_isCompact_closure hc) (ε * 2 ^ (-1 - j : ℤ))
        (ENNReal.mul_pos hε.ne' (ENNReal.zpow_pos (by norm_num) (by norm_num) _).ne')
      exact ⟨K, hK, fun n => htail _ ⟨_, ⟨n, rfl⟩, rfl⟩⟩
    choose K hK htail using hchoice
    refine ⟨Set.pi univ K, by simpa [Set.pi] using isCompact_pi_infinite hK, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    calc (μ n : Measure (ℕ → BrownianPath)) (Set.pi univ K)ᶜ
        = (μ n : Measure (ℕ → BrownianPath)) (⋃ j, (fun x : ℕ → BrownianPath => x j) ⁻¹' (K j)ᶜ) := by
          congr 1; ext x; simp [not_forall]
      _ ≤ ∑' j, (μ n : Measure (ℕ → BrownianPath)) ((fun x => x j) ⁻¹' (K j)ᶜ) := measure_iUnion_le _
      _ = ∑' j, (((μ n).map (fun x => x j) : ProbabilityMeasure BrownianPath) : Measure BrownianPath) (K j)ᶜ :=
          tsum_congr fun j => (Measure.map_apply (measurable_pi_apply j) (hK j).measurableSet.compl).symm
      _ ≤ ∑' j : ℕ, ε * 2 ^ (-1 - (j : ℤ)) := ENNReal.tsum_le_tsum fun j => htail j n
      _ = ε := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_two_zpow_neg_add_one, mul_one]
  obtain ⟨Q, _, φ, hφ, hQ⟩ := (isCompact_closure_of_isTightMeasureSet htight).tendsto_subseq
    fun n => subset_closure (mem_range_self n)
  refine ⟨Q, fun j => tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hQ (continuous_apply j))
      ((hmarginal j).comp hφ.tendsto_atTop), ?_⟩
  have hS := isClosed_negativeEntranceOrderSet v
  have hmass : ∀ n, ((μ ∘ φ) n : Measure (ℕ → BrownianPath)) (negativeEntranceOrderSet v) = 1 :=
    fun n => by simpa using (ae_mem_iff_measure_eq hS.measurableSet.nullMeasurableSet).mp (horder (φ n))
  have hone : (1 : ℝ≥0∞) ≤ (Q : Measure (ℕ → BrownianPath)) (negativeEntranceOrderSet v) := by
    simpa only [hmass, limsup_const] using ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hQ hS
  exact (ae_mem_iff_measure_eq hS.measurableSet.nullMeasurableSet).mpr
    (le_antisymm (measure_mono (subset_univ _)) (by simpa using hone))

end DOZZ.Proofs
