/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
The monotone cylinder argument is adapted to antitone cylinder probabilities. -/
module

public import PottsDiscontinuity.FK.CylinderConvergence

@[expose] public section

open Set MeasureTheory Filter Topology

namespace PottsDiscontinuity.FK

noncomputable section

/-- If every finite all-open cylinder probability is antitone along a sequence,
then the sequence converges weakly to a unique probability measure. -/
theorem probabilityMeasures_tendsto_of_antitone_allOpen
    {μs : ℕ → ProbabilityMeasure LatticeConfiguration}
    (hanti : ∀ F : Finset squareLattice.edgeSet,
      Antitone fun n => μs n (LatticeConfiguration.allOpen F)) :
    ∃! μ : ProbabilityMeasure LatticeConfiguration, Tendsto μs atTop (𝓝 μ) := by
  obtain ⟨μ, φ, hφ, hweak⟩ := CompactSpace.tendsto_subseq μs
  have hlimit (F : Finset squareLattice.edgeSet) :
      μ _ =
        ⨅ n, μs n _ := tendsto_nhds_unique (LatticeConfiguration.tendsto_allOpen_of_weak hweak F) ((tendsto_atTop_ciInf (hanti F) (by simp)).comp hφ.tendsto_atTop)
  have hfull  := (continuous_cylinderProbabilityCoordinates.isClosedEmbedding (by
      intro μ₁ μ₂ h
      apply LatticeConfiguration.probabilityMeasure_eq_of_allOpen
      intro F
      exact congrFun h F)).tendsto_nhds_iff.mpr (by
      apply tendsto_pi_nhds.2
      intro F
      let f : ℕ → NNReal := fun n => μs n (LatticeConfiguration.allOpen F)
      have ht := tendsto_atTop_ciInf (hanti F) (by simp)
      change Tendsto f atTop (𝓝 (μ _))
      grind)
  refine ⟨μ, hfull, ?_⟩
  intro ν hν
  exact tendsto_nhds_unique hν hfull

end
end PottsDiscontinuity.FK
