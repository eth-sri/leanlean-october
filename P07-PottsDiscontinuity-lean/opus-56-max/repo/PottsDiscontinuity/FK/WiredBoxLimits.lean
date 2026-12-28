/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
The all-open comparison is antitone for wired laws with open exterior extension. -/
module

public import PottsDiscontinuity.FK.WiredBoxComparison
public import PottsDiscontinuity.FK.AntitoneCylinderConvergence
public import PottsDiscontinuity.FK.BoxExhaustion

/-! A common weak limit of wired FK laws along every nested exhaustive box sequence. -/

@[expose] public section

namespace PottsDiscontinuity.FK

open MeasureTheory Filter Topology
noncomputable section

private theorem wiredAllOpen_antitone_nnreal (θ : Parameters)
    (c d : LatticeVertex) (r s : ℕ)
    (hbox : latticeBox c r ⊆ latticeBox d s) (F : Finset squareLattice.edgeSet) :
    wiredBoxProbabilityMeasure θ d s (LatticeConfiguration.allOpen F) ≤
      wiredBoxProbabilityMeasure θ c r (LatticeConfiguration.allOpen F) := by
  have h := wiredBoxProbabilityMeasure_allOpen_antitone θ c d r s hbox F
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at h
  exact ENNReal.coe_le_coe.mp h

/-- The wired finite-volume laws have a unique common weak limit along every
nested exhaustive sequence of translated square boxes. -/
theorem wiredBoxLimit_existsUnique (θ : Parameters) :
    ∃! μ : ProbabilityMeasure LatticeConfiguration,
      ∀ (c : ℕ → LatticeVertex) (r : ℕ → ℕ),
        (∀ n, latticeBox (c n) (r n) ⊆ latticeBox (c (n + 1)) (r (n + 1))) →
        (∀ v : LatticeVertex, ∃ n, v ∈ latticeBox (c n) (r n)) →
        Tendsto (fun n => wiredBoxProbabilityMeasure θ (c n) (r n)) atTop (𝓝 μ) := by
  let originLaw : ℕ → ProbabilityMeasure LatticeConfiguration :=
    fun n => wiredBoxProbabilityMeasure θ (0, 0) n
  have originAntitone : ∀ F : Finset squareLattice.edgeSet,
      Antitone fun n => originLaw n (LatticeConfiguration.allOpen F) := by
    intro F m n hmn
    grind [wiredAllOpen_antitone_nnreal, latticeBox_mono]
  obtain ⟨μ, hμ, _⟩ := probabilityMeasures_tendsto_of_antitone_allOpen originAntitone
  refine ⟨μ, by
      intro c r hnest hexhaust
      have arbitraryAntitone : ∀ F : Finset squareLattice.edgeSet,
          Antitone fun n => wiredBoxProbabilityMeasure θ (c n) (r n)
            (LatticeConfiguration.allOpen F) := by
        intro F m n hmn
        simp_all [wiredAllOpen_antitone_nnreal, latticeBox_subset_of_nested]
      obtain ⟨ν, hν, _⟩ := probabilityMeasures_tendsto_of_antitone_allOpen arbitraryAntitone
      have hμF (F : Finset squareLattice.edgeSet) :
          Tendsto _ atTop
            _ :=
        LatticeConfiguration.tendsto_allOpen_of_weak hμ F
      have hνF (F : Finset squareLattice.edgeSet) :
          Tendsto _ atTop
            _ :=
        LatticeConfiguration.tendsto_allOpen_of_weak hν F
      have hμleν (F : Finset squareLattice.edgeSet) :
          μ (LatticeConfiguration.allOpen F) ≤ ν (LatticeConfiguration.allOpen F) := by
        have hfixed (j : ℕ) :
            μ (LatticeConfiguration.allOpen F) ≤
              wiredBoxProbabilityMeasure θ (c j) (r j) (LatticeConfiguration.allOpen F) := by
          obtain ⟨N, hN⟩ := latticeBox_subset_eventually_of_nested_exhaustive
            origin_latticeBox_nested origin_latticeBox_exhaustive (c j) (r j)
          apply le_of_tendsto_of_tendsto (hμF F) tendsto_const_nhds
          exact eventually_atTop.2 ⟨N, by grind [wiredAllOpen_antitone_nnreal]⟩
        exact le_of_tendsto_of_tendsto tendsto_const_nhds (hνF F)
          (Eventually.of_forall hfixed)
      have hνleμ (F : Finset squareLattice.edgeSet) :
          ν (LatticeConfiguration.allOpen F) ≤ μ (LatticeConfiguration.allOpen F) := by
        have hfixed (j : ℕ) :
            ν (LatticeConfiguration.allOpen F) ≤ originLaw j (LatticeConfiguration.allOpen F) := by
          obtain ⟨N, hN⟩ := latticeBox_subset_eventually_of_nested_exhaustive
            hnest hexhaust (0, 0) j
          apply le_of_tendsto_of_tendsto (hνF F) tendsto_const_nhds
          exact eventually_atTop.2 ⟨N, by grind [wiredAllOpen_antitone_nnreal]⟩
        exact le_of_tendsto_of_tendsto tendsto_const_nhds (hμF F)
          (Eventually.of_forall hfixed)
      have hμν : μ = ν := by
        apply LatticeConfiguration.probabilityMeasure_eq_of_allOpen
        grind
      grind, ?_⟩
  intro ν hν
  have hνorigin := hν _ _
    origin_latticeBox_nested origin_latticeBox_exhaustive
  grind

end
end PottsDiscontinuity.FK
