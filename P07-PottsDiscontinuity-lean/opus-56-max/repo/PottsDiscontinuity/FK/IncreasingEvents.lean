/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Parameter generalization: independent 0 < p < 1 and 1 ≤ q, with no upper bound on q. -/
module

public import PottsDiscontinuity.FK.BoundaryComparison
public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import PottsDiscontinuity.FK.ComponentSupermodular

/-!
# FKG and wiring comparison for actual increasing events

The finite sums are identified with the real-valued probabilities of the
existing full power-set FK measure. In particular the correlation inequality
and wiring comparison below are statements about that measure itself.
-/

@[expose] public section

namespace PottsDiscontinuity.FK

open scoped BigOperators
noncomputable section

variable {V : Type*} [Finite V] {G : SimpleGraph V}
local instance increasingEventsEdgeFintype : Fintype G.edgeSet := Fintype.ofFinite _
local instance increasingEventsEdgeDecidableEq : DecidableEq G.edgeSet := Classical.decEq _

theorem measure_toReal_eq_indicator_sum (q : Parameters) (ξ : BoundaryCondition V)
    (s : Set (Configuration G)) :
    (measure G q ξ s).toReal =
      ∑ A, configurationProbability G q ξ A * s.indicator (fun _ => 1) A := by
  classical
  rw [measure_apply, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro A hA
    by_cases h : A ∈ s
    · grind [Set.indicator, law_apply, ENNReal.toReal_ofReal, configurationProbability_pos]
    simp_all
  intro A hA
  by_cases h : A ∈ s
  · simpa [h] using (law G q ξ).apply_ne_top A
  simp_all

omit [Finite V] in
private theorem event_indicator_nonneg (s : Set (Configuration G)) :
    ∀ A, 0 ≤ s.indicator (fun _ => (1 : ℝ)) A := by
  grind [Set.indicator]

omit [Finite V] in
private theorem event_indicator_monotone (s : Set (Configuration G)) (hs : IsUpperSet s) :
    Monotone (s.indicator (fun _ => (1 : ℝ))) := by
  classical
  intro A B hAB
  by_cases hA : A ∈ s
  · have hB := hs hAB hA
    simp_all
  simp_all [event_indicator_nonneg]

/-- Increasing event probabilities increase when boundary identifications are added. -/
theorem measure_boundary_comparison (q : Parameters) (ξ η : BoundaryCondition V)
    (hξη : ξ.partition ≤ η.partition) (s : Set (Configuration G)) (hs : IsUpperSet s) :
    (measure G q ξ s).toReal ≤ (measure G q η s).toReal := by
  have h := configurationProbability_boundary_comparison q ξ η hξη
    _ (event_indicator_nonneg s) (event_indicator_monotone s hs)
  grind [measure_toReal_eq_indicator_sum]

end
end PottsDiscontinuity.FK
