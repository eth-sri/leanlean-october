module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homotopy.Path
public import PottsDiscontinuity.Duality.ConnectionEvents
public import PottsDiscontinuity.FK.FreeBoxLimitV1
public import PottsDiscontinuity.FK.BoxCompactness
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import PottsDiscontinuity.FK.ComponentSupermodular
public import PottsDiscontinuity.FK.ProbabilityProduct
public import PottsDiscontinuity.FK.BoxLimits
public import PottsDiscontinuity.Infra.CylinderUniqueness

/-! Positive association for actual, unbounded free connectivity events. -/

@[expose] public section

open MeasureTheory Filter Topology

namespace PottsDiscontinuity.Duality

open FK

/-- Any frozen free box limit is the existing unique free weak limit. -/
lemma free_limit_eq_selected (θ : Parameters) (μ : Measure LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ 0 μ) :
    μ = (Classical.choose (freeBoxLimit_existsUnique θ)).toMeasure := by
  let ν := Classical.choose (freeBoxLimit_existsUnique θ)
  have hν := (Classical.choose_spec (freeBoxLimit_existsUnique θ)).1
    (fun _ => (0, 0)) (fun n => n) origin_latticeBox_nested origin_latticeBox_exhaustive
  exact rc_limit_unique θ.toP θ.toQ 0 μ ν.toMeasure hμ
    (isRCInfiniteVolumeLimit_of_freeBox_tendsto θ ν hν)

end PottsDiscontinuity.Duality
