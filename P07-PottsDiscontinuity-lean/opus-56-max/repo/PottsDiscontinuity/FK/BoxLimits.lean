/- Original assembly of the ported finite-box limits and the exact frozen cylinder bridge. -/
module

public import PottsDiscontinuity.FK.FrozenLimitBridge
public import PottsDiscontinuity.FK.FreeBoxLimit
public import PottsDiscontinuity.FK.WiredBoxLimits
public import PottsDiscontinuity.FK.BoundaryPartitionLaw

@[expose] public section

open MeasureTheory Filter Topology

namespace PottsDiscontinuity.FK

noncomputable section

/-- The origin-centered ported box is exactly the frozen box. -/
theorem latticeBox_origin_eq_box (n : ℕ) : latticeBox (0, 0) n = box n := by
  grind [latticeBox, box]

/-- Every weak limit of the ported free origin-box laws has the exact frozen characterization. -/
theorem isRCInfiniteVolumeLimit_of_freeBox_tendsto (θ : Parameters)
    (μ : ProbabilityMeasure LatticeConfiguration)
    (hμ : Tendsto (fun n => boxProbabilityMeasure θ (0, 0) n) atTop (𝓝 μ)) :
    IsRCInfiniteVolumeLimit θ.toP θ.toQ 0 μ.toMeasure := by
  refine isRCInfiniteVolumeLimit_of_extended_tendsto θ 0
    _ latticeBox_origin_eq_box
    (fun n => boxConfiguration _ n) ?_ μ ?_
  · intro n C f
    exact boxConfiguration_at _ n C f
  assumption

/-- Every weak limit of the ported wired origin-box laws has the exact frozen characterization. -/
theorem isRCInfiniteVolumeLimit_of_wiredBox_tendsto (θ : Parameters)
    (μ : ProbabilityMeasure LatticeConfiguration)
    (hμ : Tendsto (fun n => wiredBoxProbabilityMeasure θ (0, 0) n) atTop (𝓝 μ)) :
    IsRCInfiniteVolumeLimit θ.toP θ.toQ 1 μ.toMeasure := by
  refine isRCInfiniteVolumeLimit_of_extended_tendsto θ 1
    _ latticeBox_origin_eq_box
    (fun n => wiredBoxConfiguration _ n) ?_ μ ?_
  · intro n C f
    exact wiredBoxConfiguration_at _ n C f
  assumption

end
end PottsDiscontinuity.FK
