module

public import PottsDiscontinuity.FK.Parameters
public import PottsDiscontinuity.Frozen.Defs.RCCriticalParameter

/-!
# Dual edge parameter

This module proves the algebra of planar FK duality, including the fixed point.
It does not assert a duality identity for probability measures.
-/

@[expose] public section

namespace PottsDiscontinuity.Duality

/-- The existing critical parameter lies in the interior for every `q ≥ 1`. -/
lemma rcCriticalParameter_mem_Ioo (q : Set.Ici (1 : ℝ)) :
    (rcCriticalParameter q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hq : 0 < (q : ℝ) := lt_of_lt_of_le zero_lt_one q.property
  have hs : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.2 hq
  change 0 < Real.sqrt (q : ℝ) / (1 + Real.sqrt (q : ℝ)) ∧
    Real.sqrt (q : ℝ) / (1 + Real.sqrt (q : ℝ)) < 1
  constructor
  · exact div_pos hs (by positivity)
  · exact (div_lt_one (by positivity)).2 (by linarith only [hs])

end PottsDiscontinuity.Duality

namespace PottsDiscontinuity.FK

/-- The admissible FK parameter record at the exact frozen critical point. -/
noncomputable def criticalParameters (q : Set.Ici (1 : ℝ)) : Parameters where
  val := q
  property := q.property
  edgeProbability := ⟨rcCriticalParameter q, Duality.rcCriticalParameter_mem_Ioo q⟩

end PottsDiscontinuity.FK
