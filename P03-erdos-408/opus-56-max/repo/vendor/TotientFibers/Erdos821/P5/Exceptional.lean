module

public import Erdos821.Blueprint.Classical

public section

namespace Erdos821.P5Core

open Blueprint.Analytic

/-- The occupied cells are finite before any analytic estimate is used. -/
theorem occupied_finite (s) (b) (threshold Tmax) :
    (occupied s b threshold Tmax).Finite := by
  apply (Set.finite_Icc (⌈-Tmax - 1⌉) ⌊Tmax⌋).subset
  intro j hj
  obtain ⟨t, hjt, htj, ht, _⟩ := hj
  have ht' := abs_le.mp ht
  constructor
  · apply Int.ceil_le.mpr
    linarith
  · apply Int.le_floor.mpr
    linarith
