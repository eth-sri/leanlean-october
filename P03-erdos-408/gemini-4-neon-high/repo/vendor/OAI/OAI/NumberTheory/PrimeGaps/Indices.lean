module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

namespace OAI.LargePrimeGaps

noncomputable def theta (n : ℕ) : ℝ := if Nat.Prime n then Real.log n else 0

end OAI.LargePrimeGaps
