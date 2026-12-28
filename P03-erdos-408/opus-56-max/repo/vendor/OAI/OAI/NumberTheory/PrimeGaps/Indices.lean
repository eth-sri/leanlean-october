module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

namespace OAI.LargePrimeGaps

noncomputable def theta (n)  := if Nat.Prime n then Real.log n else 0

theorem log_pos_of_two_le {X : ℕ} (hX : 2 ≤ X) : 0 < Real.log (X : ℝ) :=
  Real.log_pos (by exact_mod_cast show 1 < X by omega)
