module

public import PottsDiscontinuity.Torus.SmoothingSum
public import PottsDiscontinuity.Infra.Lambda

/-!
# The parameter conversion in (3.12)

This connects the proved local smoothing sums to the exact parameter `sqrt (2 + sqrt q)`.
It supplies no FK or global topological input.
-/

@[expose] public section

open Finset PottsDiscontinuity.SixVertex

namespace PottsDiscontinuity.Torus

/-- The positive parameter from (3.10), expressed using the already proved arcosh API. -/
theorem exp_add_exp_neg_arcosh (q : ℝ) (hq : 4 < q) :
    Real.exp (Real.arcosh (q.sqrt / 2)) +
      Real.exp (-Real.arcosh (q.sqrt / 2)) = q.sqrt := by
  grind [arcosh_pos_of_gt4, Real.cosh_eq]

/-- Squaring the half-parameter sum gives (3.12); positivity chooses the positive square root. -/
theorem half_exp_add_eq_sqrt (q lam : ℝ)
    (h : lam.exp + Real.exp (-lam) = q.sqrt) :
    Real.exp (lam / 2) + Real.exp (-lam / 2) = Real.sqrt (2 + q.sqrt) := by
  have hp : Real.exp (lam / 2) ^ 2 = lam.exp := by
    rw [pow_two, ← Real.exp_add]
    simp
  have hn : Real.exp (-lam / 2) ^ 2 = Real.exp (-lam) := by
    rw [pow_two, ← Real.exp_add]
    simp
  have hm : Real.exp (lam / 2) * Real.exp (-lam / 2) = 1 := by
    rw [← Real.exp_add, show lam / 2 + -lam / 2 = 0 by ring, Real.exp_zero]
  have hs : (Real.exp (lam / 2) + Real.exp (-lam / 2)) ^ 2 = 2 + q.sqrt := by
    linarith
  grind [Real.exp_pos, Real.sqrt_sq]

/-- The exact parameter in Corollary 3.13, for the canonical choice of lambda. -/
theorem half_exp_arcosh_eq_sqrt (q : ℝ) (hq : 4 < q) :
    Real.exp (Real.arcosh (q.sqrt / 2) / 2) +
      Real.exp (-Real.arcosh (q.sqrt / 2) / 2) = Real.sqrt (2 + q.sqrt) :=
  by grind [half_exp_add_eq_sqrt, exp_add_exp_neg_arcosh]

/-- The smoothing expansion in a fixed row sector at the exact parameter. -/
theorem sum_smoothingWeight_eq_Z6Vr_sqrt {N M : ℕ} (q : ℝ) (hq : 4 < q) (r : ℕ) :
    (∑ ω : ArrowConfig N M with ω.absUp + r = N / 2,
      ∑ s : Smoothing N M, smoothingWeight (Real.arcosh (q.sqrt / 2)) ω s) =
      Z6Vr (Real.sqrt (2 + q.sqrt)) N M r := by
  simp_all [sum_smoothingWeight_eq_Z6Vr, half_exp_arcosh_eq_sqrt]

end PottsDiscontinuity.Torus
