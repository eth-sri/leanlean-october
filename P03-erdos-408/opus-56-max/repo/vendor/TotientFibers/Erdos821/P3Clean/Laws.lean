module

public import Erdos821.P3Clean.Structure

/-! Probability normalization of the original auxiliary laws. -/

public section

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph

variable {P : PrimeGroups}

variable (g : P.Group)

theorem mu_pos (p) : 0 < P.mu g p := by
  unfold PrimeGroups.mu
  exact inv_pos.mpr (mul_pos (by
      unfold PrimeGroups.V
      apply Finset.sum_pos'
      · simp
      · refine ⟨p.val, p.property, ?_⟩
        exact inv_pos.mpr (by exact_mod_cast (P.prime g p.val p.property).pos))
    (by exact_mod_cast (P.prime g p.val p.property).pos))

theorem mu_sum (hV : P.V g ≠ 0) : ∑ p : P.Prime g, P.mu g p = 1 := by
  classical
  simp only [PrimeGroups.mu, mul_inv_rev]
  rw [← Finset.sum_mul, show ∑ p : P.Prime g, (p.val : ℝ)⁻¹ = P.V g by
      symm
      exact Finset.sum_subtype (P.primes g) (fun _ => Iff.rfl) (fun p => (p : ℝ)⁻¹), mul_inv_cancel₀ hV]
