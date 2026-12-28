module

public import Erdos408.OneSided.Decomposition.LiftSum
public import Erdos408.OneSided.Decomposition.Measure

/-!
# Shared labels and pad collisions

Label tuples and pads drawn independently with the harmonic laws `μ_i(p) = 1/(p V_i)`.

* Two label tuples share a prime with probability at most `K² ε`, where `ε` bounds every
  atom `μ_i(p)` (PD Lemma 1.2 and `mem:unshared-collisions`).
* The pads fail to be distinct and disjoint from the labels with probability at most
  `((KJ)² + 2KJ) ε` (PD §4.9).
-/

@[expose] public section

namespace Erdos408.OneSided

open Finset

variable {K : ℕ}

/-- The probability `∏_i μ_i(p_i)` of a label tuple. -/
noncomputable def labelWeight (x) (d : Data K) (p : Fin K → ℕ)  :=
  ∏ i, 1 / (p i * harmonicMass (band x (d.a i)))

section
variable {S : Finset ℕ} (hS : 0 < harmonicMass S)
include hS

/-- Each harmonic law has total mass one. -/
theorem sum_one_div_mul_harmonicMass :
    ∑ y ∈ S, 1 / (y * harmonicMass S) = 1 := by
  calc _ = ∑ y ∈ S, 1 / y * (harmonicMass S)⁻¹ :=
        sum_congr rfl fun y _ => by ring
    _ = _ := by rw [← sum_mul]; rfl
    _ = 1 := mul_inv_cancel₀ hS.ne'

/-- The atoms of a harmonic law are nonnegative. -/
theorem one_div_mul_harmonicMass_nonneg (y : ℕ) :
    0 ≤ 1 / ((y : ℝ) * harmonicMass S) := by
  positivity

end

/-- The label tuples have total mass one. -/
theorem sum_labelWeight {x : ℝ} {d : Data K} (hV : ∀ i, 0 < harmonicMass (band x (d.a i))) :
    ∑ p ∈ d.labels x, labelWeight x d p = 1 := by
  unfold labelWeight Data.labels
  exact sum_piFinset_prod_eq_one fun i => sum_one_div_mul_harmonicMass (hV i)
