module

public import Erdos821.Blueprint.Analytic
public import OAI.NumberTheory.PrimeGaps.MultiplicativeSieve

@[expose] public section

set_option maxHeartbeats 1000000

namespace Erdos821.P4Rat

open Blueprint.Analytic

/-- §3 rational Fourier expansion, on the group of reduced residue classes.
Suggested proof: coefficient = normalized character transform of the unit
phase; reconstruct by DirichletCharacter.sum_char_inv_mul_char_eq, and use
OAI.LargePrimeGaps.character_transform_bound for the L1 estimate. -/
def RationalFourierTask : Prop :=
  ∀ (r : ℕ) (u : ℤ), 1 ≤ r →
    ∃ c : DirichletCharacter ℂ r → ℂ,
      (∑ ψ, ‖c ψ‖) ≤ Real.sqrt (r.totient : ℝ) ∧
      ∀ n : ℕ, Nat.Coprime n r →
        e ((u : ℝ) * n / r) = ∑ ψ, c ψ * ψ (n : ZMod r)

section
variable (t : ℝ)

lemma rf_e_norm : ‖e t‖ = 1 := by
  unfold e
  rw [show 2 * Real.pi * t * Complex.I = (2 * Real.pi * t : ℝ) * Complex.I by
      push_cast
      ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma rf_e_add_int (k : ℤ) : e (t + (k : ℝ)) = e t := by
  have hcast : (t + k : ℝ) = (t : ℝ) + ((k : ℤ) : ℂ) := by
    push_cast
    ring
  unfold e
  rw [show (2 * (Real.pi : ℂ) * (t + k : ℝ) * Complex.I : ℂ) = 2 * (Real.pi : ℂ) * (t : ℝ) * Complex.I + ((k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by grind, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I k, mul_one]

end

variable (r : ℕ)

section
variable (u : ℤ) (v : (ZMod r)ˣ)

noncomputable def rf_unitPhase  :=
  e (u * v.val.val / r)

lemma rf_unitPhase_norm : ‖rf_unitPhase r u v‖ = 1 :=
  rf_e_norm _

end

noncomputable def rf_coeff [NeZero r] (u) (ψ : DirichletCharacter ℂ r)  :=
  (r.totient : ℂ) ⁻¹ * ∑ v : (ZMod r)ˣ, rf_unitPhase r u v * star (ψ v.val)
