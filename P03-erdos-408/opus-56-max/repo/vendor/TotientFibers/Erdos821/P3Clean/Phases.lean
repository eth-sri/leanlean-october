module

public import Erdos821.P3Clean.FiniteFourier

/-! Unit character factors can be absorbed into the ideal frequency. -/

public section

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph

theorem phase_nat_mul (theta : ℝ) (n : ℕ) :
    phase (theta * n) = phase theta ^ n := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem exists_phase_of_norm_one (z) (h : ‖z‖ = 1) :
    ∃ theta, phase theta = z := by
  refine ⟨z.arg / (2 * Real.pi), ?_⟩
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have he : (2 : ℝ) * Real.pi * (z.arg / (2 * Real.pi)) = z.arg :=
    mul_div_cancel₀ _ hpi
  unfold phase
  rw [show 2 * Real.pi * (z.arg / (2 * Real.pi) : ℝ) = (z.arg : ℂ) by exact_mod_cast he]
  simpa only [h, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z

theorem imaginaryPower_mul (a b) (ha : 0 < a) (hb : 0 < b) (zeta) :
    imaginaryPower (a * b) zeta = imaginaryPower a zeta * imaginaryPower b zeta := by
  unfold imaginaryPower
  rw [Nat.cast_mul, Real.log_mul (by positivity)
    (by positivity), ← Complex.exp_add]
  congr 1
  push_cast
  ring
