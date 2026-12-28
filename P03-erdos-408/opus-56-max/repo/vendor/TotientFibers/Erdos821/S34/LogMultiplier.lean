module

public import Erdos821.S34.CellCosts

@[expose] public noncomputable section

namespace Erdos821.S34Core

section
variable (t : ℝ)

def unitPhase  := Complex.exp (Complex.I * t)

theorem norm_unitPhase : ‖unitPhase t‖ = 1 := by
  simp [unitPhase, Complex.norm_exp]

end

section
variable (s t : ℝ)

theorem unitPhase_add : unitPhase (s + t) = unitPhase s * unitPhase t := by
  simp only [unitPhase, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem norm_unitPhase_sub : ‖unitPhase s - unitPhase t‖ ≤ |s - t| := by
  have he : unitPhase s - unitPhase t = unitPhase t * (unitPhase (s - t) - 1) := by
    rw [mul_sub, ← unitPhase_add]
    simp
  rw [he, norm_mul, norm_unitPhase, one_mul]
  simpa only [unitPhase, Real.norm_eq_abs] using
    Real.norm_exp_I_mul_ofReal_sub_one_le (x := s - t)

end

section
variable (ζ β v : ℝ)

def logMultiplier  := unitPhase (ζ * v + 2 * Real.pi * β * Real.exp v)

theorem norm_logMultiplier : ‖logMultiplier ζ β v‖ = 1 := norm_unitPhase _

end

theorem logMultiplier_difference (ζ β u v H) (hu : u ≤ H) (hv : v ≤ H) :
    ‖logMultiplier ζ β v - logMultiplier ζ β u‖ ≤
      (|ζ| + 2 * Real.pi * |β| * Real.exp H) * |v - u| := by
  calc
    _ ≤ _ := norm_unitPhase_sub _ _
    _ = |ζ * (v - u) + 2 * Real.pi * β * (Real.exp v - Real.exp u)| := by ring
    _ ≤ _ := abs_add_le _ _
    _ = |ζ| * |v - u| + 2 * Real.pi * |β| * |Real.exp v - Real.exp u| := by
      simp
    _ ≤ _ :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (show |Real.exp v - Real.exp u| ≤ Real.exp H * |v - u| by
          simpa  using
            Convex.norm_image_sub_le_of_norm_deriv_le
              (fun t _ht => Real.differentiableAt_exp) (by simp)
              (convex_Iic H) hu hv) (show 0 ≤ 2 * Real.pi * |β| by positivity))
    _ = _ := by ring
