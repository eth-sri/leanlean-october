module

public import Erdos821.P3Clean.TiltedIdealKernel
public import Erdos821.S2.ClosedPaths
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A unit-period Fourier integral enforces return of the physical position. -/

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

theorem phase_prod {ι } (s) (f : ι → ℝ) :
    ∏ i ∈ s, phase (f i) = phase (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, Erdos821.P3Clean.phase_add]

theorem integral_phase_int (n : ℤ) :
    ∫ theta : ℝ in (0 : ℝ)..1, phase (theta * n) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [phase]
  · rw [ite_eq_right hn]
    let c : ℂ := 2 * Real.pi * n * Complex.I
    have hf (theta : ℝ) : phase (theta * n) = Complex.exp (c * theta) := by
      unfold phase
      congr 1
      push_cast
      ring
    simp_rw [hf]
    rw [integral_exp_mul_complex (show c ≠ 0 from mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) (by exact_mod_cast hn)) Complex.I_ne_zero)]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, show Complex.exp c = 1 by
        rw [show c = n * (2 * Real.pi * Complex.I) by ring]
        exact Complex.exp_int_mul_two_pi_mul_I n,
      Complex.exp_zero, sub_self, zero_div]

namespace ResiduePath

variable {F : FixedData} {P : PrimeGroups} {J m n : ℕ} {A : Model F P J m}
  (Q : ResiduePath A n)

theorem offset_last : Q.offset (Fin.last n) = ∑ i : Fin n, Q.step i := by
  unfold offset
  simp

section
variable (theta : ℝ)

theorem edgeCoefficient_phase (i) :
    Q.edgeCoefficient theta i = Q.edgeCoefficient 0 i * phase (theta * Q.step i) := by
  simp only [edgeCoefficient, zero_mul, phase, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one]

theorem weight_phase_factor :
    Q.Weight theta = Q.Weight 0 * phase (theta * Q.offset (Fin.last n)) := by
  unfold Weight
  simp_rw [Q.edgeCoefficient_phase theta]
  rw [Finset.prod_mul_distrib, phase_prod]
  have hs : ∑ i : Fin n, theta * Q.step i = theta * Q.offset (Fin.last n) := by
    rw [← Finset.mul_sum, Q.offset_last, Int.cast_sum]
  grind

end

theorem weight_continuous : Continuous (fun theta => Q.Weight theta) := by
  rw [funext Q.weight_phase_factor]
  exact continuous_const.mul (by
      unfold phase
      fun_prop)

theorem integral_weight :
    ∫ theta : ℝ in (0 : ℝ)..1, Q.Weight theta =
      if Q.offset (Fin.last n) = 0 then Q.Weight 0 else 0 := by
  rw [show (fun theta => Q.Weight theta) = fun theta => Q.Weight 0 * phase (theta * Q.offset (Fin.last n)) from funext Q.weight_phase_factor, intervalIntegral.integral_const_mul, integral_phase_int]
  simp
