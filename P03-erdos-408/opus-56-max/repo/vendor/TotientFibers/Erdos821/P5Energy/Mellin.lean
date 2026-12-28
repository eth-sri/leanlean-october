module

public import Erdos821.P5Energy.Kernel
public import Mathlib.Analysis.Real.Pi.Bounds

/-! The Mellin kernel `M(t,t')`, its decay, and the Schur bound for the weighted
`u`-energy of the log-coordinate amplitude transform. -/

@[expose] public noncomputable section

open MeasureTheory

open scoped FourierTransform

namespace Erdos821.P5Energy

section
variable (x : ℝ)

/-- `e^{i x}`. -/
def phase  := Complex.exp (x * Complex.I)

@[simp] theorem norm_phase : ‖phase x‖ = 1 := by
  simp [phase, Complex.norm_exp_ofReal_mul_I]

end

theorem continuous_phase : Continuous phase := by
  unfold phase; fun_prop

/-- The amplitude with its oscillation, in log coordinates. -/
def ampE (h t u : ℝ)  := amp (h * t / (2 * Real.pi)) u * phase (-(t * u))

/-- Polynomial decay weight. -/
def omega (h : ℝ) (N) (t)  := ((1 + |h * t|) ^ N)⁻¹

/-- Schur kernel. -/
def kern (ξ : ℝ)  := (1 + ξ ^ 2)⁻¹

section
variable (h : ℝ) (N : ℕ)

section
variable (t : ℝ)

theorem omega_nonneg : 0 ≤ omega h N t := by
  unfold omega; positivity

theorem omega_le_one : omega h N t ≤ 1 := by
  unfold omega
  apply inv_le_one_of_one_le₀
  exact one_le_pow₀ (by grind)

end

theorem continuous_omega : Continuous (omega h N) := by
  unfold omega
  apply Continuous.inv₀ (by fun_prop)
  intro t; positivity

end

theorem kern_nonneg (ξ) : 0 ≤ kern ξ := by unfold kern; positivity

theorem continuous_kern : Continuous kern := by
  unfold kern
  apply Continuous.inv₀ (by fun_prop)
  intro t; positivity

theorem integrable_kern : Integrable kern := integrable_inv_one_add_sq

theorem integral_kern_sub (t) : ∫ t' : ℝ, kern (t - t') = Real.pi := by
  rw [integral_sub_left_eq_self kern volume t]
  exact integral_univ_inv_one_add_sq

variable (h t t' : ℝ)

/-- The Mellin kernel. -/
def Mker  :=
  ∫ u : ℝ, logCompactWeight u * (ampE h t u * (starRingEnd ℂ) (ampE h t' u))

theorem Mker_eq_fourier :
    Mker h t t' = 𝓕 (gfun (h * t / (2 * Real.pi)) (h * t' / (2 * Real.pi)))
      ((t - t') / (2 * Real.pi)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Mker]
  congr 1
  funext u
  rw [smul_eq_mul, ← show phase (-(t * u)) * (starRingEnd ℂ) (phase (-(t' * u))) = Complex.exp ((-2 * Real.pi * u * ((t - t') / (2 * Real.pi)) : ℝ) * Complex.I) by
      unfold phase
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      field_simp
      ring]
  unfold ampE gfun
  grind
