module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import OAI.NumberTheory.DirichletL.Inversion.KernelSourceUniform
public import OAI.NumberTheory.DirichletL.CompactProfileFamily
public import OAI.NumberTheory.DirichletL.Descent.ActualProfiles
public import OAI.NumberTheory.DirichletL.Descent.DescentHeight

@[expose] public noncomputable section

namespace OAI

open MeasureTheory FourierBridge

open scoped SchwartzMap FourierTransform

namespace SevenEighths.InverseClippingProfiles

section
variable (v : ℝ → ℂ) (L ρ : ℝ)

def logWindow (y)  := v ((y + ρ) / L)

def rootedWindow (a H y)  :=
  Real.exp (a * y - H * L) * logWindow v L ρ y

end

def rootSchwartz (v : 𝓢(ℝ, ℂ)) (M B L ρ a H : ℝ)
    (hL : 0 < L) (hρ : |ρ| ≤ B * L)
    (hv : Function.support v ⊆ Set.Icc (-M) M) : 𝓢(ℝ, ℂ) :=
  (show HasCompactSupport (rootedWindow v L ρ a H) by
      apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      intro y hy
      apply (show Function.support (logWindow v L ρ) ⊆ Set.Icc (-(M+B)*L) ((M+B)*L) by
          intro y hy
          have hy' := hv hy
          have hl := (le_div_iff₀ hL).mp hy'.1
          have hu := (div_le_iff₀ hL).mp hy'.2
          grind)
      exact (mul_ne_zero_iff.mp hy).2).toSchwartzMap
    (by
        apply ContDiff.mul _ ((v.smooth ⊤).comp ((contDiff_id.add contDiff_const).div_const L))
        exact Complex.ofRealCLM.contDiff.comp
          (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

def momentOrder (J)  := J + (volume : Measure ℝ).integrablePower

open InverseMoment

def firstRootExponent (y : Fin 9 → ℝ)  :=
  -y 3-y 4/2-y 5-(y 7+y 8)/2

def secondRootExponent (y : Fin 6 → ℝ)  :=
  -y 1-y 2-(y 4+y 5)/2

def firstRootSlope : Fin 9 → ℝ := ![0,0,0,-1,-(1/2),-1,0,-(1/2),-(1/2)]

def secondRootSlope : Fin 6 → ℝ := ![0,-1,-1,0,-(1/2),-(1/2)]

section
variable (V : ℝ → ℂ) (y : ℝ)

lemma inverseNormWindow_exp :
    inverseNormWindow V y = Real.exp (-y) *V y := by
  simp only [inverseNormWindow, Real.exp_neg, Complex.ofReal_inv, div_eq_mul_inv]
  ring

lemma inverseRootWindow_exp :
    inverseRootWindow V y = Real.exp (-(y/2)) *V y := by
  rw [inverseRootWindow, ← Real.exp_half, Real.exp_neg, Complex.ofReal_inv]
  ring

end

theorem firstRootWindows_exp (V) (i) (y) :
    firstRootWindows V i y = Real.exp (firstRootSlope i*y) *V i y := by
  fin_cases i <;> simp [firstRootWindows, firstRootSlope, inverseNormWindow_exp,
    inverseRootWindow_exp, neg_mul]
  all_goals grind

theorem secondRootWindows_exp (V) (i) (y) :
    secondRootWindows V i y = Real.exp (secondRootSlope i*y) *V i y := by
  fin_cases i <;> simp [secondRootWindows, secondRootSlope, inverseNormWindow_exp,
    inverseRootWindow_exp, neg_mul]
  all_goals grind

theorem firstRootWindows_prod (V) (y) :
    ∏ i, firstRootWindows V i (y i) =
      Real.exp (firstRootExponent y) * ∏ i, V i (y i) := by
  simp_rw [firstRootWindows_exp]
  rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Real.exp_sum]
  congr 2
  simp only [firstRootSlope, firstRootExponent, Fin.sum_univ_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one]
  norm_num
  ring

theorem secondRootWindows_prod (V) (y) :
    ∏ i, secondRootWindows V i (y i) =
      Real.exp (secondRootExponent y) * ∏ i, V i (y i) := by
  simp_rw [secondRootWindows_exp]
  rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Real.exp_sum]
  congr 2
  simp only [secondRootSlope, secondRootExponent, Fin.sum_univ_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one]
  norm_num
  ring

section
variable (f : ℝ → ℂ)

theorem fourier_phase_shift (θ t) :
    (𝓕 (fun y => logPhase θ y * f y)) t = (𝓕 f) (t-θ) := by
  simp only [Real.fourier_eq', logPhase, smul_eq_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

theorem fourier_translate (ρ t) :
    (𝓕 (fun y => f (y+ρ))) t = logPhase t ρ * (𝓕 f) t := by
  have h := congrFun
    (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
      volume (innerₗ ℝ) f ρ) t
  change _ = Real.fourierChar (inner ℝ ρ t) • (𝓕 f) t at h
  have h' : (𝓕 (fun y => f (y+ρ))) t = Real.fourierChar (inner ℝ ρ t) • (𝓕 f) t := by
    simpa only [Real.fourier_eq, VectorFourier.fourierIntegral, Function.comp_def, innerₗ_apply_apply] using h
  rw [h']
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, logPhase]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

section
variable (ρ θ t : ℝ)

theorem fourier_translated_twist :
    (𝓕 (fun y => logPhase θ y * f (y+ρ))) t =
      logPhase (t-θ) ρ * (𝓕 f) (t-θ) := by
  rw [fourier_phase_shift, fourier_translate]

theorem norm_fourier_translated_twist :
    ‖(𝓕 (fun y => logPhase θ y * f (y+ρ))) t‖ = ‖(𝓕 f) (t-θ)‖ := by
  rw [fourier_translated_twist, norm_mul, logPhase_norm, one_mul]

end

end

def firstBalancedSlope : Fin 9 → ℝ := ![1/2,1/2,1,-1,-(1/2),0,0,0,0]

def secondBalancedSlope : Fin 6 → ℝ := ![1,-1,0,0,0,0]
