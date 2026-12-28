module

public import OAI.NumberTheory.DirichletL.Detector.InitialScales

public section

namespace OAI

open MeasureTheory

namespace SevenEighths.ProbePhysical

open CompletedGauss

variable (W : SchwartzMap ℝ ℂ) (a b : ℝ) (ha : 0<a) (hW : Function.support W⊆Set.Icc a b) (σ : ℝ)
include a b ha hW

lemma outer_source_vertical_inverse (r) (hr : 0<r) :
    W r=verticalIntegral σ (fun w=> r ^(-w)*mellin W w) := by
  simpa only [verticalIntegral,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul,
    Complex.ofReal_ofNat] using compactMellin_inversion W a b ha hW (W.smooth (⊤)) σ r hr

lemma outer_source_scaled_inverse (N Y : ℝ) (hN : 0<N) (hY : 0<Y) :
    (Y:ℂ)⁻¹*W (N/Y)=
      verticalIntegral σ (fun w=>(Y:ℂ)^(w-1)*(N:ℂ)^(-w)*mellin W w) := by
  rw [outer_source_vertical_inverse W a b ha hW σ (N/Y) (div_pos hN hY)]
  have he (w : ℂ) : (Y:ℂ)⁻¹*((N/Y:ℝ):ℂ)^(-w)=(Y:ℂ)^(w-1)*(N:ℂ)^(-w) := by
    rw [Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg hN.le hY.le,div_eq_mul_inv,
      ←Complex.cpow_neg,neg_neg, show w-1= -1 +w by ring,Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hY.ne'),Complex.cpow_neg_one]
    ring
  unfold verticalIntegral
  simp_rw [←he,mul_assoc,integral_const_mul]
  ring
