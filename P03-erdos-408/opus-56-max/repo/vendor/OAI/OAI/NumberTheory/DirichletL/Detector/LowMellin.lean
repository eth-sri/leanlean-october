module

public import OAI.NumberTheory.DirichletL.Detector.LowCutoff
public import OAI.NumberTheory.DirichletL.Detector.PhysicalNorms

public section

namespace OAI

open MeasureTheory CompletedGauss

open scoped ContDiff

namespace SevenEighths.ProbePhysical

lemma low_mellin_phase_norm (a v : ℝ) (ha : 0<a) :
    ‖(a:ℂ)^(v *Complex.I)‖=1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ha]
  simp

variable (W : ℝ→ℂ) (a0 b0 : ℝ) (ha0 : 0<a0) (hW : Function.support W⊆Set.Icc a0 b0) (hWs : ContDiff ℝ ∞ W)
include a0 b0 ha0 hW hWs

section
variable (a b : ℝ) (ha : 0<a) (hb : 0<b)
include ha hb

lemma low_mellin_ratio_integrable :
    Integrable (fun v : ℝ=> a ^(-(v *Complex.I))* b ^(v *Complex.I)*
      mellin W (v *Complex.I)) := by
  have hc : Continuous (fun v : ℝ=>(a:ℂ)^(-((v:ℂ)*Complex.I))*(b:ℂ)^((v:ℂ)*Complex.I)) :=
    (Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr ha.ne'))).mul
      (Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hb.ne')))
  simpa only [mul_comm] using (show Integrable (fun v : ℝ=>mellin W ((v:ℂ)*Complex.I)) by
      have hh := compactMellin_vertical_integrable W a0 b0 ha0 hW hWs 0
      change Integrable (fun v : ℝ=>mellin W (0+v*Complex.I)) at hh
      simpa using hh).mul_bdd hc.aestronglyMeasurable (Filter.Eventually.of_forall (show ∀v : ℝ,‖(a:ℂ)^(-((v:ℂ)*Complex.I))*(b:ℂ)^((v:ℂ)*Complex.I)‖≤1 by
          intro v
          rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ha,Complex.norm_cpow_eq_rpow_re_of_pos hb]
          simp))

lemma low_mellin_ratio :
    W (a/b)= 1/(2*Real.pi) *∫v : ℝ,
      a ^(-(v *Complex.I))* b ^(v *Complex.I)*mellin W (v *Complex.I) := by
  rw [compactMellin_inversion W a0 b0 ha0 hW hWs 0 _ (div_pos ha hb)]
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  dsimp only
  rw [Complex.ofReal_zero,zero_add,Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg ha.le hb.le]
  simp only [div_eq_mul_inv,←Complex.cpow_neg,neg_neg]

end

theorem physical_radial_low_mellin
    (B q X Y m) (hB : 0<B) (hq : 0<q) (hX : 0<X) (hY : 0<Y) (hm : 0<m) :
    (Real.sqrt (B*q*X):ℂ)⁻¹*W (m/(B*q*X))=
      (Real.sqrt (B*X*Y):ℂ)⁻¹*(1/(2*Real.pi))*
        ∫v : ℝ, (m/(B*X*Y):ℝ) ^(-(v *Complex.I))*
          (q/Y:ℝ) ^(-(1/2)+ v *Complex.I)*mellin W (v *Complex.I) := by
  have hb : 0<q/Y := div_pos hq hY
  have hbc : ((q/Y:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have he : m/(B*q*X)= m/(B*X*Y) /(q/Y) := by field_simp
  rw [he,low_mellin_ratio W a0 b0 ha0 hW hWs _ _ (div_pos hm (by positivity)) hb, show (Real.sqrt (B*q*X):ℂ)⁻¹= (Real.sqrt (B*X*Y):ℂ)⁻¹*((q/Y:ℝ):ℂ)^(-(1/2:ℂ)) by
      rw [show B*q*X= B*X*Y *(q/Y) by field_simp,Real.sqrt_mul (show 0<B*X*Y by positivity).le,Complex.ofReal_mul,Complex.cpow_neg,ProbeEuler.cpow_half_eq_sqrt _ (div_pos hq hY).le]
      ring]
  simp_rw [Complex.cpow_add _ _ hbc]
  rw [show (fun v : ℝ=>((m/(B*X*Y):ℝ):ℂ)^(-((v:ℂ)*Complex.I))*
    (((q/Y:ℝ):ℂ)^(-(1/2:ℂ))*((q/Y:ℝ):ℂ)^((v:ℂ)*Complex.I))*mellin W ((v:ℂ)*Complex.I))=
    fun v : ℝ=>((q/Y:ℝ):ℂ)^(-(1/2:ℂ))*
      ((m/(B*X*Y):ℝ)^(-(v*Complex.I))*(q/Y:ℝ)^(v*Complex.I)*mellin W ((v:ℂ)*Complex.I)) by grind, integral_const_mul]
  ring
