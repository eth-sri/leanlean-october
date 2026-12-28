module

public import OAI.NumberTheory.DirichletL.Hecke.DyadicMellin

@[expose] public noncomputable section

namespace OAI

open MeasureTheory Set Complex

open scoped Classical ContDiff

namespace SevenEighths.HeckeDyadic

open HeckeFamily

variable (χ : Character)

section
variable (inverse : Bool)

def integrand (W)
    (D σ freq : ℝ) (s)  :=
  mellin W s * D ^(s+shift σ freq- 1/2) *
    series χ inverse (s+shift σ freq)

theorem series_norm_le {b } (hb : 1<b)
    {s } (hs : b≤s.re) :
    ‖series χ inverse s‖ ≤ HeckeReciprocalBound.bound b := by
  cases inverse
  · exact HeckeStripActual.LFunction_norm_le χ hb hs
  · exact HeckeReciprocalBound.reciprocal_norm_le χ hb hs

theorem series_differentiableAt_right {s }
    (hs : 1<s.re) : DifferentiableAt ℂ (series χ inverse) s := by
  cases inverse
  · exact LFunction_differentiableAt χ
      (by intro h; norm_num [h] at hs) (Or.inl (by intro h; norm_num [h] at hs))
  · exact HeckeReciprocal.reciprocal_differentiableAt χ
      (lt_of_le_of_lt HeckeZeroSupremum.beta_le_one hs)

section
variable (W : ℝ → ℂ)

theorem integrand_differentiableAt
    (a b) (ha : 0<a) (hWs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W)
    (D σ freq) (hD : 0<D) {s }
    (hseries : DifferentiableAt ℂ (series χ inverse) (s+shift σ freq)) :
    DifferentiableAt ℂ (integrand χ inverse W D σ freq) s := by
  apply DifferentiableAt.mul
  · apply DifferentiableAt.mul
    · exact CubicReflectionKernel.compact_source_mellin_differentiable W a b ha hWs hW s
    · exact ((differentiableAt_id.add_const (shift σ freq)).sub_const (1/2)).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hD.ne'))
  fun_prop

theorem integrand_norm
    (D σ freq) (hD : 0<D) (s) :
    ‖integrand χ inverse W D σ freq s‖ =
      ‖mellin W s‖*D^(s.re+σ-1/2)*‖series χ inverse (s+shift σ freq)‖ := by
  unfold integrand
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hD]
  simp

theorem integrand_vertical_integrable
    (a b) (ha : 0<a) (hWs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W)
    (D c σ freq : ℝ) (hD : 0<D) (hc : 1<c+σ) :
    Integrable (fun t : ℝ => integrand χ inverse W D σ freq (c +t*I)) := by
  have hcont : Continuous (fun t : ℝ => integrand χ inverse W D σ freq ((c : ℂ)+t*I)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply (integrand_differentiableAt χ inverse W a b ha hWs hW D σ freq hD
      (series_differentiableAt_right χ inverse (by simpa using hc))).continuousAt.comp
    fun_prop
  have hm := (CompletedGauss.compactMellin_vertical_integrable W a b ha hWs hW c).norm
  apply (hm.mul_const (D^(c+σ-1/2)*HeckeReciprocalBound.bound (c+σ))).mono'
    hcont.aestronglyMeasurable
  apply ae_of_all
  intro t
  rw [integrand_norm χ inverse W D σ freq hD]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, zero_mul,
    sub_self, add_zero]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_left
    (series_norm_le χ inverse hc (by simp))
  positivity

end

end

theorem polynomial_finite_shift (hχ : χ.residue≠1) (inverse)
    (W) (a b) (ha : 0<a)
    (hWs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W)
    (D σ freq l r T) (hD : 0<D) (hr : 1<r+σ) (hT : 0≤T)
    (hz : ∀ s ∈ uIcc l r ×ℂ uIcc (-T) T, inverse=true →
      LFunction χ (s+shift σ freq)≠0) :
    polynomial χ inverse W D σ freq = 1/(2*Real.pi) *
      ((∫ t : ℝ in -T..T, integrand χ inverse W D σ freq (l +t*I)) +
      I*((∫ x : ℝ in l..r, integrand χ inverse W D σ freq (x + -T *I)) -
        ∫ x : ℝ in l..r, integrand χ inverse W D σ freq (x +T*I)) +
      ∫ t : ℝ in (Icc (-T) T)ᶜ, integrand χ inverse W D σ freq (r +t*I)) := by
  rw [polynomial_mellin χ inverse W a b ha hWs hW D r σ freq hD hr]
  change 1/(2*Real.pi) * ∫ t : ℝ, integrand χ inverse W D σ freq (r+t*I) = _
  rw [← integral_add_compl measurableSet_Icc
    (integrand_vertical_integrable χ inverse W a b ha hWs hW D r σ freq hD hr), integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -T≤T)]
  rw [show ∫ t : ℝ in -T..T, integrand χ inverse W D σ freq ((r : ℂ)+t*I) = (∫ t : ℝ in -T..T, integrand χ inverse W D σ freq ((l : ℂ)+t*I)) + I*((∫ x : ℝ in l..r, integrand χ inverse W D σ freq ((x : ℂ)+ -T *I)) - ∫ x : ℝ in l..r, integrand χ inverse W D σ freq ((x : ℂ)+T*I)) by
      have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        (integrand χ inverse W D σ freq) (l+ -T *I) (r+T*I)
        (by simpa using (by
            intro s hs
            exact (integrand_differentiableAt χ inverse W a b ha hWs hW D σ freq hD
              (by
                  cases inverse
                  · exact LFunction_entire_nonprincipal χ hχ (s + OAI.SevenEighths.HeckeDyadic.shift σ freq)
                  · rw [show series χ true = fun z => (LFunction χ z)⁻¹ by
                        funext z
                        simp [series, HeckeReciprocal.reciprocal, hχ]]
                    exact (LFunction_entire_nonprincipal χ hχ (s + OAI.SevenEighths.HeckeDyadic.shift σ freq)).inv ((hz s hs) rfl))).differentiableWithinAt))
      have hh := congrArg (fun z => -I*z) (by simpa [smul_eq_mul] using h)
      ring_nf at hh ⊢
      simp only [I_sq] at hh
      linear_combination hh]
