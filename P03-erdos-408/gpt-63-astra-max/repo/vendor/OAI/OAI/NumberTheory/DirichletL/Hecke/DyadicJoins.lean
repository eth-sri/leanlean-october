module

public import OAI.NumberTheory.DirichletL.Hecke.Dyadic
public import OAI.NumberTheory.DirichletL.Hecke.StripActual

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeDyadic
open scoped Classical Topology ContDiff
open MeasureTheory Set HeckeFamily

private instance : Countable O := ActualEisensteinCubic.latticeCoordEquiv.injective.countable
private instance : Countable <| Ideal O := ConcretePrimeRowBridge.idealGenerator_injective.countable

section
variable (χ : Character) (inverse : Bool)

def twistedCoefficient (σ freq : ℝ) (I : NonzeroIdeal) : ℂ :=
  coefficient χ inverse I.val * (norm I : ℂ)^(-shift σ freq)

theorem twisted_coefficient_summable (c σ freq : ℝ)
    (hc : 1 < c+σ) :
    Summable fun I : NonzeroIdeal => ‖twistedCoefficient χ inverse σ freq I‖*norm I^(-c) := by
  apply CubicEisenstein.fullIdealWeight_summable_norm ((c+σ : ℝ) : ℂ)
    (by simpa using hc) |>.comp_injective (Subtype.val_injective : Function.Injective
      (fun I : NonzeroIdeal => I.val)) |>.of_nonneg_of_le fun I => mul_nonneg (norm_nonneg _) <| Real.rpow_nonneg (norm_pos I).le _
  intro I
  have hI := I.property
  change ‖twistedCoefficient χ inverse σ freq I‖*norm I^(-c) ≤
    ‖CubicEisenstein.fullIdealWeight ((c+σ : ℝ) : ℂ) I.val‖
  rw [CubicEisenstein.fullIdealWeight, ite_eq_right hI]
  change ‖twistedCoefficient χ inverse σ freq I‖*norm I^(-c) ≤
    ‖(norm I : ℂ)^(-((c+σ : ℝ) : ℂ))‖
  rw [Complex.norm_cpow_eq_rpow_re_of_pos <| norm_pos I]
  simp only [Complex.neg_re, Complex.ofReal_re]
  unfold twistedCoefficient
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos <| norm_pos I, Complex.neg_re, shift_re]
  exact le_of_eq_of_le (by
      rw [mul_assoc, ← Real.rpow_add <| norm_pos I]
      congr 2
      ring)
    <| mul_le_of_le_one_left (Real.rpow_nonneg (norm_pos I).le _)
      <| coefficient_norm_le χ inverse I.val

theorem twisted_series_eq (σ freq : ℝ)
    {s : ℂ} (hs : 1 < (s+shift σ freq).re) :
    (∑' I : NonzeroIdeal, twistedCoefficient χ inverse σ freq I*(norm I : ℂ)^(-s)) =
      series χ inverse (s+shift σ freq) := by
  rw [series_eq_tsum χ inverse hs]
  apply tsum_congr
  intro I
  unfold twistedCoefficient
  rw [mul_assoc, ← Complex.cpow_add _ _ <| Complex.ofReal_ne_zero.mpr (norm_pos I).ne']
  congr 2
  ring

variable (W : ℝ → ℂ)

theorem polynomial_eq_weighted (D σ freq : ℝ) (hD : 0 < D) :
    polynomial χ inverse W D σ freq =
      (D : ℂ)^(shift σ freq-(1/2 : ℂ)) *
        ∑' I : NonzeroIdeal, twistedCoefficient χ inverse σ freq I * W (norm I/D) := by
  have he (I : NonzeroIdeal) : summand χ inverse W D σ freq I =
      (D : ℂ)^shift σ freq * (twistedCoefficient χ inverse σ freq I * W (norm I/D)) := by
    unfold summand twistedCoefficient
    rw [CompletedGauss.positive_quotient_cpow_neg _ _ (norm_pos I) hD]
    ring
  unfold polynomial
  simp_rw [he]
  rw [tsum_mul_left, ← mul_assoc, ← Complex.cpow_add _ _ <| Complex.ofReal_ne_zero.mpr hD.ne']
  congr 2
  ring

theorem polynomial_mellin
    (a b : ℝ) (ha : 0 < a) (hWs : Function.support W ⊆ Icc a b)
    (hW : ContDiff ℝ ∞ W) (D c σ freq : ℝ) (hD : 0 < D) (hc : 1 < c+σ) :
    polynomial χ inverse W D σ freq = (1/(2*Real.pi) : ℂ)*∫ t : ℝ,
      mellin W ((c : ℂ)+t*Complex.I) *
        (D : ℂ)^((c : ℂ)+t*Complex.I+shift σ freq-(1/2 : ℂ)) *
          series χ inverse ((c : ℂ)+t*Complex.I+shift σ freq) := by
  rw [polynomial_eq_weighted χ inverse W D σ freq hD,
    CompletedGauss.weightedMellin_inversion norm norm_pos
    (twistedCoefficient χ inverse σ freq) c (twisted_coefficient_summable χ inverse c σ freq hc)
    W a b ha hWs hW D hD,
    mul_left_comm, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  rw [twisted_series_eq χ inverse σ freq <| by simpa using hc]
  have he : (D : ℂ)^(shift σ freq-(1/2 : ℂ))*(D : ℂ)^((c : ℂ)+t*Complex.I) =
      (D : ℂ)^((c : ℂ)+t*Complex.I+shift σ freq-(1/2 : ℂ)) := by
    rw [← Complex.cpow_add _ _ <| Complex.ofReal_ne_zero.mpr hD.ne']
    congr 1
    ring
  grind

end
open Complex

section
variable (χ : Character)

section
variable (inverse : Bool)

def integrand (W : ℝ → ℂ)
    (D σ freq : ℝ) (s : ℂ) : ℂ :=
  mellin W s * (D : ℂ)^(s+shift σ freq-(1/2 : ℂ)) *
    series χ inverse (s+shift σ freq)

theorem series_norm_le {b : ℝ} (hb : 1<b)
    {s : ℂ} (hs : b≤s.re) :
    ‖series χ inverse s‖ ≤ HeckeReciprocalBound.bound b := by
  cases inverse
  · exact HeckeStripActual.LFunction_norm_le χ hb hs
  · exact HeckeReciprocalBound.reciprocal_norm_le χ hb hs

theorem series_differentiableAt_right {s : ℂ}
    (hs : 1<s.re) : DifferentiableAt ℂ (series χ inverse) s := by
  cases inverse
  · exact LFunction_differentiableAt χ
      (by intro h; norm_num [h] at hs) <| Or.inl <| by intro h; norm_num [h] at hs
  · exact HeckeReciprocal.reciprocal_differentiableAt χ
      <| lt_of_le_of_lt HeckeZeroSupremum.beta_le_one hs

end

theorem series_differentiableAt_nonprincipal (hχ : χ.residue≠1)
    (inverse : Bool) {s : ℂ} (hz : inverse=true → LFunction χ s≠0) :
    DifferentiableAt ℂ (series χ inverse) s := by
  cases inverse
  · exact LFunction_entire_nonprincipal χ hχ s
  · rw [show series χ true = fun z => (LFunction χ z)⁻¹ by
        funext z
        simp [series, HeckeReciprocal.reciprocal, hχ]]
    exact LFunction_entire_nonprincipal χ hχ s |>.inv <| hz rfl

section
variable (inverse : Bool) (W : ℝ → ℂ)

theorem integrand_differentiableAt
    (a b : ℝ) (ha : 0<a) (hWs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W)
    (D σ freq : ℝ) (hD : 0<D) {s : ℂ}
    (hseries : DifferentiableAt ℂ (series χ inverse) <| s+shift σ freq) :
    DifferentiableAt ℂ (integrand χ inverse W D σ freq) s := by
  apply DifferentiableAt.mul
  · apply DifferentiableAt.mul
    · exact CubicReflectionKernel.compact_source_mellin_differentiable W a b ha hWs hW s
    · exact differentiableAt_id.add_const (shift σ freq) |>.sub_const (1/2) |>.const_cpow
        <| Or.inl <| Complex.ofReal_ne_zero.mpr hD.ne'
  fun_prop

theorem integrand_norm (D σ freq : ℝ) (hD : 0<D) (s : ℂ) :
    ‖integrand χ inverse W D σ freq s‖ =
      ‖mellin W s‖*D^(s.re+σ-1/2)*‖series χ inverse <| s+shift σ freq‖ := by
  unfold integrand
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hD]
  simp

theorem integrand_vertical_integrable
    (a b : ℝ) (ha : 0<a) (hWs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W)
    (D c σ freq : ℝ) (hD : 0<D) (hc : 1<c+σ) :
    Integrable fun t : ℝ => integrand χ inverse W D σ freq <| (c : ℂ)+t*I := by
  have hcont : Continuous fun t : ℝ => integrand χ inverse W D σ freq <| (c : ℂ)+t*I := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply integrand_differentiableAt χ inverse W a b ha hWs hW D σ freq hD
      (series_differentiableAt_right χ inverse <| by simpa using hc) |>.continuousAt.comp
    fun_prop
  apply CompletedGauss.compactMellin_vertical_integrable W a b ha hWs hW c |>.norm.mul_const (D^(c+σ-1/2)*HeckeReciprocalBound.bound (c+σ)) |>.mono'
    hcont.aestronglyMeasurable
  apply ae_of_all
  intro t
  rw [integrand_norm χ inverse W D σ freq hD]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, zero_mul,
    sub_self, add_zero]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_left
    <| series_norm_le χ inverse hc <| by simp
  positivity

end

variable (hχ : χ.residue≠1) (inverse : Bool) (W : ℝ → ℂ) (a b : ℝ) (ha : 0<a)
  (hWs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W) (D σ freq l r T : ℝ) (hD : 0<D)
  (hr : 1<r+σ) (hT : 0≤T)
  (hz : ∀ s ∈ (uIcc l r ×ℂ uIcc (-T) T), inverse=true →
    LFunction χ (s+shift σ freq)≠0)
include hχ ha hWs hW hD hz

theorem finite_rectangle :
    (∫ t : ℝ in -T..T, integrand χ inverse W D σ freq ((r : ℂ)+t*I)) =
      (∫ t : ℝ in -T..T, integrand χ inverse W D σ freq ((l : ℂ)+t*I)) +
      I*((∫ x : ℝ in l..r, integrand χ inverse W D σ freq ((x : ℂ)+(-T)*I)) -
        (∫ x : ℝ in l..r, integrand χ inverse W D σ freq ((x : ℂ)+T*I))) := by
  have hhol : DifferentiableOn ℂ (integrand χ inverse W D σ freq)
      (uIcc l r ×ℂ uIcc (-T) T) := fun s hs => integrand_differentiableAt χ inverse W a b ha hWs hW D σ freq hD
      (series_differentiableAt_nonprincipal χ hχ inverse <| hz s hs) |>.differentiableWithinAt
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (integrand χ inverse W D σ freq) ((l : ℂ)+(-T)*I) ((r : ℂ)+T*I)
    <| by simpa using hhol
  have hh := congrArg (-I*·) <| by
    simpa [smul_eq_mul] using h
  ring_nf at hh ⊢
  simp only [I_sq] at hh
  linear_combination hh

include hr hT in
theorem polynomial_finite_shift :
    polynomial χ inverse W D σ freq = (1/(2*Real.pi) : ℂ)*
      ((∫ t : ℝ in -T..T, integrand χ inverse W D σ freq ((l : ℂ)+t*I)) +
      I*((∫ x : ℝ in l..r, integrand χ inverse W D σ freq ((x : ℂ)+(-T)*I)) -
        (∫ x : ℝ in l..r, integrand χ inverse W D σ freq ((x : ℂ)+T*I))) +
      ∫ t : ℝ in (Icc (-T) T)ᶜ, integrand χ inverse W D σ freq ((r : ℂ)+t*I)) := by
  rw [polynomial_mellin χ inverse W a b ha hWs hW D r σ freq hD hr]
  change (1/(2*Real.pi) : ℂ)*(∫ t : ℝ, integrand χ inverse W D σ freq ((r : ℂ)+t*I)) = _
  rw [← integral_add_compl measurableSet_Icc
    <| integrand_vertical_integrable χ inverse W a b ha hWs hW D r σ freq hD hr,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -T≤T),
    finite_rectangle χ hχ inverse W a b ha hWs hW D σ freq l r T hD hz]

end

theorem rapid_tail_bound (F : ℝ → ℂ) (C T : ℝ) (n : ℕ) (hC : 0≤C) (hT : 0≤T)
    (hF : ∀ t : ℝ, (1+|t|)^(n+2)*‖F t‖≤C) :
    ‖∫ t : ℝ in (Icc (-T) T)ᶜ, F t‖ ≤ C/(1+T)^n*Real.pi := by
  have hen (t : ℝ) (ht : t ∈ (Icc (-T) T)ᶜ) :
      ‖F t‖≤C/(1+T)^n*(1+t^2)⁻¹ := by
    have ht' : T≤|t| := by
      by_contra h
      have hab : |t|<T := lt_of_not_ge h
      exact ht ⟨abs_lt.mp hab |>.1.le, abs_lt.mp hab |>.2.le⟩
    have hp : (1+T)^n*(1+t^2)≤(1+|t|)^(n+2) := by
      rw [pow_add]
      apply mul_le_mul
      · gcongr
      · nlinarith [sq_abs t, abs_nonneg t]
      · positivity
      · positivity
    have hb := le_div_iff₀ (by positivity : 0<(1+T)^n*(1+t^2)) |>.mpr <| mul_le_mul_of_nonneg_left hp (norm_nonneg _) |>.trans <| by simpa [mul_comm] using hF t
    simpa [div_mul_eq_div_div, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hb
  have hint := integrable_inv_one_add_sq.const_mul <| C/(1+T)^n
  calc
    _ ≤ ∫ t : ℝ, C/(1+T)^n*(1+t^2)⁻¹ :=
      le_trans (by
      apply norm_integral_le_of_norm_le hint.integrableOn
      filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with t ht
      exact hen t ht) <| integral_mono_measure Measure.restrict_le_self (by filter_upwards [] with t; positivity) hint
    _ = _ := by rw [integral_const_mul, integral_univ_inv_one_add_sq]

section
variable (χ : Character) (inverse : Bool) (W : ℝ → ℂ)

theorem absolute_tail_bound
    (D r σ freq C T : ℝ) (n : ℕ) (hD : 0<D) (hr : 1<r+σ) (hC : 0≤C) (hT : 0≤T)
    (hm : ∀ t : ℝ, (1+|t|)^(n+2)*‖mellin W <| (r : ℂ)+t*I‖≤C) :
    ‖∫ t : ℝ in (Icc (-T) T)ᶜ, integrand χ inverse W D σ freq ((r : ℂ)+t*I)‖ ≤
      C*D^(r+σ-1/2)*HeckeReciprocalBound.bound (r+σ)/(1+T)^n*Real.pi := by
  apply rapid_tail_bound _ _ T n
  · exact mul_nonneg (mul_nonneg hC <| Real.rpow_nonneg hD.le _)
      <| tsum_nonneg fun _ => norm_nonneg _
  · exact hT
  · intro t
    rw [integrand_norm χ inverse W D σ freq hD]
    have hb := series_norm_le χ inverse hr (s := (r : ℂ)+t*I+shift σ freq) <| by simp
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, zero_mul,
      sub_self, add_zero]
    exact le_of_eq_of_le (by ring)
      <| mul_le_mul (mul_le_mul_of_nonneg_right (hm t) <| Real.rpow_nonneg hD.le _)
        hb (norm_nonneg _) <| mul_nonneg hC <| Real.rpow_nonneg hD.le _

theorem central_segment_bound
    (D l σ freq C K T : ℝ) (hD : 0<D) (hC : 0≤C) (hK : 0≤K) (hT : 0≤T)
    (hm : ∀ t : ℝ, (1+|t|)^2*‖mellin W <| (l : ℂ)+t*I‖≤C)
    (hs : ∀ t ∈ Icc (-T) T, ‖series χ inverse <| (l : ℂ)+t*I+shift σ freq‖≤K) :
    ‖∫ t : ℝ in -T..T, integrand χ inverse W D σ freq ((l : ℂ)+t*I)‖ ≤
      C*D^(l+σ-1/2)*K*Real.pi := by
  rw [intervalIntegral.integral_of_le (by linarith : -T≤T)]
  have hint := integrable_inv_one_add_sq.const_mul <| C*D^(l+σ-1/2)*K
  calc
    _ ≤ ∫ t : ℝ, C*D^(l+σ-1/2)*K*(1+t^2)⁻¹ :=
      le_trans (by
      apply norm_integral_le_of_norm_le hint.integrableOn
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [integrand_norm χ inverse W D σ freq hD]
      have hb := CubicReflectionKernel.weighted_two_to_cauchy (norm_nonneg _) t <| hm t
      simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, zero_mul,
        sub_self, add_zero]
      exact le_of_le_of_eq (mul_le_mul (mul_le_mul_of_nonneg_right hb <| Real.rpow_nonneg hD.le _)
            (hs t ⟨ht.1.le,ht.2⟩) (norm_nonneg _) <| by positivity) <| by ring) <| integral_mono_measure Measure.restrict_le_self (by filter_upwards [] with t; positivity) hint
    _ = _ := by rw [integral_const_mul, integral_univ_inv_one_add_sq]

theorem horizontal_join_bound (D σ freq l r y C K : ℝ) (n : ℕ)
    (hD : 1≤D) (hlr : l≤r) (hC : 0≤C) (_hK : 0≤K)
    (hm : ∀ x ∈ Icc l r, (1+|y|)^n*‖mellin W <| (x : ℂ)+y*I‖≤C)
    (hs : ∀ x ∈ Icc l r, ‖series χ inverse <| (x : ℂ)+y*I+shift σ freq‖≤K) :
    ‖∫ x : ℝ in l..r, integrand χ inverse W D σ freq ((x : ℂ)+y*I)‖ ≤
      C*D^(r+σ-1/2)*K/(1+|y|)^n*|r-l| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  have hx' : x ∈ Icc l r := by simpa [uIcc_of_le hlr] using uIoc_subset_uIcc hx
  have hb : ‖mellin W <| (x : ℂ)+y*I‖≤C/(1+|y|)^n := by
    apply le_div_iff₀ (by positivity : 0<(1+|y|)^n) |>.mpr
    simpa [mul_comm] using hm x hx'
  have hpow : D^(x+σ-1/2)≤D^(r+σ-1/2) :=
    Real.rpow_le_rpow_of_exponent_le hD <| by linarith [hx'.2]
  rw [integrand_norm χ inverse W D σ freq <| by linarith]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, zero_mul,
    sub_self, add_zero]
  calc
    _ ≤ _ :=
      mul_le_mul (mul_le_mul hb hpow (by positivity) <| by positivity)
        (hs x hx') (norm_nonneg _) <| by positivity
    _ = _ := by ring

end

theorem profile_strip_decay (a b : ℝ) (ha : 0<a) (l r : ℝ) (n : ℕ) :
    ∃ (S : Finset (ℕ×ℕ)) (C : ℝ), 0<C ∧
      ∀ W : 𝒮ℂ, Function.support (W : ℝ → ℂ)⊆Icc a b →
      ∀ x ∈ Icc l r, ∀ y : ℝ,
      (1+|y|)^n*‖mellin W <| (x : ℂ)+y*I‖≤
        C*S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W :=
  CubicReflectionKernel.mellin_strip_source_bound a b ha l r n

end OAI.SevenEighths.HeckeDyadic
