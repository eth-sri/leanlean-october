module

public import OAI.NumberTheory.DirichletL.Hecke.DyadicJoins
public import OAI.NumberTheory.DirichletL.Hecke.RayFamily
public import OAI.NumberTheory.DirichletL.PrimeCounting.IdealPrimeMass

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckePrimeDyadic
open scoped Classical Topology ContDiff
open MeasureTheory Set HeckeFamily HeckeDyadic

private instance : Countable O := ActualEisensteinCubic.latticeCoordEquiv.injective.countable
private instance : Countable <| Ideal O := ConcretePrimeRowBridge.idealGenerator_injective.countable

section
variable (χ : Character)

def coefficient (I : Ideal O) : ℂ :=
  (IdealMangoldt.value I : ℂ) * idealCoeff χ I

def series (s : ℂ) : ℂ := -deriv (LFunction χ) s / LFunction χ s

theorem series_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    series χ s = ∑' I : NonzeroIdeal, coefficient χ I.val * (norm I : ℂ)^(-s) := by
  have he : (∑' I : NonzeroIdeal, (IdealMangoldt.value I.val : ℂ) *
      IdealEuler.weighted (idealCoeff χ) s I.val) =
      ∑' I : Ideal O, (IdealMangoldt.value I : ℂ) * IdealEuler.weighted (idealCoeff χ) s I := by
    apply tsum_subtype_eq_of_support_subset (s := {I : Ideal O | I ≠ 0})
      (f := fun I : Ideal O => (IdealMangoldt.value I : ℂ) * IdealEuler.weighted (idealCoeff χ) s I)
    intro I hI hi
    subst I
    exact hI <| by
      norm_num
  change -deriv (LFunction χ) s / LFunction χ s = _
  rw [← HeckeLogDerivative.coeff_LSeries_eq χ hs]
  change LSeries (IdealLogDerivative.coeff <| idealCoeff χ) s = _
  rw [← IdealLogDerivative.mangoldt_series_eq_LSeries _ (idealCoeff_norm_le_one χ) s hs, ← he]
  apply tsum_congr
  intro I
  simp only [coefficient, IdealEuler.weighted, IdealEuler.normWeight,
    MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, CubicEisenstein.fullIdealWeight]
  rw [ite_eq_right_iff.mpr fun h => I.property h |>.elim]
  simp only [HeckeDyadic.norm, Complex.ofReal_natCast, mul_assoc]

def twistedCoefficient (σ freq : ℝ) (I : NonzeroIdeal) : ℂ :=
  coefficient χ I.val * (norm I : ℂ)^(-shift σ freq)

theorem twisted_coefficient_summable (c σ freq : ℝ)
    (hc : 1 < c+σ) :
    Summable fun I : NonzeroIdeal => ‖twistedCoefficient χ σ freq I‖*norm I^(-c) := by
  convert (IdealLogDerivative.mangoldt_weighted_summable_norm
    (idealCoeff χ) (idealCoeff_norm_le_one χ) ((c+σ : ℝ) : ℂ)
    (by simpa using hc) |>.comp_injective (Subtype.val_injective : Function.Injective
      (fun I : NonzeroIdeal => I.val))) using 1
  ext I
  simp only [Function.comp_apply, twistedCoefficient, coefficient, IdealEuler.weighted, IdealEuler.normWeight,
    MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, CubicEisenstein.fullIdealWeight,
    ite_eq_right_iff.mpr fun h => I.property h |>.elim, norm_mul]
  change ‖(IdealMangoldt.value I.val : ℂ)‖ * ‖idealCoeff χ I.val‖ *
      ‖(norm I : ℂ)^(-shift σ freq)‖ * norm I^(-c) =
    ‖(IdealMangoldt.value I.val : ℂ)‖ * (‖idealCoeff χ I.val‖ *
      ‖(norm I : ℂ)^(-((c+σ : ℝ) : ℂ))‖)
  rw [Complex.norm_cpow_eq_rpow_re_of_pos <| norm_pos I,
    Complex.norm_cpow_eq_rpow_re_of_pos <| norm_pos I]
  simp only [Complex.neg_re, shift_re, Complex.ofReal_re]
  rw [mul_assoc, mul_assoc, ← Real.rpow_add <| norm_pos I]
  congr 3
  ring

section
variable (W : ℝ → ℂ) (D σ freq : ℝ)

def summand (I : NonzeroIdeal) : ℂ :=
  coefficient χ I.val * W (norm I/D) * ((norm I/D : ℝ) : ℂ)^(-shift σ freq)

def polynomial : ℂ :=
  (D : ℂ)^(-(1/2 : ℂ)) * ∑' I : NonzeroIdeal, summand χ W D σ freq I

end

theorem twisted_series_eq (σ freq : ℝ)
    {s : ℂ} (hs : 1 < (s+shift σ freq).re) :
    (∑' I : NonzeroIdeal, twistedCoefficient χ σ freq I*(norm I : ℂ)^(-s)) =
      series χ (s+shift σ freq) := by
  rw [series_eq_tsum χ hs]
  apply tsum_congr
  intro I
  unfold twistedCoefficient
  rw [mul_assoc, ← Complex.cpow_add _ _ <| Complex.ofReal_ne_zero.mpr (norm_pos I).ne']
  congr 2
  ring

variable (W : ℝ → ℂ)

theorem polynomial_eq_weighted (D σ freq : ℝ) (hD : 0 < D) :
    polynomial χ W D σ freq =
      (D : ℂ)^(shift σ freq-(1/2 : ℂ)) *
        ∑' I : NonzeroIdeal, twistedCoefficient χ σ freq I * W (norm I/D) := by
  have he (I : NonzeroIdeal) : summand χ W D σ freq I =
      (D : ℂ)^shift σ freq * (twistedCoefficient χ σ freq I * W (norm I/D)) := by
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
    polynomial χ W D σ freq = (1/(2*Real.pi) : ℂ)*∫ t : ℝ,
      mellin W ((c : ℂ)+t*Complex.I) *
        (D : ℂ)^((c : ℂ)+t*Complex.I+shift σ freq-(1/2 : ℂ)) *
          series χ ((c : ℂ)+t*Complex.I+shift σ freq) := by
  rw [polynomial_eq_weighted χ W D σ freq hD,
    CompletedGauss.weightedMellin_inversion norm norm_pos
    (twistedCoefficient χ σ freq) c (twisted_coefficient_summable χ c σ freq hc)
    W a b ha hWs hW D hD,
    mul_left_comm, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  rw [twisted_series_eq χ σ freq <| by simpa using hc]
  have he : (D : ℂ)^(shift σ freq-(1/2 : ℂ))*(D : ℂ)^((c : ℂ)+t*Complex.I) =
      (D : ℂ)^((c : ℂ)+t*Complex.I+shift σ freq-(1/2 : ℂ)) := by
    rw [← Complex.cpow_add _ _ <| Complex.ofReal_ne_zero.mpr hD.ne']
    congr 1
    ring
  grind

end

def eulerBound (b : ℝ) : ℝ :=
  ∑' I : NonzeroIdeal, IdealMangoldt.value I.val * norm I^(-b)

theorem eulerBound_summable {b : ℝ} (hb : 1<b) :
    Summable fun I : NonzeroIdeal => IdealMangoldt.value I.val * norm I^(-b) := by
  have ha (I : Ideal O) : ‖IdealEuler.normWeight 0 I‖ ≤ 1 := by
    change ‖CubicEisenstein.fullIdealWeight 0 I‖ ≤ 1
    by_cases hI : I = 0
    · rw [CubicEisenstein.fullIdealWeight, ite_eq_left_iff.mpr fun h => h hI |>.elim, norm_zero]
      norm_num
    · rw [CubicEisenstein.fullIdealWeight, ite_eq_right_iff.mpr fun h => hI h |>.elim]
      simp
  convert (IdealLogDerivative.mangoldt_weighted_summable_norm
    (IdealEuler.normWeight 0) ha (b : ℂ) (by simpa using hb) |>.comp_injective
      (Subtype.val_injective : Function.Injective (fun I : NonzeroIdeal => I.val))) using 1
  ext I
  simp only [Function.comp_apply, IdealEuler.weighted, IdealEuler.normWeight,
    MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, CubicEisenstein.fullIdealWeight,
    ite_eq_right_iff.mpr fun h => I.property h |>.elim, neg_zero, Complex.cpow_zero, one_mul]
  change IdealMangoldt.value I.val * norm I^(-b) =
    ‖(IdealMangoldt.value I.val : ℂ) * (norm I : ℂ)^(-(b : ℂ))‖
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg <| IdealMangoldt.value_nonneg _,
    Complex.norm_cpow_eq_rpow_re_of_pos <| norm_pos I]
  simp

theorem series_norm_le (χ : Character) {b : ℝ} (hb : 1<b)
    {s : ℂ} (hs : b≤s.re) : ‖series χ s‖ ≤ eulerBound b := by
  rw [series_eq_tsum χ <| hb.trans_le hs]
  have hbound (I : NonzeroIdeal) :
      ‖coefficient χ I.val * (norm I : ℂ)^(-s)‖ ≤
        IdealMangoldt.value I.val * norm I^(-b) := by
    rw [norm_mul]
    have hn : 1 ≤ norm I := by
      unfold HeckeDyadic.norm
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr I.property
    have hc : ‖coefficient χ I.val‖ ≤ IdealMangoldt.value I.val := by
      rw [coefficient, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg <| IdealMangoldt.value_nonneg _]
      exact mul_le_of_le_one_right (IdealMangoldt.value_nonneg _) <| idealCoeff_norm_le_one χ _
    rw [Complex.norm_cpow_eq_rpow_re_of_pos <| norm_pos I, Complex.neg_re]
    exact mul_le_mul hc (Real.rpow_le_rpow_of_exponent_le hn <| neg_le_neg hs)
      (Real.rpow_nonneg (norm_pos I).le _) <| IdealMangoldt.value_nonneg _

  have hf := eulerBound_summable hb |>.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  exact norm_tsum_le_tsum_norm hf |>.trans <| hf.tsum_le_tsum hbound <| eulerBound_summable hb

end OAI.SevenEighths.HeckePrimeDyadic

namespace OAI.SevenEighths.HeckePrimePowers
open scoped Classical
open HeckeFamily

theorem nonprime_primePow_powerful {I : Ideal O} (hpow : IsPrimePow I) (hprime : ¬Prime I) :
    CompletedGauss.PowerfulIdeal I := by
  obtain ⟨P,k,hP,hk,rfl⟩ := hpow
  have hk2 : 2≤k := by
    by_contra h
    have hk1 : k=1 := by omega
    subst k
    exact hprime <| by simpa using hP
  refine ⟨pow_ne_zero _ hP.ne_zero,?_⟩
  intro Q hQ
  rw [hP.irreducible.normalizedFactors_pow] at hQ ⊢
  have hQP := Multiset.mem_replicate.mp hQ |>.2
  subst Q
  simpa using hk2

section
variable (I : Ideal O)

def logWeight : ℝ := IdealMangoldt.value I / Real.log (Ideal.absNorm I)

theorem logWeight_nonneg : 0≤logWeight I :=
  div_nonneg (IdealMangoldt.value_nonneg _) <| Real.log_natCast_nonneg _

theorem logWeight_le_one : logWeight I≤1 := by
  by_cases hlog : Real.log (Ideal.absNorm I)=0
  · simp [logWeight,hlog]
  · apply div_le_one (lt_of_le_of_ne (Real.log_natCast_nonneg _) <| Ne.symm hlog) |>.mpr
    exact IdealLogDerivative.value_le_log_norm I

end

theorem logWeight_prime {P : Ideal O} (hP : Prime P) : logWeight P=1 := by
  have hp2 : (2 : ℝ)≤P.absNorm := by
    exact_mod_cast SmoothMobiusCorrection.prime_norm_two_le ⟨P,hP⟩
  rw [logWeight, PNT.IdealPrimeMass.value_prime hP, div_self (Real.log_pos <| by linarith).ne']

theorem logWeight_eq_zero {I : Ideal O} (hI : ¬IsPrimePow I) : logWeight I=0 := by
  simp only [logWeight, IdealMangoldt.value, ite_eq_right hI, zero_div]

theorem sum_prime_extraction (χ : Character) (S : Finset <| Ideal O) (f : Ideal O→ℂ) :
    (∑ I∈S, (logWeight I : ℂ)*idealCoeff χ I*f I) -
      (∑ I∈S.filter Prime, idealCoeff χ I*f I) =
      ∑ I∈S.filter fun I => IsPrimePow I ∧ ¬Prime I,
        (logWeight I : ℂ)*idealCoeff χ I*f I := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro I hI
  by_cases hP : Prime I
  · simp only [hP, ite_true, not_true_eq_false, and_false, ite_false,
      logWeight_prime hP, Complex.ofReal_one, one_mul, sub_self]
  · by_cases hp : IsPrimePow I
    · simp [hP,hp]
    · simp [hP,hp,logWeight_eq_zero hp]

theorem prime_extraction_error (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (χ : Character) (S : Finset <| Ideal O) (f : Ideal O→ℂ)
      (X B : ℝ), 1≤X → 0≤B →
      (∀ I∈S, 𝒩 I≤X) → (∀ I∈S, ‖f I‖≤B) →
      ‖(∑ I∈S, (logWeight I : ℂ)*idealCoeff χ I*f I) -
        (∑ I∈S.filter Prime, idealCoeff χ I*f I)‖ ≤ C*X^(1/2+ε)*B := by
  obtain ⟨C,hC,hcount⟩ := CompletedGauss.powerful_ideal_count ε hε
  refine ⟨C,hC,?_⟩
  intro χ S f X B hX hB hnorm hf
  rw [sum_prime_extraction]
  let A := S.filter fun I => IsPrimePow I ∧ ¬Prime I
  have hA : (A.card : ℝ)≤C*X^(1/2+ε) := by
    apply hcount A X hX
    intro I hI
    obtain ⟨hIS,hpow,hprime⟩ := Finset.mem_filter.mp hI
    exact ⟨nonprime_primePow_powerful hpow hprime,hnorm I hIS⟩
  apply norm_sum_le _ _ |>.trans
  calc
    _ ≤ ∑ _I∈A, B := by
      apply Finset.sum_le_sum
      intro I hI
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg <| logWeight_nonneg _]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (logWeight_nonneg I) (idealCoeff_norm_le_one χ I) |>.trans
          <| logWeight_le_one I) (norm_nonneg _) |>.trans
        <| by simpa using hf I (Finset.mem_filter.mp hI).1
    _ ≤ _ := le_of_eq_of_le (by simp) <| mul_le_mul_of_nonneg_right hA hB

end OAI.SevenEighths.HeckePrimePowers

namespace OAI.SevenEighths.HeckePrimeDyadic
open scoped Classical Topology ContDiff
open MeasureTheory Set Complex HeckeFamily

variable (χ : Character)

def integrand (W : ℝ → ℂ)
    (D σ freq : ℝ) (s : ℂ) : ℂ :=
  mellin W s * (D : ℂ)^(s+HeckeDyadic.shift σ freq-(1/2 : ℂ)) *
    series χ (s+HeckeDyadic.shift σ freq)

theorem series_differentiableAt_nonprincipal (hχ : χ.residue≠1)
    {s : ℂ} (hz : LFunction χ s≠0) : DifferentiableAt ℂ (series χ) s := by
  have h := LFunction_entire_nonprincipal χ hχ |>.analyticAt s
  exact h.deriv.neg.div h hz |>.differentiableAt

theorem series_differentiableAt_right {s : ℂ}
    (hs : 1<s.re) : DifferentiableAt ℂ (series χ) s := by
  have ha : AnalyticAt ℂ (LFunction χ) s := by
    apply Complex.analyticOnNhd_iff_differentiableOn (Complex.isOpen_re_gt 1) |>.2 ?_ s hs
    intro z hz
    exact LFunction_differentiableAt χ
      (by intro h; norm_num [h] at hz) (Or.inl <| by intro h; norm_num [h] at hz) |>.differentiableWithinAt
  exact ha.deriv.neg.div ha (LFunction_ne_zero_of_one_lt_re χ hs) |>.differentiableAt

section
variable (W : ℝ → ℂ)

theorem integrand_differentiableAt
    (a b : ℝ) (ha : 0<a) (hWs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W)
    (D σ freq : ℝ) (hD : 0<D) {s : ℂ}
    (hseries : DifferentiableAt ℂ (series χ) <| s+HeckeDyadic.shift σ freq) :
    DifferentiableAt ℂ (integrand χ W D σ freq) s := by
  apply DifferentiableAt.mul
  · apply DifferentiableAt.mul
    · exact CubicReflectionKernel.compact_source_mellin_differentiable W a b ha hWs hW s
    · exact differentiableAt_id.add_const (HeckeDyadic.shift σ freq) |>.sub_const (1/2) |>.const_cpow
        <| Or.inl <| Complex.ofReal_ne_zero.mpr hD.ne'
  fun_prop

theorem integrand_norm (D σ freq : ℝ) (hD : 0<D) (s : ℂ) :
    ‖integrand χ W D σ freq s‖ =
      ‖mellin W s‖*D^(s.re+σ-1/2)*‖series χ <| s+HeckeDyadic.shift σ freq‖ := by
  unfold integrand
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hD]
  simp

theorem integrand_vertical_integrable
    (a b : ℝ) (ha : 0<a) (hWs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W)
    (D c σ freq : ℝ) (hD : 0<D) (hc : 1<c+σ) :
    Integrable fun t : ℝ => integrand χ W D σ freq <| (c : ℂ)+t*I := by
  have hcont : Continuous fun t : ℝ => integrand χ W D σ freq <| (c : ℂ)+t*I := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply integrand_differentiableAt χ W a b ha hWs hW D σ freq hD
      (series_differentiableAt_right χ <| by simpa using hc) |>.continuousAt.comp
    fun_prop
  apply CompletedGauss.compactMellin_vertical_integrable W a b ha hWs hW c |>.norm.mul_const (D^(c+σ-1/2)*eulerBound (c+σ)) |>.mono'
    hcont.aestronglyMeasurable
  apply ae_of_all
  intro t
  rw [integrand_norm χ W D σ freq hD]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, zero_mul,
    sub_self, add_zero]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_left
    <| series_norm_le χ hc <| by simp
  positivity

end

variable (hχ : χ.residue≠1) (W : ℝ → ℂ) (a b : ℝ) (ha : 0<a) (hWs : Function.support W⊆Icc a b)
  (hW : ContDiff ℝ ∞ W) (D σ freq l r T : ℝ) (hD : 0<D) (hr : 1<r+σ) (hT : 0≤T)
  (hz : ∀ s ∈ (uIcc l r ×ℂ uIcc (-T) T), LFunction χ (s+HeckeDyadic.shift σ freq)≠0)
include hχ ha hWs hW hD hz

theorem finite_rectangle :
    (∫ t : ℝ in -T..T, integrand χ W D σ freq ((r : ℂ)+t*I)) =
      (∫ t : ℝ in -T..T, integrand χ W D σ freq ((l : ℂ)+t*I)) +
      I*((∫ x : ℝ in l..r, integrand χ W D σ freq ((x : ℂ)+(-T)*I)) -
        (∫ x : ℝ in l..r, integrand χ W D σ freq ((x : ℂ)+T*I))) := by
  have hhol : DifferentiableOn ℂ (integrand χ W D σ freq)
      (uIcc l r ×ℂ uIcc (-T) T) := fun s hs => integrand_differentiableAt χ W a b ha hWs hW D σ freq hD
      (series_differentiableAt_nonprincipal χ hχ <| hz s hs) |>.differentiableWithinAt
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (integrand χ W D σ freq) ((l : ℂ)+(-T)*I) ((r : ℂ)+T*I)
    <| by simpa using hhol
  have hh := congrArg (-I*·) <| by
    simpa [smul_eq_mul] using h
  ring_nf at hh ⊢
  simp only [I_sq] at hh
  linear_combination hh

include hr hT in
theorem polynomial_finite_shift :
    polynomial χ W D σ freq = (1/(2*Real.pi) : ℂ)*
      ((∫ t : ℝ in -T..T, integrand χ W D σ freq ((l : ℂ)+t*I)) +
      I*((∫ x : ℝ in l..r, integrand χ W D σ freq ((x : ℂ)+(-T)*I)) -
        (∫ x : ℝ in l..r, integrand χ W D σ freq ((x : ℂ)+T*I))) +
      ∫ t : ℝ in (Icc (-T) T)ᶜ, integrand χ W D σ freq ((r : ℂ)+t*I)) := by
  rw [polynomial_mellin χ W a b ha hWs hW D r σ freq hD hr]
  change (1/(2*Real.pi) : ℂ)*(∫ t : ℝ, integrand χ W D σ freq ((r : ℂ)+t*I)) = _
  rw [← integral_add_compl measurableSet_Icc
    <| integrand_vertical_integrable χ W a b ha hWs hW D r σ freq hD hr,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -T≤T),
    finite_rectangle χ hχ W a b ha hWs hW D σ freq l r T hD hz]

end OAI.SevenEighths.HeckePrimeDyadic
