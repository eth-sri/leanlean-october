module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import RequestProject.ArcLength

/-!
# Herglotz waves and their driven transport equation (Lemma 4.4)

For `E = k² ≥ 0` and a direction density `a ∈ L²(0, 2π)`, the Herglotz wave is
`u_a(z) = (2π)⁻¹ ∫₀^{2π} a(φ) e^{-ik Re(z e^{-iφ})} dφ`.
Its "holomorphic jets" `y_{a,n} = (2i/k)ⁿ ∂ⁿ u_a` are the coefficients
`F_n(z) = (2π)⁻¹ ∫₀^{2π} a(φ) e^{-inφ} e^{-ik Re(z e^{-iφ})} dφ` (`herglotzCoeff`), the Fourier
coefficients of `a · e^{-ik Re(z e^{-i·})}`. The vector
`y_a(z) = (F_0(z)/√2, F_1(z), F_2(z), …)` lies in `ℓ²(ℕ₀)` by Parseval (`herglotzVec`).

-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ComplexConjugate Real Interval

noncomputable section

namespace PolyaNeumann

/-- The plane wave `e^{-ik Re(z e^{-iφ})}`. -/
def planeWave (k : ℝ) (z : ℂ) (φ : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * k) * ((z * Complex.exp (-(φ * Complex.I))).re : ℂ))

/-- The Herglotz coefficients `F_m(z) = (2π)⁻¹ ∫₀^{2π} e^{-imφ} a(φ) e^{-ik Re(z e^{-iφ})} dφ`.
For `m ≥ 1`, `F_m = (2i/k)^m ∂^m u_a`. -/
def herglotzCoeff (k : ℝ) (a : ℝ → ℂ) (m : ℤ) (z : ℂ) : ℂ :=
  ((2 * π : ℝ) : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..(2 * π),
    Complex.exp (-((m : ℂ) * φ * Complex.I)) * (a φ * planeWave k z φ)

/-- The Herglotz wave `u_a(z) = (2π)⁻¹ ∫₀^{2π} a(φ) e^{-ik Re(z e^{-iφ})} dφ`. -/
def herglotzWave (k : ℝ) (a : ℝ → ℂ) (z : ℂ) : ℂ :=
  ((2 * π : ℝ) : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..(2 * π), a φ * planeWave k z φ

/-- The coordinates `y_{a,0} = u_a/√2`, `y_{a,n} = F_n` (`n ≥ 1`) of the Herglotz vector. -/
def herglotzSeq (k : ℝ) (a : ℝ → ℂ) (z : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then herglotzCoeff k a 0 z / (Real.sqrt 2 : ℂ) else herglotzCoeff k a n z

/-- The conormal derivative `g_a(θ) = |γ'(θ)| (∂_ν u_a)(γ(θ))` of the Herglotz wave along `γ`,
with outward unit normal `-iγ'/|γ'|`: the derivative of `u_a` at `γ(θ)` in the direction
`-i γ'(θ)`. -/
def herglotzConormal (k : ℝ) (a : ℝ → ℂ) (γ : ℝ → ℂ) (θ : ℝ) : ℂ :=
  fderiv ℝ (herglotzWave k a) (γ θ) (-(Complex.I * deriv γ θ))

/-- `L²` direction densities on `(0, 2π]`. -/
abbrev IsDirDensity (a : ℝ → ℂ) : Prop := MemLp a 2 (volume.restrict (Ioc 0 (2 * π)))

/-! ### Basic properties -/

lemma planeWave_eq (k : ℝ) (z : ℂ) (φ : ℝ) :
    planeWave k z φ = Complex.exp (Complex.I *
      ((-(k * (z * Complex.exp (-(φ * Complex.I))).re) : ℝ) : ℂ)) := by
  unfold planeWave
  congr 1
  push_cast
  ring

lemma norm_planeWave (k : ℝ) (z : ℂ) (φ : ℝ) : ‖planeWave k z φ‖ = 1 := by
  rw [planeWave_eq, Complex.norm_exp_I_mul_ofReal]

lemma norm_exp_neg_mul_I (φ : ℝ) : ‖Complex.exp (-(φ * Complex.I))‖ = 1 := by
  rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

lemma herglotzWave_eq (k : ℝ) (a : ℝ → ℂ) (z : ℂ) :
    herglotzWave k a z = herglotzCoeff k a 0 z := by
  simp [herglotzWave, herglotzCoeff]

lemma continuous_planeWave (k : ℝ) (z : ℂ) : Continuous (planeWave k z) := by
  unfold planeWave
  fun_prop

lemma continuous_exp_neg_mul (m : ℤ) :
    Continuous fun φ : ℝ => Complex.exp (-((m : ℂ) * φ * Complex.I)) := by
  fun_prop

/-- The normalized Fourier integral on `[0, 2π]` is `fourierCoeffOn`. -/
lemma coeffIntegral_eq_fourierCoeffOn (f : ℝ → ℂ) (m : ℤ) :
    ((2 * π : ℝ) : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..(2 * π), Complex.exp (-((m : ℂ) * φ * Complex.I)) * f φ =
      fourierCoeffOn Real.two_pi_pos f m := by
  rw [fourierCoeffOn_eq_integral, Complex.real_smul]
  congr 1
  · push_cast; ring
  · refine intervalIntegral.integral_congr fun φ _ => ?_
    simp only [smul_eq_mul]
    rw [fourier_coe_apply]
    congr 2
    have : (2 * π - 0 : ℝ) = 2 * π := by ring
    rw [this]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp

lemma intervalIntegrable_herglotz {a : ℝ → ℂ} (ha : IntervalIntegrable a volume 0 (2 * π))
    (k : ℝ) (m : ℤ) (z : ℂ) :
    IntervalIntegrable (fun φ => Complex.exp (-((m : ℂ) * φ * Complex.I)) *
      (a φ * planeWave k z φ)) volume 0 (2 * π) := by
  have := ha.continuousOn_mul
    ((continuous_exp_neg_mul m).mul (continuous_planeWave k z)).continuousOn
  exact this.congr fun φ _ => by simp only [Pi.mul_apply]; ring

lemma herglotzCoeff_eq_fourierCoeffOn (k : ℝ) (a : ℝ → ℂ) (m : ℤ) (z : ℂ) :
    herglotzCoeff k a m z =
      fourierCoeffOn Real.two_pi_pos (fun φ => a φ * planeWave k z φ) m :=
  coeffIntegral_eq_fourierCoeffOn _ m

lemma IsDirDensity.intervalIntegrable {a : ℝ → ℂ} (ha : IsDirDensity a) :
    IntervalIntegrable a volume 0 (2 * π) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
  haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π))) := by
    rw [isFiniteMeasure_restrict]; exact measure_Ioc_lt_top.ne
  exact ha.integrable (by norm_num)

lemma hasSum_herglotz {a : ℝ → ℂ} (ha : IsDirDensity a) (k : ℝ) (z : ℂ) :
    HasSum (fun m : ℤ => ‖herglotzCoeff k a m z‖^2)
      ((2*π)⁻¹ * ∫ t in (0:ℝ)..(2*π), ‖a t‖^2) := by
  have h : IsDirDensity (fun t => a t * planeWave k z t) :=
    ha.of_le (ha.aestronglyMeasurable.mul (continuous_planeWave _ _).aestronglyMeasurable)
      (Eventually.of_forall fun t => by rw [norm_mul,norm_planeWave,mul_one])
  simpa only [sub_zero,smul_eq_mul,norm_mul,norm_planeWave,mul_one,herglotzCoeff_eq_fourierCoeffOn]
    using hasSum_sq_fourierCoeffOn Real.two_pi_pos h

lemma short_zero (a : ℝ → ℂ) (k : ℝ) (z : ℂ) (n : ℕ) :
    ‖herglotzSeq k a z n‖ ^ 2 ≤ ‖herglotzCoeff k a n z‖ ^ 2 := by
  cases n with
  | zero =>
    simp only [herglotzSeq, if_true, Nat.cast_zero, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact pow_le_pow_left₀ (by positivity) (div_le_self (norm_nonneg _)
      (Real.one_le_sqrt.mpr (by norm_num : (1:ℝ) ≤ 2))) _
  | succ n => exact le_rfl

/-- Only the coefficients at the starting point are needed as a vector. -/
def herglotzVec {a : ℝ → ℂ} (ha : IsDirDensity a) (k : ℝ) (z : ℂ) : Ell2 :=
  ⟨herglotzSeq k a z, memℓp_of_summable_sq (((hasSum_herglotz ha k z).summable.comp_injective
    Nat.cast_injective).of_nonneg_of_le (fun _ => sq_nonneg _) (short_zero a k z))⟩

@[simp] lemma herglotzVec_apply {a : ℝ → ℂ} (ha : IsDirDensity a) (k : ℝ) (z : ℂ) (n : ℕ) :
    (herglotzVec ha k z : ℕ → ℂ) n = herglotzSeq k a z n := rfl

lemma herglotzVec_bound {a : ℝ → ℂ} (ha : IsDirDensity a) (k : ℝ) (z : ℂ) :
    ‖herglotzVec ha k z‖ ≤ Real.sqrt ((2*π)⁻¹ * ∫ t in (0:ℝ)..(2*π), ‖a t‖^2) := by
  apply Real.le_sqrt_of_sq_le
  rw [← tsum_sq_eq_norm_sq,← (hasSum_herglotz ha k z).tsum_eq]
  exact Summable.tsum_le_tsum_of_inj ((↑) : ℕ → ℤ) Nat.cast_injective (fun _ _ => sq_nonneg _)
    (short_zero a k z) (summable_sq _) (hasSum_herglotz ha k z).summable

/-! ### Derivatives -/

lemma norm_herglotzCoeff_le {a : ℝ → ℂ} (k : ℝ) (m : ℤ) (z : ℂ) :
    ‖herglotzCoeff k a m z‖ ≤ (2 * π)⁻¹ * ∫ φ in (0 : ℝ)..(2 * π), ‖a φ‖ := by
  rw [herglotzCoeff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  gcongr
  refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans (le_of_eq ?_)
  refine intervalIntegral.integral_congr fun φ _ => ?_
  simp only [norm_mul, norm_planeWave, mul_one]
  rw [Complex.norm_exp]
  simp

/-- The real-linear map `w ↦ Re(w e^{-iφ}) = (e^{-iφ} w + conj(e^{-iφ}) conj w)/2`, as a
complex-valued map. -/
def reMulCLM (φ : ℝ) : ℂ →L[ℝ] ℂ :=
  (Complex.exp (-(φ * Complex.I)) / 2) • ContinuousLinearMap.id ℝ ℂ +
    (conj (Complex.exp (-(φ * Complex.I))) / 2) • Complex.conjCLE.toContinuousLinearMap

lemma reMulCLM_apply (φ : ℝ) (w : ℂ) :
    reMulCLM φ w = Complex.exp (-(φ * Complex.I)) / 2 * w +
      conj (Complex.exp (-(φ * Complex.I))) / 2 * conj w := by
  simp [reMulCLM]

lemma reMulCLM_apply_eq_re (φ : ℝ) (w : ℂ) :
    reMulCLM φ w = ((w * Complex.exp (-(φ * Complex.I))).re : ℂ) := by
  rw [reMulCLM_apply, Complex.re_eq_add_conj, map_mul]
  ring

lemma norm_reMulCLM_le (φ : ℝ) : ‖reMulCLM φ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  rw [reMulCLM_apply_eq_re, Complex.norm_real, Real.norm_eq_abs, one_mul]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_exp_neg_mul_I, mul_one]

lemma continuous_reMulCLM : Continuous reMulCLM := by
  unfold reMulCLM
  fun_prop

lemma hasFDerivAt_planeWave (k : ℝ) (z : ℂ) (φ : ℝ) :
    HasFDerivAt (fun z => planeWave k z φ)
      ((planeWave k z φ * -(Complex.I * k)) • reMulCLM φ) z := by
  have h := ((reMulCLM φ).hasFDerivAt (x := z)).const_mul (-(Complex.I * k))
  simpa only [reMulCLM_apply_eq_re, smul_smul,planeWave] using h.cexp

lemma fderiv_coeff_integral {a : ℝ → ℂ} (ha : IntervalIntegrable a volume 0 (2 * π))
    (k : ℝ) (m : ℤ) (z : ℂ) :
    DifferentiableAt ℝ (herglotzCoeff k a m) z ∧ ∀ w,
      fderiv ℝ (herglotzCoeff k a m) z w = ((2*π:ℝ):ℂ)⁻¹ * ∫ φ in (0:ℝ)..(2*π),
        Complex.exp (-((m:ℂ)*φ*Complex.I)) * a φ * planeWave k z φ * -(Complex.I * k) * reMulCLM φ w := by
  set c : ℂ := -(Complex.I * k)
  set ex : ℝ → ℂ := fun φ => Complex.exp (-((m : ℂ) * φ * Complex.I)) with hex
  set F : ℂ → ℝ → ℂ := fun z φ => ex φ * (a φ * planeWave k z φ) with hF
  set F' : ℂ → ℝ → ℂ →L[ℝ] ℂ := fun z φ => (ex φ * a φ * planeWave k z φ * c) • reMulCLM φ
    with hF'
  have ham : AEStronglyMeasurable a (volume.restrict (Ι 0 (2 * π))) :=
    (intervalIntegrable_iff.mp ha).aestronglyMeasurable
  have hexc : Continuous ex := continuous_exp_neg_mul m
  have hnex : ∀ φ, ‖ex φ‖ = 1 := fun φ => by rw [hex, Complex.norm_exp]; simp
  have hF'meas : ∀ z, AEStronglyMeasurable (F' z) (volume.restrict (Ι 0 (2 * π))) := fun z =>
    (((hexc.aestronglyMeasurable.mul ham).mul
      (continuous_planeWave k z).aestronglyMeasurable).mul_const c).smul
        continuous_reMulCLM.aestronglyMeasurable
  have hbound : ∀ z φ, ‖F' z φ‖ ≤ |k| * ‖a φ‖ := fun z φ => by
    simp only [hF', norm_smul, norm_mul, hnex, norm_planeWave, one_mul, mul_one]
    have hc : ‖c‖ = |k| := by simp [c, Complex.norm_real]
    rw [hc, mul_comm (‖a φ‖)]
    calc |k| * ‖a φ‖ * ‖reMulCLM φ‖ ≤ |k| * ‖a φ‖ * 1 := by gcongr; exact norm_reMulCLM_le φ
      _ = |k| * ‖a φ‖ := mul_one _
  have hbint : IntervalIntegrable (fun φ => |k| * ‖a φ‖) volume 0 (2 * π) := ha.norm.const_mul _
  have hF'int : ∀ z, IntervalIntegrable (F' z) volume 0 (2 * π) := fun z => by
    refine (intervalIntegrable_iff.mpr ?_)
    exact Integrable.mono' (intervalIntegrable_iff.mp hbint) (hF'meas z)
      (Eventually.of_forall fun φ => hbound z φ)
  have hdiff : ∀ z φ, HasFDerivAt (fun z => F z φ) (F' z φ) z := fun z φ => by
    have := (hasFDerivAt_planeWave k z φ).const_mul (ex φ * a φ)
    rw [smul_smul] at this
    convert this using 1
    · funext z; simp only [hF]; ring
    · simp only [hF']; congr 1; ring
  have hint : HasFDerivAt (fun z => ∫ φ in (0 : ℝ)..(2 * π), F z φ)
      (∫ φ in (0 : ℝ)..(2 * π), F' z φ) z :=
    intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ)
      Filter.univ_mem (Eventually.of_forall fun z =>
        (intervalIntegrable_iff.mp (intervalIntegrable_herglotz ha k m z)).aestronglyMeasurable)
      (intervalIntegrable_herglotz ha k m z) (hF'meas z)
      (Eventually.of_forall fun φ _ z _ => hbound z φ) hbint
      (Eventually.of_forall fun φ _ z _ => hdiff z φ)
  have he : HasFDerivAt (herglotzCoeff k a m) _ z := hint.const_mul ((2*π:ℝ):ℂ)⁻¹
  exact ⟨he.differentiableAt,fun w => by
    rw [he.fderiv,ContinuousLinearMap.smul_apply,ContinuousLinearMap.intervalIntegral_apply (hF'int z)]
    rfl⟩

lemma differentiable_herglotzCoeff {a : ℝ → ℂ} (ha : IntervalIntegrable a volume 0 (2 * π))
    (k : ℝ) (m : ℤ) : Differentiable ℝ (herglotzCoeff k a m) :=
  fun z => (fderiv_coeff_integral ha k m z).1

/-- The derivative of `F_m`: `D F_m(z) w = -(ik/2) (w F_{m+1}(z) + conj(w) F_{m-1}(z))`. -/
lemma fderiv_herglotzCoeff_apply {a : ℝ → ℂ} (ha : IntervalIntegrable a volume 0 (2 * π))
    (k : ℝ) (m : ℤ) (z w : ℂ) :
    fderiv ℝ (herglotzCoeff k a m) z w =
      -(Complex.I * k / 2) * (w * herglotzCoeff k a (m + 1) z +
        conj w * herglotzCoeff k a (m - 1) z) := by
  let c := -(Complex.I * k)
  rw [(fderiv_coeff_integral ha k m z).2, herglotzCoeff,herglotzCoeff]
  have h1 := intervalIntegrable_herglotz ha k (m + 1) z
  have h2 := intervalIntegrable_herglotz ha k (m - 1) z
  rw [show ∀ A B : ℂ, -(Complex.I * k / 2) * (w * (((2 * π : ℝ) : ℂ)⁻¹ * A) +
      conj w * (((2 * π : ℝ) : ℂ)⁻¹ * B)) =
      ((2 * π : ℝ) : ℂ)⁻¹ * ((c / 2 * w) * A + (c / 2 * conj w) * B) from fun A B => by
        simp only [c]; ring]
  congr 1
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (h1.const_mul _) (h2.const_mul _)]
  refine intervalIntegral.integral_congr fun φ _ => ?_
  simp only [reMulCLM_apply]
  have e1 : Complex.exp (-((m : ℂ) * φ * Complex.I)) * Complex.exp (-(φ * Complex.I)) =
      Complex.exp (-(((m + 1 : ℤ) : ℂ) * φ * Complex.I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : Complex.exp (-((m : ℂ) * φ * Complex.I)) * conj (Complex.exp (-(φ * Complex.I))) =
      Complex.exp (-(((m - 1 : ℤ) : ℂ) * φ * Complex.I)) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1
    simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  rw [← e1, ← e2]
  unfold c; ring

lemma norm_fderiv_herglotzCoeff_le {a : ℝ → ℂ} (ha : IntervalIntegrable a volume 0 (2 * π))
    (k : ℝ) (m : ℤ) (z : ℂ) :
    ‖fderiv ℝ (herglotzCoeff k a m) z‖ ≤ |k| * ((2 * π)⁻¹ * ∫ φ in (0 : ℝ)..(2 * π), ‖a φ‖) := by
  set A := (2 * π)⁻¹ * ∫ φ in (0 : ℝ)..(2 * π), ‖a φ‖
  have hA0 : 0 ≤ A := by
    have : 0 ≤ ∫ φ in (0 : ℝ)..(2 * π), ‖a φ‖ :=
      intervalIntegral.integral_nonneg (by positivity) fun _ _ => norm_nonneg _
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [fderiv_herglotzCoeff_apply ha, norm_mul]
  have hc : ‖-(Complex.I * k / 2)‖ = |k| / 2 := by
    rw [norm_neg, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]; norm_num
  rw [hc]
  have h1 := norm_herglotzCoeff_le (a := a) k (m + 1) z
  have h2 := norm_herglotzCoeff_le (a := a) k (m - 1) z
  calc |k| / 2 * ‖w * herglotzCoeff k a (m + 1) z + conj w * herglotzCoeff k a (m - 1) z‖
      ≤ |k| / 2 * (‖w‖ * A + ‖w‖ * A) := by
        gcongr
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_conj]
        gcongr
    _ = |k| * A * ‖w‖ := by ring

lemma lipschitzWith_herglotzCoeff {a : ℝ → ℂ} (ha : IntervalIntegrable a volume 0 (2 * π))
    (k : ℝ) (m : ℤ) : ∃ C, LipschitzWith C (herglotzCoeff k a m) := by
  set A := (2 * π)⁻¹ * ∫ φ in (0 : ℝ)..(2 * π), ‖a φ‖
  have hA0 : 0 ≤ A := by
    have : 0 ≤ ∫ φ in (0 : ℝ)..(2 * π), ‖a φ‖ :=
      intervalIntegral.integral_nonneg (by positivity) fun _ _ => norm_nonneg _
    positivity
  refine ⟨⟨|k| * A, by positivity⟩, lipschitzWith_of_nnnorm_fderiv_le
    (differentiable_herglotzCoeff ha k m) fun z => ?_⟩
  exact NNReal.coe_le_coe.mp (by exact norm_fderiv_herglotzCoeff_le ha k m z)

lemma continuous_herglotzCoeff {a : ℝ → ℂ} (ha : IntervalIntegrable a volume 0 (2 * π))
    (k : ℝ) (m : ℤ) : Continuous (herglotzCoeff k a m) :=
  (differentiable_herglotzCoeff ha k m).continuous

/-- The conormal trace in terms of the Herglotz coefficients:
`g_a = (k/2) (conj(γ') F_{-1}(γ) - γ' F_1(γ))`. -/
lemma herglotzConormal_eq {a : ℝ → ℂ} (ha : IntervalIntegrable a volume 0 (2 * π))
    (k : ℝ) (γ : ℝ → ℂ) (θ : ℝ) :
    herglotzConormal k a γ θ = (k / 2 : ℂ) * (conj (deriv γ θ) * herglotzCoeff k a (-1) (γ θ) -
      deriv γ θ * herglotzCoeff k a 1 (γ θ)) := by
  have hw : herglotzWave k a = herglotzCoeff k a 0 := funext (herglotzWave_eq k a)
  rw [herglotzConormal, hw, fderiv_herglotzCoeff_apply ha]
  simp only [zero_add, zero_sub, map_neg, map_mul, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma norm_herglotzConormal {a : ℝ → ℂ} (ha : IsDirDensity a) (k : ℝ)
    {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ) (t : ℝ) :
    ‖herglotzConormal k a γ t‖ ≤ |k| * ((2*π)⁻¹ * ∫ s in (0:ℝ)..(2*π), ‖a s‖) * K := by
  rw [herglotzConormal,funext (herglotzWave_eq k a)]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [norm_neg,norm_mul,Complex.norm_I,one_mul]
  have h := norm_fderiv_herglotzCoeff_le ha.intervalIntegrable k 0 (γ t)
  exact mul_le_mul h (norm_deriv_le_of_lipschitz hK) (norm_nonneg _) ((norm_nonneg _).trans h)

lemma planeWave_zero (k : ℝ) (φ : ℝ) : planeWave k 0 φ = 1 := by
  simp [planeWave]

/-- At the origin the Herglotz coefficients are the Fourier coefficients of the density on the
circle of length `2π`. -/
lemma herglotzCoeff_zero_eq_fourierCoeff [Fact (0 < 2 * π)] (f : AddCircle (2 * π) → ℂ) (k : ℝ)
    (m : ℤ) : herglotzCoeff k (fun φ => f φ) m 0 = fourierCoeff f m := by
  rw [fourierCoeff_eq_intervalIntegral f m 0, zero_add, herglotzCoeff, Complex.real_smul]
  congr 1
  · push_cast; ring
  · refine intervalIntegral.integral_congr fun φ _ => ?_
    simp only [planeWave_zero, mul_one, smul_eq_mul]
    rw [fourier_coe_apply]
    congr 2
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp

end PolyaNeumann
