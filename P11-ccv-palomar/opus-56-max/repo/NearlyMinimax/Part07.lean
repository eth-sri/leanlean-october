module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part06
public import RoughRegime.Part01

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax
/-- Projection of a real-valued statistic to an interval. -/
def clip (lo hi x : ℝ) := max lo (min hi x)

/-- Projection to the interval is `1`-Lipschitz. -/
theorem clip_lipschitz (lo hi) : LipschitzWith 1 (clip lo hi) := (LipschitzWith.id.const_min hi).const_max lo

/-- The clipped statistic lies in the designated interval. -/
theorem clip_mem_Icc (hinterval : lo ≤ hi) :
    clip lo hi x ∈ Icc lo hi := ⟨le_max_left _ _, max_le hinterval (by simp)⟩

/-- Any clipped statistic and interval-valued target are separated by
at most the diameter of the interval. -/
theorem clip_error_le_diameter (hlo : lo ≤ V) (hhi : V ≤ hi) :
    |clip lo hi x - V| ≤ hi - lo := by
  have hc := clip_mem_Icc (x := x) (hlo.trans hhi)
  grind

/-- Clipping cannot increase the absolute error at an admissible target. -/
theorem clip_error_le (hlo : lo ≤ V) (hhi : V ≤ hi) :
    |clip lo hi x - V| ≤ |x - V| := by
  grind [clip]

/-- The stabilized and clipped pair-ratio inequality (eq. U14-stab).
`ED` represents the expected denominator. -/
theorem stabilized_ratio_error
    (ha : 0 < a) (hlo : lo ≤ V) (hhi : V ≤ hi)
    (hV : 0 ≤ V) (hED : 2 * a ≤ ED) :
    |clip lo hi (N / max D a) - V| ≤
      a⁻¹ * (|N - V * D| + hi * |D - ED|) := by
  have hmax : 0 < max D a := by positivity
  have href : a ≤ ED := by linarith
  have hhineg := hV.trans hhi
  have hf : |max D a - D| ≤ |D - ED| := by grind
  have hnum : |N - V * max D a| ≤ |N - V * D| + hi * |D - ED| := by
    calc
      _ = _ := by ring
      _ ≤ |N - V * D| + |V * (max D a - D)| := abs_sub _ _
      _ = |N - V * D| + V * |max D a - D| := by simp_all
      _ ≤ _ := by
        gcongr
  exact (clip_error_le hlo hhi).trans (by
    have hid : N / max D a - V = (N - V * max D a) / max D a := by
      field_simp
    rw [hid, abs_div, abs_of_pos hmax]
    have htotal : 0 ≤ |N - V * D| + hi * |D - ED| := by positivity
    calc
      _ ≤
          _ := by
        gcongr
      _ ≤ _ :=
        div_le_div_of_nonneg_left htotal ha (by simp)
      _ = _ := by ring)

/-- Squaring the comparison and subtracting the exceptional-state
contribution yields the risk lower bound in eq. path-risk. -/
theorem path_risk_lower_bound {Δ B r risk D ε : ℝ}
    (hB : 0 ≤ B) (hr : 0 ≤ r) (hΔ : 0 ≤ Δ)
    (hsep : Δ ≤ (2 + B) * r)
    (hrisk : r ^ 2 = risk + D ^ 2 * ε) :
    Δ ^ 2 / (2 + B) ^ 2 - D ^ 2 * ε ≤ risk := by
  have hsq : Δ ^ 2 ≤ ((2 + B) * r) ^ 2 := by
    gcongr
  have hdiv : Δ ^ 2 / (2 + B) ^ 2 ≤ r ^ 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos (by linarith))).mpr
    linarith
  linarith

/-- Integral Cauchy–Schwarz on an arbitrary measure space, stated with
ordinary real second moments. -/
theorem integral_cauchy_schwarz [MeasurableSpace α]
    (μ : Measure α) (f g) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hholder : Real.HolderConjugate 2 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hcs := integral_mul_norm_le_Lp_mul_Lq hholder
    (by simpa using hf) (by simpa using hg)
  have hcs' := by
    simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] using hcs
  calc
    _ ≤ _ := norm_integral_le_integral_norm fun x => f x * g x
    _ = _ := by simp
    _ ≤ _ := hcs'

/-- Mean-square risk controls bias for arbitrary probability laws. -/
theorem probability_mean_error_le [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (T) (V r : ℝ)
    (hT : MemLp T 2 μ) (hr : 0 ≤ r)
    (hrisk : ∫ x, (T x - V) ^ 2 ∂μ ≤ r ^ 2) :
    |∫ x, T x ∂μ - V| ≤ r := by
  have hcs := integral_cauchy_schwarz μ _ _ (hT.sub (memLp_const V)) (memLp_const 1)
  simp at hcs
  rw [integral_sub (hT.integrable (by norm_num)) (integrable_const V)] at hcs
  simp at hcs
  exact hcs.trans (Real.sqrt_le_iff.mpr (by tauto))

/-- Exceptional latent states cost at most the squared clipping diameter
times their probability, on an arbitrary probability space. -/
theorem probability_mixture_exceptional_risk_bound [MeasurableSpace Α]
    (μ : Measure Α) [IsProbabilityMeasure μ] (e bad) (hbadmeas : MeasurableSet bad) (risk D ε)
    (he : Integrable e μ) (hrisk : 0 ≤ risk)
    (hgood : ∀ᵐ x ∂μ, x ∉ bad → e x ≤ risk)
    (hbad : ∀ᵐ x ∂μ, x ∈ bad → e x ≤ D ^ 2)
    (hmass : μ.real bad ≤ ε) :
    ∫ x, e x ∂μ ≤ risk + D ^ 2 * ε := by
  have hI : Integrable (bad.indicator fun _ => D ^ 2) μ :=
    by fun_prop
  have hp : e ≤ᵐ[μ] fun x => risk + bad.indicator (fun _ => D ^ 2) x := by
    filter_upwards [hgood, hbad] with x hxgood hxbad
    by_cases hx : x ∈ bad
    · rw [indicator_of_mem hx]
      grind
    simp_all
  calc
    _ ≤ _ :=
      integral_mono_ae he (by fun_prop) hp
    _ = risk + D ^ 2 * μ.real bad := by
      rw [integral_add (integrable_const _) hI, integral_indicator hbadmeas]
      simp [mul_comm]
    _ ≤ _ := by gcongr

theorem ternaryMass_measurable_comp [MeasurableSpace α]
    (a V) (F : α → ℝ) (hF : Measurable F) (y) :
    Measurable fun x => ternaryMass a (F x) V y := by
  fin_cases y <;> simp [ternaryMass] <;> fun_prop

/-- The errors have actual values `-a-f(x)`, `-f(x)`, and `a-f(x)`. -/
def ternaryErrorKernel [MeasurableSpace α]
    (a V : ℝ) (F : α → ℝ) (hF : Measurable F) : Kernel α ℝ where
  toFun x := ∑ y : Fin 3, ENNReal.ofReal (ternaryMass a (F x) V y) •
    Measure.dirac (ternaryValue a y - F x)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp
    apply Finset.measurable_sum
    intro y _
    exact (ENNReal.measurable_ofReal.comp (ternaryMass_measurable_comp a V F hF y)).mul
      (measurable_const.indicator (measurable_const.sub hF hs))

theorem ternaryErrorKernel_apply [MeasurableSpace α]
    (a V F hF) (x : α) :
    ternaryErrorKernel a V F hF x = ∑ y : Fin 3,
      ENNReal.ofReal (ternaryMass a (F x) V y) •
        Measure.dirac (ternaryValue a y - F x) := rfl

theorem ternaryErrorKernel_markov [MeasurableSpace α]
    (a V) (F : α → ℝ) (hF) (ha : a ≠ 0)
    (hp : ∀ x y, 0 ≤ ternaryMass a (F x) V y) :
    IsMarkovKernel (ternaryErrorKernel a V F hF) := by
  constructor
  intro x
  constructor
  simp [ternaryErrorKernel_apply]
  rw [← ENNReal.ofReal_sum_of_nonneg (by grind), ternary_normalized a _ V ha]
  simp

theorem ternary_error_integrable [MeasurableSpace α]
    (a V F hF) (x : α) (G : ℝ → ℝ) :
    Integrable G (ternaryErrorKernel a V F hF x) := by
  apply integrable_finsetSum_measure.mpr
  intro y _
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem ternary_error_integral [MeasurableSpace α]
    (a V F hF) (x : α)
    (hp : ∀ y, 0 ≤ ternaryMass a (F x) V y) (G : ℝ → ℝ) :
    ∫ u, G u ∂ternaryErrorKernel a V F hF x =
      ∑ y, ternaryMass a (F x) V y * G (ternaryValue a y - F x) := by
  have ternaryErrorKernel_apply : ternaryErrorKernel a V F hF x = ∑ y : Fin 3,
    ENNReal.ofReal (ternaryMass a (F x) V y) •
      Measure.dirac (ternaryValue a y - F x) := rfl
  rw [ternaryErrorKernel_apply, integral_finsetSum_measure]
  · simp_all
  · intro y _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem ternary_error_mean [MeasurableSpace α]
    (a V F hF) (x : α)
    (ha : a ≠ 0) (hp : ∀ y, 0 ≤ ternaryMass a (F x) V y) :
    ∫ u, u ∂ternaryErrorKernel a V F hF x = 0 := by
  rw [ternary_error_integral a V F hF x hp]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hm := ternary_mean a (F x) V ha
  change ∑ y, ternaryMass a _ V y * ternaryValue a y = F x at hm
  rw [hm, ternary_normalized a _ V ha]
  ring

theorem ternary_error_variance [MeasurableSpace α]
    (a V F hF) (x : α)
    (ha : a ≠ 0) (hp : ∀ y, 0 ≤ ternaryMass a (F x) V y) :
    ∫ u, u ^ 2 ∂ternaryErrorKernel a V F hF x = V := by
  rw [ternary_error_integral a V F hF x hp]
  exact ternary_variance a _ V ha

theorem ternary_error_fourth [MeasurableSpace α]
    (a V F hF) (x : α)
    (ha : a ≠ 0) (hp : ∀ y, 0 ≤ ternaryMass a (F x) V y) :
    ∫ u, u ^ 4 ∂ternaryErrorKernel a V F hF x =
      a ^ 2 * V + (6 * V - 3 * a ^ 2) * F x ^ 2 + 3 * F x ^ 4 := by
  rw [ternary_error_integral a V F hF x hp]
  exact ternary_fourth_central_moment a _ V ha

/-- Global bounds imply the paper's exact order-zero norm bound on any domain. -/
theorem holderNorm_order_zero_of_global_bounds (U)
    (F : Covariate d → ℝ) (α M H) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hsup : ∀ x, |F x| ≤ M)
    (hmod : ∀ x y, |F x - F y| ≤ H * euclideanNorm (x - y) ^ α) :
    holderNorm U F 0 α ≤ ENNReal.ofReal (M + H) := by
  have hs : derivativeSup U F ≤ ENNReal.ofReal M := by
    apply iSup_le
    simp_all
  have hh : holderSeminorm U F α ≤ ENNReal.ofReal H := by
    apply iSup_le
    intro x
    apply iSup_le
    intro y
    by_cases hxy : (x : Covariate d) = y
    · simp_all
    · simp [ite_eq_right_iff.mpr fun h => False.elim (hxy h)]
      apply ENNReal.ofReal_le_ofReal
      exact (div_le_iff₀ (Real.rpow_pos_of_pos
        (euclideanNorm_pos_of_ne_zero _ (sub_ne_zero.mpr hxy)) α)).mpr
          (hmod x y)
  rw [(by
    have hflat : (List.finRange d).flatMap (fun _ => ([] : List (Fin d))) = [] :=
      by simp
    simp [holderNorm, multiPartial, hflat] : holderNorm U F 0 α = derivativeSup U F + holderSeminorm U F α), ENNReal.ofReal_add hM hH]
  gcongr

/-- The genuine original-model parameter with uniform design and ternary errors. -/
def uniformTernaryParameter (a V) (F : Covariate d → ℝ)
    (hF : Measurable F) (ha : a ≠ 0) (hp : ∀ x y, 0 ≤ ternaryMass a (F x) V y) :
    RegressionParameter d := {
  density := fun _ => 1
  regression := F
  variance := V
  errors := ternaryErrorKernel a V F hF
  errors_markov := ternaryErrorKernel_markov a V F hF ha hp }

/-- Uniform interior margins for nonzero regression fields and the variance path. -/
structure LowSmoothnessTernaryConstants {d : ℕ} (C : ModelConstants d) where
  a : ℝ
  v : ℝ
  ρ : ℝ
  c : ℝ
  a_pos : 0 < a
  ρ_pos : 0 < ρ
  c_pos : 0 < c
  legal : ∀ f V, |f| ≤ ρ → |V - v| ≤ ρ →
    C.varianceLower < V ∧ V < C.varianceUpper ∧
      (∀ y, c ≤ ternaryMass a f V y) ∧
      ternaryExpectation a f V (fun y => (y - f) ^ 4) ≤ C.fourthBound

theorem lowSmoothnessTernaryConstants_exists (C : ModelConstants d) :
    Nonempty (LowSmoothnessTernaryConstants C) := by
  obtain ⟨P⟩ := (by
    let s := Real.sqrt C.fourthBound
    have hC4 : 0 < C.fourthBound := lt_trans (sq_pos_of_pos C.varianceLower_pos) C.fourth_margin
    have hs : 0 < s := Real.sqrt_pos.2 hC4
    have hs2 : s ^ 2 = C.fourthBound := Real.sq_sqrt hC4.le
    have hvs : C.varianceLower < s := by nlinarith [C.fourth_margin]
    let t := (C.varianceLower + s) / 2
    have hvt : C.varianceLower < t := by grind
    have hts : t < s := by grind
    have ht : 0 < t := lt_trans C.varianceLower_pos hvt
    let hi := min C.varianceUpper t
    have hvhi : C.varianceLower < hi := lt_min C.variance_interval hvt
    let l := C.varianceLower
    let r := (l + hi) / 2
    have hl : 0 < l := C.varianceLower_pos
    have hlr : l < r := by grind
    have hrt : r < t := by grind
    have hr : 0 < r := lt_trans hl hlr
    let a := Real.sqrt t
    have ha : 0 < a := Real.sqrt_pos.2 ht
    have ha2 : a ^ 2 = t := Real.sq_sqrt ht.le
    let cf := min (l / (2 * a ^ 2)) (1 - r / a ^ 2)
    have ha2pos : 0 < a ^ 2 := sq_pos_of_pos ha
    have hcf : 0 < cf := lt_min (by positivity)
        (sub_pos.2 ((div_lt_one ha2pos).2 (by linarith)))
    let Cf := 3 / a ^ 2
    let delta := min ((r - l) / 4) (Real.sqrt cf / (2 * Cf))
    exact ⟨⟨a, l, r, cf, Cf, delta, ha, hl, le_rfl, hlr, by grind,
      ha2 ▸ hrt, by
      nlinarith, hcf, by positivity, by
      intro V hV y
      have hleft : cf ≤ V / (2 * a ^ 2) :=
        le_trans (min_le_left _ _) (div_le_div_of_nonneg_right hV.1 (by positivity))
      have hmid : cf ≤ 1 - V / a ^ 2 := le_trans (min_le_right _ _) (sub_le_sub_left
          (div_le_div_of_nonneg_right hV.2 ha2pos.le) 1)
      fin_cases y <;> simpa [ternaryMass] using by linarith, by
      intro y
      have hsmall : 3 / (2 * a ^ 2) ≤ Cf := by
        apply (div_le_div_iff₀ (by positivity) ha2pos).2
        nlinarith
      fin_cases y
      · change |3 * (1 / (2 * a ^ 2))| ≤ Cf
        grind
      · change |3 * (-1 / a ^ 2)| ≤ Cf
        grind
      · change |3 * (1 / (2 * a ^ 2))| ≤ Cf
        grind, by positivity, min_le_left _ _, by
      have hprod : delta * (2 * Cf) ≤ Real.sqrt cf := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      have hsqrt := Real.sq_sqrt hcf.le
      have hp : 0 ≤ delta * (2 * Cf) := by positivity
      apply (div_le_iff₀ hcf).2
      nlinarith⟩⟩ : Nonempty (ParametricTernaryConstants C))
  let v := (P.l + P.r) / 2
  obtain ⟨ρ, c, hρ, hc, hlegal⟩ := ternary_admissible_neighborhood P.a v
    C.varianceLower C.varianceUpper C.fourthBound P.a_pos (by unfold v; linarith [P.l_pos, P.interval]) (by unfold v; linarith [P.variance_lt_square, P.interval]) (by unfold v; linarith [P.lower_le, P.interval]) (by unfold v; linarith [P.upper_le, P.interval]) (by
    exact (mul_lt_mul_of_pos_left (by unfold v; linarith [P.interval]) (sq_pos_of_pos P.a_pos)).trans_le P.fourth_le)
  exact ⟨⟨P.a, v, ρ, c, P.a_pos, hρ, hc, hlegal⟩⟩

namespace LowSmoothnessTernaryConstants

variable {d : ℕ} {C : ModelConstants d} (P : LowSmoothnessTernaryConstants C)

end LowSmoothnessTernaryConstants

section
open scoped ContDiff
theorem high_raw_mass_lower (C : ModelConstants d) (M cm m)
    (hM : 2 ≤ M) (hcm : 0 ≤ cm) (hcmU : cm ≤ 1 / C.densityUpper)
    (hm : |m - 1| ≤ cm / M) : 1 / 2 ≤ m := by
  have hcm1 : cm ≤ 1 := by
    apply hcmU.trans
    exact (div_le_one (lt_trans (by norm_num) C.one_lt_densityUpper)).mpr C.one_lt_densityUpper.le
  have hhalf : cm / M ≤ 1 / 2 := by
    gcongr
  grind

def highRawDensityMass (p : Covariate d → ℝ) :=
  ∫ x, p x ∂cubeVolume d

def highNormalizedDensity (p) (x : Covariate d) :=
  p x / highRawDensityMass p

theorem highNormalizedDensity_measurable (p : Covariate d → ℝ)
    (hp : Measurable p) : Measurable (highNormalizedDensity p) := hp.div_const _

theorem highNormalizedDensity_normalized (p)
    (hp : Integrable p (cubeVolume d)) (hp0 : 0 ≤ᵐ[cubeVolume d] p)
    (hm : 0 < highRawDensityMass p) :
    ∫⁻ x, ENNReal.ofReal (highNormalizedDensity p x) ∂cubeVolume d = 1 := by
  unfold highNormalizedDensity
  rw [← ofReal_integral_eq_lintegral_ofReal (hp.div_const _) (hp0.mono
    fun x hx => div_nonneg hx hm.le), integral_div]
  change ENNReal.ofReal (highRawDensityMass p / highRawDensityMass p) = 1
  simp [div_self hm.ne']

theorem highNormalizedDensity_bounds (C : ModelConstants d) (M cm)
    (hM : 2 ≤ M) (hcm : 0 ≤ cm) (hcmU : cm ≤ 1 / C.densityUpper)
    (p)
    (hb : ∀ᵐ x ∂cubeVolume d,
      C.densityLower + 1 / M ≤ p x ∧ p x ≤ C.densityUpper - 1 / M)
    (hm : |highRawDensityMass p - 1| ≤ cm / M) :
    ∀ᵐ x ∂cubeVolume d,
      C.densityLower ≤ highNormalizedDensity p x ∧
        highNormalizedDensity p x ≤ C.densityUpper := by
  filter_upwards [hb] with x hx
  have hU : 0 < C.densityUpper := lt_trans (by norm_num) C.one_lt_densityUpper
  have hM0 : 0 < M := by linarith
  have hm0 : 0 < (highRawDensityMass p) := lt_of_lt_of_le (by norm_num) (high_raw_mass_lower C M cm (highRawDensityMass p) hM hcm hcmU hm)
  have hcmprod : C.densityUpper * cm ≤ 1 := by
    have h := (le_div_iff₀ hU).mp hcmU
    nlinarith
  have hLcm : C.densityLower * cm ≤ 1 := by
    have hLU : C.densityLower ≤ C.densityUpper :=
      C.densityLower_lt_one.le.trans C.one_lt_densityUpper.le
    nlinarith
  have hmass := abs_le.mp hm
  have hmulU : C.densityUpper * (cm / M) ≤ 1 / M := by
    have h := div_le_div_of_nonneg_right hcmprod hM0.le
    grind
  have hmulL : C.densityLower * (cm / M) ≤ 1 / M := by
    have h := div_le_div_of_nonneg_right hLcm hM0.le
    grind
  constructor
  · apply (le_div_iff₀ hm0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hmass.2 C.densityLower_pos.le]
  · apply (div_le_iff₀ hm0).mpr
    nlinarith

/-- Actual ternary regression model with a normalized, nonuniform design. -/
def normalizedDensityTernaryParameter (p F : Covariate d → ℝ)
    (a V) (hF : Measurable F) (ha : a ≠ 0)
    (hp : ∀ x y, 0 ≤ ternaryMass a (F x) V y) : RegressionParameter d where
  density := highNormalizedDensity p
  regression := F
  variance := V
  errors := ternaryErrorKernel a V F hF
  errors_markov := ternaryErrorKernel_markov a V F hF ha hp

end

section
open Matrix
/-- Matrices use their finite product Borel structure. -/
instance designMatrixMeasurableSpace {ι κ : Type*} : MeasurableSpace (Matrix ι κ ℝ) :=
  inferInstanceAs (MeasurableSpace (ι → κ → ℝ))

instance designMatrixMeasurableAdd {ι κ : Type*} : MeasurableAdd₂ (Matrix ι κ ℝ) :=
  inferInstanceAs (MeasurableAdd₂ (ι → κ → ℝ))

instance designMatrixMeasurableSub {ι κ : Type*} : MeasurableSub₂ (Matrix ι κ ℝ) :=
  inferInstanceAs (MeasurableSub₂ (ι → κ → ℝ))

instance designMatrixBorelSpace {ι κ : Type*} [Fintype ι] [Fintype κ] :
    BorelSpace (Matrix ι κ ℝ) := inferInstanceAs (BorelSpace (ι → κ → ℝ))

/-- An exact Gram–Schmidt projection update. Real inversion returns
zero at a zero residual, so this also handles dependent columns. -/
def designProjectionUpdate [Fintype ι]
    (P) (v : ι → ℝ) :=
  let r := v - P *ᵥ v
  P + (projectionEnergy r)⁻¹ • vecMulVec r r

/-- A rank-safe Gram–Schmidt projection onto a list of design columns. -/
def designListProjection [Fintype ι] : List (ι → ℝ) → Matrix ι ι ℝ
  | [] => 0
  | v :: vs => designProjectionUpdate (designListProjection vs) v

/-- The new residual is in the kernel of the old projection. -/
theorem design_update_residual_killed [Fintype ι]
    (P) (hidem : P * P = P) (v : ι → ℝ) :
    P *ᵥ (v - P *ᵥ v) = 0 := by
  rw [mulVec_sub, mulVec_mulVec, hidem, sub_self]

/-- The inverse coefficient is correct even when the residual vanishes. -/
theorem design_inverse_energy_identity (e : ℝ) : e⁻¹ * (e⁻¹ * e) = e⁻¹ := by
  grind

/-- Updating uses only vectors in the existing range and the newly
supplied column, so it preserves membership in their span. -/
theorem design_update_range [Fintype ι]
    (P v) (K : Submodule ℝ (ι → ℝ))
    (hP : ∀ x, P *ᵥ x ∈ K) (hv : v ∈ K) :
    ∀ x, designProjectionUpdate P v *ᵥ x ∈ K := by
  intro x
  unfold designProjectionUpdate
  rw [add_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
  aesop

/-- Span of the supplied design vectors. -/
def designListSpan [Fintype ι] (vs : List (ι → ℝ)) :=
  Submodule.span ℝ {v | v ∈ vs}

/-- The recursively constructed matrix is the genuine orthogonal
projection onto the design span, including dependent or zero columns. -/
theorem design_list_projection_spec [Fintype ι]
    (vs : List (ι → ℝ)) :
    (designListProjection vs)ᵀ = designListProjection vs ∧
    designListProjection vs * designListProjection vs = designListProjection vs ∧
    (∀ v ∈ vs, designListProjection vs *ᵥ v = v) ∧
    ∀ x, designListProjection vs *ᵥ x ∈ designListSpan vs := by
  induction vs with
  | nil =>
    simp [designListProjection]
  | cons v vs ih =>
    obtain ⟨hsym, hidem, hfix, hrange⟩ := ih
    have hspan : designListSpan vs ≤ designListSpan (v :: vs) := by
      apply Submodule.span_mono
      grind
    refine ⟨(by simp [designProjectionUpdate, hsym] : (designProjectionUpdate (designListProjection vs) v)ᵀ = designProjectionUpdate (designListProjection vs) v), (by
      let r := v - (designListProjection vs) *ᵥ v
      have hr : (designListProjection vs) *ᵥ r = 0 := design_update_residual_killed (designListProjection vs) hidem v
      have hPr : (designListProjection vs) * vecMulVec r r = 0 := by rw [mul_vecMulVec, hr, zero_vecMulVec]
      have hrP : vecMulVec r r * (designListProjection vs) = 0 := by
        rw [vecMulVec_mul, ← mulVec_transpose, hsym, hr, vecMulVec_zero]
      have hrr : vecMulVec r r * vecMulVec r r = projectionEnergy r • vecMulVec r r := by
        rw [vecMulVec_mul_vecMulVec]
        simp [projectionEnergy]
      change ((designListProjection vs) + (projectionEnergy r)⁻¹ • vecMulVec r r) *
        ((designListProjection vs) + (projectionEnergy r)⁻¹ • vecMulVec r r) = (designListProjection vs) + (projectionEnergy r)⁻¹ • vecMulVec r r
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hidem,
        Matrix.mul_smul, hPr, smul_zero, add_zero, Matrix.smul_mul, hrP, smul_zero,
        Matrix.smul_mul, Matrix.mul_smul, hrr, smul_smul, smul_smul]
      grind), ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with heq | hq
      · subst q
        let r := v - (designListProjection vs) *ᵥ v
        have horth : r ⬝ᵥ (designListProjection vs) *ᵥ v = 0 := by
          rw [dotProduct_mulVec, ← mulVec_transpose, hsym, design_update_residual_killed (designListProjection vs) hidem v, zero_dotProduct]
        have hv : v = (designListProjection vs) *ᵥ v + r := by ring
        have hd : r ⬝ᵥ v = projectionEnergy r := by
          conv_lhs => rw [hv]
          rw [dotProduct_add, horth, zero_add]
          rfl
        change ((designListProjection vs) + (projectionEnergy r)⁻¹ • vecMulVec r r) *ᵥ v = v
        rw [add_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, hd, smul_smul]
        by_cases he : projectionEnergy r = 0
        · have hrzero : r = 0 := dotProduct_self_eq_zero.mp he
          rw [hrzero, smul_zero]
          grind
        · rw [inv_mul_cancel₀ he, one_smul]
          ring
      · have design_update_preserves_fixed (P) (hsym : Pᵀ = P) (hidem : P * P = P) (hq : P *ᵥ q = q) : designProjectionUpdate P v *ᵥ q = q := by
          let r := v - P *ᵥ v
          have hr := design_update_residual_killed P hidem v
          have hd : r ⬝ᵥ q = 0 := by
            calc
              r ⬝ᵥ q = r ⬝ᵥ (P *ᵥ q) := by grind
              _ = (P *ᵥ r) ⬝ᵥ q := by rw [dotProduct_mulVec, ← mulVec_transpose, hsym]
              _ = 0 := by rw [hr, zero_dotProduct]
          change (P + (projectionEnergy r)⁻¹ • vecMulVec r r) *ᵥ q = q
          rw [add_mulVec, hq, smul_mulVec, vecMulVec_mulVec, hd, MulOpposite.op_zero,
            zero_smul, smul_zero, add_zero]
        exact design_update_preserves_fixed _ hsym hidem (by grind)
    · exact design_update_range _ v _ (by tauto) (Submodule.subset_span List.mem_cons_self)

/-- A canonical exact empirical projection constructed by rank-safe
Gram–Schmidt on the design columns. -/
def empiricalDesignProjection [Fintype ι] [Fintype κ] [DecidableEq κ]
    (B : Matrix ι κ ℝ) :=
  designListProjection (Finset.univ.toList.map B.col)

/-- The measurable construction has all the algebraic projection
properties, and its range is exactly the design column range. -/
theorem empirical_design_projection_spec [Fintype ι] [Fintype κ]
    [DecidableEq κ] (B : Matrix ι κ ℝ) :
    (empiricalDesignProjection B)ᵀ = empiricalDesignProjection B ∧
    empiricalDesignProjection B * empiricalDesignProjection B = empiricalDesignProjection B ∧
    LinearMap.range (empiricalDesignProjection B).mulVecLin = LinearMap.range B.mulVecLin := by
  obtain ⟨hsym, hidem, hfix, hrange⟩ :=
    design_list_projection_spec (Finset.univ.toList.map B.col)
  refine ⟨hsym, hidem, le_antisymm ?_ ?_⟩
  · intro v hv
    rcases hv with ⟨x, rfl⟩
    rw [← (by
      rw [Matrix.range_mulVecLin]
      unfold designListSpan
      congr 1
      ext NearlyMinimax.LowSmoothnessTernaryConstants.v
      simp : designListSpan (Finset.univ.toList.map B.col) = LinearMap.range B.mulVecLin)]
    tauto
  · rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro v ⟨j, rfl⟩
    aesop

/-- The exact residual retains at least sample size minus design-column
count degrees of freedom even if the design matrix is rank deficient. -/
theorem empirical_design_residual_degrees [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (B : Matrix ι κ ℝ) :
    Fintype.card ι - Fintype.card κ ≤ (1 - empiricalDesignProjection B).trace := by
  have hs := empirical_design_projection_spec B
  exact projection_degrees_of_freedom_bound _ B hs.2.1 hs.2.2.le

/-- Matrix-vector evaluation is measurable entry by entry. -/
theorem design_measurable_mulVec [MeasurableSpace X] [Fintype ι]
    (P : X → Matrix ι ι ℝ) (v) (hP : Measurable P) (hv : Measurable v) :
    Measurable fun x => P x *ᵥ v x := by
  fun_prop

/-- Rank-safe Gram–Schmidt is Borel at a vanishing residual: its scalar
inverse is the measurable real inverse, including its value zero at zero. -/
theorem design_update_measurable [MeasurableSpace X] [Fintype ι]
    (P) (v : X → ι → ℝ) (hP : Measurable P) (hv : Measurable v) :
    Measurable fun x => designProjectionUpdate (P x) (v x) := by
  have hr : Measurable fun x => v x - P x *ᵥ v x :=
    by fun_prop
  exact hP.add (((by
    unfold projectionEnergy dotProduct
    fun_prop : Measurable fun x => projectionEnergy ((fun x => v x - P x *ᵥ v x) x))).inv.smul (by
    fun_prop))

/-- A finite sequence of measurable design columns produces a
measurable orthogonal projection without any constant-rank restriction. -/
theorem design_list_projection_measurable
    [MeasurableSpace X] [Fintype ι] (vs : List κ) (v : κ → X → ι → ℝ)
    (hv : ∀ j, Measurable (v j)) :
    Measurable fun x => designListProjection (vs.map fun j => v j x) := by
  induction vs with
  | nil => simp
  | cons j vs ih =>
    grind [design_update_measurable, designListProjection]

/-- The corresponding real-valued residual estimator is Borel as a
function of both the design and response data, at every design rank. -/
theorem empirical_residual_estimator_measurable
    [MeasurableSpace X] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (B : X → Matrix ι κ ℝ) (Y) (hB : Measurable B) (hY : Measurable Y) :
    Measurable fun x => projectionEstimator (1 - empiricalDesignProjection (B x)) (Y x) := by
  let A := fun x => 1 - empiricalDesignProjection (B x)
  have hA : Measurable A := measurable_const.sub ((by
    apply design_list_projection_measurable Finset.univ.toList
      _
    intro j
    apply measurable_pi_iff.mpr
    measurability))
  have hnum : Measurable fun x => projectionQuadratic (A x) (Y x) := by
    unfold projectionQuadratic dotProduct
    fun_prop
  have htrace : Measurable fun x => (A x).trace := by
    fun_prop
  exact hnum.div htrace
end

section
open Matrix

end

section
open Matrix MvPolynomial
/-- A rectangular monomial index set; it contains every monomial of
bounded total degree and has `(order+1)^dimension` elements. -/
abbrev PolynomialBox (d ℓ) := Fin d → Fin (ℓ + 1)

def polynomialBoxExponent (γ : PolynomialBox d ℓ) :=
  Finsupp.equivFunOnFinite.symm fun i => (γ i).val

@[simp] theorem polynomial_box_exponent_apply
    (γ : PolynomialBox d ℓ) (i) : polynomialBoxExponent γ i = (γ i).val := by
  rfl

theorem polynomial_box_exponent_injective :
    Function.Injective (polynomialBoxExponent (d := d) (ℓ := ℓ)) := by
  intro γ δ he
  funext i
  apply Fin.ext
  exact congrArg (fun w => w i) he

/-- Every bounded-degree polynomial has an exact expansion in the
finite rectangular monomial feature set. -/
theorem polynomial_as_box_sum (P : MvPolynomial _ ℝ)
    (hP : P.totalDegree ≤ ℓ) :
    P = ∑ γ : PolynomialBox d ℓ,
      monomial (polynomialBoxExponent γ) (P.coeff (polynomialBoxExponent γ)) := by
  classical
  apply MvPolynomial.ext
  intro w
  by_cases hw : ∀ i, w i ≤ ℓ
  · let γw : PolynomialBox d ℓ := fun i => ⟨w i, by grind⟩
    have hencode : polynomialBoxExponent γw = w := by
      grind [polynomial_box_exponent_apply]
    have heq : ∀ γ : PolynomialBox d ℓ, polynomialBoxExponent γ = w ↔ γ = γw := by
      grind [polynomial_box_exponent_injective]
    simp [heq]
    simp [hencode]
  · have hz : P.coeff w = 0 := by
      by_contra hn
      exact hw ((by
        have hsum := (le_totalDegree (mem_support_iff.mpr hn)).trans hP
        rw [Finsupp.sum_fintype _ _ (by simp)] at hsum
        intro i
        exact (Finset.single_le_sum (by simp) (Finset.mem_univ i)).trans hsum))
    simp_all

/-- Polynomial evaluation is exactly finite feature-vector evaluation. -/
theorem polynomial_box_evaluation (P)
    (hP : P.totalDegree ≤ ℓ) (x : Covariate d) :
    eval x P = ∑ γ : PolynomialBox d ℓ,
      P.coeff (polynomialBoxExponent γ) * ∏ i, x i ^ (γ i).val := by
  conv_lhs => rw [polynomial_as_box_sum P hP]
  rw [map_sum]
  congr! with γ hγ
  rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl

/-- The empirical design for cellwise polynomial approximation,
using the actual sample covariates and their actual cell labels. -/
def cellPolynomialDesign {ι κ } [DecidableEq κ]
    (cell : ι → κ) (x : ι → Covariate d) : Matrix ι (κ × PolynomialBox d ℓ) ℝ :=
  fun i j => if cell i = j.1 then ∏ r, x i r ^ (j.2 r).val else 0

/-- Every concrete cellwise polynomial fitted by this matrix is killed
by its exact residual projector, including irregular or deficient designs. -/
theorem cell_polynomial_residual_kills
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (cell) (x : ι → Covariate d)
    (P : κ → MvPolynomial _ ℝ) (hP : ∀ c, (P c).totalDegree ≤ ℓ) :
    (1 - empiricalDesignProjection (cellPolynomialDesign (ℓ := ℓ) cell x)) *ᵥ
      (fun i => eval (x i) (P (cell i))) = 0 := by
  have empirical_design_fixes_evaluation (B : Matrix ι (κ × PolynomialBox d ℓ) ℝ) (a) : empiricalDesignProjection B *ᵥ B *ᵥ a = B *ᵥ a := by
    have hs := empirical_design_projection_spec B
    have hq : B *ᵥ a ∈ LinearMap.range (empiricalDesignProjection B).mulVecLin := by
      simp_all
    rcases hq with ⟨NearlyMinimax.LowSmoothnessTernaryConstants.v, hv⟩
    change empiricalDesignProjection B *ᵥ NearlyMinimax.LowSmoothnessTernaryConstants.v = B *ᵥ a at hv
    rw [← hv, mulVec_mulVec, hs.2.1]
  rw [← (by
    classical
    ext i
    simp only [cellPolynomialDesign, mulVec, dotProduct, Fintype.sum_prod_type, ite_mul, zero_mul]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [Finset.sum_eq_single (cell i)]
    · rw [polynomial_box_evaluation _ (hP _) _]
      grind
    all_goals grind : cellPolynomialDesign (ℓ := ℓ) cell x *ᵥ
    (fun j => (P j.1).coeff (polynomialBoxExponent j.2)) =
    fun i => eval (x i) (P (cell i))), sub_mulVec, one_mulVec,
    empirical_design_fixes_evaluation, sub_self]

/-- A genuine polynomial approximation error controls residual energy;
the fitting and projection steps are proved from matrix evaluation. -/
theorem cell_polynomial_residual_bound
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (cell x) (f : ι → ℝ)
    (P : κ → MvPolynomial (Fin d) ℝ) (hP : ∀ c, (P c).totalDegree ≤ ℓ)
    (b) (hb : 0 ≤ b) (herror : ∀ i, |f i - eval (x i) (P (cell i))| ≤ b) :
    projectionEnergy ((1 - empiricalDesignProjection (cellPolynomialDesign (ℓ := ℓ) cell x)) *ᵥ f) ≤
      Fintype.card ι * b ^ 2 := by
  have hs := empirical_design_projection_spec (cellPolynomialDesign (ℓ := ℓ) cell x)
  have hA := projection_complement _ hs.1 hs.2.1
  exact projection_approximation_bound _ hA.1 hA.2 f _
    (cell_polynomial_residual_kills cell x P hP) b hb herror

/-- The box design has a fixed number of monomial columns per cell. -/
theorem cell_polynomial_residual_degrees
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (cell : ι → κ) (x : ι → Covariate d) :
    Fintype.card ι - Fintype.card κ * (ℓ + 1 : ℕ) ^ d ≤
      (1 - empiricalDesignProjection (cellPolynomialDesign (ℓ := ℓ) cell x)).trace := by
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_pow] using
    empirical_design_residual_degrees (cellPolynomialDesign cell x)

/-- Monomial evaluation and cell labels give a Borel polynomial design. -/
theorem cell_polynomial_design_measurable {X ι κ }
    [MeasurableSpace X] [Fintype ι] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (cell : X → ι → κ) (x : X → ι → Covariate d)
    (hcell : Measurable cell) (hx : Measurable x) :
    Measurable fun ω => cellPolynomialDesign (ℓ := ℓ) (cell ω) (x ω) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  apply Measurable.ite (by measurability)
    _ measurable_const
  fun_prop
end

section
open Matrix MvPolynomial
/-- Exactly the nonconstant monomials of total degree at most `ℓ`. -/
abbrev AnchoredIndex (d ℓ) :=
  {γ : PolynomialBox d ℓ // 0 < ∑ i, (γ i).val ∧ ∑ i, (γ i).val ≤ ℓ}

def anchoredDegree (γ : AnchoredIndex d ℓ) := ∑ i, (γ.val i).val

def anchoredExponent (γ : AnchoredIndex d ℓ) :=
  polynomialBoxExponent γ.val

@[simp] theorem anchoredExponent_apply (γ : AnchoredIndex d ℓ)
    (i) : anchoredExponent γ i = (γ.val i).val :=
  by rfl

theorem anchoredExponent_injective :
    Function.Injective (anchoredExponent (d := d) (ℓ := ℓ)) := by
  intro γ δ h
  exact Subtype.ext (polynomial_box_exponent_injective h)

def anchoredMonomial (γ : AnchoredIndex d ℓ) (v : Covariate d) :=
  ∏ i, v i ^ (γ.val i).val

def anchoredFeature (u w) (γ : AnchoredIndex d ℓ) :=
  anchoredMonomial γ (w - u)

/-- The exact scale-`j` feature from the manuscript. -/
def dyadicAnchoredFeature (j) (x z : Covariate d)
    (γ : AnchoredIndex d ℓ) :=
  anchoredMonomial γ fun i => 2 ^ j * (z i - x i)

theorem anchoredMonomial_scale (γ : AnchoredIndex d ℓ)
    (a v) :
    anchoredMonomial γ (fun i => a * v i) = a ^ anchoredDegree γ * anchoredMonomial γ v := by
  unfold anchoredMonomial anchoredDegree
  simp [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

@[simp] theorem anchoredMonomial_zero (γ : AnchoredIndex d ℓ) :
    anchoredMonomial γ 0 = 0 := by
  have h := anchoredMonomial_scale γ 0 fun _ => 1
  have hd : anchoredDegree γ ≠ 0 := ne_of_gt γ.property.1
  change anchoredMonomial γ (fun _ => 0) = 0
  simp_all

@[simp] theorem anchoredFeature_self (x)
    (γ : AnchoredIndex d ℓ) : anchoredFeature x x γ = 0 := by
  simp [anchoredFeature]

/-- The fixed transport is diagonal, with precisely the paper's monomial factors. -/
def anchoredTransport (d ℓ) : Matrix (AnchoredIndex d ℓ) (AnchoredIndex d ℓ) ℝ :=
  Matrix.diagonal fun γ => 2 ^ (-(anchoredDegree γ : ℤ))

theorem dyadicAnchoredFeature_transport (j x z) :
    anchoredTransport d ℓ *ᵥ dyadicAnchoredFeature (j + 1) x z =
      dyadicAnchoredFeature j x z := by
  classical
  ext γ
  rw [anchoredTransport, mulVec_diagonal, (by grind [dyadicAnchoredFeature, anchoredMonomial_scale] : dyadicAnchoredFeature (j + 1) x z γ =
    2 ^ anchoredDegree γ * dyadicAnchoredFeature j x z γ)]
  simp

theorem anchoredMonomial_continuous (γ : AnchoredIndex d ℓ) :
    Continuous (anchoredMonomial γ) := by
  unfold anchoredMonomial
  fun_prop

theorem anchoredFeature_continuous (γ : AnchoredIndex d ℓ) :
    Continuous fun z : Covariate d × Covariate d => anchoredFeature z.1 z.2 γ := (anchoredMonomial_continuous γ).comp (continuous_snd.sub continuous_fst)

theorem anchoredMonomial_abs_le_one (γ : AnchoredIndex d ℓ)
    (v) (hv : ∀ i, |v i| ≤ 1) : |anchoredMonomial γ v| ≤ 1 := by
  unfold anchoredMonomial
  rw [Finset.abs_prod]
  simp
  exact (Finset.prod_le_prod₀ (by simp)
    fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hv i) _).trans_eq
    (by simp)

/-- Coefficients in the concrete nonconstant monomial index set. -/
def anchoredPolynomial (c : AnchoredIndex d ℓ → ℝ) :=
  ∑ γ, monomial (anchoredExponent γ) (c γ)

theorem anchoredPolynomial_eval (c : AnchoredIndex d ℓ → ℝ)
    (v : Covariate d) :
    eval v (anchoredPolynomial c) = ∑ γ, c γ * anchoredMonomial γ v := by
  unfold anchoredPolynomial
  rw [map_sum]
  congr! with γ hγ
  rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl

theorem anchoredPolynomial_eq_zero_iff (c : AnchoredIndex d ℓ → ℝ) :
    anchoredPolynomial c = 0 ↔ c = 0 := by
  constructor
  · intro h
    funext γ
    have := congrArg (fun P => P.coeff (anchoredExponent γ)) h
    simpa [(by
      classical
      simp [anchoredPolynomial]
      have heq : ∀ δ : AnchoredIndex d ℓ, anchoredExponent δ = anchoredExponent γ ↔ δ = γ :=
        by grind [anchoredExponent_injective]
      simp only [heq]
      simp : (anchoredPolynomial c).coeff (anchoredExponent γ) = c γ)] using this
  · rintro rfl
    simp [anchoredPolynomial]

theorem unitCube_isCompact (d) : IsCompact (unitCube d) := by
  rw [unitCube_eq_pi]
  exact isCompact_univ_pi fun _ => isCompact_Icc

/-- The actual known Lebesgue Gram, with no positivity hypothesis built into its definition. -/
def anchoredGram (u : Covariate d) :
    Matrix (AnchoredIndex d ℓ) (AnchoredIndex d ℓ) ℝ :=
  fun γ δ => ∫ w, anchoredFeature u w γ * anchoredFeature u w δ ∂cubeVolume d

theorem anchoredFeature_product_integrable (u)
    (γ δ : AnchoredIndex d ℓ) :
    Integrable (fun w => anchoredFeature u w γ * anchoredFeature u w δ) (cubeVolume d) := ContinuousOn.integrableOn_compact (unitCube_isCompact d) (((anchoredMonomial_continuous γ).comp (continuous_id.sub continuous_const)).mul
    ((anchoredMonomial_continuous δ).comp (continuous_id.sub continuous_const))).continuousOn

theorem anchoredGram_isHermitian (u : Covariate d) :
    (anchoredGram (ℓ := ℓ) u).IsHermitian := by
  ext γ δ
  simp [anchoredGram]
  grind

theorem anchoredGram_quadratic (u)
    (c : AnchoredIndex d ℓ → ℝ) :
    c ⬝ᵥ anchoredGram u *ᵥ c =
      ∫ w, (∑ γ, c γ * anchoredFeature u w γ) ^ 2 ∂cubeVolume d := by
  classical
  have heq : (fun w => (∑ γ, c γ * anchoredFeature u w γ) ^ 2) =
      fun w => ∑ γ, ∑ δ, c γ *
        (anchoredFeature u w γ * anchoredFeature u w δ) * c δ := by
    funext w
    rw [pow_two, Finset.sum_mul]
    congr! with γ hγ
    rw [Finset.mul_sum]
    grind
  rw [heq, integral_finset_sum]
  · simp [dotProduct, mulVec, Finset.mul_sum, anchoredGram]
    congr! with γ hγ
    rw [integral_finset_sum]
    · simp_rw [integral_mul_const, integral_const_mul]
      ring
    · intro δ hδ
      exact ((anchoredFeature_product_integrable u γ δ).const_mul _).mul_const _
  · intro γ hγ
    exact integrable_finset_sum _ fun δ hδ =>
      ((anchoredFeature_product_integrable u γ δ).const_mul _).mul_const _

/-- The known anchored Gram is positive definite for every anchor, including
all boundary anchors, since translation preserves monomial independence. -/
theorem anchoredGram_posDef (u : Covariate d) :
    (anchoredGram (ℓ := ℓ) u).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (anchoredGram_isHermitian u)
  intro c hc
  simpa [anchoredGram_quadratic] using (by
    classical
    let f := fun w => ∑ γ, c γ * anchoredFeature u w γ
    have hf : Continuous f := by
      apply continuous_finset_sum
      intro γ hγ
      exact ((anchoredMonomial_continuous γ).comp
        (continuous_id.sub continuous_const)).const_mul _
    have hint : Integrable (fun w => f w ^ 2) (cubeVolume d) :=
      ContinuousOn.integrableOn_compact (unitCube_isCompact d) (hf.pow 2).continuousOn
    have hn : 0 ≤ ∫ w, f w ^ 2 ∂cubeVolume d := by positivity
    by_contra hnot
    have hz : ∫ w, f w ^ 2 ∂cubeVolume d = 0 := by linarith
    let U : Set (Covariate d) := univ.pi fun _ => Ioo 0 1
    have hU : IsOpen U := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
    have haU : f =ᵐ[volume.restrict U] 0 :=
      ae_restrict_of_ae_restrict_of_subset (by
      intro w hw i
      grind) (((integral_eq_zero_iff_of_nonneg fun w => by positivity hint).mp hz).mono
        (by simp))
    have hpoly : anchoredPolynomial c = 0 := by
      apply MvPolynomial.funext_set (fun i => Ioo (-u i) (1 - u i))
        fun i => Ioo_infinite (by linarith)
      intro NearlyMinimax.LowSmoothnessTernaryConstants.v hv
      have hvU : (fun i => NearlyMinimax.LowSmoothnessTernaryConstants.v i + u i) ∈ U := by
        grind
      have hfv := Measure.eqOn_open_of_ae_eq haU hU hf.continuousOn continuous_const.continuousOn hvU
      have hs : (fun i => NearlyMinimax.LowSmoothnessTernaryConstants.v i + u i) - u = NearlyMinimax.LowSmoothnessTernaryConstants.v := by
        funext i
        simp
      simp [f, anchoredFeature, hs] at hfv
      rwa [anchoredPolynomial_eval]
    grind [anchoredPolynomial_eq_zero_iff])
end

section
open Matrix
open scoped Matrix.Norms.L2Operator
/-- Each coordinate is bounded by the manuscript's Euclidean norm. -/
theorem abs_coordinate_le_euclideanNorm (v) (i : Fin d) :
    |v i| ≤ euclideanNorm v := by
  simpa [Real.sqrt_sq_eq_abs, euclideanNorm] using Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i))

theorem anchoredMonomial_abs_le_euclideanNorm (γ : AnchoredIndex d ℓ)
    (v) (hv : ∀ i, |v i| ≤ 1) :
    |anchoredMonomial γ v| ≤ euclideanNorm v := by
  obtain ⟨i, hi⟩ := (by
    classical
    obtain ⟨i, hi, hip⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (ne_of_gt γ.property.1)
    have hpow : |v i| ^ (γ.val i).val ≤ |v i| := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hip
      rw [hk, pow_succ]
      simpa using mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _) (hv i) k).trans_eq (one_pow k)) (by simp)
    have hrest : ∏ j ∈ Finset.univ.erase i,
        |v j| ^ (γ.val j).val ≤ 1 := (Finset.prod_le_prod₀ (by simp)
        fun j _ => pow_le_pow_left₀ (abs_nonneg _) (hv j) _).trans_eq (by simp)
    use i
    unfold anchoredMonomial
    rw [Finset.abs_prod]
    simp
    rw [← Finset.prod_erase_mul _ _ hi]
    exact (mul_le_mul_of_nonneg_right hrest (by simp)).trans
      (by linarith) : ∃ i, |anchoredMonomial γ v| ≤ |v i|)
  exact hi.trans (abs_coordinate_le_euclideanNorm v i)

/-- Every monomial transport factor is at most one half. -/
theorem anchoredTransport_entry_bound (γ : AnchoredIndex d ℓ) :
    |(2 : ℝ) ^ (-(anchoredDegree γ : ℤ))| ≤ 1 / 2 := by
  have hpow : (2 : ℝ) ≤ 2 ^ anchoredDegree γ := by
    simpa using pow_le_pow_right₀ (by simp)
      (show 1 ≤ anchoredDegree γ from γ.property.1)
  simpa using
    by gcongr

/-- The exact diagonal transport obeys the manuscript's genuine operator-norm bound. -/
theorem anchoredTransport_norm_le_half (d ℓ) :
    ‖anchoredTransport d ℓ‖ ≤ 1 / 2 := by
  classical
  rw [anchoredTransport, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by simp)).mpr
  exact anchoredTransport_entry_bound
end

section
attribute [local instance] Classical.propDecidable
section
open scoped ContDiff
theorem finite_sum_norm_le_active_count [Fintype J]
    [NormedAddCommGroup E] (g : J → E) (N B) (hB : 0 ≤ B)
    (hbound : ∀ j, ‖g j‖ ≤ B)
    (hcount : (Finset.univ.filter fun j => g j ≠ 0).card ≤ N) :
    ‖∑ j, g j‖ ≤ N * B := by
  let A := Finset.univ.filter fun j => g j ≠ 0
  have hsum : ∑ j, ‖g j‖ = ∑ j ∈ A, ‖g j‖ := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    simp_all
  calc
    _ ≤ _ := norm_sum_le _ _
    _ = _ := hsum
    _ ≤ ∑ _j ∈ A, B := Finset.sum_le_sum (by grind)
    _ = A.card * B := by simp
    _ ≤ _ := by gcongr

/-- Combining the uniform derivative bound and the next-derivative
Lipschitz bound preserves the fractional exponent, uniformly in resolution. -/
theorem holder_of_scaled_sup_and_lipschitz (k r A α q : ℝ)
    (hk : 0 < k) (hr : 0 ≤ r) (hA : 0 ≤ A) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hsup : q ≤ 2 * A * k ^ (-α))
    (hlip : q ≤ A * k ^ (1 - α) * r) :
    q ≤ 2 * A * r ^ α := by
  by_cases hr0 : r = 0
  · subst r
    simpa [Real.zero_rpow hα0.ne'] using hlip
  by_cases hkr : k * r ≤ 1
  · have hp : (k * r) ^ (1 - α) ≤ 1 :=
      Real.rpow_le_one (by positivity) hkr (sub_nonneg.mpr hα1)
    have hid : k ^ (1 - α) * r = (k * r) ^ (1 - α) * r ^ α := by
      rw [Real.mul_rpow hk.le hr, mul_assoc, ← Real.rpow_add (by positivity)]
      simp
    have hsmall : A * k ^ (1 - α) * r ≤ A * r ^ α := by
      calc
        _ = A * ((k * r) ^ (1 - α) * r ^ α) := by grind
        _ ≤ A * (1 * r ^ α) := by gcongr
        _ = _ := by ring
    have hpositive : 0 ≤ A * r ^ α := by positivity
    linarith
  · have hkinv : k ^ (-α) ≤ r ^ α := by
      rw [Real.rpow_neg hk.le, ← one_div]
      apply (div_le_iff₀ (by positivity)).mpr
      simpa [Real.mul_rpow hk.le hr, mul_comm] using Real.one_le_rpow (le_of_not_ge hkr) hα0.le
    nlinarith

theorem multiIndexBasis_norm (γ : Fin d → ℕ) (j) :
    ‖multiIndexBasis γ j‖ = 1 := by
  simp [multiIndexBasis, wordBasis, Pi.norm_single]

/-- The actual scaled Fréchet bounds imply the manuscript's sorted mixed
partial bounds and top-order Euclidean Hölder modulus. -/
theorem mixed_bounds_of_scaled_derivatives (C : ModelConstants d)
    (F) (hF : ContDiff ℝ ∞ F) (k A)
    (hk : 1 ≤ k) (hA : 0 ≤ A)
    (hbound : ∀ q ≤ C.order + 1, ∀ x,
      ‖iteratedFDeriv ℝ q F x‖ ≤ A * k ^ (q - C.smoothness)) :
    (∀ γ : Fin d → Fin (C.order + 1), ∑ r, (γ r).val ≤ C.order → ∀ x,
      |multiPartial F (fun r => (γ r).val) x| ≤ A) ∧
    ∀ γ : Fin d → Fin (C.order + 1), ∑ r, (γ r).val = C.order → ∀ x y,
      |multiPartial F (fun r => (γ r).val) x - multiPartial F (fun r => (γ r).val) y| ≤
        2 * A * euclideanNorm (x - y) ^ C.alpha := by
  have hkpos : 0 < k := by positivity
  constructor
  · intro γ hγ x
    have multiPartial_norm_le_iterated (γ) : |multiPartial F γ x| ≤ ‖iteratedFDeriv ℝ (∑ r, γ r) F x‖ := by
      rw [multiPartial_eq_iteratedFDeriv univ isOpen_univ F _
        (hF.of_le (by simp)).contDiffOn γ le_rfl x (mem_univ x)]
      simpa [multiIndexBasis_norm] using (iteratedFDeriv ℝ _ F x).le_opNorm (multiIndexBasis γ)
    apply (multiPartial_norm_le_iterated _).trans
    apply (hbound _ (by omega) x).trans
    have hcast : ((∑ r, (γ r).val : ℕ) : ℝ) ≤ C.order := by gcongr
    have hp : k ^ (∑ r, (γ r).val - C.smoothness) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hk (by linarith [C.order_lt])
    nlinarith
  · intro γ hγ x y
    have hsup z : ‖iteratedFDeriv ℝ C.order F z‖ ≤ A * k ^ (-C.alpha) := by
      grind [ModelConstants.alpha]
    have hnext z : ‖fderiv ℝ (iteratedFDeriv ℝ C.order F) z‖ ≤
        A * k ^ (1 - C.alpha) := by
      rw [norm_fderiv_iteratedFDeriv]
      grind [ModelConstants.alpha]
    have hlarge : ‖iteratedFDeriv ℝ C.order F x - iteratedFDeriv ℝ C.order F y‖ ≤
        2 * A * k ^ (-C.alpha) := (norm_sub_le _ _).trans (by grind)
    have hsmall := by
      have hfFinite : ContDiff ℝ (C.order + 1) F := hF.of_le (by simp)
      exact Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z _hz =>
          hfFinite.contDiffAt.differentiableAt_iteratedFDeriv
            (by exact_mod_cast Nat.lt_succ_self C.order))
        (fun z _ => hnext z) convex_univ (mem_univ y) (mem_univ x)
    have multiPartial_diff_norm_le_iterated (γ) : |multiPartial F γ x - multiPartial F γ y| ≤
      ‖iteratedFDeriv ℝ _ F x - iteratedFDeriv ℝ (∑ r, γ r) F y‖ := by
      rw [multiPartial_eq_iteratedFDeriv univ isOpen_univ F _
        (hF.of_le (by simp)).contDiffOn γ le_rfl x (mem_univ x),
        multiPartial_eq_iteratedFDeriv univ isOpen_univ F _
        (hF.of_le (by simp)).contDiffOn γ le_rfl y (mem_univ y)]
      have hh := (iteratedFDeriv ℝ _ F x -
        iteratedFDeriv ℝ _ F y).le_opNorm (multiIndexBasis γ)
      simpa [multiIndexBasis_norm] using hh
    have heval := multiPartial_diff_norm_le_iterated (fun r => (γ r).val)
    rw [hγ] at heval
    exact (heval.trans (holder_of_scaled_sup_and_lipschitz k _ A C.alpha
      _
      hkpos (norm_nonneg _) hA (sub_pos.mpr C.order_lt) (by
        unfold ModelConstants.alpha
        linarith [C.smoothness_le_order_add_one]) hlarge hsmall)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) ((by
        apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
        intro r
        exact abs_coordinate_le_euclideanNorm (x - y) r)) (sub_pos.mpr C.order_lt).le)
      (by positivity))

end

end

section
open RoughRegime.ComplexDerivativeBridge
open scoped ContDiff
def frameCoefficientL1 (P : MvPolynomial (Fin d) ℝ) :=
  ∑ β ∈ P.support, |P.coeff β|

theorem frameCoefficientL1_nonneg (P : MvPolynomial (Fin d) ℝ) :
    0 ≤ frameCoefficientL1 P := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

def frameScaledPolynomial (P : MvPolynomial (Fin d) ℝ) :=
  MvPolynomial.bind₁ (fun r => MvPolynomial.C (1 / 8) * MvPolynomial.X r) P

theorem frameScaledPolynomial_eval (P) (x : Covariate d) :
    MvPolynomial.eval x (frameScaledPolynomial P) = MvPolynomial.eval (fun r => x r / 8) P := by
  change MvPolynomial.eval₂Hom (RingHom.id ℝ) x _ = MvPolynomial.eval₂Hom (RingHom.id ℝ) _ P
  rw [frameScaledPolynomial, MvPolynomial.eval₂Hom_bind₁]
  simp only [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.id_apply]
  ring

theorem frame_complex_eval_norm_le_l1 (P)
    (z : Fin d → ℂ) (hz : ∀ r, ‖z r‖ ≤ 1) :
    ‖MvPolynomial.eval₂ Complex.ofRealHom z P‖ ≤ frameCoefficientL1 P := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro β hβ
  have hp : ‖∏ r, z r ^ β r‖ ≤ 1 := by
    rw [norm_prod]
    apply Finset.prod_le_one₀
    · simp
    · intro r hr
      simpa using pow_le_one₀ (norm_nonneg _) (hz r)
  simp_all

theorem frameScaledPolynomial_complex_bound (P)
    (u : Covariate d) (hu : ‖u‖ ≤ 1) (z)
    (hz : ‖z - fun r => (u r : ℂ)‖ < 1) :
    ‖MvPolynomial.eval z (complexify (frameScaledPolynomial P))‖ ≤ frameCoefficientL1 P := by
  rw [(by
    rw [complexify, MvPolynomial.eval_map]
    change MvPolynomial.eval₂Hom Complex.ofRealHom z _ =
      MvPolynomial.eval₂Hom Complex.ofRealHom _ P
    rw [frameScaledPolynomial, MvPolynomial.eval₂Hom_bind₁]
    simp only [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
    change MvPolynomial.eval₂Hom Complex.ofRealHom (fun r => (1 / 8 : ℝ) * z r) P = _
    have he : (fun r => (1 / 8 : ℝ) * z r) = fun r => z r / 8 := by
      push_cast
      ring
    grind : MvPolynomial.eval z (complexify (frameScaledPolynomial P)) =
    MvPolynomial.eval₂ Complex.ofRealHom (fun r => z r / 8) P)]
  apply frame_complex_eval_norm_le_l1
  intro r
  have hcoord : ‖z r - u r‖ < 1 := (norm_le_pi_norm
    _ r).trans_lt hz
  have hucoord : ‖(u r : ℂ)‖ ≤ 1 := by
    simpa using (norm_le_pi_norm u r).trans hu
  have hzcoord : ‖z r‖ ≤ 2 := by
    have htri := norm_sub_norm_le (z r) (u r)
    linarith
  simpa using (div_le_one (by norm_num : (0 : ℝ) < 8)).mpr (by linarith)

theorem frameScaledPolynomial_contDiff (P : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ ∞ fun x => MvPolynomial.eval x (frameScaledPolynomial P) :=
  (RoughRegime.PolynomialDerivatives.polynomial_contDiff _).of_le le_top

/-- A bound for every derivative through a fixed order, independent of the
polynomial degree and the number of frame coefficients. -/
theorem frameScaledPolynomial_derivatives_bound (P m q) (hq : q ≤ m) (u : Covariate d) (hu : ‖u‖ ≤ 1) :
    ‖iteratedFDeriv ℝ q (fun x => MvPolynomial.eval x (frameScaledPolynomial P)) u‖ ≤
      frameCoefficientL1 P * m.factorial * Real.exp 1 ^ m := by
  have hf : q.factorial ≤ m.factorial := by gcongr
  have hL1 := frameCoefficientL1_nonneg P
  have he : 1 ≤ Real.exp 1 := by simp
  have hp := pow_le_pow_right₀ he hq
  by_cases hq0 : q = 0
  · subst q
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    apply ((by
      have hc := frameScaledPolynomial_complex_bound P u hu (fun r => u r) (by simp)
      rw [complexify, MvPolynomial.eval_map] at hc
      change ‖MvPolynomial.eval₂ Complex.ofRealHom (Complex.ofRealHom ∘ u)
        _‖ ≤ frameCoefficientL1 P at hc
      rw [← MvPolynomial.eval₂_comp] at hc
      simp_all : |MvPolynomial.eval u (frameScaledPolynomial P)| ≤ frameCoefficientL1 P)).trans
    have hmfac : (1 : ℝ) ≤ m.factorial := by simp_all
    have hh : 1 ≤ m.factorial * Real.exp 1 ^ m := by nlinarith
    nlinarith
  · apply ((by
    simpa using real_polynomial_derivative_norm_bound
      _ u 1 _ (by norm_num)
      (frameCoefficientL1_nonneg P) (frameScaledPolynomial_complex_bound P u hu) (Nat.pos_of_ne_zero hq0) : ‖iteratedFDeriv ℝ q (fun x => MvPolynomial.eval x (frameScaledPolynomial P)) u‖ ≤
    frameCoefficientL1 P * q.factorial * Real.exp 1 ^ q)).trans
    gcongr

def highFrameProfile (P) (u : Covariate d) :=
  highWindowTensor d u * MvPolynomial.eval u (frameScaledPolynomial P)

theorem highFrameProfile_contDiff (P : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ ∞ (highFrameProfile P) :=
  (highWindowTensor_contDiff d).mul (frameScaledPolynomial_contDiff P)

theorem highFrameProfile_tsupport_subset (P) :
    tsupport (highFrameProfile P) ⊆ tsupport (highWindowTensor d) :=
  tsupport_mul_subset_left

end

section
attribute [local instance] Classical.propDecidable
section
open Function
open scoped ContDiff
theorem integerLatticeTranslate_locallyFinite (d) (G : Covariate d → ℝ)
    (hG : ∀ u, G u ≠ 0 → ∀ r, |u r| < 1) :
    LocallyFinite fun z : Fin d → ℤ => support fun x : Covariate d =>
      G fun r => x r - z r := by
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x (by norm_num), ?_⟩
  apply (Fintype.piFinset fun r => Finset.Icc (⌊x r⌋ - 3) (⌊x r⌋ + 3)).finite_toSet.subset
  intro z hz
  obtain ⟨y, hy, hnear⟩ := hz
  apply Fintype.mem_piFinset.mpr
  intro r
  have hclose := abs_lt.mp (hG _ hy r)
  have hcoord := (show |y r - x r| ≤ ‖y - x‖ from norm_le_pi_norm (y - x) r).trans_lt hnear
  have hfloor := Int.floor_le (x r)
  have hceil := Int.lt_floor_add_one (x r)
  apply Finset.mem_Icc.mpr
  constructor
  · apply Int.cast_le (R := ℝ).mp
    grind
  · apply Int.cast_le (R := ℝ).mp
    grind

def highPeriodizedChart (d k) (j : HighWindowLabels d k)
    (G : Covariate d → ℝ) (x : Covariate d) :=
  ∑ᶠ z : Fin d → ℤ, if ∀ r, z r = j r then
    G fun r => k * x r - z r else 0

theorem highPeriodizedChart_locallyFinite (d k) (j : HighWindowLabels d k)
    (G : Covariate d → ℝ) (hG0 : ∀ u, highWindowTensor d u = 0 → G u = 0) :
    LocallyFinite fun z : Fin d → ℤ => support fun x : Covariate d =>
      if ∀ r, z r = j r then G fun r => k * x r - z r else 0 := by
  have hc : Continuous fun x : Covariate d => fun r => k * x r := by fun_prop
  apply ((integerLatticeTranslate_locallyFinite d G (by
    intro u hu r
    exact (highWindowTensor_support_bound (by tauto) r).trans (by norm_num))).preimage_continuous hc).subset
  simp

theorem highPeriodizedChart_contDiff (d k j G) (hG : ContDiff ℝ ∞ G)
    (hG0 : ∀ u, highWindowTensor d u = 0 → G u = 0) :
    ContDiff ℝ ∞ (highPeriodizedChart d k j G) := by
  apply ContMDiff.contDiff
  apply contMDiff_finsum _ (highPeriodizedChart_locallyFinite d k j G hG0)
  intro z
  apply ContDiff.contMDiff
  by_cases hz : ∀ r, z r = j r
  · simp [ite_eq_left hz]
    fun_prop
  · simp [ite_eq_right hz]
    fun_prop

/-- Any chart supported by the compact profile has one smooth chart formula
in a neighborhood, including points where that formula is zero. -/
theorem highPeriodizedChart_eventuallyEq_single (d k) [NeZero k] (hk : 4 ≤ k)
    (j G)
    (hG0 : ∀ u, highWindowTensor d u = 0 → G u = 0) (x) :
    ∃ z : Fin d → ℤ, (∀ r, (z r : ZMod k) = j r) ∧
      highPeriodizedChart d k j G =ᶠ[𝓝 x]
        fun y => G fun r => k * y r - z r := by
  have highPeriodicWindow_eventuallyEq_single (j x) : ∃ z : ℤ, (z : ZMod k) = j ∧ highPeriodicWindow k j =ᶠ[𝓝 x]
    fun y => highWindowProfile (k * y - z) := by
    have hkR : (4 : ℝ) ≤ k := by simp_all
    have hk0 : (0 : ℝ) < k := by linarith
    let z := j.val + k * ⌊x - j.val / k + 1 / 2⌋
    have hzj : z = j := by simp [z]
    have hfloor := Int.floor_le (x - j.val / k + 1 / 2)
    have hceil := Int.lt_floor_add_one (x - j.val / k + 1 / 2)
    have hdiv : k * ((j.val : ℝ) / k) = j.val := by field_simp
    have hclose : |k * x - z| ≤ k / 2 := by
      dsimp [z]
      push_cast
      apply abs_le.mpr
      constructor <;> nlinarith
    refine ⟨z, hzj, ?_⟩
    have hradius : 0 < 1 / (4 * (k : ℝ)) := by positivity
    filter_upwards [Metric.ball_mem_nhds x hradius] with y hy
    have hxy : |k * y - k * x| < 1 / 4 := by
      have hdist : |y - x| < 1 / (4 * k) := hy
      rw [← mul_sub, abs_mul, abs_of_pos hk0]
      have h := mul_lt_mul_of_pos_left hdist hk0
      grind
    rw [highPeriodicWindow, finsum_eq_single _ z]
    · grind
    · intro q hq
      by_cases hqj : q = j
      · simp [hqj]
        apply highWindowProfile_eq_zero
        obtain ⟨b, hb⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub z q k).mp
          (hzj.trans hqj.symm)
        have habs : 1 ≤ |b| := by
          grind
        have hsep : k ≤ |(q : ℝ) - z| := by exact_mod_cast (by
          simp_all)
        grind
      grind
  choose z hz he using fun r => highPeriodicWindow_eventuallyEq_single _ (x r)
  refine ⟨z, hz, ?_⟩
  have hcoord r :=
    (continuous_apply r).continuousAt.eventually (he r)
  filter_upwards [Filter.eventually_all.mpr hcoord] with y hy
  rw [highPeriodizedChart, finsum_eq_single _ z]
  · grind
  · intro q hq
    by_cases hqj : ∀ r, q r = j r
    · simp [ite_eq_left hqj]
      by_contra hnonzero
      have hprof : highWindowTensor d (fun r => k * y r - q r) ≠ 0 :=
        by tauto
      have hqeq : q = z := by
        funext r
        have hqr : highWindowProfile (k * y r - q r) ≠ 0 := by
          intro hh
          exact hprof (Finset.prod_eq_zero (Finset.mem_univ r) hh)
        have hqpositive :=
          lt_of_le_of_ne (highWindowProfile_nonneg _) (Ne.symm hqr)
        have hzpositive : 0 < highWindowProfile (k * y r - z r) := by
          have hh : highWindowProfile (k * (y r) - (q r)) ≤ highPeriodicWindow k (j r) (y r) := by
            have hh := single_le_finsum (q r) (highPeriodicWindow_locallyFinite k (j r) |>.point_finite (y r))
              fun q' => by
                split_ifs
                · exact highWindowProfile_nonneg _
                rfl
            grind [highPeriodicWindow]
          grind
        have hqs : q r ∈ support fun a : ℤ => if a = j r then
            highWindowProfile (k * y r - a) else 0 := by
          simp_all
        exact highPeriodicWindow_support_subsingleton k (by omega) _ _ hqs (by
          aesop)
      tauto
    grind

def highFrameField (d k) [NeZero k] (η)
    (P : HighWindowLabels d k → MvPolynomial _ ℝ) (x) :=
  η * ∑ j, highPeriodizedChart d k j (highFrameProfile (P j)) x

theorem highFrameProfile_zero_of_window_zero (P u) (hu : highWindowTensor d u = 0) : highFrameProfile P u = 0 := by
  grind [highFrameProfile]

theorem highFrameField_contDiff (d k) [NeZero k] (η P) :
    ContDiff ℝ ∞ (highFrameField d k η P) := by
  change ContDiff ℝ ∞ fun x => η • ∑ j, highPeriodizedChart d k j _ x
  apply ContDiff.const_smul
  apply ContDiff.sum
  intro j hj
  exact highPeriodizedChart_contDiff d k j _ (highFrameProfile_contDiff _)
    (highFrameProfile_zero_of_window_zero _)

end

section
open Function
def highTorusPatch (d k) (j : HighWindowLabels d k) : Set (Covariate d) :=
  {x | ∃ z : Fin d → ℤ, (∀ r, z r = j r) ∧
    ∀ r, |k * x r - z r| < 1}

theorem highTorusPatch_measurableSet (d k j) :
    MeasurableSet (highTorusPatch d k j) := by
  unfold highTorusPatch
  measurability

def highPatchCoordinate (k) (j : ZMod k) :=
  if j = 0 then Icc 0 (1 / (k : ℝ)) ∪ Icc (1 - 1 / k) 1 else
    Icc ((j.val - 1) / k) ((j.val + 1) / k)

theorem highPatchCoordinate_volume_le (k) (hk : 0 < k) (j) :
    volume (highPatchCoordinate k j) ≤ ENNReal.ofReal (2 / k) := by
  unfold highPatchCoordinate
  split_ifs
  · calc
      _ ≤ _ :=
        measure_union_le _ _
      _ = ENNReal.ofReal (1 / k) + ENNReal.ofReal (1 / k) := by
        simp
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring
  · rw [Real.volume_Icc]
    grind

/-- The genuine torus patch, including patches wrapping across the
boundary of the unit cube, has the manuscript's volume bound. -/
theorem highTorusPatch_volume_le (d k) [NeZero k] (hk : 2 ≤ k)
    (j) :
    cubeVolume d (highTorusPatch d k j) ≤ ENNReal.ofReal (2 / k) ^ d := by
  rw [cubeVolume, Measure.restrict_apply (highTorusPatch_measurableSet d k j)]
  calc
    _ ≤ _ :=
      measure_mono ((by
        intro x hx r hr
        obtain ⟨z, hz, hclose⟩ := hx.1
        have highPatchCoordinate_contains_lift (j) (z : ℤ) (hz : (z : ZMod k) = j) (hclose : |(k : ℝ) * (x r) - z| < 1) : (x r) ∈ highPatchCoordinate k j := by
          have hx := (hx.2 r)
          have hkR : (0 : ℝ) < k := by positivity
          have hkv : (j.val : ℤ) < k := by grind
          obtain ⟨q, hq⟩ := (ZMod.intCast_eq_iff k z j).mp hz
          have hzz : 0 ≤ z ∧ z ≤ k := by
            have h := abs_lt.mp hclose
            have hzL : (-1 : ℝ) < z := by nlinarith [mul_nonneg hkR.le hx.1]
            have hzU : (z : ℝ) < k + 1 := by nlinarith [mul_le_mul_of_nonneg_left hx.2 hkR.le]
            have hzLZ := by exact_mod_cast hzL
            have hzUZ := by exact_mod_cast hzU
            omega
          have hqs : q = 0 ∨ q = 1 := by
            have hqL : 0 ≤ q := by
              nlinarith
            have hqU : q ≤ 1 := by
              nlinarith
            omega
          have hcl := abs_lt.mp hclose
          rcases hqs with hq0 | hq1
          · have hzval : z = j.val := by grind
            have hzvalR : (z : ℝ) = j.val := by simp_all
            unfold highPatchCoordinate
            split_ifs with hj
            · apply Or.inl
              rw [hj] at hzvalR
              simp only [ZMod.val_zero, Nat.cast_zero] at hzvalR
              use hx.1
              apply (le_div_iff₀ hkR).mpr
              nlinarith
            · constructor
              · apply (div_le_iff₀ hkR).mpr
                nlinarith
              · apply (le_div_iff₀ hkR).mpr
                nlinarith
          · have hjval : j.val = 0 := by grind
            have hj : j = 0 := by
              simp_all
            have hzR : (z : ℝ) = k := by
              simp_all
            unfold highPatchCoordinate
            have hr : (k - 1) / k ≤ (x r) := (div_le_iff₀ hkR).mpr (by nlinarith)
            grind
        exact highPatchCoordinate_contains_lift _ _ (hz r) (hclose r)))
    _ = _ := volume_pi_pi _
    _ ≤ ∏ _r : Fin d, ENNReal.ofReal (2 / k) :=
      Finset.prod_le_prod (by grind [highPatchCoordinate_volume_le])
    _ = _ := by simp

def highNeighborLabels (d k) (j : HighWindowLabels d k) : Finset (HighWindowLabels d k) :=
  Fintype.piFinset fun r => {j r - 1, j r, j r + 1}

theorem highNeighborLabels_card_le (d k) [NeZero k] (j) :
    (highNeighborLabels d k j).card ≤ 3 ^ d := by
  rw [highNeighborLabels, Fintype.card_piFinset]
  calc
    _ ≤ ∏ _r : Fin d, 3 := Finset.prod_le_prod' (by grind)
    _ = _ := by simp

theorem highNeighborLabels_self_mem (d k j) :
    j ∈ highNeighborLabels d k j := by
  apply Fintype.mem_piFinset.mpr
  simp

theorem highNeighborLabels_symmetric (d k j l)
    (h : l ∈ highNeighborLabels d k j) : j ∈ highNeighborLabels d k l := by
  apply Fintype.mem_piFinset.mpr
  intro r
  have hr := Fintype.mem_piFinset.mp h r
  grind

theorem highTorusPatch_intersects_neighbor (d k) [NeZero k]
    (j l) (h : (highTorusPatch d k j ∩ highTorusPatch d k l).Nonempty) :
    l ∈ highNeighborLabels d k j := by
  obtain ⟨x, ⟨z, hz, hc⟩, ⟨q, hq, hd⟩⟩ := h
  apply Fintype.mem_piFinset.mpr
  intro r
  have hdiff : |(q r : ℝ) - z r| < 2 := by
    grind
  have hdiffZ : -1 ≤ q r - z r ∧ q r - z r ≤ 1 := by
    have hh := abs_lt.mp hdiff
    have hL := by exact_mod_cast hh.1
    have hU := by exact_mod_cast hh.2
    omega
  have hqcases : q r = z r - 1 ∨ q r = z r ∨ q r = z r + 1 := by omega
  rcases hqcases with he | he | he
  · have he' : l r = j r - 1 := by rw [← hq r, he, ← hz r]; simp
    grind
  · grind
  · have he' : l r = j r + 1 := by rw [← hq r, he, ← hz r]; simp
    grind

theorem highTorusPatch_disjoint_of_not_neighbor (d k) [NeZero k]
    (j l) (h : l ∉ highNeighborLabels d k j) :
    Disjoint (highTorusPatch d k j) (highTorusPatch d k l) := Set.disjoint_left.mpr fun x hj hl =>
    h (highTorusPatch_intersects_neighbor d k j l (by tauto))

theorem highPeriodicTensor_supported_patch (d k j) :
    support (highPeriodicTensor d k j) ⊆ highTorusPatch d k j := by
  intro x hx
  obtain ⟨z, hz, hclose⟩ := highPeriodicTensor_support_lift d k j x hx
  use z, hz
  grind
end

def boundedMultiIndexMultiset (d ℓ) (γ : Fin d → Fin (ℓ + 1)) :=
  ∑ r, Multiset.replicate (γ r).val r.castSucc +
    Multiset.replicate (ℓ - ∑ r, (γ r).val) (Fin.last d)

theorem boundedMultiIndexMultiset_count (d ℓ γ r) :
    (boundedMultiIndexMultiset d ℓ γ).count r.castSucc = (γ r).val := by
  simp only [boundedMultiIndexMultiset, Multiset.count_add, Multiset.count_sum',
    Multiset.count_replicate]
  have hlast : Fin.last d ≠ r.castSucc := by
    grind
  simp_all

section
open scoped ContDiff
def highWindowHolderConstant (C : ModelConstants d) :=
  2 ^ d * (((d + C.order).choose d : ℝ) + 2)

/-- With the original binomial count, the full norm constant is exactly
the manuscript's C_w. -/
theorem highFrameField_original_model_bounds (C : ModelConstants d) :
    ∃ Cfr, 1 ≤ Cfr ∧ ∀ k, ∀ (_ : NeZero k), 4 ≤ k →
      ∀ cf, 0 ≤ cf → ∀ P,
      (∀ j, frameCoefficientL1 (P j) ≤ Cfr⁻¹) →
      let F := highFrameField d k (cf * k ^ (-C.smoothness)) P
      (∀ x, |F x| ≤ 2 ^ d * (cf * k ^ (-C.smoothness))) ∧
      (∀ γ : Fin d → Fin (C.order + 1), ∑ r, (γ r).val ≤ C.order → ∀ x,
        |multiPartial F (fun r => (γ r).val) x| ≤ 2 ^ d * cf) ∧
      (∀ γ : Fin d → Fin (C.order + 1), ∑ r, (γ r).val = C.order → ∀ x y,
        |multiPartial F (fun r => (γ r).val) x - multiPartial F (fun r => (γ r).val) y| ≤
          2 * (2 ^ d * cf) * euclideanNorm (x - y) ^ C.alpha) ∧
      ∀ U, holderNorm U F C.order C.alpha ≤
        ENNReal.ofReal (highWindowHolderConstant C * cf) := by
  obtain ⟨Cfr, hCfr, hbound⟩ := (by
    have highFrameField_derivative_bound (m) : ∃ Cfr, 1 ≤ Cfr ∧ ∀ k, ∀ (_ : NeZero k), 4 ≤ k → ∀ η,
      ∀ P,
      (∀ j, frameCoefficientL1 (P j) ≤ Cfr⁻¹) → ∀ q ≤ m, ∀ x,
      ‖iteratedFDeriv ℝ q (highFrameField d k η P) x‖ ≤
        |η| * 2 ^ d * k ^ q := by
      obtain ⟨B, hB0, hB⟩ := (by
        obtain ⟨B, hB0, hB⟩ := highWindowTensor_derivative_bound d m
        let B' := max B 1
        let Cp := m.factorial * Real.exp 1 ^ m
        let K := 2 ^ m * B' * Cp
        have hK : 0 < K := by positivity
        use K, hK
        intro P q hq u
        have hL1 := frameCoefficientL1_nonneg P
        by_cases hu : u ∈ tsupport (highWindowTensor d)
        · calc
            _ ≤ _ := (norm_iteratedFDeriv_mul_le (highWindowTensor_contDiff d)
            (frameScaledPolynomial_contDiff P) u (n := q) (by simp))
            _ ≤ ∑ j ∈ Finset.range _, q.choose j * B' *
                (frameCoefficientL1 P * Cp) := by
              apply Finset.sum_le_sum
              intro j hj
              gcongr
              · grind
              · simpa only [mul_assoc] using
                  frameScaledPolynomial_derivatives_bound P m _ (by omega) u (by
            apply (pi_norm_le_iff_of_nonneg (by simp)).mpr
            intro r
            simpa using (highWindowTensor_tsupport_bound hu r).trans (by norm_num))
            _ = 2 ^ q * B' * (frameCoefficientL1 P * Cp) := by
              rw [← Finset.sum_mul, ← Finset.sum_mul]
              rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
            _ ≤ 2 ^ m * B' * (frameCoefficientL1 P * Cp) := by
              gcongr
              norm_num
            _ = _ := by ring
        · have hzero : iteratedFDeriv ℝ q (highFrameProfile P) u = 0 := by
            have hsub : Function.support _ ⊆
                tsupport (highFrameProfile P) := support_iteratedFDeriv_subset (𝕜 := ℝ) q
            grind [highFrameProfile_tsupport_subset, Function.support]
          simp_all : ∃ K, 0 < K ∧ ∀ P, ∀ q ≤ m, ∀ u : Covariate d,
        ‖iteratedFDeriv ℝ q (highFrameProfile P) u‖ ≤ K * frameCoefficientL1 P)
      let Cfr := max B 1
      have hCfr0 : 0 < Cfr := by positivity
      refine ⟨Cfr, le_max_right _ _, ?_⟩
      intro k hk0 hk η P hP q hq x
      have hprofile j u :
          ‖iteratedFDeriv ℝ q (highFrameProfile (P j)) u‖ ≤ 1 := by
        calc
          _ ≤ _ := by grind
          _ ≤ _ := mul_le_mul (le_max_left _ _) (hP j)
            (frameCoefficientL1_nonneg _) hCfr0.le
          _ = 1 := mul_inv_cancel₀ hCfr0.ne'
      have hchart j := by
        simpa using (by
          obtain ⟨z, hz, he⟩ := highPeriodizedChart_eventuallyEq_single d k hk j (highFrameProfile (P j)) (highFrameProfile_zero_of_window_zero _) x
          rw [(he.iteratedFDeriv ℝ q).eq_of_nhds]
          have hh := smooth_affine_iteratedFDeriv_bound (highFrameProfile (P j)) (highFrameProfile_contDiff _) k
            (fun r => z r) x q 1 (hprofile j)
          change ‖iteratedFDeriv ℝ q (fun y => (highFrameProfile (P j)) fun r => k * y r - z r) x‖ ≤
            1 * |(k : ℝ)| ^ q at hh
          simp_all : ‖iteratedFDeriv ℝ q (highPeriodizedChart d k j (highFrameProfile (P j))) x‖ ≤ 1 * k ^ q)
      have hsmooth j :
          ContDiffAt ℝ q _ x :=
        ((highPeriodizedChart_contDiff d k j _ (highFrameProfile_contDiff _)
          (highFrameProfile_zero_of_window_zero (P j))).of_le (by simp)).contDiffAt
      have he : iteratedFDeriv ℝ q (highFrameField d k η P) x =
          η • ∑ j, iteratedFDeriv ℝ q (highPeriodizedChart d k j (highFrameProfile (P j))) x := by
        change iteratedFDeriv ℝ q
          (fun y => η • ∑ j, highPeriodizedChart d k j _ y) x = _
        rw [iteratedFDeriv_const_smul_apply' (by fun_prop), iteratedFDeriv_fun_sum_apply (by fun_prop)]
      rw [he, norm_smul, Real.norm_eq_abs]
      have highPeriodizedChart_derivative_overlap (G : HighWindowLabels d k → Covariate d → ℝ) (hG0 : ∀ j u, highWindowTensor d u = 0 → G j u = 0) : (Finset.univ.filter fun j => iteratedFDeriv ℝ q (highPeriodizedChart d k j (G j)) x ≠ 0).card ≤
        2 ^ d := (Finset.card_le_card ((by
          intro j hj
          have highPeriodizedChart_derivative_support_lift (G) (hG0 : ∀ u, highWindowTensor d u = 0 → G u = 0) (hx : iteratedFDeriv ℝ q (highPeriodizedChart d k j G) x ≠ 0) : ∃ z : Fin d → ℤ, (∀ r, z r = j r) ∧
            ∀ r, |k * x r - z r| ≤ 3 / 4 := by
            obtain ⟨z, hz, he⟩ := highPeriodizedChart_eventuallyEq_single d k hk j G hG0 x
            let A : Covariate d → ℝ := fun y => G fun r => k * y r - z r
            have hn : iteratedFDeriv ℝ q A x ≠ 0 := by
              rwa [← (he.iteratedFDeriv ℝ q).eq_of_nhds]
            have hsub : Function.support _ ⊆ tsupport A :=
              support_iteratedFDeriv_subset (𝕜 := ℝ) q
            have hs : x ∈ tsupport A := by tauto
            have hc : Continuous fun y : Covariate d => fun r => k * y r - z r := by
              fun_prop
            have highPeriodizedChart_tsupport_profile : tsupport G ⊆ tsupport (highWindowTensor d) := by
              apply closure_mono
              tauto
            exact ⟨z, hz, highWindowTensor_tsupport_bound
              (highPeriodizedChart_tsupport_profile (tsupport_comp_subset_preimage G hc hs))⟩
          obtain ⟨z, hz, hclose⟩ := highPeriodizedChart_derivative_support_lift _
            (hG0 j) (by grind)
          apply Fintype.mem_piFinset.mpr
          intro r
          have he := integer_close_three_quarters _ _ (hclose r)
          rcases he with he | he
          · grind
          · simp [← hz r, he] : Finset.univ.filter fun j => iteratedFDeriv ℝ q (highPeriodizedChart d k j (G j)) x ≠ 0 ⊆
          highActiveLabelBox d k x))).trans
          ((by
            unfold highActiveLabelBox
            rw [Fintype.card_piFinset]
            calc
              _ ≤ ∏ _r : Fin d, 2 := by
                apply Finset.prod_le_prod'
                grind
              _ = _ := by simp))
      have hh' := mul_le_mul_of_nonneg_left (finite_sum_norm_le_active_count
        (fun j => iteratedFDeriv ℝ q _ x)
        _ _ (by simp) hchart
        (highPeriodizedChart_derivative_overlap _
          (fun j => highFrameProfile_zero_of_window_zero _))) (abs_nonneg η)
      grind
    obtain ⟨Cfr, hCfr1, hCfr⟩ := highFrameField_derivative_bound (C.order + 1)
    refine ⟨Cfr, hCfr1, ?_⟩
    intro k hk0 hk cf hcf P hP
    let F := highFrameField d k (cf * k ^ (-C.smoothness)) P
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast by omega
    have hA : 0 ≤ 2 ^ d * cf := by positivity
    have hbound : ∀ q ≤ C.order + 1, ∀ x,
        ‖iteratedFDeriv ℝ q F x‖ ≤ 2 ^ d * cf *
          k ^ (q - C.smoothness) := by
      intro q hq x
      have hh := hCfr k hk0 hk (cf * k ^ (-C.smoothness)) P hP q hq x
      rw [abs_of_nonneg (by positivity)] at hh
      have hp : k ^ (-C.smoothness) * k ^ q =
          (k : ℝ) ^ (q - C.smoothness) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]
        ring
      nlinarith
    obtain ⟨hs, hm⟩ := mixed_bounds_of_scaled_derivatives C F
      (highFrameField_contDiff _ _ _ _) _ _ hkR hA hbound
    have hvalue x :
        |F x| ≤ 2 ^ d * (cf * k ^ (-C.smoothness)) := by
      have hh := hCfr k hk0 hk (cf * k ^ (-C.smoothness)) P hP 0 (by omega) x
      have hη : 0 ≤ cf * k ^ (-C.smoothness) := by positivity
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg hη, pow_zero,
        mul_one] at hh
      linarith
    refine ⟨hvalue, hs, hm, ?_⟩
    intro U
    have holderNorm_of_scaled_derivatives (A) (hA : 0 ≤ A) (hbound : ∀ q ≤ C.order + 1, ∀ x,
        ‖iteratedFDeriv ℝ q F x‖ ≤ A * (↑k) ^ (q - C.smoothness)) : holderNorm U F C.order C.alpha ≤
      ENNReal.ofReal (((C.order + 1 : ℕ) ^ d + 2) * A) := by
      obtain ⟨hs, hm⟩ := mixed_bounds_of_scaled_derivatives C F (highFrameField_contDiff _ _ _ _) (↑k) A hkR hA hbound
      have holderNorm_of_global_mixed_bounds (L) (hL : 0 ≤ L) (hmod : ∀ γ : Fin d → Fin (C.order + 1), ∑ i, (γ i).val = C.order → ∀ x y,
          |multiPartial F (fun i => (γ i).val) x - multiPartial F (fun i => (γ i).val) y| ≤
            L * euclideanNorm (x - y) ^ C.alpha) : holderNorm U F C.order C.alpha ≤ ENNReal.ofReal ((C.order + 1 : ℕ) ^ d * A + L) := by
        have hs (γ : Fin d → Fin (C.order + 1)) (hγ : ∑ i, (γ i).val ≤ C.order) :
            derivativeSup U (multiPartial F fun i => (γ i).val) ≤ ENNReal.ofReal A := by
          apply iSup_le
          simp_all
        have hh (γ : Fin d → Fin (C.order + 1)) (hγ : (∑ i, (γ i).val) = C.order) :
            holderSeminorm U (multiPartial F (fun i => (γ i).val)) C.alpha ≤ ENNReal.ofReal L := by
          apply iSup_le
          intro x
          apply iSup_le
          intro y
          by_cases hxy : (x : Covariate d) = y
          · simp_all
          · simp [ite_eq_right_iff.mpr fun h => False.elim (hxy h)]
            apply ENNReal.ofReal_le_ofReal
            apply (div_le_iff₀ (Real.rpow_pos_of_pos
              (euclideanNorm_pos_of_ne_zero (x.val - y.val) (sub_ne_zero.mpr hxy)) C.alpha)).mpr
            simp_all
        have hsum : (∑ γ : Fin d → Fin (C.order + 1),
            if (∑ i, (γ i).val) ≤ C.order then
              derivativeSup U (multiPartial F (fun i => (γ i).val)) else 0) ≤
            ENNReal.ofReal (((C.order + 1 : ℕ) : ℝ) ^ d * A) := by
          calc
            _ ≤ ∑ _γ : Fin d → Fin (C.order + 1), ENNReal.ofReal A := by
              gcongr with γ hγ
              split_ifs with h
              all_goals simp_all
            _ = _ := by
              rw [← ENNReal.ofReal_sum_of_nonneg (by grind)]
              simp
        have hsem : (⨆ γ : Fin d → Fin (C.order + 1), if (∑ i, (γ i).val) = C.order then
            holderSeminorm U (multiPartial F (fun i => (γ i).val)) C.alpha else 0) ≤ ENNReal.ofReal L := by
          apply iSup_le
          intro γ
          split_ifs with h
          all_goals simp_all
        unfold holderNorm
        rw [ENNReal.ofReal_add (mul_nonneg (by positivity) hA) hL]
        gcongr
      convert holderNorm_of_global_mixed_bounds _
         (by positivity) hm using 1
      ring
    have hh := holderNorm_of_scaled_derivatives
       _ hA hbound
    grind : ∃ Cfr, 1 ≤ Cfr ∧ ∀ k, ∀ (_ : NeZero k), 4 ≤ k →
    ∀ cf, 0 ≤ cf → ∀ P,
    (∀ j, frameCoefficientL1 (P j) ≤ Cfr⁻¹) →
    let F := highFrameField d k (cf * k ^ (-C.smoothness)) P
    (∀ x, |F x| ≤ 2 ^ d * (cf * k ^ (-C.smoothness))) ∧
    (∀ γ : Fin d → Fin (C.order + 1), ∑ r, (γ r).val ≤ C.order → ∀ x,
      |multiPartial F (fun r => (γ r).val) x| ≤ 2 ^ d * cf) ∧
    (∀ γ : Fin d → Fin (C.order + 1), ∑ r, (γ r).val = C.order → ∀ x y,
      |multiPartial F (fun r => (γ r).val) x - multiPartial F (fun r => (γ r).val) y| ≤
        2 * (2 ^ d * cf) * euclideanNorm (x - y) ^ C.alpha) ∧
    ∀ U, holderNorm U F C.order C.alpha ≤
      ENNReal.ofReal (((C.order + 1 : ℕ) ^ d + 2) * 2 ^ d * cf))
  use Cfr, hCfr
  intro k hk0 hk cf hcf P hP
  have hv := hbound k hk0 hk cf hcf P hP
  use hv.1, hv.2.1, hv.2.2.1
  intro U
  have holderNorm_of_global_mixed_bounds_binomial (F B L) (hB : 0 ≤ B) (hL : 0 ≤ L) (hsup : ∀ γ : Fin d → Fin (C.order + 1), ∑ i, (γ i).val ≤ C.order →
      ∀ x, |multiPartial F (fun i => (γ i).val) x| ≤ B) (hmod : ∀ γ : Fin d → Fin (C.order + 1), ∑ i, (γ i).val = C.order → ∀ x y,
      |multiPartial F (fun i => (γ i).val) x - multiPartial F (fun i => (γ i).val) y| ≤
        L * euclideanNorm (x - y) ^ C.alpha) : holderNorm U F C.order C.alpha ≤ ENNReal.ofReal ((d + C.order).choose d * B + L) := by
    have hs (γ : Fin d → Fin (C.order + 1)) (hγ : ∑ i, (γ i).val ≤ C.order) :
        derivativeSup U (multiPartial F fun i => (γ i).val) ≤ ENNReal.ofReal B := by
      apply iSup_le
      simp_all
    have hh (γ : Fin d → Fin (C.order + 1)) (hγ : ∑ i, (γ i).val = C.order) :
        holderSeminorm U (multiPartial F fun i => (γ i).val) C.alpha ≤ ENNReal.ofReal L := by
      apply iSup_le
      intro x
      apply iSup_le
      intro y
      by_cases hxy : (x : Covariate d) = y
      · simp_all
      · simp [ite_eq_right_iff.mpr fun h => False.elim (hxy h)]
        apply ENNReal.ofReal_le_ofReal
        apply (div_le_iff₀ (Real.rpow_pos_of_pos
          (euclideanNorm_pos_of_ne_zero (x.val - y.val) (sub_ne_zero.mpr hxy)) C.alpha)).mpr
        simp_all
    let A := Finset.univ.filter fun γ : Fin d → Fin (C.order + 1) => ∑ i, (γ i).val ≤ C.order
    have hsum : (∑ γ : Fin d → Fin (C.order + 1),
        if ∑ i, (γ i).val ≤ C.order then
          derivativeSup U (multiPartial F fun i => (γ i).val) else 0) ≤
        ENNReal.ofReal ((d + C.order).choose d * B) := by
      calc
        _ = ∑ γ ∈ A, derivativeSup U _ := by
          rw [Finset.sum_filter]
        _ ≤ ∑ _γ ∈ A, ENNReal.ofReal B := by
          gcongr with γ hγ
          exact hs γ (by grind)
        _ = ENNReal.ofReal (A.card * B) := by
          simp
        _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (by
            have boundedMultiIndexMultiset_card (γ) (hγ : ∑ r, (γ r).val ≤ C.order) : (boundedMultiIndexMultiset d C.order γ).card = C.order := by
              simp [boundedMultiIndexMultiset]
              omega
            let encode : (Finset.univ.filter fun γ : Fin d → Fin (C.order + 1) => ∑ r, (γ r).val ≤ C.order) → Sym _ C.order := fun γ =>
              ⟨boundedMultiIndexMultiset d C.order γ, boundedMultiIndexMultiset_card γ
                (Finset.mem_filter.mp γ.property).2⟩
            have hc := Fintype.card_le_of_injective encode (by
              intro γ δ he
              apply Subtype.ext
              funext r
              have hm := congrArg (fun s => s.val.count r.castSucc) he
              grind [boundedMultiIndexMultiset_count])
            rw [Fintype.card_coe, Sym.card_sym_eq_choose, Fintype.card_fin] at hc
            have hsum : d + 1 + C.order - 1 = d + C.order := by omega
            rw [hsum, ← Nat.choose_symm (by simp)] at hc
            grind)) hB)
    have hsem : (⨆ γ : Fin d → Fin (C.order + 1), if (∑ i, (γ i).val) = C.order then
        holderSeminorm U (multiPartial F (fun i => (γ i).val)) C.alpha else 0) ≤ ENNReal.ofReal L := by
      apply iSup_le
      intro γ
      split_ifs with h
      all_goals simp_all
    unfold holderNorm
    rw [ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hB) hL]
    gcongr
  have hh := holderNorm_of_global_mixed_bounds_binomial _
    _ _ (by positivity) (by positivity) hv.2.1 hv.2.2.1
  grind [highWindowHolderConstant]

theorem highFrame_ternary_amplitude_guards {C : ModelConstants d}
    (Q : LowSmoothnessTernaryConstants C) :
    ∃ η0, 0 < η0 ∧ ∀ η, 0 ≤ η → η ≤ η0 →
      η ^ 2 ≤ Q.ρ ∧ 2 ^ d * η ≤ Q.ρ / 2 := by
  use min (Real.sqrt Q.ρ) (Q.ρ / (2 * 2 ^ d)), by
    exact lt_min (Real.sqrt_pos.2 Q.ρ_pos) (div_pos Q.ρ_pos (by positivity))
  intro η hη hηU
  have hηsqrt : η ≤ Real.sqrt Q.ρ := by grind
  have hηρ : η ≤ Q.ρ / (2 * 2 ^ d) := by grind
  constructor
  · nlinarith [Real.sq_sqrt Q.ρ_pos.le]
  · have h := (le_div_iff₀ (by simp)).mp hηρ
    nlinarith
end

end
end NearlyMinimax
