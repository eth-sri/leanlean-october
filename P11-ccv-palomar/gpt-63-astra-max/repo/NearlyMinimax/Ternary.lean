module

public import NearlyMinimax.Risk

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace NearlyMinimax

/-! # The three-point response law

This file formalizes the finite response law in Section 6.1 of the paper.
Index 0 represents `-a`, index 1 represents `0`, and index 2 represents `a`.
Expectations are actual finite sums against the specified masses.
-/

section
variable (a f V : ℝ) (ha : a ≠ 0)

/-- The support of the paper's three-point response law. -/
def ternaryValue : Fin 3 → ℝ := ![-a, 0, a]

/-- The three probability masses; positivity is proved separately. -/
def ternaryMass : Fin 3 → ℝ :=
  ![(V + f ^ 2 - a * f) / (2 * a ^ 2),
    1 - (V + f ^ 2) / a ^ 2,
    (V + f ^ 2 + a * f) / (2 * a ^ 2)]

/-- Integration against the finite response law. -/
def ternaryExpectation (g : ℝ → ℝ) : ℝ :=
  ∑ y : Fin 3, ternaryMass a f V y * g (ternaryValue a y)

include ha

variable {a f V}

theorem ternary_normalized :
    ∑ y : Fin 3, ternaryMass a f V y = 1 := by
  simp [Fin.sum_univ_succ, ternaryMass]
  ring

theorem ternary_mean :
    ternaryExpectation a f V id = f := by
  simp [ternaryExpectation, Fin.sum_univ_succ, ternaryMass, ternaryValue]
  field_simp [ha]
  ring

theorem ternary_variance :
    ternaryExpectation a f V (fun y => (y - f) ^ 2) = V := by
  simp [ternaryExpectation, Fin.sum_univ_succ, ternaryMass, ternaryValue]
  field_simp [ha]
  ring

/-- The exact centered fourth moment appearing in the paper. -/
theorem ternary_fourth_central_moment :
    ternaryExpectation a f V (fun y => (y - f) ^ 4) =
      a ^ 2 * V + (6 * V - 3 * a ^ 2) * f ^ 2 + 3 * f ^ 4 := by
  simp [ternaryExpectation, Fin.sum_univ_succ, ternaryMass, ternaryValue]
  field_simp [ha]
  ring

omit ha in
/-- Explicit sufficient conditions for all masses to be strictly positive. -/
theorem ternary_mass_positive (ha : 0 < a)
    (hupper : V + f ^ 2 < a ^ 2)
    (hlower : a * |f| < V + f ^ 2) :
    ∀ y : Fin 3, 0 < ternaryMass a f V y := by
  have ha2 := sq_pos_of_pos ha
  have hleft := mul_le_mul_of_nonneg_left (le_abs_self f) ha.le
  have hright : -(a * f) ≤ a * |f| := by
    have := mul_le_mul_of_nonneg_left (neg_le_abs f) ha.le
    nlinarith
  intro y
  fin_cases y
  · exact div_pos (by linarith) (by positivity)
  · dsimp [ternaryMass]
    bound
  · exact div_pos (by linarith) (by positivity)

/-- Every nonnegative normalized mass is at most one. -/
theorem ternary_mass_le_one
    (hnonneg : ∀ y, 0 ≤ ternaryMass a f V y) {y : Fin 3} :
    ternaryMass a f V y ≤ 1 := by
  rw [← ternary_normalized ha]
  exact Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ y)

end

section
variable (a f V : ℝ) {y : Fin 3}

/-- The mass derivative in the variance direction. -/
def ternaryVarianceDerivative : Fin 3 → ℝ :=
  ![1 / (2 * a ^ 2), -1 / a ^ 2, 1 / (2 * a ^ 2)]

/-- The mass derivative in the regression direction. -/
def ternaryMeanDerivative : Fin 3 → ℝ :=
  ![(2 * f - a) / (2 * a ^ 2), -(2 * f) / a ^ 2,
    (2 * f + a) / (2 * a ^ 2)]

/-- The second mass derivative in the regression direction. -/
def ternaryMeanSecondDerivative : Fin 3 → ℝ :=
  ![1 / a ^ 2, -2 / a ^ 2, 1 / a ^ 2]

/-- The displayed variance derivative is the actual derivative of every mass. -/
theorem ternary_hasDerivAt_variance :
    HasDerivAt (fun W => ternaryMass a f W y) (ternaryVarianceDerivative a y) V := by
  fin_cases y
  · change HasDerivAt (fun W => (W + f ^ 2 - a * f) / (2 * a ^ 2))
      (1 / (2 * a ^ 2)) V
    exact ((((hasDerivAt_id V).add_const (f ^ 2)).sub_const (a * f)).div_const
      (2 * a ^ 2)).congr_deriv (by ring)
  · change HasDerivAt (fun W => 1 - (W + f ^ 2) / a ^ 2) (-1 / a ^ 2) V
    exact ((hasDerivAt_const V (1 : ℝ)).sub
      (((hasDerivAt_id V).add_const (f ^ 2)).div_const (a ^ 2))).congr_deriv (by ring)
  · change HasDerivAt (fun W => (W + f ^ 2 + a * f) / (2 * a ^ 2))
      (1 / (2 * a ^ 2)) V
    exact ((((hasDerivAt_id V).add_const (f ^ 2)).add_const (a * f)).div_const
      (2 * a ^ 2)).congr_deriv (by ring)

variable (y)

/-- The displayed regression derivative is the actual derivative. -/
theorem ternary_hasDerivAt_mean :
    HasDerivAt (fun g => ternaryMass a g V y) (ternaryMeanDerivative a f y) f := by
  fin_cases y
  · change HasDerivAt (fun g => (V + g ^ 2 - a * g) / (2 * a ^ 2))
      ((2 * f - a) / (2 * a ^ 2)) f
    exact ((((hasDerivAt_const f V).add ((hasDerivAt_id f).pow 2)).sub
      ((hasDerivAt_const f a).mul (hasDerivAt_id f))).div_const
      (2 * a ^ 2)).congr_deriv (by simp)
  · change HasDerivAt (fun g => 1 - (V + g ^ 2) / a ^ 2) (-(2 * f) / a ^ 2) f
    exact ((hasDerivAt_const f (1 : ℝ)).sub
      (((hasDerivAt_const f V).add ((hasDerivAt_id f).pow 2)).div_const
      (a ^ 2))).congr_deriv (by grind)
  · change HasDerivAt (fun g => (V + g ^ 2 + a * g) / (2 * a ^ 2))
      ((2 * f + a) / (2 * a ^ 2)) f
    exact ((((hasDerivAt_const f V).add ((hasDerivAt_id f).pow 2)).add
      ((hasDerivAt_const f a).mul (hasDerivAt_id f))).div_const
      (2 * a ^ 2)).congr_deriv (by simp)

/-- The displayed second regression derivative is the actual derivative. -/
theorem ternary_hasDerivAt_mean_derivative :
    HasDerivAt (fun g => ternaryMeanDerivative a g y)
      (ternaryMeanSecondDerivative a y) f := by
  fin_cases y
  · change HasDerivAt (fun g => (2 * g - a) / (2 * a ^ 2)) (1 / a ^ 2) f
    exact ((((hasDerivAt_id f).const_mul 2).sub_const a).div_const
      (2 * a ^ 2)).congr_deriv (by ring)
  · change HasDerivAt (fun g => -(2 * g) / a ^ 2) (-2 / a ^ 2) f
    exact (((hasDerivAt_id f).const_mul 2).neg.div_const
      (a ^ 2)).congr_deriv (by ring)
  · change HasDerivAt (fun g => (2 * g + a) / (2 * a ^ 2)) (1 / a ^ 2) f
    exact ((((hasDerivAt_id f).const_mul 2).add_const a).div_const
      (2 * a ^ 2)).congr_deriv (by ring)

/-- The exact heat identity for the quadratic masses. -/
theorem ternary_heat_identity :
    ternaryMeanSecondDerivative a y = 2 * ternaryVarianceDerivative a y := by
  fin_cases y <;> simp [ternaryMeanSecondDerivative, ternaryVarianceDerivative] <;> ring

/-- The exact finite-difference identity used in the small-smoothness lower bound. -/
theorem ternary_finite_difference (g V η w : ℝ) (ha : a ≠ 0) (y : Fin 3) :
    (1 / 2 : ℝ) * ternaryMass a (g + η * w) V y +
      (1 / 2 : ℝ) * ternaryMass a (g - η * w) V y - ternaryMass a g V y =
      η ^ 2 * w ^ 2 * ternaryVarianceDerivative a y := by
  fin_cases y <;> simp [ternaryMass, ternaryVarianceDerivative] <;>
    field_simp [ha] <;> ring

end

section
/-!
# Moment identities used in variance estimation

This file uses genuine Bochner expectations and mathlib variance on probability
spaces. Square integrability is explicit, so no theorem uses the default value
of the integral for a nonintegrable squared loss.
-/

set_option backward.isDefEq.respectTransparency false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable [IsProbabilityMeasure μ] {ε : Ω → ℝ} (hε : MemLp ε 2 μ) (hmean : ∫ ω, ε ω ∂μ = 0)
include hε hmean

/-- The conditional second-moment identity, on a fixed conditional probability
space: an error of mean zero and second moment `V` gives `E Y² = f² + V`. -/
theorem response_second_moment_of_centered_error
    {V : ℝ} (hsecond : ∫ ω, ε ω ^ 2 ∂μ = V) (f : ℝ) :
    (∫ ω, (f + ε ω) ^ 2 ∂μ) = f ^ 2 + V := by
  have hmY : (∫ ω, f + ε ω ∂μ) = f := by
    rw [integral_add (integrable_const f) (hε.integrable (by norm_num)),
      integral_const, hmean]
    simp
  have hvY : variance (fun ω => f + ε ω) μ = V := by
    rw [variance_const_add hε.aestronglyMeasurable f, (show variance ε μ = ∫ ω, ε ω ^ 2 ∂μ by simpa [hmean] using variance_eq_sub hε), hsecond]
  have heq := variance_eq_sub ((memLp_const f).add hε)
  change variance (fun ω => f + ε ω) μ =
    (∫ ω, (f + ε ω) ^ 2 ∂μ) - (∫ ω, f + ε ω ∂μ) ^ 2 at heq
  grind

omit hε hmean

/-- The fourth-moment Jensen inequality. The `MemLp` hypothesis on the square
is exactly square integrability of the second-moment random variable. -/
theorem second_moment_sq_le_fourth_moment
    (hεsq : MemLp (fun ω => ε ω ^ 2) 2 μ) :
    (∫ ω, ε ω ^ 2 ∂μ) ^ 2 ≤ ∫ ω, ε ω ^ 4 ∂μ := by
  have hn := variance_nonneg (fun ω => ε ω ^ 2) μ
  rw [variance_eq_sub hεsq] at hn
  change 0 ≤ (∫ ω, (ε ω ^ 2) ^ 2 ∂μ) - (∫ ω, ε ω ^ 2 ∂μ) ^ 2 at hn
  grind
end

/-! The finite response calculations are genuine integrals against an actual
probability measure on the real response space, and instantiate the model. -/

section
variable (a f V : ℝ) (ha : a ≠ 0) (hp : ∀ y, 0 ≤ ternaryMass a f V y) {g : ℝ → ℝ}

def ternaryMeasure : Measure ℝ :=
  ∑ y : Fin 3, ENNReal.ofReal (ternaryMass a f V y) •
    Measure.dirac (ternaryValue a y)

variable {a f V}

theorem ternaryMeasure_integrable :
    Integrable g (ternaryMeasure a f V) := by
  unfold ternaryMeasure
  apply integrable_finset_sum_measure.mpr
  intro y hy
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

include ha hp

theorem ternaryMeasure_isProbability :
    IsProbabilityMeasure (ternaryMeasure a f V) := by
  constructor
  simp only [ternaryMeasure, Measure.finset_sum_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => hp y), ternary_normalized ha]
  simp

omit ha in
theorem ternaryMeasure_integral :
    (∫ y, g y ∂ternaryMeasure a f V) = ternaryExpectation a f V g := by
  unfold ternaryMeasure
  rw [integral_finset_sum_measure]
  · simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (hp _), ternaryExpectation]
  · intro y hy
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem ternaryMeasure_mean :
    (∫ y, y ∂ternaryMeasure a f V) = f := by
  rw [ternaryMeasure_integral hp]
  exact ternary_mean ha

theorem ternaryMeasure_variance :
    (∫ y, (y - f) ^ 2 ∂ternaryMeasure a f V) = V := by
  rw [ternaryMeasure_integral hp]
  exact ternary_variance ha

theorem ternaryMeasure_fourthMoment :
    (∫ y, (y - f) ^ 4 ∂ternaryMeasure a f V) =
      a ^ 2 * V + (6 * V - 3 * a ^ 2) * f ^ 2 + 3 * f ^ 4 := by
  rw [ternaryMeasure_integral hp]
  exact ternary_fourth_central_moment ha

end

section
variable (d : ℕ)

theorem unitCube_eq_pi :
    unitCube d = Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1) := by
  ext x
  simp only [unitCube, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_Icc]

theorem cubeVolume_univ : cubeVolume d Set.univ = 1 := by
  rw [cubeVolume, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, unitCube_eq_pi,
    volume_pi, Measure.pi_pi]
  simp

theorem cubeVolume_isProbability : IsProbabilityMeasure (cubeVolume d) :=
  ⟨cubeVolume_univ d⟩

end

section
variable {d : ℕ} (C : ModelConstants d)

theorem multiPartial_zero (γ : Fin d → ℕ) :
    multiPartial (fun _ : Covariate d => (0 : ℝ)) γ = 0 := by
  have hc (i : Fin d) : coordinatePartial i (fun _ : Covariate d => (0 : ℝ)) = 0 := by
    funext x
    simp [coordinatePartial]
  unfold multiPartial
  generalize ((List.finRange d).flatMap (fun i => List.replicate (γ i) i)) = xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
      rw [List.foldl_cons, hc]
      convert ih using 1

theorem holderNorm_zero (U : Set (Covariate d)) (ℓ : ℕ) (α : ℝ) :
    holderNorm U (fun _ : Covariate d => (0 : ℝ)) ℓ α = 0 := by
  simp [holderNorm, multiPartial_zero, derivativeSup, holderSeminorm]

def uniformZeroParameter (d : ℕ) {a V : ℝ} (ha : a ≠ 0)
    (hp : ∀ y, 0 ≤ ternaryMass a 0 V y) : RegressionParameter d := by
  letI := ternaryMeasure_isProbability ha hp
  exact {
    density := fun _ => 1
    regression := fun _ => 0
    variance := V
    errors := Kernel.const _ (ternaryMeasure a 0 V)
    errors_markov := inferInstance }

theorem uniformZeroParameter_admissible
    {a V : ℝ} (ha : 0 < a) (hV : C.varianceLower ≤ V)
    (hVupper : V ≤ C.varianceUpper) (hVa : V < a ^ 2)
    (hfourth : a ^ 2 * V ≤ C.fourthBound) :
    ∃ θ : RegressionParameter d, Admissible C θ ∧ θ.variance = V := by
  have hp : ∀ y, 0 ≤ ternaryMass a 0 V y := by
    apply fun y => (ternary_mass_positive ha (by simpa using hVa)
      (by simpa using C.varianceLower_pos.trans_le hV) y).le
  let θ := uniformZeroParameter d ha.ne' hp
  refine ⟨θ, ?_, rfl⟩
  refine ⟨measurable_const, measurable_const, ?_, ?_, ?_, hV, hVupper, ?_⟩
  · exact Filter.Eventually.of_forall (fun x =>
      ⟨C.densityLower_lt_one.le, C.one_lt_densityUpper.le⟩)
  · simp only [θ, uniformZeroParameter, ENNReal.ofReal_one, lintegral_const, one_mul]
    exact cubeVolume_univ d
  · refine ⟨fun _ => 0, fun _ _ => rfl, contDiffOn_const, ?_⟩
    rw [holderNorm_zero]
    positivity
  · apply Filter.Eventually.of_forall
    intro x
    simp only [θ, uniformZeroParameter, Kernel.const_apply]
    refine ⟨ternaryMeasure_integrable, ternaryMeasure_integrable,
      ternaryMeasure_integrable, ternaryMeasure_mean ha.ne' hp, ?_, ?_⟩
    · simpa using ternaryMeasure_variance ha.ne' hp
    · have he := ternaryMeasure_fourthMoment ha.ne' hp
      grind

/-- The conditional fourth-moment constraint gives the effective variance bound. -/
theorem admissible_variance_sq_le_fourth
    {θ : RegressionParameter d} (hθ : Admissible C θ) :
    θ.variance ^ 2 ≤ C.fourthBound := by
  letI := designLaw_isProbability C θ hθ
  obtain ⟨x, hx⟩ := hθ.2.2.2.2.2.2.2.exists
  obtain ⟨_, _, hi4, _, hi2, hbound⟩ := hx
  have hi4' : Integrable (fun u : ℝ => (u ^ 2) ^ 2) (θ.errors x) := by
    convert hi4 using 1
    funext u
    ring
  have hj := second_moment_sq_le_fourth_moment ((memLp_two_iff_integrable_sq (by fun_prop)).mpr hi4')
  grind

theorem admissible_variance_effective_interval
    {θ : RegressionParameter d} (hθ : Admissible C θ) :
    θ.variance ∈ Icc C.varianceLower (min C.varianceUpper (Real.sqrt C.fourthBound)) := ⟨hθ.2.2.2.2.2.1, le_min hθ.2.2.2.2.2.2.1
    (Real.le_sqrt_of_sq_le (admissible_variance_sq_le_fourth C hθ))⟩

theorem effective_variance_interval_nondegenerate :
    C.varianceLower < min C.varianceUpper (Real.sqrt C.fourthBound) := by
  apply lt_min C.variance_interval
  have he := Real.sq_sqrt ((sq_nonneg _).trans_lt C.fourth_margin).le
  nlinarith [Real.sqrt_nonneg C.fourthBound, C.varianceLower_pos, C.fourth_margin]

end

/-- The admissible submodel used for the parametric lower bound is a genuine
continuous uniform design independent of the ternary response. -/
theorem uniformZeroParameter_observationLaw (d : ℕ) (a V : ℝ) (ha : a ≠ 0)
    (hp : ∀ y, 0 ≤ ternaryMass a 0 V y) :
    observationLaw (uniformZeroParameter d ha hp) =
      (cubeVolume d).prod (ternaryMeasure a 0 V) := by
  letI := cubeVolume_isProbability d
  letI := ternaryMeasure_isProbability ha hp
  unfold observationLaw designLaw uniformZeroParameter
  simp

section
/-! Numeric constants for the interior zero-regression ternary submodel.
All constants are constructed from the strict margins in `ModelConstants`.
No statistical risk or testing conclusion is assumed here. -/

/-- Uniform numerical guards for the one-dimensional ternary variance path. -/
structure ParametricTernaryConstants {d : ℕ} (C : ModelConstants d) where
  a : ℝ
  l : ℝ
  r : ℝ
  cf : ℝ
  Cf : ℝ
  delta : ℝ
  a_pos : 0 < a
  l_pos : 0 < l
  lower_le : C.varianceLower ≤ l
  interval : l < r
  upper_le : r ≤ C.varianceUpper
  variance_lt_square : r < a ^ 2
  fourth_le : a ^ 2 * r ≤ C.fourthBound
  cf_pos : 0 < cf
  Cf_pos : 0 < Cf
  mass_lower : ∀ V ∈ Icc l r, ∀ y : Fin 3, cf ≤ ternaryMass a 0 V y
  derivative_bound : ∀ y : Fin 3, |3 * ternaryVarianceDerivative a y| ≤ Cf
  delta_pos : 0 < delta
  delta_interval : delta ≤ (r - l) / 4
  delta_score : Cf ^ 2 * delta ^ 2 / cf ≤ 1 / 4

/-- The strict model margins imply an interior ternary interval. -/
theorem parametricTernaryConstants_exists {d : ℕ} (C : ModelConstants d) :
    Nonempty (ParametricTernaryConstants C) := by
  let s := Real.sqrt C.fourthBound
  have hC4 := lt_trans (sq_pos_of_pos C.varianceLower_pos) C.fourth_margin
  have hs := Real.sqrt_pos.2 hC4
  have hs2 := Real.sq_sqrt hC4.le
  have hvs : C.varianceLower < s := by nlinarith [C.fourth_margin, C.varianceLower_pos]
  let t := (C.varianceLower + s) / 2
  have hvt : C.varianceLower < t := by grind
  have hts : t < s := by grind
  have ht := lt_trans C.varianceLower_pos hvt
  let hi := min C.varianceUpper t
  have hvhi := lt_min C.variance_interval hvt
  let l := C.varianceLower
  let r := (l + hi) / 2
  have hl := C.varianceLower_pos
  have hlr : l < r := by grind
  have hrhi : r < hi := by grind
  have hrt := lt_of_lt_of_le hrhi (min_le_right _ _)
  have hrU := le_trans hrhi.le (min_le_left _ _)
  have hr := lt_trans hl hlr
  let a := Real.sqrt t
  have ha := Real.sqrt_pos.2 ht
  have ha2 := Real.sq_sqrt ht.le
  have hfourth : a ^ 2 * r ≤ C.fourthBound := by
    rw [ha2]
    nlinarith
  let cf := min (l / (2 * a ^ 2)) (1 - r / a ^ 2)
  have ha2pos := sq_pos_of_pos ha
  have hcf : 0 < cf := by
    bound
  let Cf := 3 / a ^ 2
  have hCf : 0 < Cf := div_pos (by norm_num) ha2pos
  have hderiv : ∀ y : Fin 3, |3 * ternaryVarianceDerivative a y| ≤ Cf := by
    intro y
    have hsmall : 3 / (2 * a ^ 2) ≤ Cf := by
      bound
    fin_cases y
    · change |3 * (1 / (2 * a ^ 2))| ≤ Cf
      grind
    · change |3 * (-1 / a ^ 2)| ≤ Cf
      grind
    · change |3 * (1 / (2 * a ^ 2))| ≤ Cf
      grind
  let delta := min ((r - l) / 4) (Real.sqrt cf / (2 * Cf))
  have hdelta : 0 < delta := lt_min (div_pos (sub_pos.2 hlr) (by norm_num))
    (div_pos (Real.sqrt_pos.2 hcf) (by positivity))
  have hdeltaI : delta ≤ (r - l) / 4 := min_le_left _ _
  have hdeltaS : Cf ^ 2 * delta ^ 2 / cf ≤ 1 / 4 := by
    have hds : delta ≤ Real.sqrt cf / (2 * Cf) := min_le_right _ _
    have hprod := (le_div_iff₀ (by positivity)).1 hds
    have hsqrt := Real.sq_sqrt hcf.le
    have hp : 0 ≤ delta * (2 * Cf) := by positivity
    have hsq : (delta * (2 * Cf)) ^ 2 ≤ cf := by
      nlinarith [Real.sqrt_nonneg cf]
    apply (div_le_iff₀ hcf).2
    nlinarith
  refine ⟨⟨a, l, r, cf, Cf, delta, ha, hl, le_rfl, hlr, hrU,
    ha2 ▸ hrt, hfourth, hcf, hCf, ?_, hderiv, hdelta, hdeltaI, hdeltaS⟩⟩
  intro V hV y
  have hleft : cf ≤ V / (2 * a ^ 2) :=
    le_trans (min_le_left _ _) (div_le_div_of_nonneg_right hV.1 (by positivity))
  have hmid : cf ≤ 1 - V / a ^ 2 := le_trans (min_le_right _ _) (sub_le_sub_left
      (div_le_div_of_nonneg_right hV.2 ha2pos.le) 1)
  fin_cases y <;> simpa [ternaryMass] using (by assumption)

namespace ParametricTernaryConstants

variable {d : ℕ} {C : ModelConstants d} (P : ParametricTernaryConstants C)

variable (n : ℕ) (hn : 1 ≤ n) (V : ℝ) (hV : V ∈ Icc P.l P.r)
include hV

/-- With counting measure normalized to total mass one, the density is three
times the ternary mass.  The same positive lower guard remains valid. -/
theorem density_lower (y : Fin 3) :
    P.cf ≤ 3 * ternaryMass P.a 0 V y := by
  have hmass := P.mass_lower V hV y
  have hcf := P.cf_pos
  linarith

theorem model_variance_bounds :
    C.varianceLower ≤ V ∧ V ≤ C.varianceUpper :=
  ⟨le_trans P.lower_le hV.1, le_trans hV.2 P.upper_le⟩

theorem variance_lt_square_of_mem :
    V < P.a ^ 2 := lt_of_le_of_lt hV.2 P.variance_lt_square

theorem fourth_le_of_mem :
    P.a ^ 2 * V ≤ C.fourthBound :=
  le_trans (mul_le_mul_of_nonneg_left hV.2 (sq_nonneg _)) P.fourth_le

def varianceMinus : ℝ := (P.l + P.r) / 2 - P.delta / Real.sqrt n

def variancePlus : ℝ := (P.l + P.r) / 2 + P.delta / Real.sqrt n

omit hV

theorem perturbation_nonneg : 0 ≤ P.delta / Real.sqrt n := div_nonneg P.delta_pos.le (Real.sqrt_nonneg _)

include hn

theorem perturbation_le :
    P.delta / Real.sqrt n ≤ P.delta := by
  exact div_le_self P.delta_pos.le (Real.one_le_sqrt.2 (by exact_mod_cast hn))

theorem varianceMinus_mem :
    P.varianceMinus n ∈ Icc P.l P.r := by
  have hnonneg := P.perturbation_nonneg n
  have hpert := P.perturbation_le n hn
  have hdelta := P.delta_interval
  have hinterval := P.interval
  constructor <;> dsimp [varianceMinus] <;> linarith

theorem variancePlus_mem :
    P.variancePlus n ∈ Icc P.l P.r := by
  have hnonneg := P.perturbation_nonneg n
  have hpert := P.perturbation_le n hn
  have hdelta := P.delta_interval
  have hinterval := P.interval
  constructor <;> dsimp [variancePlus] <;> linarith

omit hn in
theorem separation :
    P.variancePlus n - P.varianceMinus n = 2 * P.delta / Real.sqrt n := by
  dsimp [varianceMinus, variancePlus]
  ring

theorem separation_pos :
    0 < P.variancePlus n - P.varianceMinus n := by
  rw [P.separation]
  exact div_pos (mul_pos (by norm_num) P.delta_pos)
    (Real.sqrt_pos.2 (by positivity))

theorem score_budget :
    (n : ℝ) * P.Cf ^ 2 * (P.variancePlus n - P.varianceMinus n) ^ 2 /
      (4 * P.cf) ≤ 1 / 4 := by
  have hnp : 0 < (n : ℝ) := by positivity
  rw [P.separation]
  have heq : (n : ℝ) * P.Cf ^ 2 * (2 * P.delta / Real.sqrt n) ^ 2 /
      (4 * P.cf) = P.Cf ^ 2 * P.delta ^ 2 / P.cf := by
    grind
  rw [heq]
  exact P.delta_score

theorem score_budget_reverse :
    (n : ℝ) * P.Cf ^ 2 * (P.varianceMinus n - P.variancePlus n) ^ 2 /
      (4 * P.cf) ≤ 1 / 4 := by
  convert P.score_budget n hn using 1 <;> ring

end ParametricTernaryConstants
end

/-! Exact restriction of the original minimax problem to bounded estimators.
This keeps extended-valued losses for arbitrary estimators and proves that
clipping to the effective variance interval preserves the minimax value.
-/

section
variable {d n : ℕ} (C : ModelConstants d) (T : Estimator d n)

def effectiveVarianceUpper : ℝ :=
  min C.varianceUpper (Real.sqrt C.fourthBound)

def clippedEstimator :
    Estimator d n :=
  ⟨fun z => clip C.varianceLower (effectiveVarianceUpper C) (T.val z),
    (clip_lipschitz _ _).continuous.measurable.comp T.property⟩

theorem clippedEstimator_mem_Icc
    (z : Fin n → Observation d) :
    (clippedEstimator C T).val z ∈ Icc C.varianceLower (effectiveVarianceUpper C) :=
  clip_mem_Icc (effective_variance_interval_nondegenerate C).le

theorem clippedEstimator_worstCaseRisk_le :
    worstCaseRisk C (clippedEstimator C T) ≤ worstCaseRisk C T := by
  apply iSup_le
  intro θ
  have clippedEstimator_risk_le :
      meanSquaredRisk (clippedEstimator C T) θ.val ≤ meanSquaredRisk T θ.val := by
    have hV := admissible_variance_effective_interval C θ.property
    apply lintegral_mono
    intro z
    apply ENNReal.ofReal_le_ofReal
    have h := clip_error_le hV.1 hV.2 (x := T.val z)
    change |clip C.varianceLower (effectiveVarianceUpper C) (T.val z) - θ.val.variance| ≤
      |T.val z - θ.val.variance| at h
    change (clip C.varianceLower (effectiveVarianceUpper C) (T.val z) - θ.val.variance) ^ 2 ≤ _
    nlinarith [sq_abs (clip C.varianceLower (effectiveVarianceUpper C) (T.val z) - θ.val.variance),
      sq_abs (T.val z - θ.val.variance), abs_nonneg (T.val z - θ.val.variance),
      abs_nonneg (clip C.varianceLower (effectiveVarianceUpper C) (T.val z) - θ.val.variance)]
  exact clippedEstimator_risk_le.trans
    (le_iSup (fun θ : {θ // Admissible C θ} => meanSquaredRisk T θ.val) θ)

/-- The bounded estimator class still quantifies all measurable statistics
with values in the effective variance interval. -/
abbrev BoundedEstimator (n : ℕ) :=
  {T : Estimator d n // ∀ z, T.val z ∈ Icc C.varianceLower (effectiveVarianceUpper C)}

theorem minimaxRisk_eq_inf_bounded (n : ℕ) :
    minimaxRisk C n = ⨅ T : BoundedEstimator C n, worstCaseRisk C T.val := by
  apply le_antisymm
  · apply le_iInf
    intro T
    exact minimaxRisk_le_worstCaseRisk C T.val
  · apply le_iInf
    intro T
    exact (iInf_le (fun B : BoundedEstimator C n => worstCaseRisk C B.val)
      ⟨clippedEstimator C T, clippedEstimator_mem_Icc C T⟩).trans
      (clippedEstimator_worstCaseRisk_le C T)

theorem boundedEstimator_risk_le_diameter
    {T : BoundedEstimator C n} {θ : RegressionParameter d} (hθ : Admissible C θ) :
    meanSquaredRisk T.val θ ≤
      ENNReal.ofReal ((effectiveVarianceUpper C - C.varianceLower) ^ 2) := by
  let _ := sampleLaw_isProbability C θ hθ n
  have hV := admissible_variance_effective_interval C hθ
  change θ.variance ∈ Icc C.varianceLower (effectiveVarianceUpper C) at hV
  have hp : ∀ z, (T.val.val z - θ.variance) ^ 2 ≤
      (effectiveVarianceUpper C - C.varianceLower) ^ 2 := by
    intro z
    have habs : |T.val.val z - θ.variance| ≤ effectiveVarianceUpper C - C.varianceLower := by
      grind
    nlinarith [sq_abs (T.val.val z - θ.variance), abs_nonneg (T.val.val z - θ.variance)]
  apply LE.le.trans_eq (lintegral_mono (fun z => ENNReal.ofReal_le_ofReal (hp z)))
  simp

end

section
/-! Two-point testing for the actual ternary-response regression submodel.
This file constructs probability densities and transfers testing to the
original observation space.  No minimax rate is an assumed premise.
-/

open RoughRegime.GeneralTesting RoughRegime.LowerMeasure

def labelBase : Measure (Fin 3) := ENNReal.ofReal (1 / 3 : ℝ) • Measure.count

instance labelBase_isProbability : IsProbabilityMeasure labelBase := by
  constructor
  simp [labelBase, Measure.smul_apply, Measure.count_univ]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

def ternaryDensityLaw {a V : ℝ} (ha : a ≠ 0)
    (hp : ∀ y, 0 ≤ ternaryMass a 0 V y) : DensityLaw labelBase where
  density y := 3 * ternaryMass a 0 V y
  measurable := measurable_of_countable _
  integrable := Integrable.of_finite
  nonneg := Filter.Eventually.of_forall (fun y => mul_nonneg (by norm_num) (hp y))
  integral_one := by
    rw [labelBase, integral_smul_measure, integral_count]
    norm_num only [ENNReal.toReal_ofReal, smul_eq_mul]
    rw [← Finset.mul_sum, ternary_normalized ha]
    norm_num

variable {d n : ℕ} (C : ModelConstants d) (a V : ℝ) (ha : a ≠ 0)
  (hp : ∀ y, 0 ≤ ternaryMass a 0 V y)

theorem ternaryDensityLaw_measure :
    (ternaryDensityLaw ha hp).measure =
      Measure.count.withDensity (fun y => ENNReal.ofReal (ternaryMass a 0 V y)) := by
  unfold DensityLaw.measure ternaryDensityLaw labelBase
  rw [withDensity_smul_measure, ← withDensity_smul]
  · congr 1
    funext y
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    congr 1
    ring
  fun_prop

theorem ternaryDensityLaw_map :
    (ternaryDensityLaw ha hp).measure.map (ternaryValue a) = ternaryMeasure a 0 V := by
  rw [ternaryDensityLaw_measure, count_withDensity,
    Measure.map_sum (measurable_of_countable _).aemeasurable, Measure.sum_fintype]
  apply Finset.sum_congr rfl
  intro y _
  rw [Measure.map_smul _ (measurable_of_countable _).aemeasurable, Measure.map_dirac]

theorem ternary_submodel_admissible
    (ha : 0 < a) (hV : C.varianceLower ≤ V)
    (hVupper : V ≤ C.varianceUpper) (_hVa : V < a ^ 2)
    (hfourth : a ^ 2 * V ≤ C.fourthBound)
    {hp : ∀ y, 0 ≤ ternaryMass a 0 V y} :
    Admissible C (uniformZeroParameter d ha.ne' hp) := by
  let θ := uniformZeroParameter d ha.ne' hp
  change Admissible C θ
  refine ⟨measurable_const, measurable_const, ?_, ?_, ?_, hV, hVupper, ?_⟩
  · exact Filter.Eventually.of_forall (fun x =>
      ⟨C.densityLower_lt_one.le, C.one_lt_densityUpper.le⟩)
  · simp only [θ, uniformZeroParameter, ENNReal.ofReal_one, lintegral_const, one_mul]
    exact cubeVolume_univ d
  · refine ⟨fun _ => 0, fun _ _ => rfl, contDiffOn_const, ?_⟩
    rw [holderNorm_zero]
    positivity
  · apply Filter.Eventually.of_forall
    intro x
    simp only [θ, uniformZeroParameter, Kernel.const_apply]
    refine ⟨ternaryMeasure_integrable, ternaryMeasure_integrable,
      ternaryMeasure_integrable, ternaryMeasure_mean ha.ne' hp, ?_, ?_⟩
    · simpa using ternaryMeasure_variance ha.ne' hp
    · have he := ternaryMeasure_fourthMoment ha.ne' hp
      grind

def encodeResponse :
    (Fin n → Fin 3) × (Fin n → Covariate d) → (Fin n → Observation d) :=
  fun z i => (z.2 i, ternaryValue a (z.1 i))

theorem encodeResponse_measurable :
    Measurable (encodeResponse (d := d) (n := n) a) := by
  apply Measurable.of_eval
  intro i
  exact ((measurable_pi_apply i).comp measurable_snd).prodMk
    ((measurable_of_countable (ternaryValue a)).comp
      ((measurable_pi_apply i).comp measurable_fst))

theorem encodeResponse_measurePreserving :
    MeasurePreserving (encodeResponse (d := d) (n := n) a)
      ((Measure.pi (fun _ : Fin n => (ternaryDensityLaw ha hp).measure)).prod
        (Measure.pi (fun _ : Fin n => cubeVolume d)))
      (sampleLaw (uniformZeroParameter d ha hp) n) := by
  let _ := cubeVolume_isProbability d
  let _ := ternaryMeasure_isProbability ha hp
  let _ : IsProbabilityMeasure (observationLaw (uniformZeroParameter d ha hp)) := by
    rw [uniformZeroParameter_observationLaw]
    infer_instance
  have hsingle : MeasurePreserving (fun z : Fin 3 × Covariate d =>
      (z.2, ternaryValue a z.1))
      (((ternaryDensityLaw ha hp).measure).prod (cubeVolume d))
      (observationLaw (uniformZeroParameter d ha hp)) :=
    ⟨measurable_snd.prodMk ((measurable_of_countable _).comp measurable_fst),
      by
        let _ := cubeVolume_isProbability d
        let _ := ternaryMeasure_isProbability ha hp
        rw [uniformZeroParameter_observationLaw]
        have h := Measure.map_prod_map (ternaryDensityLaw ha hp).measure (cubeVolume d)
          (measurable_of_countable (ternaryValue a)) measurable_id
        rw [ternaryDensityLaw_map, Measure.map_id] at h
        trans ((((ternaryDensityLaw ha hp).measure).prod (cubeVolume d)).map
            (Prod.map (ternaryValue a) id)).map Prod.swap
        · rw [Measure.map_map measurable_swap
            ((measurable_of_countable (ternaryValue a)).prodMap measurable_id)]
          rfl
        trans ((ternaryMeasure a 0 V).prod (cubeVolume d)).map Prod.swap
        · simp [*]
        exact Measure.prod_swap⟩
  have he := (measurePreserving_arrowProdEquivProdArrow (Fin 3) (Covariate d) (Fin n)
    (fun _ => (ternaryDensityLaw ha hp).measure) (fun _ => cubeVolume d)).symm
      (MeasurableEquiv.arrowProdEquivProdArrow (Fin 3) (Covariate d) (Fin n))
  exact (measurePreserving_pi _ _ (fun _ : Fin n => hsingle)).comp he

def ternaryDensitySlope : Fin 3 → ℝ :=
  ![3 / (2 * a ^ 2), -3 / a ^ 2, 3 / (2 * a ^ 2)]

theorem ternary_density_affine (y : Fin 3) :
    3 * ternaryMass a 0 V y = ![0, 3, 0] y + V * ternaryDensitySlope a y := by
  fin_cases y <;> simp [ternaryMass, ternaryDensitySlope, div_eq_mul_inv] <;> ring

/-- Actual two-point testing lower bound for the original regression minimax
problem.  The premises are numerical legality and one-observation mass bounds,
not statistical risk or estimator assumptions. -/
theorem ternary_two_point_minimax_lower {n : ℕ}
    {a V₀ V₁ cf Cf : ℝ} (ha : 0 < a) (hcf : 0 < cf) (hCf : 0 ≤ Cf)
    (hV₀ : C.varianceLower ≤ V₀) (hV₀upper : V₀ ≤ C.varianceUpper)
    (hV₁ : C.varianceLower ≤ V₁) (hV₁upper : V₁ ≤ C.varianceUpper)
    (hVa₀ : V₀ < a ^ 2) (hVa₁ : V₁ < a ^ 2)
    (hfourth₀ : a ^ 2 * V₀ ≤ C.fourthBound)
    (hfourth₁ : a ^ 2 * V₁ ≤ C.fourthBound)
    (hmass₀ : ∀ y, cf ≤ 3 * ternaryMass a 0 V₀ y)
    (hmass₁ : ∀ y, cf ≤ 3 * ternaryMass a 0 V₁ y)
    (hslope : ∀ y, |ternaryDensitySlope a y| ≤ Cf)
    (hsmall : (n : ℝ) * Cf ^ 2 * (V₀ - V₁) ^ 2 / (4 * cf) ≤ 1 / 4) :
    ENNReal.ofReal (|V₁ - V₀| / 4) ≤ minimaxRMS C n := by
  have hp₀ : ∀ y, 0 ≤ ternaryMass a 0 V₀ y := by
    grind
  have hp₁ : ∀ y, 0 ≤ ternaryMass a 0 V₁ y := by
    grind
  let θ₀ := @uniformZeroParameter d a V₀ ha.ne' hp₀
  let θ₁ := @uniformZeroParameter d a V₁ ha.ne' hp₁
  let P₀ := @ternaryDensityLaw a V₀ ha.ne' hp₀
  let P₁ := @ternaryDensityLaw a V₁ ha.ne' hp₁
  let ν := Measure.pi (fun _ : Fin n => cubeVolume d)
  let _ := cubeVolume_isProbability d
  let _ : IsProbabilityMeasure ν := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => cubeVolume d)))
  let L := densityLawWithSeed ν (iidDensityLaw P₀ n)
  let R := densityLawWithSeed ν (iidDensityLaw P₁ n)
  have hH : hellingerSquared L R ≤ 1 / 4 := by
    have hone := affine_hellinger_bound P₀ P₁ ![0, 3, 0] (ternaryDensitySlope a)
      V₀ V₁ cf Cf hcf hCf
      (Filter.Eventually.of_forall (ternary_density_affine a V₀))
      (Filter.Eventually.of_forall (ternary_density_affine a V₁))
      (Filter.Eventually.of_forall (fun y => by rw [← ternary_density_affine]; exact hmass₀ y))
      (Filter.Eventually.of_forall (fun y => by rw [← ternary_density_affine]; exact hmass₁ y))
      (Filter.Eventually.of_forall hslope)
    change hellingerSquared (densityLawWithSeed ν (iidDensityLaw P₀ n))
      (densityLawWithSeed ν (iidDensityLaw P₁ n)) ≤ _
    rw [hellinger_with_seed]
    exact (hellinger_iid_le P₀ P₁ n).trans
      ((mul_le_mul_of_nonneg_left hone (Nat.cast_nonneg n)).trans (by
        grind))
  have hL : L.measure = (Measure.pi (fun _ : Fin n => P₀.measure)).prod ν := by
    dsimp [L]
    rw [densityLawWithSeed_measure, iidDensityLaw_measure]
  have hR : R.measure = (Measure.pi (fun _ : Fin n => P₁.measure)).prod ν := by
    dsimp [R]
    rw [densityLawWithSeed_measure, iidDensityLaw_measure]
  rw [minimaxRMS_eq_inf_sup_eLpNorm]
  apply le_iInf
  intro T
  let g := (T.val ∘ encodeResponse (d := d) (n := n) a)
  have hg := T.property.comp (encodeResponse_measurable a)
  have ht :
      ENNReal.ofReal (|V₁ - V₀| / 4) ≤ eLpNorm (fun x => g x - V₀) 2 L.measure ∨
        ENNReal.ofReal (|V₁ - V₀| / 4) ≤ eLpNorm (fun x => g x - V₁) 2 R.measure := by
    rcases two_point_absolute_large_error L R g hg V₀ V₁ hH with h | h
    · exact Or.inl (tailReal_to_eLpNorm L.measure g hg V₀ |V₁ - V₀| (abs_nonneg _) h)
    · exact Or.inr (tailReal_to_eLpNorm R.measure g hg V₁ |V₁ - V₀| (abs_nonneg _) h)
  rw [hL, hR] at ht
  have he₀ : eLpNorm (fun z => T.val (encodeResponse a z) - V₀) 2
      ((Measure.pi (fun _ : Fin n => P₀.measure)).prod ν) =
      eLpNorm (fun z => T.val z - θ₀.variance) 2 (sampleLaw θ₀ n) := eLpNorm_comp_measurePreserving (T.property.sub measurable_const).aestronglyMeasurable
      (encodeResponse_measurePreserving a V₀ ha.ne' hp₀)
  have he₁ : eLpNorm (fun z => T.val (encodeResponse a z) - V₁) 2
      ((Measure.pi (fun _ : Fin n => P₁.measure)).prod ν) =
      eLpNorm (fun z => T.val z - θ₁.variance) 2 (sampleLaw θ₁ n) := eLpNorm_comp_measurePreserving (T.property.sub measurable_const).aestronglyMeasurable
      (encodeResponse_measurePreserving a V₁ ha.ne' hp₁)
  change _ ≤ eLpNorm (fun z => T.val (encodeResponse a z) - V₀) 2 _ ∨
    _ ≤ eLpNorm (fun z => T.val (encodeResponse a z) - V₁) 2 _ at ht
  rw [he₀, he₁] at ht
  rcases ht with ht | ht
  · exact ht.trans (le_iSup (fun θ : {θ // Admissible C θ} =>
      eLpNorm (fun z => T.val z - θ.val.variance) 2 (sampleLaw θ.val n)) ⟨θ₀, ternary_submodel_admissible C a V₀ ha hV₀ hV₀upper hVa₀ hfourth₀⟩)
  · exact ht.trans (le_iSup (fun θ : {θ // Admissible C θ} =>
      eLpNorm (fun z => T.val z - θ.val.variance) 2 (sampleLaw θ.val n)) ⟨θ₁, ternary_submodel_admissible C a V₁ ha hV₁ hV₁upper hVa₁ hfourth₁⟩)

/-- The original statistical class has a positive root-n minimax RMS lower
bound for every sample size n>=1 and every smoothness/dimension regime.
The constants and the actual iid submodel are constructed, not assumed. -/
theorem parametric_minimax_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (c * (n : ℝ) ^ (-(1 / 2 : ℝ))) ≤ minimaxRMS C n := by
  obtain ⟨P⟩ := parametricTernaryConstants_exists C
  refine ⟨P.delta / 2, div_pos P.delta_pos (by norm_num), ?_⟩
  intro n hn
  have hm := P.varianceMinus_mem n hn
  have hp := P.variancePlus_mem n hn
  have hb₀ := P.model_variance_bounds _ hm
  have hb₁ := P.model_variance_bounds _ hp
  have htest := ternary_two_point_minimax_lower C P.a_pos P.cf_pos P.Cf_pos.le
    hb₀.1 hb₀.2 hb₁.1 hb₁.2
    (P.variance_lt_square_of_mem _ hm) (P.variance_lt_square_of_mem _ hp)
    (P.fourth_le_of_mem _ hm) (P.fourth_le_of_mem _ hp)
    (P.density_lower _ hm) (P.density_lower _ hp)
    (fun y => by rw [(show ternaryDensitySlope P.a y = 3 * ternaryVarianceDerivative P.a y by
        fin_cases y <;> simp [ternaryDensitySlope, ternaryVarianceDerivative] <;> ring)]; exact P.derivative_bound y)
    (P.score_budget_reverse n hn)
  have hscale : |P.variancePlus n - P.varianceMinus n| / 4 =
      (P.delta / 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [abs_of_pos (P.separation_pos n hn), P.separation n, Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow]
    ring
  grind
end

section
/-! Exceptional-state risk control for actual probability mixtures of original
sample laws. Clipping and the exceptional contribution are both derived. -/

set_option backward.isDefEq.respectTransparency false

theorem probability_kernel_integral {Α Ω : Type*} [MeasurableSpace Α] [MeasurableSpace Ω]
    {μ : Measure Α} [IsProbabilityMeasure μ] {K : Kernel Α Ω} [IsMarkovKernel K]
    {f : Ω → ℝ} (hf : Integrable f (K ∘ₘ μ)) :
    (∫ x, f x ∂(K ∘ₘ μ)) = ∫ a, ∫ x, f x ∂K a ∂μ := by
  simpa only [Kernel.const_apply, ← Measure.comp_eq_comp_const_apply] using Kernel.integral_comp (κ := Kernel.const Unit μ) (η := K) (a := ())
      (f := f) (by simp [*])

variable {Α : Type*} [MeasurableSpace Α] {d n : ℕ} {C : ModelConstants d}
  (T : BoundedEstimator C n)

theorem boundedEstimator_worstCaseRisk_finite : worstCaseRisk C T.val < ∞ := by
  have hb : worstCaseRisk C T.val ≤
      ENNReal.ofReal ((effectiveVarianceUpper C - C.varianceLower) ^ 2) :=
    iSup_le (fun θ => boundedEstimator_risk_le_diameter C θ.property)
  exact hb.trans_lt ENNReal.ofReal_lt_top

end

section
/-! The manuscript's score-to-risk comparison for actual mixtures of the
original statistical experiment. The exceptional-state contribution and the
restriction to clipped estimators are consequences, not hypotheses. -/

set_option backward.isDefEq.respectTransparency false

theorem paper_score_to_risk {Α : Type*} [MeasurableSpace Α] {d n : ℕ}
    {C : ModelConstants d} {σ : ℝ → Measure Α}
    {L : ℝ → Kernel Α (Fin n → Observation d)}
    {θ : ℝ → Α → RegressionParameter d} {V : ℝ → ℝ}
    {R : ℝ → (Fin n → Observation d) → ℝ} {δ ε : ℝ} (hδ : 0 ≤ δ)
    (hσ : ∀ t ∈ Icc 0 δ, IsProbabilityMeasure (σ t))
    (hLprob : ∀ t ∈ Icc 0 δ, IsMarkovKernel (L t))
    (hL : ∀ t ∈ Icc 0 δ, ∀ a, L t a = sampleLaw (θ t a) n)
    (hVθ : ∀ t ∈ Icc 0 δ, ∀ a, (θ t a).variance = V t)
    (hV : ∀ t ∈ Icc 0 δ, V t ∈ Icc C.varianceLower (effectiveVarianceUpper C))
    {bad : ℝ → Set Α} (hbad : ∀ t ∈ Icc 0 δ, MeasurableSet (bad t))
    (hlegal : ∀ t ∈ Icc 0 δ, ∀ a ∉ bad t, Admissible C (θ t a))
    (hmass : ∀ t ∈ Icc 0 δ, (σ t).real (bad t) ≤ ε)
    (hR : ∀ᵐ t ∂volume, t ∈ Icc 0 δ → MemLp (R t) 2 (L t ∘ₘ σ t))
    (hcenter : ∀ᵐ t ∂volume, t ∈ Icc 0 δ →
      (∫ x, R t x ∂(L t ∘ₘ σ t)) = 0)
    (hAC : ∀ T : BoundedEstimator C n, AbsolutelyContinuousOnInterval
      (fun t => ∫ x, T.val.val x ∂(L t ∘ₘ σ t)) 0 δ)
    (hderiv : ∀ T : BoundedEstimator C n, ∀ᵐ t ∂volume, t ∈ Icc 0 δ →
      HasDerivAt (fun u => ∫ x, T.val.val x ∂(L u ∘ₘ σ u))
        (∫ x, T.val.val x * R t x ∂(L t ∘ₘ σ t)) t)
    (hscoreInt : IntervalIntegrable
      (fun t => Real.sqrt (∫ x, (R t x) ^ 2 ∂(L t ∘ₘ σ t))) volume 0 δ) :
    ENNReal.ofReal ((V δ - V 0) ^ 2 /
      (2 + ∫ t in (0 : ℝ)..δ, Real.sqrt (∫ x, (R t x) ^ 2 ∂(L t ∘ₘ σ t))) ^ 2
      - (effectiveVarianceUpper C - C.varianceLower) ^ 2 * ε) ≤ minimaxRisk C n := by
  let P (t : ℝ) := L t ∘ₘ σ t
  have hprob (t : ℝ) (ht : t ∈ Icc 0 δ) : IsProbabilityMeasure (P t) := by
    let _ := hσ t ht
    let _ := hLprob t ht
    dsimp only [P]
    infer_instance
  rw [minimaxRisk_eq_inf_bounded]
  apply le_iInf
  intro T
  let risk := worstCaseRisk C T.val
  let D := effectiveVarianceUpper C - C.varianceLower
  let r := Real.sqrt (risk.toReal + D ^ 2 * ε)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrEq : r ^ 2 = risk.toReal + D ^ 2 * ε :=
    Real.sq_sqrt (add_nonneg ENNReal.toReal_nonneg (mul_nonneg (sq_nonneg _)
      ((measureReal_nonneg).trans (hmass 0 ⟨le_rfl, hδ⟩))))
  have hTrisk (t : ℝ) (ht : t ∈ Icc 0 δ) :
      (∫ x, (T.val.val x - V t) ^ 2 ∂P t) ≤ r ^ 2 := by
    let _ := hσ t ht
    let _ := hLprob t ht
    rw [hrEq]
    let σ := σ t
    let L := L t
    let θ := θ t
    have hV := hV t ht
    let D := effectiveVarianceUpper C - C.varianceLower
    let f (x : Fin n → Observation d) := (T.val.val x - (V t)) ^ 2
    have hfmeas : Measurable f := by
      measurability
    have hf0 (x : Fin n → Observation d) : 0 ≤ f x := sq_nonneg _
    have hcap (x : Fin n → Observation d) : f x ≤ D ^ 2 := by
      have ht := T.property x
      have hD : 0 ≤ D := sub_nonneg.mpr (effective_variance_interval_nondegenerate C).le
      simpa only [f, sq_abs] using (sq_le_sq₀ (abs_nonneg _) hD).mpr (by
          grind)
    have hfi (μ : Measure (Fin n → Observation d)) [IsProbabilityMeasure μ] : Integrable f μ := by
      apply (integrable_const (D ^ 2)).mono' hfmeas.aestronglyMeasurable
      exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
        exact hcap x
    let e (a : Α) := ∫ x, f x ∂L a
    have hemeas : Measurable e := hfmeas.stronglyMeasurable.integral_kernel.measurable
    have he0 (a : Α) : 0 ≤ e a := integral_nonneg hf0
    have hecap (a : Α) : e a ≤ D ^ 2 := by
      simpa only [integral_const, probReal_univ, one_smul] using integral_mono (hfi (L a)) (integrable_const (D ^ 2)) hcap
    have hgood (a : Α) (ha : Admissible C (θ a)) : e a ≤ (worstCaseRisk C T.val).toReal := by
      have heq : ENNReal.ofReal (e a) = meanSquaredRisk T.val (θ a) := by
        rw [meanSquaredRisk, ← (hL t ht), (hVθ t ht)]
        exact ofReal_integral_eq_lintegral_ofReal (hfi (L a))
          (Filter.Eventually.of_forall hf0)
      have h := ENNReal.toReal_mono (boundedEstimator_worstCaseRisk_finite T).ne
        (meanSquaredRisk_le_worstCaseRisk C T.val (θ a) ha)
      rwa [← heq, ENNReal.toReal_ofReal (he0 a)] at h
    rw [probability_kernel_integral (hfi (L ∘ₘ σ))]
    refine probability_mixture_exceptional_risk_bound (hbad t ht) ?_ ENNReal.toReal_nonneg
      (Filter.Eventually.of_forall (fun a ha => hgood a ((hlegal t ht) a ha)))
      (Filter.Eventually.of_forall (fun a _ => hecap a)) (hmass t ht)
    apply (integrable_const (D ^ 2)).mono' hemeas.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs, abs_of_nonneg (he0 a)]
      exact hecap a
  have hT (t : ℝ) (ht : t ∈ Icc 0 δ) : MemLp T.val.val 2 (P t) := by
    let _ := hprob t ht
    apply MemLp.of_bound T.val.property.aestronglyMeasurable (effectiveVarianceUpper C)
    apply Filter.Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (C.varianceLower_pos.le.trans (T.property z).1)]
    grind
  have hlower :
      (V δ - V 0) ^ 2 /
        (2 + ∫ t in (0 : ℝ)..δ, Real.sqrt (∫ x, (R t x) ^ 2 ∂P t)) ^ 2
        - D ^ 2 * ε ≤ risk.toReal := by
    simpa only [sq_abs] using
      path_risk_lower_bound (intervalIntegral.integral_nonneg_of_forall hδ (fun t => Real.sqrt_nonneg _)) hr (abs_nonneg (V δ - V 0))
        (probability_absolutelyContinuous_score_path_separation_le hδ hr
          hprob hT hR hcenter (hAC T) (hderiv T) hTrisk hscoreInt) hrEq
  simpa only [P, D, risk, ENNReal.ofReal_toReal
    (boundedEstimator_worstCaseRisk_finite T).ne] using ENNReal.ofReal_le_ofReal hlower
end

end NearlyMinimax
