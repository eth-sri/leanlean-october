module

public import Mathlib

@[expose] public section

noncomputable section

section
/-!
# Lower-bound ingredients from Section 5

This file proves finite-space probability and algebraic ingredients of the
testing argument. It does not assert the marked Poisson comparison or the
asymptotic reduction proposition, whose infinite-dimensional hypotheses are
not represented by these finite-space definitions.
-/

namespace RoughRegime.Lower

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unnecessarySeqFocus false

theorem sqrt_finite_product {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) :
    Real.sqrt (∏ i, f i) = ∏ i, Real.sqrt (f i) := by
  apply (Real.sqrt_eq_iff_eq_sq (Finset.prod_nonneg fun i _ => hf i)
    (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg (f i))).mpr
  rw [← Finset.prod_pow]
  simp [*]

end
end RoughRegime.Lower
end

section
/-!
# Embedding and application reductions

This file proves the finite score embedding, Lemma 18 (hardness to risk),
the probability-event and Chebyshev steps of Lemma 19, and explicit
algebraic constructions used in Appendices B--D. The asymptotic lower
bound and the pilot's concentration theorem are not asserted here.
-/

open scoped ENNReal Topology
open Filter MeasureTheory

namespace RoughRegime.Applications

theorem eLpNorm_two_eq_squaredIntegral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : Measurable f) :
    eLpNorm f 2 μ = (∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat]
  congr 2
  funext x
  rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]

end RoughRegime.Applications
end

section
/-!
# Testing for actual measures given by densities

Normalized real densities define probability measures. A pointwise square-root
comparison gives a two-point test-error bound on arbitrary measurable spaces.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace RoughRegime.GeneralTesting

/-- A normalized nonnegative integrable density on an arbitrary base measure. -/
structure DensityLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) where
  density : Ω → ℝ
  measurable : Measurable density
  integrable : Integrable density μ
  nonneg : 0 ≤ᵐ[μ] density
  integral_one : (∫ x, density x ∂μ) = 1

namespace DensityLaw

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The actual measure induced by the density. -/
def measure (L : DensityLaw μ) : Measure Ω :=
  μ.withDensity (fun x => ENNReal.ofReal (L.density x))

instance isProbabilityMeasure (L : DensityLaw μ) : IsProbabilityMeasure L.measure where
  measure_univ := by
    rw [measure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal L.integrable L.nonneg, L.integral_one]
    exact ENNReal.ofReal_one

variable (L : DensityLaw μ) (A : Set Ω) (hA : MeasurableSet A)
include hA

theorem measureReal_eq_setIntegral :
    L.measure.real A = ∫ x in A, L.density x ∂μ := by
  rw [measureReal_def, measure, withDensity_apply _ hA]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae L.nonneg)
    L.integrable.integrableOn.aestronglyMeasurable).symm

theorem measureReal_eq_integral_indicator :
    L.measure.real A = ∫ x, A.indicator L.density x ∂μ := by
  rw [integral_indicator hA]
  exact measureReal_eq_setIntegral L A hA

end DensityLaw

/-- Squared Hellinger distance in the convention without a factor of 1/2. -/
def hellingerSquared {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (L R : DensityLaw μ) : ℝ :=
  ∫ x, (Real.sqrt (L.density x) - Real.sqrt (R.density x)) ^ 2 ∂μ

section
variable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
include ha hb

/-- The square-root discrepancy is bounded by the sum of the densities. -/
theorem sqrt_difference_sq_le_add :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ a + b := by
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- A rational Young inequality convenient for two-point testing. -/
theorem square_root_testing_lower :
    3 * (a + b) / 8 - (Real.sqrt a - Real.sqrt b) ^ 2 ≤ min a b := by
  apply le_min
  · nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
      sq_nonneg (8 * Real.sqrt a - 5 * Real.sqrt b), sq_nonneg (Real.sqrt a)]
  · nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
      sq_nonneg (5 * Real.sqrt a - 8 * Real.sqrt b), sq_nonneg (Real.sqrt b)]

end

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) {μ : Measure Ω}
  (L R : DensityLaw μ) (g : Ω → ℝ) (hg : Measurable g) (target δ : ℝ) (hδ : 0 ≤ δ)
  (a b : ℝ) (A : Set Ω) (hA : MeasurableSet A) (hH : hellingerSquared L R ≤ 1 / 4)
include hA

/-- Every measurable test has total error at least 3/4 minus squared Hellinger distance. -/
theorem test_loss_lower :
    3 / 4 - hellingerSquared L R ≤ L.measure.real Aᶜ + R.measure.real A := by
  have hH : Integrable (fun x => (Real.sqrt (L.density x) - Real.sqrt (R.density x)) ^ 2) μ := by
    refine (L.integrable.add R.integrable).mono'
      ((L.measurable.sqrt.sub R.measurable.sqrt).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [L.nonneg, R.nonneg] with x hx hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sqrt_difference_sq_le_add hx hy
  have hL := L.integrable.indicator hA.compl
  have hR := R.integrable.indicator hA
  have hp : (fun x => (3 / 8 : ℝ) * (L.density x + R.density x) -
      (Real.sqrt (L.density x) - Real.sqrt (R.density x)) ^ 2) ≤ᵐ[μ]
      (fun x => Aᶜ.indicator L.density x + A.indicator R.density x) := by
    filter_upwards [L.nonneg, R.nonneg] with x hx hy
    have hl := square_root_testing_lower hx hy
    by_cases h : x ∈ A
    · rw [indicator_of_notMem (show x ∉ Aᶜ from fun hxA => hxA h),
        indicator_of_mem h, zero_add]
      grind
    · rw [indicator_of_mem (show x ∈ Aᶜ from h), indicator_of_notMem h, add_zero]
      grind
  have hi := integral_mono_ae
    (((L.integrable.add R.integrable).const_mul (3 / 8 : ℝ)).sub hH)
    (hL.add hR) hp
  change (∫ x, (3 / 8 : ℝ) * (L.density x + R.density x) -
    (Real.sqrt (L.density x) - Real.sqrt (R.density x)) ^ 2 ∂μ) ≤
    ∫ x, Aᶜ.indicator L.density x + A.indicator R.density x ∂μ at hi
  have hI : Integrable (fun x => (3 / 8 : ℝ) * (L.density x + R.density x)) μ :=
    (L.integrable.add R.integrable).const_mul _
  rw [integral_sub hI hH,
    integral_const_mul, integral_add L.integrable R.integrable,
    L.integral_one, R.integral_one, integral_add hL hR,
    ← L.measureReal_eq_integral_indicator Aᶜ hA.compl,
    ← R.measureReal_eq_integral_indicator A hA] at hi
  norm_num at hi
  unfold hellingerSquared
  linarith

include hH

omit hA
include hg

/-- At least one of two separated target values has absolute-error probability
at least one quarter under every measurable estimator. -/
theorem two_point_absolute_large_error :
    (1 / 4 : ℝ) ≤ L.measure.real {x | |b - a| / 2 ≤ |g x - a|} ∨
      (1 / 4 : ℝ) ≤ R.measure.real {x | |b - a| / 2 ≤ |g x - b|} := by
  let A := {x | |g x - a| < |b - a| / 2}
  have he : Aᶜ = {x | |b - a| / 2 ≤ |g x - a|} := by
    ext x
    simp only [A, mem_compl_iff, mem_ofPred_eq, not_lt]
  have hsubset : A ⊆ {x | |b - a| / 2 ≤ |g x - b|} := by
    intro x hx
    have hx' : |g x - a| < |b - a| / 2 := hx
    have htri : |b - a| ≤ |g x - a| + |g x - b| := by
      simpa [abs_sub_comm, add_comm] using abs_sub_le b (g x) a
    change |b - a| / 2 ≤ |g x - b|
    linarith
  have htest : 1 / 2 ≤ L.measure.real Aᶜ + R.measure.real A := by
    have h := test_loss_lower L R A (measurableSet_lt (hg.sub measurable_const).abs measurable_const)
    linarith
  rw [he] at htest
  have hm := measureReal_mono (μ := R.measure) hsubset
  grind

omit hH
include hδ

/-- A quarter-probability error at radius δ/2 forces L² error at least δ/4.
No finite-moment assumption is needed. -/
theorem tail_to_eLpNorm
    (htail : (1 / 4 : ℝ≥0∞) ≤ ν {x | δ / 2 ≤ |g x - target|}) :
    ENNReal.ofReal (δ / 4) ≤ eLpNorm (fun x => g x - target) 2 ν := by
  let f := fun x => g x - target
  let t := δ / 2
  have ht : 0 ≤ t := by positivity
  have hs :
      ENNReal.ofReal (t ^ 2) * ν {x | t ≤ |f x|} ≤
        ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂ν := by
    have hs : MeasurableSet {x | t ≤ |f x|} := measurableSet_le measurable_const (hg.sub measurable_const).abs
    rw [← lintegral_indicator_const hs]
    apply lintegral_mono
    intro x
    by_cases hx : t ≤ |f x|
    · rw [Set.indicator_of_mem (show x ∈ {x | t ≤ |f x|} from hx)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [sq_abs (f x), sq_nonneg (|f x| - t)]
    simp [*]
  have hm : ENNReal.ofReal ((δ / 4) ^ 2) ≤
      ∫⁻ x, ENNReal.ofReal ((g x - target) ^ 2) ∂ν := by
    calc
      _ = ENNReal.ofReal ((δ / 2) ^ 2) * (1 / 4 : ℝ≥0∞) := by
        calc
          _ = ENNReal.ofReal ((δ / 2) ^ 2 * (1 / 4 : ℝ)) := by congr 1; ring
          _ = _ :=
            ENNReal.ofReal_mul (sq_nonneg _)
          _ = _ := by
            rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
            norm_num
      _ ≤ ENNReal.ofReal ((δ / 2) ^ 2) * ν {x | δ / 2 ≤ |g x - target|} :=
        by gcongr
      _ ≤ _ := hs
  rw [Applications.eLpNorm_two_eq_squaredIntegral (f := fun x => g x - target) (hg.sub measurable_const)]
  have hh := (ENNReal.le_rpow_inv_iff
    (x := ENNReal.ofReal (δ / 4))
    (y := ∫⁻ x, ENNReal.ofReal ((g x - target) ^ 2) ∂ν)
    (by norm_num : (0 : ℝ) < 2)).2
  have hh' : ENNReal.ofReal (δ / 4) ^ (2 : ℝ) ≤
      ∫⁻ x, ENNReal.ofReal ((g x - target) ^ 2) ∂ν := by
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity : 0 ≤ δ / 4) 2]
    exact hm
  grind

/-- The same L² conclusion using ordinary real event probabilities. -/
theorem tailReal_to_eLpNorm
    (htail : (1 / 4 : ℝ) ≤ ν.real {x | δ / 2 ≤ |g x - target|}) :
    ENNReal.ofReal (δ / 4) ≤ eLpNorm (fun x => g x - target) 2 ν := by
  apply tail_to_eLpNorm ν g hg target δ hδ
  simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4),
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_of_le_toReal htail

omit hδ
include hH

end RoughRegime.GeneralTesting
end

section
/-!
# The statistical model and main theorem statement

This module provides a model encoding on actual probability measures, with
Lebesgue random design, conditional expectations, coordinate derivatives,
and measurable randomized estimators. `PerModelUpperClaim`, `UniformUpperClaim`,
and `MainLowerClaim` record statements. `ModelUpper.lean` proves the uniform
upper bound with actual estimators. `ModelLower.lean` proves both lower
regimes from the original nondegeneracy condition, including the probability bound.

Coordinate derivatives are encoded by ordered lists of coordinate directions.
`MultiIndexHolder.lean` proves its exact equivalence to the paper's maximum
over classical multi-indices on the closed cube, using derivative symmetry
and boundary uniqueness. `KernelSeedBridge.lean` proves the representation of every real-output
randomized estimator by a uniform random seed, with equality of minimax risks.
`RiskBridge.lean` proves
the exact RMSE/squared-integral equivalence for the encoded experiment.
-/

open MeasureTheory
open scoped ENNReal

namespace RoughRegime.Model

section
variable (d : ℕ)

abbrev Covariate := EuclideanSpace ℝ (Fin d)

def cube : Set (Covariate d) := {x | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1}

end

variable {d : ℕ} (f : Covariate d → ℝ) (t : ℝ)

def holderOrder : ℕ := Nat.ceil t - 1

def holderExponent : ℝ := t - holderOrder t

def coordinateDerivative {q : ℕ}
    (σ : Fin q → Fin d) (x : Covariate d) : ℝ :=
  iteratedFDerivWithin ℝ q f (cube d) x (fun j ↦ EuclideanSpace.single (σ j) 1)

def derivativeSup (k : ℕ) : ℝ≥0∞ :=
  ⨆ (q : ℕ) (_ : q ≤ k) (σ : Fin q → Fin d) (x : Covariate d) (_ : x ∈ cube d),
    ENNReal.ofReal |coordinateDerivative f σ x|

def holderSeminorm : ℝ≥0∞ :=
  ⨆ (σ : Fin (holderOrder t) → Fin d) (x : Covariate d) (_ : x ∈ cube d)
    (y : Covariate d) (_ : y ∈ cube d) (_ : x ≠ y),
    ENNReal.ofReal (|coordinateDerivative f σ x -
      coordinateDerivative f σ y| / ‖x - y‖ ^ holderExponent t)

def holderNorm : ℝ≥0∞ := by
  classical
  exact if 0 < t ∧ ContDiffOn ℝ (holderOrder t) f (cube d) then
    derivativeSup f (holderOrder t) + holderSeminorm f t else ∞

def holderBall (H : ℝ) : Set (Covariate d → ℝ) :=
  {f | holderNorm f t ≤ ENNReal.ofReal H}

end RoughRegime.Model
end

section
/-! General probability-density ingredients for the one-dimensional lower bound. -/

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace RoughRegime.LowerMeasure

set_option backward.isDefEq.respectTransparency false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem integrable_sqrt_product {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hf₀ : 0 ≤ᵐ[μ] f) (hg₀ : 0 ≤ᵐ[μ] g) :
    Integrable (fun x => Real.sqrt (f x) * Real.sqrt (g x)) μ := by
  apply ((hf.add hg).div_const 2).mono'
  · fun_prop
  · filter_upwards [hf₀, hg₀] with x hfx hgx
    change 0 ≤ f x at hfx
    change 0 ≤ g x at hgx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    change Real.sqrt (f x) * Real.sqrt (g x) ≤ (f x + g x) / 2
    nlinarith [Real.sq_sqrt hfx, Real.sq_sqrt hgx,
      sq_nonneg (Real.sqrt (f x) - Real.sqrt (g x))]

section
variable (L R : GeneralTesting.DensityLaw μ)

def densityAffinity : ℝ :=
  ∫ x, Real.sqrt (L.density x) * Real.sqrt (R.density x) ∂μ

theorem densityAffinity_integrable :
    Integrable (fun x => Real.sqrt (L.density x) * Real.sqrt (R.density x)) μ :=
  integrable_sqrt_product L.integrable R.integrable L.nonneg R.nonneg

theorem hellinger_integral_eq :
    GeneralTesting.hellingerSquared L R = 2 - 2 * densityAffinity L R := by
  have he : (fun x => (Real.sqrt (L.density x) - Real.sqrt (R.density x)) ^ 2) =ᵐ[μ]
      fun x => L.density x + R.density x -
        2 * (Real.sqrt (L.density x) * Real.sqrt (R.density x)) := by
    filter_upwards [L.nonneg, R.nonneg] with x hx hy
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]
  unfold GeneralTesting.hellingerSquared
  rw [integral_congr_ae he]
  change (∫ x, (L.density + R.density) x -
    (fun x => 2 * (Real.sqrt (L.density x) * Real.sqrt (R.density x))) x ∂μ) = _
  rw [integral_sub (L.integrable.add R.integrable) ((densityAffinity_integrable L R).const_mul 2)]
  change (∫ x, L.density x + R.density x ∂μ) -
    (∫ x, 2 * (Real.sqrt (L.density x) * Real.sqrt (R.density x)) ∂μ) = _
  rw [integral_add L.integrable R.integrable, integral_const_mul, L.integral_one, R.integral_one]
  unfold densityAffinity
  ring

end

def iidDensityLaw [SigmaFinite μ] (L : GeneralTesting.DensityLaw μ) (n : ℕ) :
    GeneralTesting.DensityLaw (Measure.pi (fun _ : Fin n => μ)) where
  density xs := ∏ i, L.density (xs i)
  measurable := by
    apply Finset.measurable_prod
    intro i _
    exact L.measurable.comp (measurable_pi_apply i)
  integrable := Integrable.fintype_prod fun _ => L.integrable
  nonneg := by
    have h : ∀ᵐ xs : Fin n → Ω ∂Measure.pi (fun _ : Fin n => μ),
        ∀ i, 0 ≤ L.density (xs i) := by
      filter_upwards [ae_le_pi (fun _ : Fin n => L.nonneg)] with xs hx
      exact hx
    filter_upwards [h] with xs hx
    exact Finset.prod_nonneg fun i _ => hx i
  integral_one := by
    rw [integral_fin_nat_prod_eq_prod]
    simp [L.integral_one]

section
variable [SigmaFinite μ] (L R : GeneralTesting.DensityLaw μ) (n : ℕ)

/-- The density-product construction is exactly the iid product of the actual
probability laws, not merely an integral representation. -/
theorem iidDensityLaw_measure :
    (iidDensityLaw L n).measure = Measure.pi (fun _ : Fin n => L.measure) := by
  apply (Measure.pi_eq (μ := fun _ : Fin n => L.measure) ?_).symm
  intro s hs
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by
      rw [← Measure.pi_pi]
      exact measure_ne_top _ _)).mp
  rw [ENNReal.toReal_prod]
  change (iidDensityLaw L n).measure.real (Set.univ.pi s) = ∏ i, L.measure.real (s i)
  rw [(iidDensityLaw L n).measureReal_eq_setIntegral _ (MeasurableSet.univ_pi hs)]
  simp_rw [L.measureReal_eq_setIntegral _ (hs _)]
  rw [Measure.restrict_pi_pi]
  change (∫ xs : Fin n → Ω, ∏ i, L.density (xs i) ∂Measure.pi (fun i => μ.restrict (s i))) = _
  rw [integral_fin_nat_prod_eq_prod]

theorem densityAffinity_iid :
    densityAffinity (iidDensityLaw L n) (iidDensityLaw R n) = densityAffinity L R ^ n := by
  have he : (fun xs : Fin n → Ω =>
      Real.sqrt ((iidDensityLaw L n).density xs) * Real.sqrt ((iidDensityLaw R n).density xs)) =ᵐ[
        Measure.pi (fun _ : Fin n => μ)]
      fun xs => ∏ i, Real.sqrt (L.density (xs i)) * Real.sqrt (R.density (xs i)) := by
    filter_upwards [by
      filter_upwards [ae_le_pi (fun _ : Fin n => L.nonneg)] with xs hx
      exact hx, by
      filter_upwards [ae_le_pi (fun _ : Fin n => R.nonneg)] with xs hx
      exact hx] with xs hpx hqx
    change Real.sqrt (∏ i, L.density (xs i)) * Real.sqrt (∏ i, R.density (xs i)) = _
    rw [Lower.sqrt_finite_product hpx, Lower.sqrt_finite_product hqx,
      Finset.prod_mul_distrib]
  unfold densityAffinity
  rw [integral_congr_ae he, integral_fin_nat_prod_eq_prod (fun _ : Fin n =>
    fun x : Ω => Real.sqrt (L.density x) * Real.sqrt (R.density x))]
  simp

theorem hellinger_iid_le :
    GeneralTesting.hellingerSquared (iidDensityLaw L n) (iidDensityLaw R n) ≤
      n * GeneralTesting.hellingerSquared L R := by
  rw [hellinger_integral_eq, densityAffinity_iid, hellinger_integral_eq]
  have h := one_add_mul_sub_le_pow (by
    have densityAffinity_nonneg :
        0 ≤ densityAffinity L R :=
      integral_nonneg fun _ =>
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith [densityAffinity_nonneg] :
    -1 ≤ densityAffinity L R) n
  nlinarith

end

/-- Quadratic Hellinger bound for an affine density path on an arbitrary
measurable observation space, with all density inequalities almost everywhere. -/
theorem affine_hellinger_bound [IsProbabilityMeasure μ]
    (L R : GeneralTesting.DensityLaw μ) (f₀ f₁ : Ω → ℝ)
    (t s cf Cf : ℝ) (hcf : 0 < cf) (hCf : 0 ≤ Cf)
    (hL : L.density =ᵐ[μ] fun x => f₀ x + t * f₁ x)
    (hR : R.density =ᵐ[μ] fun x => f₀ x + s * f₁ x)
    (ht : ∀ᵐ x ∂μ, cf ≤ f₀ x + t * f₁ x)
    (hs : ∀ᵐ x ∂μ, cf ≤ f₀ x + s * f₁ x)
    (hf₁ : ∀ᵐ x ∂μ, |f₁ x| ≤ Cf) :
    GeneralTesting.hellingerSquared L R ≤ Cf ^ 2 * (t - s) ^ 2 / (4 * cf) := by
  have hx : ∀ᵐ x ∂μ, (Real.sqrt (L.density x) - Real.sqrt (R.density x)) ^ 2 ≤
      Cf ^ 2 * (t - s) ^ 2 / (4 * cf) := by
    filter_upwards [hL, hR, ht, hs, hf₁] with x hxL hxR hxt hxs hxf
    rw [hxL, hxR]
    let f := (f₀ x) + (t * (f₁ x))
    let g := (f₀ x) + (s * (f₁ x))
    have h : (Real.sqrt f - Real.sqrt g) ^ 2 ≤ (f - g) ^ 2 / (4 * cf) := by
      have hsfc := Real.sqrt_le_sqrt hxt
      have hsgc := Real.sqrt_le_sqrt hxs
      have hsc := Real.sqrt_nonneg cf
      have hsf := Real.sqrt_nonneg f
      have hsg := Real.sqrt_nonneg g
      have hscc := Real.sq_sqrt (le_of_lt hcf)
      have hsff := Real.sq_sqrt (le_trans (le_of_lt hcf) hxt)
      have hsgg := Real.sq_sqrt (le_trans (le_of_lt hcf) hxs)
      have hden : 4 * cf ≤ (Real.sqrt f + Real.sqrt g) ^ 2 := by nlinarith
      apply (le_div_iff₀ (by positivity : 0 < 4 * cf)).mpr
      nlinarith
    have hid : (f₀ x + t * f₁ x - (f₀ x + s * f₁ x)) ^ 2 =
        f₁ x ^ 2 * (t - s) ^ 2 := by ring
    rw [hid] at h
    refine le_trans h (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (by positivity))
    nlinarith [sq_abs (f₁ x), abs_nonneg (f₁ x), hxf]
  have hi := integral_mono_ae (by
      apply ((L.integrable.add R.integrable).sub ((densityAffinity_integrable L R).const_mul 2)).congr
      filter_upwards [L.nonneg, R.nonneg] with x hx hy
      change 0 ≤ L.density x at hx
      change 0 ≤ R.density x at hy
      change L.density x + R.density x - 2 * (Real.sqrt (L.density x) * Real.sqrt (R.density x)) = _
      grind)
    (integrable_const (Cf ^ 2 * (t - s) ^ 2 / (4 * cf))) hx
  simpa [GeneralTesting.hellingerSquared] using hi

def densityLawWithSeed {S : Type*} [MeasurableSpace S] (ν : Measure S)
    [SigmaFinite μ] [IsProbabilityMeasure ν] (L : GeneralTesting.DensityLaw μ) :
    GeneralTesting.DensityLaw (μ.prod ν) where
  density x := L.density x.1
  measurable := L.measurable.comp measurable_fst
  integrable := by
    simpa using L.integrable.mul_prod (integrable_const (1 : ℝ) : Integrable (fun _ : S => (1 : ℝ)) ν)
  nonneg := by
    filter_upwards [quasiMeasurePreserving_fst.tendsto_ae.eventually L.nonneg] with x hx
    exact hx
  integral_one := by
    rw [integral_fun_fst]
    simp [L.integral_one]

variable {S : Type*} [MeasurableSpace S] (ν : Measure S) [SigmaFinite μ]
  [IsProbabilityMeasure ν] (L : GeneralTesting.DensityLaw μ)

theorem densityLawWithSeed_measure :
    (densityLawWithSeed ν L).measure = L.measure.prod ν := by
  unfold densityLawWithSeed GeneralTesting.DensityLaw.measure
  exact (prod_withDensity_left (ENNReal.measurable_ofReal.comp L.measurable)).symm

theorem hellinger_with_seed (R : GeneralTesting.DensityLaw μ) :
    GeneralTesting.hellingerSquared (densityLawWithSeed ν L) (densityLawWithSeed ν R) =
      GeneralTesting.hellingerSquared L R := by
  change (∫ x : Ω × S, (Real.sqrt (L.density x.1) - Real.sqrt (R.density x.1)) ^ 2 ∂μ.prod ν) =
    ∫ x, (Real.sqrt (L.density x) - Real.sqrt (R.density x)) ^ 2 ∂μ
  rw [integral_fun_fst (fun x => (Real.sqrt (L.density x) - Real.sqrt (R.density x)) ^ 2)]
  simp

end RoughRegime.LowerMeasure
end
