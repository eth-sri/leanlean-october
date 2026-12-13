module

public import NearlyMinimax.HolderTaylorBridge
public import NearlyMinimax.ObservationMoments
public import NearlyMinimax.PaperGoals

@[expose] public section

noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NearlyMinimax

section
open Matrix MvPolynomial

section
variable {d : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (C : ModelConstants d) (n : ℕ) {θ : RegressionParameter d} (hθ : Admissible C θ) {k : ℕ}
  (hk : 0 < k) {cell : ι → κ} {x : ι → Covariate d} {z : κ → Covariate d}
  (hx : ∀ i, x i ∈ unitCube d)
include hθ hx

/-- The original admissibility norm supplies a genuine cellwise Taylor
approximation, which the actual polynomial design fits exactly. -/
theorem admissible_cell_polynomial_residual_bound
    (hz : ∀ c, z c ∈ unitCube d)
    {h : ℝ} (hh : 0 ≤ h) (hradius : ∀ i r, |x i r - z (cell i) r| ≤ h) :
    projectionEnergy
      ((1 - empiricalDesignProjection (cellPolynomialDesign (ℓ := C.order) cell x)) *ᵥ
        (fun i => θ.regression (x i))) ≤
      Fintype.card ι * (taylorErrorFactor C * C.holderBound * h ^ C.smoothness) ^ 2 := by
  classical
  choose P hP using fun c => show ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ C.order ∧
    ∀ y ∈ unitCube d, (∀ i, |y i - (z c) i| ≤ h) →
      |θ.regression y - MvPolynomial.eval y P| ≤
        taylorErrorFactor C * C.holderBound * h ^ C.smoothness by
    let x := z c
    rcases hθ with ⟨_, _, _, _, ⟨F, hcube, hreg, hNorm⟩, _, _, _⟩
    refine ⟨modelTaylorPolynomial C F x, modelTaylorPolynomial_degree C F x, ?_⟩
    intro y hy hxy
    simpa only [hcube y hy] using
      modelTaylorPolynomial_cell_error C F hreg hNorm x (hz c) hy hh hxy
  apply cell_polynomial_residual_bound cell
    (fun c => (hP c).1)
  · exact mul_nonneg (mul_nonneg (taylorErrorFactor_pos C).le C.holderBound_pos.le)
      (Real.rpow_nonneg hh _)
  simp [*]

omit hθ hx

/-- A genuine Borel higher-order projection estimator on the original
sample space. Features are explicit monomials of observed covariates. -/
def polynomialGridEstimator : Estimator d n :=
  ⟨fun z => projectionEstimator
    (1 - empiricalDesignProjection (cellPolynomialDesign (ℓ := C.order)
      (fun i => regularGridCell hk (z i).1) (fun i => (z i).1)))
    (fun i => (z i).2), by
    apply empirical_residual_estimator_measurable
    · apply cell_polynomial_design_measurable
      · apply measurable_pi_iff.mpr
        intro i
        exact (regular_grid_cell_measurable hk).comp (by fun_prop)
      · fun_prop
    · fun_prop⟩

end

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (C : ModelConstants d)
  {θ : RegressionParameter d} (hθ : Admissible C θ) (k : ℕ) {hk : 0 < k} (hn : 0 < n)
  (hcolumns : (k : ℝ) ^ d * (C.order + 1 : ℕ) ^ d ≤ (n : ℝ) / 2) {x : Fin n → Covariate d}
  (hx : ∀ i, x i ∈ unitCube d) {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ε : Fin n → Ω → ℝ} (hε : ∀ i, MemLp (ε i) 4 μ) (hind : iIndepFun ε μ)
  (hmean : ∀ i, (∫ ω, ε i ω ∂μ) = 0) (hsecond : ∀ i, (∫ ω, ε i ω ^ 2 ∂μ) = θ.variance)
  (hfourth : ∀ i, (∫ ω, ε i ω ^ 4 ∂μ) ≤ C.fourthBound)

/-- The full-smoothness Taylor bias contribution. -/
def polynomialGridBias : ℝ :=
  4 * (taylorErrorFactor C * C.holderBound * (1 / k) ^ C.smoothness) ^ 4

include hθ hn hcolumns hx hε hind hmean hsecond hfourth

/-- The conditional full-smoothness projection MSE is proved from the
original Hölder model, explicit features, and actual independent moments. -/
theorem independent_polynomial_grid_projection_mse_bound :
    (∫ ω, ((polynomialGridEstimator C n hk).val
      (fun i => (x i, θ.regression (x i) + ε i ω)) - θ.variance) ^ 2 ∂μ) ≤
      gridProjectionConstant C / n + polynomialGridBias C k := by
  let B := cellPolynomialDesign (ℓ := C.order) (fun i => regularGridCell hk (x i)) x
  have hP := empirical_design_projection_spec B
  have hA := projection_complement hP.1 hP.2.1
  have hdegree : (n : ℝ) / 2 ≤ (1 - empiricalDesignProjection B).trace := by
    have hdeg :
        (Fintype.card (Fin n) : ℝ) - k ^ d * (C.order + 1 : ℕ) ^ d ≤
          (1 - empiricalDesignProjection (cellPolynomialDesign (ℓ := C.order)
            (fun i => regularGridCell hk (x i)) x)).trace := by
      simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using
        cell_polynomial_residual_degrees (ℓ := C.order) (fun i => regularGridCell hk (x i))
    simp only [Fintype.card_fin] at hdeg
    linarith
  have hbound := independent_projection_half_degrees_mse hA.1 hA.2
    (by simpa using hn) (by simpa using hdegree) C.holderBound
    (taylorErrorFactor C * C.holderBound * (1 / k) ^ C.smoothness)
    (C.varianceLower_pos.le.trans hθ.2.2.2.2.2.1) C.holderBound_pos.le
    (fun i => admissible_regression_value_bound hθ (hx i))
    (by
      apply admissible_cell_polynomial_residual_bound C hθ hx
        (regular_grid_corner_mem_cube hk) (by positivity)
      exact fun i r => regular_grid_cell_radius hk (hx i) r)
    hε hind hmean hsecond hfourth
  apply hbound.trans
  have hdiv := div_le_div_of_nonneg_right (show 4 * max C.fourthBound (2 * θ.variance ^ 2) +
      32 * θ.variance * C.holderBound ^ 2 ≤ gridProjectionConstant C by
      have hV0 := C.varianceLower_pos.le.trans hθ.2.2.2.2.2.1
      have hV := hθ.2.2.2.2.2.2.1
      have hsq := (sq_le_sq₀ hV0 (hV0.trans hV)).mpr hV
      have hm := max_le_max_left C.fourthBound (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 2))
      unfold gridProjectionConstant
      nlinarith)
    (Nat.cast_nonneg n)
  simpa only [Fintype.card_fin, polynomialGridBias] using
    add_le_add hdiv (le_refl (polynomialGridBias C k))

end

variable {d n : ℕ} (C : ModelConstants d) {θ : RegressionParameter d}
  (hθ : Admissible C θ) {k : ℕ} {hk : 0 < k} (hn : 0 < n)
  (hcolumns : (k : ℝ) ^ d * (C.order + 1 : ℕ) ^ d ≤ (n : ℝ) / 2)
include hθ hn hcolumns

/-- The actual iid-sample polynomial-projection risk upper bound in
all smoothness orders. No conditional independence or risk identity is assumed. -/
theorem polynomial_grid_sample_risk_bound :
    meanSquaredRisk (polynomialGridEstimator C n hk) θ ≤
      ENNReal.ofReal (gridProjectionConstant C / n + polynomialGridBias C k) := by
  letI := designLaw_isProbability C θ hθ
  letI : IsProbabilityMeasure (designVectorLaw θ n) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => designLaw θ)))
  rw [meanSquaredRisk_conditioning θ hθ]
  have hconditional : ∀ᵐ x ∂designVectorLaw θ n,
      (∫⁻ u, ENNReal.ofReal
        (((polynomialGridEstimator C n hk).val (samplesFromDesignErrors θ (x, u)) - θ.variance) ^ 2)
        ∂conditionalErrorLaw θ x) ≤
      ENNReal.ofReal (gridProjectionConstant C / n + polynomialGridBias C k) := by
    filter_upwards [admissible_conditional_error_facts θ hθ n] with x hx
    obtain ⟨hcube, hε, hind, hmean, hsecond, hfourth⟩ := hx
    let B := cellPolynomialDesign (ℓ := C.order) (fun i => regularGridCell hk (x i)) x
    let A := 1 - empiricalDesignProjection B
    let f := fun i => θ.regression (x i)
    have hP := empirical_design_projection_spec B
    have hX := projection_estimator_memLp_two (projection_complement hP.1 hP.2.1).1 f
      (fun i => (hε i).mono_exponent (by norm_num))
      (independent_error_product_memLp_two hε)
    change (∫⁻ ω, ENNReal.ofReal
      ((projectionEstimator A (f + fun i => (fun i u => u i) i ω) - θ.variance) ^ 2) ∂(conditionalErrorLaw θ x)) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (by
      simpa only [Real.norm_eq_abs, sq_abs, Pi.sub_apply] using
        (hX.sub (memLp_const θ.variance)).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)) (Filter.Eventually.of_forall (fun ω => sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal
      (independent_polynomial_grid_projection_mse_bound C hθ k hn hcolumns hcube hε hind hmean hsecond hfourth)
  exact (lintegral_mono_ae hconditional).trans_eq (by simp)

omit hθ

/-- Number of rectangular monomial features per grid cell. -/
def polynomialFeatureCount : ℕ := (C.order + 1) ^ d

omit hn hcolumns

theorem polynomialFeatureCount_pos :
    0 < polynomialFeatureCount C := by
  unfold polynomialFeatureCount
  positivity

/-- The actual root-floor grid uses half the sample as its feature budget. -/
def polynomialProjectionGridSize (n : ℕ) : ℕ :=
  ⌊((n : ℝ) / (2 * polynomialFeatureCount C)) ^ ((d : ℝ)⁻¹)⌋₊

theorem polynomial_projection_grid_size_spec
    (hn : 2 * polynomialFeatureCount C ≤ n) :
    0 < polynomialProjectionGridSize C n ∧
    (polynomialProjectionGridSize C n : ℝ) ^ d * (C.order + 1 : ℕ) ^ d ≤ (n : ℝ) / 2 ∧
    ((n : ℝ) / (2 * polynomialFeatureCount C)) ^ ((d : ℝ)⁻¹) ≤
      2 * polynomialProjectionGridSize C n := by
  have hdreal : (0 : ℝ) < d := by exact_mod_cast C.dimension_pos
  have hqreal : (0 : ℝ) < polynomialFeatureCount C := by exact_mod_cast polynomialFeatureCount_pos C
  let r := ((n : ℝ) / (2 * polynomialFeatureCount C)) ^ ((d : ℝ)⁻¹)
  have hb1 : (1 : ℝ) ≤ n / (2 * polynomialFeatureCount C) := by
    apply (le_div_iff₀ (by positivity)).mpr
    simpa only [one_mul] using by exact_mod_cast hn
  have hk : 0 < polynomialProjectionGridSize C n := Nat.floor_pos.mpr
    (Real.one_le_rpow hb1 (inv_nonneg.mpr hdreal.le))
  have hkle : (polynomialProjectionGridSize C n : ℝ) ≤ r := Nat.floor_le (by positivity)
  have hbudget := (pow_le_pow_left₀ (Nat.cast_nonneg _) hkle d).trans_eq
    (Real.rpow_inv_natCast_pow (by positivity) C.dimension_pos.ne')
  have hbudget' := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * polynomialFeatureCount C)).mp hbudget
  have hfeature : ((C.order + 1 : ℕ) : ℝ) ^ d = polynomialFeatureCount C := by
    simp only [polynomialFeatureCount, Nat.cast_pow]
  have hcolumns : (polynomialProjectionGridSize C n : ℝ) ^ d * (C.order + 1 : ℕ) ^ d ≤ (n : ℝ) / 2 := by
    rw [hfeature]
    nlinarith
  have hfloor : r < (polynomialProjectionGridSize C n : ℝ) + 1 := Nat.lt_floor_add_one r
  have hk1 : (1 : ℝ) ≤ polynomialProjectionGridSize C n := by exact_mod_cast hk
  grind

/-- Floor rounding changes inverse cell width by a fixed model factor. -/
theorem polynomial_projection_grid_inverse_width_bound
    (hn : 2 * polynomialFeatureCount C ≤ n) :
    1 / (polynomialProjectionGridSize C n : ℝ) ≤
      (2 * (2 * polynomialFeatureCount C : ℝ) ^ ((d : ℝ)⁻¹)) *
        (n : ℝ) ^ (-((d : ℝ)⁻¹)) := by
  have hqreal : (0 : ℝ) < polynomialFeatureCount C := by exact_mod_cast polynomialFeatureCount_pos C
  have hnreal : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le (by have := polynomialFeatureCount_pos C; omega : 0 < 2 * polynomialFeatureCount C) hn)
  have hspec := polynomial_projection_grid_size_spec C hn
  have hi : 1 / (polynomialProjectionGridSize C n : ℝ) ≤
      2 / (((n : ℝ) / (2 * polynomialFeatureCount C)) ^ ((d : ℝ)⁻¹)) := by
    apply (div_le_div_iff₀ (by exact_mod_cast hspec.1) (Real.rpow_pos_of_pos (by positivity) _)).mpr
    linarith
  apply hi.trans_eq
  rw [Real.div_rpow hnreal.le (by positivity), Real.rpow_neg hnreal.le]
  field_simp

/-- Explicit full-smoothness approximation constant, independent of sample size. -/
def polynomialProjectionApproximationConstant : ℝ :=
  4 * (taylorErrorFactor C * C.holderBound *
    (2 * (2 * polynomialFeatureCount C : ℝ) ^ ((d : ℝ)⁻¹)) ^ C.smoothness) ^ 4

/-- A single finite model constant for all sample sizes, including the
small-sample fallback. -/
def projectionUpperConstant : ℝ :=
  gridProjectionConstant C + polynomialProjectionApproximationConstant C +
    2 * polynomialFeatureCount C * (C.varianceUpper - C.varianceLower) ^ 2

theorem polynomialProjectionApproximationConstant_nonneg :
    0 ≤ polynomialProjectionApproximationConstant C := by
  unfold polynomialProjectionApproximationConstant
  positivity

theorem projectionUpperConstant_nonneg :
    0 ≤ projectionUpperConstant C := by
  have hg := gridProjectionConstant_nonneg C
  have ha := polynomialProjectionApproximationConstant_nonneg C
  unfold projectionUpperConstant
  positivity

/-- Explicit Borel estimator: the polynomial grid when its feature budget
fits, and the admissible lower variance endpoint for smaller samples. -/
def projectionUpperEstimator (n : ℕ) : Estimator d n :=
  if hn : 2 * polynomialFeatureCount C ≤ n then
    polynomialGridEstimator C n
      (polynomial_projection_grid_size_spec C hn).1
  else constantEstimator d n C.varianceLower

include hn

/-- Uniform worst-case risk of the constructed estimator, against the
original iid model, in every smoothness order and every positive sample size. -/
theorem projection_upper_estimator_risk :
    worstCaseRisk C (projectionUpperEstimator C n) ≤
      ENNReal.ofReal (projectionUpperConstant C *
        (1 / (n : ℝ) + (n : ℝ) ^ (-(4 * C.smoothness / d)))) := by
  have hnreal : (0 : ℝ) < n := by positivity
  have hbounds :
      gridProjectionConstant C ≤ projectionUpperConstant C ∧
      polynomialProjectionApproximationConstant C ≤ projectionUpperConstant C ∧
      2 * polynomialFeatureCount C * (C.varianceUpper - C.varianceLower) ^ 2 ≤
        projectionUpperConstant C := by
    have hg := gridProjectionConstant_nonneg C
    have ha := polynomialProjectionApproximationConstant_nonneg C
    have hf : 0 ≤ 2 * (polynomialFeatureCount C : ℝ) * (C.varianceUpper - C.varianceLower) ^ 2 := by positivity
    unfold projectionUpperConstant
    grind
  have hK := projectionUpperConstant_nonneg C
  by_cases hbudget : 2 * polynomialFeatureCount C ≤ n
  · rw [projectionUpperEstimator, dite_eq_left hbudget]
    have hspec := polynomial_projection_grid_size_spec C hbudget
    let k' := polynomialProjectionGridSize C n
    have hk' := hspec.1
    have hbase :
        worstCaseRisk C (polynomialGridEstimator C n hk') ≤
          ENNReal.ofReal (gridProjectionConstant C / n + polynomialGridBias C k') := by
      unfold worstCaseRisk
      exact iSup_le fun θ => polynomial_grid_sample_risk_bound C θ.property hn hspec.2.1
    apply hbase.trans
    apply ENNReal.ofReal_le_ofReal
    have hb :
        polynomialGridBias C (polynomialProjectionGridSize C n) ≤
          polynomialProjectionApproximationConstant C * (n : ℝ) ^ (-(4 * C.smoothness / d)) := by
      have hnreal : (0 : ℝ) < n := by
        exact_mod_cast (lt_of_lt_of_le (by have := polynomialFeatureCount_pos C; omega : 0 < 2 *
          polynomialFeatureCount C) hbudget)
      have hcoef :=
        mul_nonneg (taylorErrorFactor_pos C).le C.holderBound_pos.le
      have hHp := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity : 0 ≤ 1 / (polynomialProjectionGridSize C n : ℝ))
          (polynomial_projection_grid_inverse_width_bound C hbudget) C.smoothness_pos.le) hcoef
      have hpow := pow_le_pow_left₀ (mul_nonneg hcoef (Real.rpow_nonneg (by positivity) _)) hHp 4
      unfold polynomialGridBias polynomialProjectionApproximationConstant
      apply (mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 4)).trans_eq
      rw [Real.mul_rpow (by positivity) (by positivity)]
      have hpower : (((n : ℝ) ^ (-((d : ℝ)⁻¹))) ^ C.smoothness) ^ 4 =
          (n : ℝ) ^ (-(4 * C.smoothness / d)) := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity), ← Real.rpow_mul hnreal.le]
        congr 1
        ring
      grind
    have hG := mul_le_mul_of_nonneg_right hbounds.1 (by positivity : 0 ≤ (n : ℝ)⁻¹)
    have hA := mul_le_mul_of_nonneg_right hbounds.2.1
      (Real.rpow_nonneg hnreal.le (-(4 * C.smoothness / d)))
    grind
  · rw [projectionUpperEstimator, dite_eq_right hbudget]
    unfold worstCaseRisk
    apply iSup_le
    intro θ
    apply (constantEstimator_risk_bound C θ.val θ.property).trans
    apply ENNReal.ofReal_le_ofReal
    have hsmall : (n : ℝ) ≤ 2 * polynomialFeatureCount C := by
      exact_mod_cast (by omega : n ≤ 2 * polynomialFeatureCount C)
    have hrate : 0 ≤ (n : ℝ) ^ (-(4 * C.smoothness / d)) := Real.rpow_nonneg hnreal.le _
    calc
      _ ≤ projectionUpperConstant C / n := by
          apply (le_div_iff₀ hnreal).mpr
          nlinarith
      _ ≤ _ := by rw [div_eq_mul_inv, one_div]; nlinarith

/-- The projection upper bound in the paper's root mean square scale,
with the maximum of parametric and smoothness contributions. -/
theorem minimax_rms_projection_upper :
    minimaxRMS C n ≤ ENNReal.ofReal (Real.sqrt (2 * projectionUpperConstant C) *
      max ((n : ℝ) ^ (-(1 / 2 : ℝ))) ((n : ℝ) ^ (-(2 * C.smoothness / d)))) := by
  have hnreal : (0 : ℝ) < n := by positivity
  have hK := projectionUpperConstant_nonneg C
  let a := (n : ℝ) ^ (-(1 / 2 : ℝ))
  let b := (n : ℝ) ^ (-(2 * C.smoothness / d))
  let m := max a b
  have ha0 : 0 ≤ a := Real.rpow_nonneg hnreal.le _
  have hm0 := ha0.trans (le_max_left a b)
  have ha : a ^ 2 = 1 / (n : ℝ) := by
    dsimp [a]
    rw [← Real.rpow_mul_natCast hnreal.le]
    norm_num
    simp only [Real.rpow_neg_one]
  have hb : b ^ 2 = (n : ℝ) ^ (-(4 * C.smoothness / d)) := by
    dsimp [b]
    rw [← Real.rpow_mul_natCast hnreal.le]
    ring
  have ham := (sq_le_sq₀ ha0 hm0).mpr (le_max_left a b)
  have hbm := (sq_le_sq₀ (Real.rpow_nonneg hnreal.le _) hm0).mpr (le_max_right a b)
  have hreal : projectionUpperConstant C *
      (1 / (n : ℝ) + (n : ℝ) ^ (-(4 * C.smoothness / d))) ≤
      2 * projectionUpperConstant C * m ^ 2 := by
    rw [← ha, ← hb]
    nlinarith
  unfold minimaxRMS
  apply (ENNReal.rpow_le_rpow
    ((show minimaxRisk C n ≤ ENNReal.ofReal (projectionUpperConstant C *
        (1 / (n : ℝ) + (n : ℝ) ^ (-(4 * C.smoothness / d)))) from (minimaxRisk_le_worstCaseRisk C _).trans
          (projection_upper_estimator_risk C hn)).trans (ENNReal.ofReal_le_ofReal hreal)) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ 2 * projectionUpperConstant C * m ^ 2) (by norm_num)]
  congr 1
  rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity : 0 ≤ 2 * projectionUpperConstant C),
    Real.sqrt_sq hm0]

omit hn

/-- Manuscript `thm:parametric`, proved against the original statistical
class by combining the actual projection estimator and constructed
ternary two-point submodel. -/
theorem paper_parametric : ParametricClaim C := by
  intro hs hparametric
  obtain ⟨c, hc, hlower⟩ := parametric_minimax_lower C
  let A := max (Real.sqrt (2 * projectionUpperConstant C)) (max 1 c⁻¹)
  have hA : 0 < A := lt_of_lt_of_le (by norm_num) ((le_max_left 1 c⁻¹).trans (le_max_right _ _))
  have hAcinv : c⁻¹ ≤ A := (le_max_right 1 c⁻¹).trans (le_max_right _ _)
  have hAc : A⁻¹ ≤ c := by
    apply LE.le.trans_eq ((inv_le_inv₀ hA (inv_pos.mpr hc)).mpr hAcinv)
    exact inv_inv c
  refine ⟨A, hA, ?_⟩
  intro n hn
  have hscale := Real.rpow_nonneg (Nat.cast_nonneg n) (-(1 / 2 : ℝ))
  constructor
  · exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAc hscale)).trans (hlower n hn)
  · have minimax_rms_projection_parametric_upper :
        minimaxRMS C n ≤ ENNReal.ofReal (Real.sqrt (2 * projectionUpperConstant C) *
          (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
      have hn : 0 < n := by omega
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hexp : -(2 * C.smoothness / d) ≤ -(1 / 2 : ℝ) := by
        apply neg_le_neg
        apply (le_div_iff₀ (by exact_mod_cast C.dimension_pos)).mpr
        linarith
      simpa only [max_eq_left (Real.rpow_le_rpow_of_exponent_le hn1 hexp)] using minimax_rms_projection_upper C hn
    exact minimax_rms_projection_parametric_upper.trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hscale))

end NearlyMinimax
