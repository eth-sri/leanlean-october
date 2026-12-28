module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part07
public import NearlyMinimax.Part13
public import NearlyMinimax.Part14
public import NearlyMinimax.Part21
public import NearlyMinimax.Part25
public import NearlyMinimax.Part27
public import NearlyMinimax.Part28
public import NearlyMinimax.Part29
public import NearlyMinimax.Part32
public import NearlyMinimax.Part36

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax
section
open Matrix MvPolynomial
/-- The original admissibility norm supplies a genuine cellwise Taylor
approximation, which the actual polynomial design fits exactly. -/
theorem admissible_cell_polynomial_residual_bound
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (C θ) (hθ : Admissible C θ)
    (cell) (x : ι → Covariate d) (z : κ → Covariate d)
    (hx : ∀ i, x i ∈ unitCube d) (hz : ∀ c, z c ∈ unitCube d)
    (h) (hh : 0 ≤ h) (hradius : ∀ i r, |x i r - z (cell i) r| ≤ h) :
    projectionEnergy
      ((1 - empiricalDesignProjection (cellPolynomialDesign (ℓ := C.order) cell x)) *ᵥ
        fun i => θ.regression (x i)) ≤
      Fintype.card ι * (taylorErrorFactor C * C.holderBound * h ^ C.smoothness) ^ 2 := by
  classical
  choose P hP using fun c => (by
    rcases hθ with ⟨_, _, _, _, ⟨F, hcube, hreg, hNorm⟩, _, _, _⟩
    refine ⟨modelTaylorPolynomial C F (z c), modelTaylorPolynomial_degree C F (z c), ?_⟩
    grind [modelTaylorPolynomial_cell_error] : ∃ P, P.totalDegree ≤ C.order ∧
    ∀ y ∈ unitCube d, (∀ i, |y i - (z c) i| ≤ h) →
      |θ.regression y - MvPolynomial.eval y P| ≤
        taylorErrorFactor C * C.holderBound * h ^ C.smoothness)
  apply cell_polynomial_residual_bound cell x _ P
    (by grind) _
  · exact mul_nonneg (mul_nonneg (taylorErrorFactor_pos C).le C.holderBound_pos.le)
      (by positivity)
  grind

/-- A genuine Borel higher-order projection estimator on the original
sample space. Features are explicit monomials of observed covariates. -/
def polynomialGridEstimator (C : ModelConstants d) (n k)
    (hk : 0 < k) : Estimator d n :=
  ⟨fun z => projectionEstimator
    (1 - empiricalDesignProjection (cellPolynomialDesign (ℓ := C.order)
      (fun i => regularGridCell k hk (z i).1) fun i => (z i).1))
    fun i => (z i).2, by
    apply empirical_residual_estimator_measurable
    · apply cell_polynomial_design_measurable
      · apply measurable_pi_iff.mpr
        intro i
        exact (regular_grid_cell_measurable k hk).comp (by fun_prop)
      fun_prop
    fun_prop⟩

/-- The full-smoothness Taylor bias contribution. -/
def polynomialGridBias (C : ModelConstants d) (k : ℕ) :=
  4 * (taylorErrorFactor C * C.holderBound * (1 / k) ^ C.smoothness) ^ 4

end

/-- The actual iid-sample polynomial-projection risk upper bound in
all smoothness orders. No conditional independence or risk identity is assumed. -/
theorem polynomial_grid_sample_risk_bound {d n : ℕ} (C)
    (θ : RegressionParameter d) (hθ : Admissible C θ)
    (k : ℕ) (hk) (hn : 0 < n)
    (hcolumns : k ^ d * (C.order + 1 : ℕ) ^ d ≤ (n : ℝ) / 2) :
    meanSquaredRisk (polynomialGridEstimator C n k hk) θ ≤
      ENNReal.ofReal (gridProjectionConstant C / n + polynomialGridBias C k) := by
  letI := designLaw_isProbability C θ hθ
  letI : IsProbabilityMeasure (designVectorLaw θ n) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => designLaw θ)))
  rw [meanSquaredRisk_conditioning C _ θ hθ]
  exact (lintegral_mono_ae (by
    filter_upwards [admissible_conditional_error_facts C θ hθ n] with x hx
    have polynomial_grid_conditional_lintegral_bound (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] (ε) (hε : ∀ i, MemLp (ε i) 4 μ) (hind : iIndepFun ε μ) (hmean : ∀ i, ∫ ω, ε i ω ∂μ = 0) (hsecond : ∀ i, ∫ ω, ε i ω ^ 2 ∂μ = θ.variance) (hfourth : ∀ i, ∫ ω, ε i ω ^ 4 ∂μ ≤ C.fourthBound) : ∫⁻ ω, ENNReal.ofReal (((polynomialGridEstimator C n k hk).val
      (fun i => (x i, θ.regression (x i) + ε i ω)) - θ.variance) ^ 2) ∂μ ≤
      ENNReal.ofReal (gridProjectionConstant C / n + polynomialGridBias C k) := by
      let B := cellPolynomialDesign (ℓ := C.order) (fun i => regularGridCell k hk (x i)) x
      let A := 1 - empiricalDesignProjection B
      let f := fun i => θ.regression (x i)
      have hP := empirical_design_projection_spec B
      have hX := projection_estimator_memLp_two μ A (projection_complement _ hP.1 hP.2.1).1 f _
        (fun i => (hε i).mono_exponent (by norm_num))
        (independent_error_product_memLp_two μ ε hε)
      change ∫⁻ ω, ENNReal.ofReal
        ((projectionEstimator A (f + fun i => ε i ω) - θ.variance) ^ 2) ∂μ ≤ _
      rw [← ofReal_integral_eq_lintegral_ofReal (by
        simpa using
          (hX.sub (memLp_const θ.variance)).integrable_norm_pow (by simp)) (Filter.Eventually.of_forall fun ω => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal ((by
        let B := cellPolynomialDesign (ℓ := C.order) (fun i => regularGridCell k hk (x i)) x
        have hP := empirical_design_projection_spec B
        have hA := projection_complement _ hP.1 hP.2.1
        have hdegree : n / 2 ≤ (1 - empiricalDesignProjection B).trace := by
          have hdeg : Fintype.card (Fin n) - k ^ d * (C.order + 1 : ℕ) ^ d ≤
            (1 - empiricalDesignProjection (cellPolynomialDesign (ℓ := C.order)
              (fun i => regularGridCell k hk (x i)) x)).trace := by
            simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using
              cell_polynomial_residual_degrees (fun i => regularGridCell k hk _) x
          simp only [Fintype.card_fin] at hdeg
          linarith
        apply (independent_projection_half_degrees_mse μ _ hA.1 hA.2
          (by simp_all) (by simp_all) (fun i => θ.regression (x i)) ε
          θ.variance C.fourthBound C.holderBound
          (taylorErrorFactor C * C.holderBound * (1 / k) ^ C.smoothness)
          (C.varianceLower_pos.le.trans hθ.2.2.2.2.2.1) C.holderBound_pos.le
          (fun i => admissible_regression_value_bound C θ hθ (x i) (hx.1 i))
          ((admissible_cell_polynomial_residual_bound C θ hθ
      _ x _ hx.1
      (regular_grid_corner_mem_cube k hk) _ (by positivity) fun i r => regular_grid_cell_radius k hk _ (hx.1 i) r))
          hε hind hmean hsecond hfourth).trans
        have hdiv := div_le_div_of_nonneg_right ((by
          have hV0 := C.varianceLower_pos.le.trans hθ.2.2.2.2.2.1
          have hV := hθ.2.2.2.2.2.2.1
          have hVupper0 := hV0.trans hV
          have hm := max_le_max_left C.fourthBound (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hV0 hVupper0).mpr hV) (by norm_num : (0 : ℝ) ≤ 2))
          unfold gridProjectionConstant
          nlinarith : 4 * max C.fourthBound (2 * θ.variance ^ 2) +
          32 * θ.variance * C.holderBound ^ 2 ≤ gridProjectionConstant C))
          (Nat.cast_nonneg n)
        simpa [polynomialGridBias] using
          by linarith))
    exact polynomial_grid_conditional_lintegral_bound
        (conditionalErrorLaw θ x) _ hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2)).trans_eq (by simp)

/-- Number of rectangular monomial features per grid cell. -/
def polynomialFeatureCount (C : ModelConstants d) := (C.order + 1) ^ d

theorem polynomialFeatureCount_pos (C : ModelConstants d) :
    0 < polynomialFeatureCount C := by
  unfold polynomialFeatureCount
  positivity

/-- The actual root-floor grid uses half the sample as its feature budget. -/
def polynomialProjectionGridSize (C : ModelConstants d) (n : ℕ) :=
  ⌊((n : ℝ) / (2 * polynomialFeatureCount C)) ^ (d : ℝ)⁻¹⌋₊

theorem polynomial_projection_grid_size_spec (C : ModelConstants d)
    (hn : 2 * polynomialFeatureCount C ≤ n) :
    0 < polynomialProjectionGridSize C n ∧
    polynomialProjectionGridSize C n ^ d * (C.order + 1 : ℕ) ^ d ≤ (n : ℝ) / 2 ∧
    ((n : ℝ) / (2 * polynomialFeatureCount C)) ^ (d : ℝ)⁻¹ ≤
      2 * polynomialProjectionGridSize C n := by
  have hdreal : (0 : ℝ) < d := by exact_mod_cast C.dimension_pos
  have hqreal : (0 : ℝ) < polynomialFeatureCount C := by exact_mod_cast polynomialFeatureCount_pos C
  have hnreal : 2 * (polynomialFeatureCount C : ℝ) ≤ n := by exact_mod_cast hn
  let r := ((n : ℝ) / (2 * polynomialFeatureCount C)) ^ (d : ℝ)⁻¹
  have hb1 : (1 : ℝ) ≤ n / (2 * polynomialFeatureCount C) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have hk : 0 < polynomialProjectionGridSize C n := Nat.floor_pos.mpr (Real.one_le_rpow hb1 (inv_nonneg.mpr hdreal.le))
  have hkle : polynomialProjectionGridSize C n ≤ r := Nat.floor_le (by positivity)
  have hroot : r ^ d = n / (2 * polynomialFeatureCount C) :=
    Real.rpow_inv_natCast_pow (by positivity) C.dimension_pos.ne'
  have hbudget' := (le_div_iff₀ (by positivity)).mp ((pow_le_pow_left₀ (Nat.cast_nonneg _) hkle d).trans_eq hroot)
  have hfeature : ((C.order + 1 : ℕ) : ℝ) ^ d = polynomialFeatureCount C := by
    simp [polynomialFeatureCount]
  have hcolumns : polynomialProjectionGridSize C n ^ d * (C.order + 1 : ℕ) ^ d ≤ (n : ℝ) / 2 := by
    nlinarith
  have hfloor : r < polynomialProjectionGridSize C n + 1 := Nat.lt_floor_add_one r
  have hk1 : (1 : ℝ) ≤ polynomialProjectionGridSize C n := by exact_mod_cast hk
  grind

/-- Explicit full-smoothness approximation constant, independent of sample size. -/
def polynomialProjectionApproximationConstant (C : ModelConstants d) :=
  4 * (taylorErrorFactor C * C.holderBound *
    (2 * (2 * polynomialFeatureCount C) ^ (d : ℝ)⁻¹) ^ C.smoothness) ^ 4

/-- A single finite model constant for all sample sizes, including the
small-sample fallback. -/
def projectionUpperConstant (C : ModelConstants d) :=
  gridProjectionConstant C + polynomialProjectionApproximationConstant C +
    2 * polynomialFeatureCount C * (C.varianceUpper - C.varianceLower) ^ 2

theorem polynomialProjectionApproximationConstant_nonneg (C : ModelConstants d) :
    0 ≤ polynomialProjectionApproximationConstant C := by
  unfold polynomialProjectionApproximationConstant
  positivity

theorem projectionUpperConstant_nonneg (C : ModelConstants d) :
    0 ≤ projectionUpperConstant C := by
  have hg := gridProjectionConstant_nonneg C
  have ha := polynomialProjectionApproximationConstant_nonneg C
  unfold projectionUpperConstant
  positivity

/-- Explicit Borel estimator: the polynomial grid when its feature budget
fits, and the admissible lower variance endpoint for smaller samples. -/
def projectionUpperEstimator (C : ModelConstants d) (n) :=
  if hn : 2 * polynomialFeatureCount C ≤ n then
    polynomialGridEstimator C n _
      (polynomial_projection_grid_size_spec C hn).1
  else constantEstimator d n C.varianceLower

/-- The projection upper bound in the paper's root mean square scale,
with the maximum of parametric and smoothness contributions. -/
theorem minimax_rms_projection_upper (C : ModelConstants d) (hn : 0 < n) :
    minimaxRMS C n ≤ ENNReal.ofReal (Real.sqrt (2 * projectionUpperConstant C) *
      max ((n : ℝ) ^ (-(1 / 2 : ℝ))) (n ^ (-(2 * C.smoothness / d)))) := by
  have hnreal : (0 : ℝ) < n := by positivity
  have hK := projectionUpperConstant_nonneg C
  let a := (n : ℝ) ^ (-(1 / 2 : ℝ))
  let b := (n : ℝ) ^ (-(2 * C.smoothness / d))
  let m := max a b
  have hm0 : 0 ≤ m := by positivity
  have ha : a ^ 2 = 1 / n := by
    rw [← Real.rpow_mul_natCast hnreal.le]
    simp [Real.rpow_neg_one]
  have hb : b ^ 2 = n ^ (-(4 * C.smoothness / d)) := by
    rw [← Real.rpow_mul_natCast hnreal.le]
    ring
  have ham := (sq_le_sq₀ (Real.rpow_nonneg hnreal.le _) hm0).mpr (le_max_left a b)
  have hbm := (sq_le_sq₀ (Real.rpow_nonneg hnreal.le _) hm0).mpr (le_max_right a b)
  have hreal : projectionUpperConstant C *
      (1 / n + n ^ (-(4 * C.smoothness / d))) ≤
      2 * projectionUpperConstant C * m ^ 2 := by
    nlinarith
  apply (ENNReal.rpow_le_rpow ((((minimaxRisk_le_worstCaseRisk C _).trans ((by
      have hnreal : (0 : ℝ) < n := by positivity
      have hbounds : gridProjectionConstant C ≤ projectionUpperConstant C ∧
      polynomialProjectionApproximationConstant C ≤ projectionUpperConstant C ∧
      2 * polynomialFeatureCount C * (C.varianceUpper - C.varianceLower) ^ 2 ≤
        projectionUpperConstant C := by
        have hg := gridProjectionConstant_nonneg C
        have ha := polynomialProjectionApproximationConstant_nonneg C
        have hf : 0 ≤ 2 * polynomialFeatureCount C * (C.varianceUpper - C.varianceLower) ^ 2 := by positivity
        unfold projectionUpperConstant
        grind
      have hK := projectionUpperConstant_nonneg C
      by_cases hbudget : 2 * polynomialFeatureCount C ≤ n
      · rw [projectionUpperEstimator, dite_eq_left hbudget]
        have hspec := polynomial_projection_grid_size_spec C hbudget
        apply ((iSup_le (by grind [polynomial_grid_sample_risk_bound]) : worstCaseRisk C (polynomialGridEstimator C n (polynomialProjectionGridSize C n) hspec.1) ≤
          ENNReal.ofReal (gridProjectionConstant C / n + polynomialGridBias C (polynomialProjectionGridSize C n)))).trans
        apply ENNReal.ofReal_le_ofReal
        have hb : polynomialGridBias C (polynomialProjectionGridSize C n) ≤
          polynomialProjectionApproximationConstant C * n ^ (-(4 * C.smoothness / d)) := by
          have hnreal : (0 : ℝ) < n := by
            exact_mod_cast by grind [polynomialFeatureCount]
          have hcoef : 0 ≤ taylorErrorFactor C * C.holderBound :=
            mul_nonneg (taylorErrorFactor_pos C).le C.holderBound_pos.le
          have hHp := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by simp)
            ((by
              have hqreal := by exact_mod_cast polynomialFeatureCount_pos C
              have hnreal : (0 : ℝ) < n := by
                exact_mod_cast by grind [polynomialFeatureCount]
              have hspec := polynomial_projection_grid_size_spec C hbudget
              have hi : 1 / polynomialProjectionGridSize C n ≤
                  2 / ((n : ℝ) / (2 * polynomialFeatureCount C)) ^ (d : ℝ)⁻¹ := by
                apply (div_le_div_iff₀ (by simp_all) (by positivity)).mpr
                linarith
              apply hi.trans_eq
              rw [Real.div_rpow hnreal.le (by positivity), Real.rpow_neg hnreal.le]
              field_simp : 1 / polynomialProjectionGridSize C n ≤
              2 * (2 * polynomialFeatureCount C) ^ (d : ℝ)⁻¹ *
                (n : ℝ) ^ (-(d : ℝ)⁻¹))) C.smoothness_pos.le) hcoef
          have hbase : 0 ≤ taylorErrorFactor C * C.holderBound *
              (1 / polynomialProjectionGridSize C n) ^ C.smoothness :=
            by positivity
          unfold polynomialGridBias polynomialProjectionApproximationConstant
          apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase hHp 4) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq
          rw [Real.mul_rpow (by positivity) (by positivity)]
          have hpower : ((n ^ (-(d : ℝ)⁻¹)) ^ C.smoothness) ^ 4 =
              (n : ℝ) ^ (-(4 * C.smoothness / d)) := by
            rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity), ← Real.rpow_mul hnreal.le]
            ring
          grind
        have hG := mul_le_mul_of_nonneg_right hbounds.1 (by positivity : 0 ≤ (n : ℝ)⁻¹)
        have hA := mul_le_mul_of_nonneg_right hbounds.2.1
          (Real.rpow_nonneg hnreal.le (-(4 * C.smoothness / d)))
        grind
      · rw [projectionUpperEstimator, dite_eq_right hbudget]
        apply iSup_le
        intro θ
        apply (constantEstimator_risk_bound C θ.val θ.property).trans
        apply ENNReal.ofReal_le_ofReal
        have hsmall : (n : ℝ) ≤ 2 * polynomialFeatureCount C := by
          exact_mod_cast by omega
        have hdiam : (C.varianceUpper - C.varianceLower) ^ 2 ≤ projectionUpperConstant C / n := by
          apply (le_div_iff₀ hnreal).mpr
          nlinarith
        have hrate : 0 ≤ (n : ℝ) ^ (-(4 * C.smoothness / d)) := Real.rpow_nonneg hnreal.le _
        exact hdiam.trans (by rw [div_eq_mul_inv, one_div]; nlinarith) : worstCaseRisk C (projectionUpperEstimator C n) ≤
      ENNReal.ofReal (projectionUpperConstant C *
        (1 / n + n ^ (-(4 * C.smoothness / d)))))))).trans (ENNReal.ofReal_le_ofReal hreal)) (by simp)).trans_eq
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity),
    Real.sqrt_sq hm0]

/-- Estimation of a parameter equal to `u` under `P` and to `v` under a mixture with
bounded second-moment likelihood ratio. -/
theorem mixture_separation_le [MeasurableSpace Ω] [MeasurableSpace Ξ] (P : Measure Ω)
    (π : Measure Ξ) [IsProbabilityMeasure P] [IsProbabilityMeasure π] (g)
    (hg : Measurable (Function.uncurry g)) (h1 : ∀ ξ, ∫⁻ z, g ξ z ∂P = 1) (T)
    (hT : Measurable T) (u v K) (hK : 0 ≤ K) (R)
    (h0 : ∫⁻ z, ENNReal.ofReal ((T z - u) ^ 2) ∂P ≤ R)
    (hR : ∀ ξ, ∫⁻ z, g ξ z * ENNReal.ofReal ((T z - v) ^ 2) ∂P ≤ R)
    (hχ : ∀ ξ', ∫⁻ ξ, ∫⁻ z, g ξ z * g ξ' z ∂P ∂π ≤ ENNReal.ofReal K) :
    ENNReal.ofReal ((u - v) ^ 2 / (2 * (1 + K))) ≤ R := by
  have hgs z : Measurable fun ξ => g ξ z := hg.of_uncurry_right
  have hgz ξ : Measurable (g ξ) := hg.of_uncurry_left
  let L z := ∫⁻ ξ, g ξ z ∂π
  have hL : Measurable L := hg.lintegral_prod_left'
  have sw f (hf : Measurable f) : ∫⁻ z, L z * f z ∂P = ∫⁻ ξ, ∫⁻ z, g ξ z * f z ∂P ∂π := by
    simp_rw [L, ← lintegral_mul_const _ (hgs _)]
    exact lintegral_lintegral_swap (by fun_prop)
  have hL1 := by simpa [h1] using sw 1 measurable_one
  have hLT : ∫⁻ z, L z * ENNReal.ofReal _ ∂P ≤ R :=
    (sw _ (by fun_prop)).trans_le ((lintegral_mono hR).trans_eq (by simp))
  have hLL : ∫⁻ z, L z * L z ∂P ≤ ENNReal.ofReal K := by
    rw [sw L hL]
    simp_rw [mul_comm (g _ _), sw _ (hgz _)]
    exact (lintegral_mono hχ).trans_eq (by simp)
  rcases eq_or_ne R ∞ with rfl | hRt
  · simp
  lift R to ℝ≥0 using hRt
  have hp : ∀ᵐ z ∂P, ENNReal.ofReal ((1 + 2 * K) * (u - v) ^ 2) * L z ≤
      ENNReal.ofReal ((1 + K) ^ 2) * (L z * ENNReal.ofReal ((T z - v) ^ 2)) +
        ENNReal.ofReal ((1 + K) ^ 2) * ENNReal.ofReal ((T z - u) ^ 2) +
          ENNReal.ofReal ((u - v) ^ 2) * (L z * L z) := by
    filter_upwards [ae_lt_top hL (by simp_all)] with z hz
    lift L z to ℝ≥0 using hz.ne with l
    rw [← ENNReal.ofReal_coe_nnreal]
    repeat rw [← ENNReal.ofReal_mul (by positivity)]
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_nonneg l.2 (sq_nonneg ((1 + K) * (T z - v) + v - u)), sq_nonneg ((1 + K) * (T z - u) - (v - u) * l)]
  have := lintegral_mono_ae hp
  rw [lintegral_const_mul _ hL, hL1, lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
    lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)] at this
  have := this.trans (add_le_add (add_le_add (mul_le_mul_right hLT _) (mul_le_mul_right h0 _)) (mul_le_mul_right hLL _))
  rw [mul_one] at this
  rw [← ENNReal.ofReal_coe_nnreal] at this ⊢
  repeat rw [← ENNReal.ofReal_mul (by positivity)] at this
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at this
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).2 ?_)
  nlinarith

theorem lintegral_uniformTernary (a V F hF ha hp g) (hg : Measurable g) :
    ∫⁻ z, g z ∂observationLaw (uniformTernaryParameter a V F hF ha hp) =
      ∫⁻ x, ∑ y, ENNReal.ofReal (ternaryMass a (F x) V y) * g (x, ternaryValue a y) ∂cubeVolume d := by
  have hd : designLaw (uniformTernaryParameter a V F hF ha hp) = cubeVolume d := by simp [designLaw, uniformTernaryParameter]
  let := cubeVolume_isProbability d
  rw [observationLaw, hd, lintegral_map hg (by fun_prop), Measure.lintegral_compProd (by fun_prop)]
  simp [uniformTernaryParameter, ternaryErrorKernel_apply]

/-- Likelihood ratio of the ternary laws `(f, V)` and `(0, W)` at response `r`. -/
def ternaryRatio (a V W f r : ℝ) := 1 + r * f / W + (V + f ^ 2 - W) * (r ^ 2 - W) / (W * (a ^ 2 - W))

theorem ternaryRatio_mass (ha : a ≠ 0) (hW : 0 < W) (hWa : W < a ^ 2) (y) :
    ternaryMass a 0 W y * ternaryRatio a V W f (ternaryValue a y) = ternaryMass a f V y := by
  have := (sub_pos.2 hWa).ne'
  fin_cases y <;> simp [ternaryMass, ternaryRatio, ternaryValue] <;> field_simp <;> ring

theorem ternaryRatio_sum (ha : a ≠ 0) (hW : 0 < W) (hWa : W < a ^ 2) :
    ∑ y, ternaryMass a f V y * ternaryRatio a V W f' (ternaryValue a y) =
      1 + f * f' / W + (V + f ^ 2 - W) * (V + f' ^ 2 - W) / (W * (a ^ 2 - W)) := by
  simp [Fin.sum_univ_succ, ternaryMass, ternaryRatio, ternaryValue]
  grind

theorem uniformTernary_admissible (P : LowSmoothnessTernaryConstants C)
    (hV : |V - P.v| ≤ P.ρ) (hF) (hFρ : ∀ x, |F x| ≤ P.ρ)
    (hreg : ContDiffOn ℝ C.order F C.domain)
    (hnorm : holderNorm C.domain F C.order C.alpha ≤ ENNReal.ofReal C.holderBound)
    (hp) :
    Admissible C (uniformTernaryParameter P.a V F hF P.a_pos.ne' hp) := by
  have h x := P.legal _ V (hFρ x) hV
  refine ⟨measurable_const, hF, .of_forall fun _ => ⟨C.densityLower_lt_one.le, C.one_lt_densityUpper.le⟩, ?_,
    by tauto, (h 0).1.le, (h 0).2.1.le, .of_forall fun x =>
    ⟨ternary_error_integrable _ _ _ hF x _, ternary_error_integrable _ _ _ hF x _, ternary_error_integrable _ _ _ hF x _,
      ternary_error_mean _ _ _ hF x P.a_pos.ne' (hp x), ternary_error_variance _ _ _ hF x P.a_pos.ne' (hp x), ?_⟩⟩
  · simp [uniformTernaryParameter, cubeVolume_univ]
  · have := (h x).2.2.2
    rw [ternary_fourth_central_moment _ _ _ P.a_pos.ne'] at this
    exact (ternary_error_fourth _ _ _ hF x P.a_pos.ne' (hp x)).trans_le this

theorem ternary_center_bounds (P : LowSmoothnessTernaryConstants C) :
    0 < P.v ∧ 0 < P.a ^ 2 - P.v := by
  have ha := pow_pos P.a_pos 2
  have h := (P.legal 0 P.v (by simpa using P.ρ_pos.le) (by simpa using P.ρ_pos.le)).2.2.1
  have h0 := P.c_pos.trans_le (h 0)
  have h1 := P.c_pos.trans_le (h 1)
  simp [ternaryMass] at h0 h1
  exact ⟨by simp_all, sub_pos.2 ((div_lt_one ha).1 h1)⟩

/-- Lower bound for ternary submodels with uniform design: a prior on regressions with
variance `P.v - δ` against the zero regression with variance `P.v`. -/
theorem ternary_mixture_minimax_lower {C } (P : LowSmoothnessTernaryConstants C) (n : ℕ)
     [MeasurableSpace Ξ] (π : Measure Ξ) [IsProbabilityMeasure π] (hδ : |δ| ≤ P.ρ) (hK : 0 ≤ K)
    (F) (hF : Measurable (Function.uncurry F)) (hFρ : ∀ ξ x, |F ξ x| ≤ P.ρ)
    (hreg : ∀ ξ, ContDiffOn ℝ C.order (F ξ) C.domain)
    (hnorm : ∀ ξ, holderNorm C.domain (F ξ) C.order C.alpha ≤ ENNReal.ofReal C.holderBound)
    (hχ : ∀ ξ', ∫⁻ ξ, ENNReal.ofReal (Real.exp (n * ∫ x, F ξ x * F ξ' x / P.v +
      (F ξ x ^ 2 - δ) * (F ξ' x ^ 2 - δ) / (P.v * (P.a ^ 2 - P.v)) ∂cubeVolume d)) ∂π ≤ ENNReal.ofReal K) :
    ENNReal.ofReal (|δ| / √(2 * (1 + K))) ≤ minimaxRMS C n := by
  have ha := P.a_pos.ne'
  have hρ := P.ρ_pos.le
  have hV : |P.v - δ - P.v| ≤ P.ρ := by grind
  have hv0 : |P.v - P.v| ≤ P.ρ := by simpa
  have hleg := (P.legal 0 P.v (by simpa) hv0).2.2.1
  have hW := (ternary_center_bounds P).1
  have hWa := sub_pos.1 (ternary_center_bounds P).2
  have h0 (_ : Covariate d) y : 0 ≤ ternaryMass P.a 0 P.v y := P.c_pos.le.trans (hleg y)
  have hp ξ x y : 0 ≤ ternaryMass P.a (F ξ x) _ y := P.c_pos.le.trans ((P.legal _ _ (by grind) hV).2.2.1 y)
  let θ ξ := uniformTernaryParameter P.a _ _ hF.of_uncurry_left ha (hp ξ)
  let θ0 := uniformTernaryParameter P.a P.v _ measurable_const ha h0
  have hA ξ : Admissible C (θ ξ) := by grind [uniformTernary_admissible]
  have hA0 : Admissible C θ0 := uniformTernary_admissible P hv0 _ (by simpa) contDiffOn_const (by simp [holderNorm_zero]) _
  let r ξ (z : Observation d) := ENNReal.ofReal (ternaryRatio P.a (P.v - δ) P.v (F ξ z.1) z.2)
  have hr : Measurable (Function.uncurry r) := by
    unfold r ternaryRatio
    fun_prop
  have hr' ξ : Measurable (r ξ) := hr.of_uncurry_left
  have := observationLaw_isProbability C θ0 hA0
  have := sampleLaw_isProbability C θ0 hA0 n
  have hs ξ : sampleLaw (θ ξ) n = (sampleLaw θ0 n).withDensity fun z => ∏ i, r ξ (z i) := by
    have h := observationLaw_isProbability C _ (hA ξ)
    have observationLaw_uniformTernary : observationLaw (uniformTernaryParameter P.a (P.v - δ) (F ξ) (Measurable.of_uncurry_left hF) ha (hp ξ)) =
      (observationLaw (uniformTernaryParameter P.a P.v (fun _ : Covariate d => 0) measurable_const ha h0)).withDensity
        fun z => ENNReal.ofReal (ternaryRatio P.a (P.v - δ) P.v ((F ξ) z.1) z.2) := by
      have hm : Measurable fun z : Observation d => ENNReal.ofReal (ternaryRatio P.a (P.v - δ) P.v ((F ξ) z.1) z.2) := by
        unfold ternaryRatio; fun_prop
      refine Measure.ext_of_lintegral _ fun g hg => ?_
      rw [lintegral_uniformTernary _ _ _ _ _ _ _ hg, lintegral_withDensity_eq_lintegral_mul _ hm hg,
        lintegral_uniformTernary _ _ _ _ _ _ _ (hm.mul hg)]
      simp_rw [Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul (h0 0 _), ternaryRatio_mass ha hW hWa]
    have ho : observationLaw (θ ξ) = (observationLaw θ0).withDensity _ := observationLaw_uniformTernary
    rw [ho] at h
    rw [sampleLaw, ho, probability_pi_withDensity _ _ (hr' ξ) h]
    rfl
  have hm ξ : Measurable fun z : Fin n → Observation d => ∏ i, r ξ (z i) := by fun_prop
  have hrisk : ENNReal.ofReal (δ ^ 2 / (2 * (1 + K))) ≤ minimaxRisk C n := by
    refine le_iInf fun T => ?_
    have h := mixture_separation_le (sampleLaw θ0 n) π (fun ξ z => ∏ i, r ξ (z i)) ?_ (fun ξ => ?_) T.1 T.2 P.v (P.v - δ) K hK _
      (le_iSup (fun θ : {θ // Admissible C θ} => meanSquaredRisk T θ.1) ⟨θ0, hA0⟩) (fun ξ => ?_) fun ξ' => ?_
    · rwa [sub_sub_cancel] at h
    · fun_prop
    · have := (sampleLaw_isProbability C _ (hA ξ) n).measure_univ
      simp_all
    · have := le_iSup (fun θ : {θ // Admissible C θ} => meanSquaredRisk T θ.1) ⟨θ ξ, hA ξ⟩
      have hT := T.2
      rwa [meanSquaredRisk, hs, lintegral_withDensity_eq_lintegral_mul _ (hm ξ) (by fun_prop)] at this
    · refine (lintegral_mono fun ξ => ?_).trans (hχ ξ')
      simp_rw [← Finset.prod_mul_distrib]
      let G (_ : Fin n) z := r ξ z * r ξ' z
      have hq i : Measurable (G i) := by fun_prop
      change ∫⁻ x, ∏ i, G i _ ∂Measure.pi _ ≤ _
      rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ (iIndepFun_pi (by fun_prop))
        (by fun_prop),
        Finset.prod_congr rfl fun i _ => (measurePreserving_eval _ i).lintegral_comp (hq i),
        Finset.prod_congr rfl fun i _ => lintegral_uniformTernary _ _ _ _ _ _ _ (hq i)]
      simp [G]
      rw [Real.exp_nat_mul, ENNReal.ofReal_pow (by positivity)]
      refine pow_le_pow_left' ?_ n
      have hn x y := mul_nonneg (hp ξ x y) ((by
        have h := (hp ξ' x y)
        rw [← ternaryRatio_mass ha hW hWa] at h
        refine nonneg_of_mul_nonneg_right h ?_
        have := (div_lt_one (by positivity)).2 hWa
        fin_cases y <;> simp [ternaryMass] <;> first | positivity | linarith : 0 ≤ ternaryRatio P.a (P.v - δ) P.v (F ξ' x) (ternaryValue P.a y)))
      simp_rw [r, ← mul_assoc, ← ENNReal.ofReal_mul (h0 0 _), ternaryRatio_mass ha hW hWa, ← ENNReal.ofReal_mul (hp ξ _ _),
        ← ENNReal.ofReal_sum_of_nonneg fun y _ => hn _ y]
      have := cubeVolume_isProbability d
      have h1 := hF.of_uncurry_left (x := ξ)
      have h2 := hF.of_uncurry_left (x := ξ')
      have hβ := mul_pos hW (sub_pos.2 hWa)
      have hb {u : ℝ} (hu : |u| ≤ P.ρ) :=
        (norm_sub_le (u ^ 2) δ).trans (add_le_add (by simpa using pow_le_pow_left₀ (abs_nonneg u) hu 2) hδ)
      have hD : Integrable (fun x => F ξ x * F ξ' x / P.v + (F ξ x ^ 2 - δ) * (F ξ' x ^ 2 - δ) / (P.v * (P.a ^ 2 - P.v))) (cubeVolume d) := by
        refine .of_bound (by fun_prop) (P.ρ * P.ρ / P.v + (P.ρ ^ 2 + P.ρ) * (P.ρ ^ 2 + P.ρ) / (P.v * (P.a ^ 2 - P.v))) (.of_forall fun x => ?_)
        refine (norm_add_le _ _).trans ?_
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_div, abs_mul, abs_of_pos hW, abs_of_pos hβ]
        gcongr <;> first | exact hFρ _ _ | exact hb (hFρ _ _)
      have hsum x : ∑ y, ternaryMass P.a (F ξ x) (P.v - δ) y * ternaryRatio P.a (P.v - δ) P.v (F ξ' x) (ternaryValue P.a y) =
          F ξ x * F ξ' x / P.v + (F ξ x ^ 2 - δ) * (F ξ' x ^ 2 - δ) / (P.v * (P.a ^ 2 - P.v)) + 1 := by
        rw [ternaryRatio_sum ha hW hWa]
        ring
      have hn' x := Finset.sum_nonneg fun y (_ : y ∈ Finset.univ) => hn x y
      simp_rw [hsum] at hn' ⊢
      refine (ofReal_integral_eq_lintegral_ofReal (hD.add (integrable_const 1)) (.of_forall hn')).symm.trans_le ?_
      exact integral_add' hD (integrable_const 1) ▸ ENNReal.ofReal_le_ofReal (by simpa using Real.add_one_le_exp _)
  refine (le_of_eq ?_).trans (ENNReal.rpow_le_rpow hrisk (by simp))
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem parametric_minimax_lower (C : ModelConstants d) :
    ∃ c, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ENNReal.ofReal (c * n ^ (-(1 / 2 : ℝ))) ≤ minimaxRMS C n := by
  obtain ⟨P⟩ := lowSmoothnessTernaryConstants_exists C
  have hρ := P.ρ_pos
  let β := P.v * (P.a ^ 2 - P.v)
  refine ⟨P.ρ / √(2 * (1 + Real.exp (P.ρ ^ 2 / β))), by positivity, fun n hn => ?_⟩
  have hx : (0 : ℝ) < n := by positivity
  have h := ternary_mixture_minimax_lower P n (Measure.dirac ()) (δ := P.ρ / √n) (K := Real.exp (P.ρ ^ 2 / β))
    (by rw [abs_of_nonneg (by positivity)]; exact div_le_self hρ.le (by simp_all)) (by positivity) (fun _ _ => 0) measurable_const
    (by grind) (by fun_prop) (by simp [holderNorm_zero]) fun _ => ?_
  · convert h using 2
    rw [abs_of_nonneg (by positivity), Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
    ring
  · have := cubeVolume_isProbability d
    simp only [integral_const, probReal_univ, lintegral_const, measure_univ]
    simp only [one_smul, mul_one, β]
    grind

/-- The law of a fair sign, on the labels `0, 1, 2` of the values `-1, 0, 1`. -/
def signMeasure : Measure (Fin 3) := (2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 2)

instance : IsProbabilityMeasure signMeasure :=
  ⟨by simp [signMeasure, ENNReal.inv_two_add_inv_two]⟩

theorem integral_signMeasure (g : Fin 3 → ℝ) : ∫ y, g y ∂signMeasure = (g 0 + g 2) / 2 := by
  rw [signMeasure, integral_smul_measure, integral_add_measure .of_finite .of_finite]
  simp
  ring

theorem two_sided_bracket {f : ℕ → ℝ} {R : ℕ → ℝ≥0∞} (hf : ∀ n, 0 ≤ f n) (hc : 0 < c)
    (hl : ∀ n, 1 ≤ n → ENNReal.ofReal (c * f n) ≤ R n) (hu : ∀ n, 1 ≤ n → R n ≤ ENNReal.ofReal (K * f n)) :
    ∃ A, 0 < A ∧ ∀ n, 1 ≤ n → ENNReal.ofReal (A⁻¹ * f n) ≤ R n ∧ R n ≤ ENNReal.ofReal (A * f n) := ⟨max K c⁻¹, by positivity, fun n hn => ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ hc (by simp)) (hf n))).trans (hl n hn),
    (hu n hn).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by simp) (hf n)))⟩⟩

theorem gridPriorField_update (d k η ξ j y x) : gridPriorField d k η (Function.update ξ j y) x =
      gridPriorField d k η ξ x + η * (gridTensorWindow d k j x * (ternaryValue 1 y - ternaryValue 1 (ξ j))) := by
  rw [gridPriorField, gridPriorField, ← mul_add]
  congr 1
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single j (by grind) (by simp)]
  grind

theorem paper_low_smoothness (C : ModelConstants d) : LowSmoothnessClaim C := by
  intro hs
  obtain ⟨c, hc, h1⟩ := parametric_minimax_lower C
  obtain ⟨c', hc', h2⟩ := (by
    obtain ⟨P⟩ := lowSmoothnessTernaryConstants_exists C
    have hs0 := C.smoothness_pos
    have hρ := P.ρ_pos
    have hH := C.holderBound_pos
    have h0 : C.order = 0 := by
      have := C.order_lt.trans_le hs
      simp_all
    obtain ⟨hv, hva⟩ := ternary_center_bounds P
    have hβ := mul_pos hv hva
    let D : ℝ := 69 * 2 ^ d * (d + 1)
    have hD : 0 < D := by positivity
    let b := min (min 1 P.ρ) C.holderBound / D
    have hb : 0 < b := by positivity
    have hDb : D * b = min _ C.holderBound := mul_div_cancel₀ _ hD.ne'
    have hb1 : D * b ≤ 1 := by grind
    have hbρ : D * b ≤ P.ρ := by grind
    have hbH : D * b ≤ C.holderBound := by grind
    have hdb : 2 ^ d * b + 68 * 2 ^ d * (d + 1) * b ≤ D * b := by
      have : 0 ≤ 2 ^ d * d * b := by positivity
      linarith
    have hb2 : b ≤ 2 ^ d * b := le_mul_of_one_le_left hb.le (one_le_pow₀ (by norm_num))
    let Q := 2 * (2 ^ d / P.v + 2 * 2 ^ d * ((2 ^ d) ^ 2 + 1) / (P.v * (P.a ^ 2 - P.v)))
    let K := Real.exp (8 ^ d * Q ^ 2 * b ^ 4 / 8)
    refine ⟨b ^ 2 / 5 ^ (2 * C.smoothness) / √(2 * (1 + K)), by positivity, fun n hn => ?_⟩
    have hx : (1 : ℝ) ≤ n := by simp_all
    let k := lowSmoothnessGrid d C.smoothness n
    let η := lowSmoothnessAmplitude d C.smoothness b n
    have hk : 4 ≤ k := lowSmoothnessGrid_ge_four hs0 hx
    have lowSmoothnessAmplitude_nonneg : 0 ≤ lowSmoothnessAmplitude d C.smoothness b (↑n) := by
      unfold lowSmoothnessAmplitude
      positivity
    have hη0 : 0 ≤ η := lowSmoothnessAmplitude_nonneg
    have hηb : η ≤ b := div_le_self hb.le (Real.one_le_rpow (by
  have hh := lowSmoothnessGrid_ge_four (d := d) hs0 hx
  exact_mod_cast by omega) hs0.le)
    have hηρ : 2 ^ d * η ≤ P.ρ := by nlinarith
    have hF ξ x := gridPriorField_abs_bound d k η hη0 ξ x
    have hFc ξ := (gridPriorField_continuous d k η ξ).measurable
    have hFm : Measurable (Function.uncurry (gridPriorField d k η)) := measurable_from_prod_countable_right hFc
    have h := ternary_mixture_minimax_lower P n (Measure.pi fun _ => signMeasure) (δ := η ^ 2) (K := K)
      (by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith) (by positivity) _ hFm (by grind)
      (fun ξ => by simpa [h0] using contDiffOn_zero (𝕜 := ℝ).2 (gridPriorField_continuous d k η ξ).continuousOn) (fun ξ => ?_) fun ξ' => ?_
    · refine (ENNReal.ofReal_le_ofReal ?_).trans h
      rw [abs_of_nonneg (sq_nonneg _), div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (lowSmoothness_variance_separation hs0 hx) (Real.sqrt_nonneg _)
    · have := holderNorm_order_zero_of_global_bounds C.domain _ C.smoothness _ _ (by positivity) (by positivity) (hF ξ)
        (gridPriorField_holder_bound d k C.smoothness b (by omega) hs0.le hs hb.le ξ)
      simp [ModelConstants.alpha, h0]
      exact this.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
    · have := cubeVolume_isProbability d
      let E ξ x := gridPriorField d k η ξ x * gridPriorField d k η ξ' x / P.v +
        (gridPriorField d k η ξ x ^ 2 - η ^ 2) * (gridPriorField d k η ξ' x ^ 2 - η ^ 2) / (P.v * (P.a ^ 2 - P.v))
      let G ξ := ∫ x, E ξ x ∂cubeVolume d
      have hEm : Measurable (Function.uncurry E) := by
        fun_prop
      have hsq ξ x : |gridPriorField d k η ξ x ^ 2 - η ^ 2| ≤ ((2 ^ d) ^ 2 + 1) * η ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (hF ξ x) 2
        rw [sq_abs, mul_pow] at this
        rw [abs_le]
        constructor <;> nlinarith
      let R := 2 ^ d * η * (2 ^ d * η) / P.v + ((2 ^ d) ^ 2 + 1) * η ^ 2 * (((2 ^ d) ^ 2 + 1) * η ^ 2) / (P.v * (P.a ^ 2 - P.v))
      have hER ξ x : ‖E ξ x‖ ≤ R := by
        refine (norm_add_le _ _).trans ?_
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_div, abs_mul, abs_of_pos hv, abs_of_pos hβ]
        unfold R
        gcongr <;> first | exact hF _ _ | grind
      have hEi ξ : Integrable (E ξ) (cubeVolume d) := .of_bound hEm.of_uncurry_left.aestronglyMeasurable R (.of_forall (hER ξ))
      have hG0 : ∫ ξ, G ξ ∂Measure.pi (fun _ => signMeasure) = 0 := by
        rw [integral_integral_swap (.of_bound hEm.aestronglyMeasurable R (.of_forall (by grind)))]
        refine (integral_congr_ae (.of_forall fun x => ?_)).trans (integral_zero _ _)
        have h1 : ∫ ξ, gridPriorField d k η ξ x ∂Measure.pi (fun _ => signMeasure) = 0 ∧
          ∫ ξ, gridPriorField d k η ξ x ^ 2 ∂Measure.pi (fun _ => signMeasure) = η ^ 2 := by
          have h0 : ∫ ξ, gridPriorField d k η ξ x ∂Measure.pi (fun _ => signMeasure) = 0 := by
            have hj j : ∫ ξ : (Fin d → Fin (k + 1)) → Fin 3, ternaryValue 1 (ξ j) ∂Measure.pi (fun _ => signMeasure) = 0 := by
              rw [integral_comp_eval (μ := fun _ => signMeasure) (by fun_prop),
                integral_signMeasure]
              simp [ternaryValue]
            simp_rw [gridPriorField]
            rw [integral_const_mul, integral_finsetSum _ (by simp)]
            simp [integral_const_mul, hj]
          have hv := variance_sum_pi (μ := fun _ => signMeasure)
            (X := fun j y => η * (gridTensorWindow d k j x * ternaryValue 1 y)) fun _ => .of_discrete
          have he : (∑ j, fun ξ => η * (gridTensorWindow d k j x * ternaryValue 1 (ξ j))) =
              fun ξ => gridPriorField d k η ξ x := by
            ext ξ
            simp [gridPriorField, Finset.mul_sum]
          have h1 y : Var[fun z => η * (gridTensorWindow d k y x * ternaryValue 1 z); signMeasure] = η ^ 2 * gridTensorWindow d k y x ^ 2 := by
            rw [variance_eq_sub .of_discrete, integral_signMeasure, integral_signMeasure]
            simp [ternaryValue]
            ring
          rw [he, variance_eq_sub .of_discrete, h0] at hv
          simp_rw [h1, ← Finset.mul_sum, (by
            simp [gridTensorWindow, ← Finset.prod_pow]
            rw [← Fintype.prod_sum fun i j => gridWindow k j _ ^ 2]
            simp [gridWindow_square_partition] : ∑ j : Fin d → Fin _, gridTensorWindow d k j x ^ 2 = 1)] at hv
          simp_all
        rw [integral_add .of_finite .of_finite, integral_div, integral_div, integral_mul_const, integral_mul_const,
          integral_sub .of_finite .of_finite, h1.1, h1.2]
        simp
      have hosc j ξ y : |G (Function.update ξ j y) - G ξ| ≤ Q * η ^ 2 * (2 / k) ^ d := by
        rw [← integral_sub (hEi _) (hEi _)]
        refine (norm_integral_le_integral_norm _).trans ((integral_mono ((hEi _).sub (hEi _)).norm
          ((integrable_const (Q * η ^ 2)).indicator (gridPatch_measurable d k j)) fun x => ?_).trans ?_)
        · by_cases hxp : x ∈ gridPatch d k j
          have gridPriorField_update (x) : gridPriorField d k η (Function.update ξ j y) x =
                gridPriorField d k η ξ x + η * (gridTensorWindow d k j x * (ternaryValue 1 y - ternaryValue 1 (ξ j))) := by
            rw [gridPriorField, gridPriorField, ← mul_add]
            congr 1
            rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single j (by grind) (by simp)]
            grind
          · have h1 := hF (Function.update ξ j y) x
            have h2 := gridTensorWindow_nonneg d k j x
            have h3 := gridTensorWindow_le_one d k j x
            have h4 := (norm_sub_le _ (ternaryValue 1 _)).trans (add_le_add (ternaryValue_one_abs_le y) (ternaryValue_one_abs_le (ξ j)))
            rw [gridPriorField_update] at h1
            simp only [E, gridPriorField_update, indicator_of_mem hxp]
            set f := gridPriorField d k η ξ x
            set g := gridPriorField d k η ξ' x
            set t := η * (gridTensorWindow d k j x * (ternaryValue 1 y - ternaryValue 1 _))
            have h5 := (abs_add_le _ _).trans (add_le_add (hF ξ x) h1)
            calc _ = |t * (g / P.v + (f + (f + t)) * (g ^ 2 - η ^ 2) / (P.v * (P.a ^ 2 - P.v)))| := by
                  rw [Pi.sub_apply]
                  congr 1
                  ring
              _ ≤ η * (1 * 2) * (2 ^ d * η / P.v + (2 ^ d * η + 2 ^ d * η) * (((2 ^ d) ^ 2 + 1) * η ^ 2) / (P.v * (P.a ^ 2 - P.v))) := by
                rw [abs_mul]
                refine mul_le_mul (by
              rw [abs_mul, abs_mul, abs_of_nonneg hη0, abs_of_nonneg h2]
              gcongr
              exact h4.trans (by norm_num)) ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by positivity)
                rw [abs_div, abs_div, abs_mul, abs_of_pos hv, abs_of_pos hβ]
                gcongr <;> first | exact hF _ _ | exact hsq _ _
              _ ≤ η * (1 * 2) * (2 ^ d * η / P.v + (2 ^ d * η + 2 ^ d * η) * (((2 ^ d) ^ 2 + 1) * 1) / (P.v * (P.a ^ 2 - P.v))) := by
                gcongr
                exact pow_le_one₀ hη0 (by linarith)
              _ = _ := by ring
          · simp [E, gridPriorField_update, (by
            obtain ⟨i, hi⟩ := not_forall.mp hxp
            have ht : gridTent k _ _ = 0 := max_eq_left (by linarith)
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by grind [gridWindow_eq_zero_iff]) : gridTensorWindow d k j x = 0), indicator_of_notMem hxp]
        · rw [integral_indicator_const _ (gridPatch_measurable d k j), smul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (gridPatch_cube_probability_bound d k j (by omega)) (by positivity)
      have hm := fintype_product_centered_mgf_le (fun _ => signMeasure) G (measurable_of_finite _) R
        _ (by positivity) (fun ξ => (norm_integral_le_of_norm_le_const (.of_forall (hER ξ))).trans (by simp)) hosc n
      rw [← ofReal_integral_eq_lintegral_ofReal .of_finite (.of_forall fun _ => (Real.exp_pos _).le)]
      simp only [hG0, sub_zero] at hm
      refine ENNReal.ofReal_le_ofReal (hm.trans (Real.exp_le_exp.2 ?_))
      have hnum : n ^ 2 * η ^ 4 / k ^ d ≤ b ^ 4 := lowSmoothness_numeric_score_budget hs0 hb.le hx
      have hcard : (Fintype.card (Fin d → Fin (k + 1)) : ℝ) ≤ (2 * k) ^ d := by
        simp
        gcongr
        exact_mod_cast by omega
      calc _ ≤ (2 * k) ^ d * n ^ 2 * (Q * η ^ 2 * (2 / k) ^ d) ^ 2 / 8 := by gcongr
        _ = 8 ^ d * Q ^ 2 * (n ^ 2 * η ^ 4 / k ^ d) / 8 := by
          have : (8 : ℝ) ^ d = 2 ^ d * 2 ^ d * 2 ^ d := by rw [← mul_pow, ← mul_pow]; norm_num
          rw [this, mul_pow, div_pow]
          field_simp
        _ ≤ _ := by gcongr : ∃ c, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    ENNReal.ofReal (c * n ^ (-4 * C.smoothness / (d + 4 * C.smoothness))) ≤ minimaxRMS C n)
  obtain ⟨K, -, hK⟩ := (by
    have h0 := C.smoothness_pos
    have hv := sub_pos.2 C.variance_interval
    have hR := Real.sqrt_nonneg (pairRateSquaredConstant C 2 (1 / 4) (1 / 4))
    let L := 2 * (d + 1) * C.holderBound * √d ^ C.smoothness
    refine ⟨3 * (C.varianceUpper - C.varianceLower) + √(pairRateSquaredConstant C 2 _ _) *
      (L ^ 2 + √(5 ^ d) + 1), by positivity, fun n hn => ?_⟩
    have hx : (1 : ℝ) ≤ n := by simp_all
    have hx0 : (0 : ℝ) < n := by linarith
    have hA : (√n)⁻¹ ≤ lowSmoothnessScale C.smoothness d n := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx0.le]
      exact le_max_left _ _
    by_cases h6 : 6 ≤ n
    · have hB := le_max_right ((n : ℝ) ^ (-(1 / 2 : ℝ))) (n ^ (-(4 * C.smoothness / (d + 4 * C.smoothness))))
      have hB2 : n ^ (-8 * C.smoothness / (d + 4 * C.smoothness)) =
          ((n : ℝ) ^ (-(4 * C.smoothness / (d + 4 * C.smoothness)))) ^ 2 := by
        rw [← Real.rpow_mul_natCast hx0.le]
        ring_nf
      let k := lowSmoothnessGrid d C.smoothness n
      have hk0 : (0 : ℝ) < k := lowSmoothnessGrid_positive h0 hx
      have hk : 0 < k := by simp_all
      let e : PairVector := WithLp.toLp 2 ![1, -1, 0]
      refine minimaxRMS_le_of_estimator_rms C (coefficientPairEstimator C k hk (fun _ _ => e) measurable_const) fun θ hθ => ?_
      refine (coefficientPairEstimator_rms_bound C θ hθ h6 k hk _ measurable_const (fun _ => e) 0 2 0
        (2 * (d + 1) * C.holderBound * (√d * (1 / k)) ^ elementarySmoothness C) (by ext; simp [pairPilotCoefficient])
        ⟨by simp, by simp, by fun_prop, by simp, by
          rw [EuclideanSpace.norm_eq]
          norm_num [e, Fin.sum_univ_succ], by simp, by simp, by simp, by simp, by simp [PilotFields.test]⟩ (by simp [e]) ?_).trans
        (ENNReal.ofReal_le_ofReal ?_)
      · filter_upwards [regularPairDesignMeasure_cube_ae C θ hθ k hk, regularPairDesignMeasure_same_cell_ae θ k hk] with w hw hc
        have := regular_grid_same_cell_regression_difference C θ hθ k hk w.2 w.1 hw.2 hw.1 hc.symm
        simpa [e, pairResponseVector, PiLp.inner_apply, Fin.sum_univ_succ, sub_eq_add_neg] using this
      · have hu : ((1 / k) ^ C.smoothness) ^ 2 ≤ lowSmoothnessScale C.smoothness d n := by
          refine ((pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg hx0.le (-(4 * C.smoothness / (d + 4 * C.smoothness)))) two_ne_zero).1 ?_).trans hB
          rw [← hB2]
          refine (le_of_eq ?_).trans (lowSmoothnessGrid_pair_bias_budget h0 hx)
          rw [one_div, Real.inv_rpow hk0.le, ← Real.rpow_neg hk0.le, ← Real.rpow_mul_natCast hk0.le,
            ← Real.rpow_mul_natCast hk0.le]
          grind
        have hw : √(k ^ d) / n ≤ √(5 ^ d) * lowSmoothnessScale C.smoothness d n := by
          refine ((pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_).trans
            (mul_le_mul_of_nonneg_left hB (by positivity))
          rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← hB2]
          exact lowSmoothnessGrid_pair_variance_budget h0 hx
        rw [elementarySmoothness, min_eq_left hs, Real.mul_rpow (by positivity) (by positivity), pairFluctuationScale]
        calc _ = √(pairRateSquaredConstant C 2 _ _) *
              (L ^ 2 * ((1 / k) ^ C.smoothness) ^ 2 + √(k ^ d) / n + (√n)⁻¹) := by ring
          _ ≤ √(pairRateSquaredConstant C 2 _ _) * (L ^ 2 * lowSmoothnessScale C.smoothness d n +
              √(5 ^ d) * lowSmoothnessScale C.smoothness d n + lowSmoothnessScale C.smoothness d n) := by gcongr
          _ ≤ _ := by nlinarith
    · refine minimaxRMS_le_of_estimator_rms C (constantEstimator d n C.varianceLower) fun θ hθ => ?_
      refine (ENNReal.rpow_le_rpow (constantEstimator_risk_bound C θ hθ) (by norm_num)).trans ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_sq hv.le]
      have h3 : √n ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by exact_mod_cast by omega⟩
      have : 1 ≤ 3 * (√n)⁻¹ := by rwa [← div_eq_mul_inv, one_le_div (by positivity)]
      have h5 : 0 ≤ √(pairRateSquaredConstant C 2 (1 / 4) (1 / 4)) * (L ^ 2 + √(5 ^ d) + 1) := by positivity
      exact ENNReal.ofReal_le_ofReal (by nlinarith) : ∃ K, 0 < K ∧ ∀ n, 1 ≤ n →
    minimaxRMS C n ≤ ENNReal.ofReal (K * lowSmoothnessScale C.smoothness d n))
  refine two_sided_bracket (c := min c c') (fun n => (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans (le_max_left _ _)) (by positivity) (fun n hn => ?_) hK
  have h0 e := Real.rpow_nonneg (Nat.cast_nonneg n) e
  unfold lowSmoothnessScale
  rcases max_choice ((n : ℝ) ^ (-(1 / 2 : ℝ))) _ with h | h <;> rw [h]
  · exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by simp) (h0 _))).trans (h1 n hn)
  · refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) (h0 _))).trans ?_
    grind

theorem paper_parametric (C : ModelConstants d) : ParametricClaim C := by
  intro _ hd
  obtain ⟨c, hc, h⟩ := parametric_minimax_lower C
  exact two_sided_bracket fun n => by positivity hc h fun n hn => (by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hexp : -(2 * C.smoothness / d) ≤ -(1 / 2) := by
      apply neg_le_neg
      apply (le_div_iff₀ (by exact_mod_cast C.dimension_pos)).mpr
      linarith
    have hp := Real.rpow_le_rpow_of_exponent_le hn1 hexp
    grind [minimax_rms_projection_upper] : minimaxRMS C n ≤ ENNReal.ofReal (Real.sqrt (2 * projectionUpperConstant C) *
    n ^ (-(1 / 2 : ℝ))))

end NearlyMinimax
