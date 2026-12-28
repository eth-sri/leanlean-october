module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part27
public import NearlyMinimax.Part29
public import NearlyMinimax.Part30

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax
section
open Matrix
open scoped Matrix.Norms.L2Operator

theorem anchoredVectorMoment_sub (u p g h) (hpmeas : Measurable p) (b)
    (hp : ∀ᵐ w ∂cubeVolume d, 0 ≤ p w ∧ p w ≤ b)
    (hg : ContinuousOn g (unitCube d)) (hh : ContinuousOn h (unitCube d)) :
    anchoredVectorMoment (ℓ := ℓ) u p (g - h) =
      anchoredVectorMoment u p g - anchoredVectorMoment u p h := by
  ext γ
  change ∫ w, p w * anchoredFeature u w γ * (g w - h w) ∂cubeVolume d = _
  simp [mul_sub]
  have anchoredVectorMoment_integrable (g) (hg : ContinuousOn g (unitCube d)) : Integrable (fun w => p w * anchoredFeature u w γ * g w) (cubeVolume d) := by
    have hc : ContinuousOn (fun w => anchoredFeature u w γ * g w) _ :=
      ((anchoredMonomial_continuous γ).comp (continuous_id.sub continuous_const)).continuousOn.mul hg
    have hi := ContinuousOn.integrableOn_compact (μ := volume) (unitCube_isCompact d) hc
    convert hi.bdd_mul hpmeas.aestronglyMeasurable
      (hp.mono fun w hw => by rw [Real.norm_eq_abs, abs_of_nonneg hw.1]; linarith) using 1
    · ring
    rfl
  exact integral_sub (anchoredVectorMoment_integrable g hg)
    (anchoredVectorMoment_integrable h hh)

/-- A uniform coefficient-error constant derived from density bounds and the
known Gram. The approximation premise is solely a genuine polynomial residual. -/
theorem anchoredPopulationFit_coefficient_error [Nonempty (AnchoredIndex d ℓ)]
    (a b) (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ D, 0 < D ∧ ∀ u ∈ unitCube d, ∀ p g,
      Measurable p → (∀ᵐ w ∂cubeVolume d, a ≤ p w ∧ p w ≤ b) →
      ContinuousOn g (unitCube d) → ∀ c,
      ∀ R, 0 ≤ R → (∀ w ∈ unitCube d, |g w - anchoredFitPolynomial u c w| ≤ R) →
      ‖(EuclideanSpace.equiv (AnchoredIndex d ℓ) ℝ).symm (anchoredPopulationFit u p g - c)‖ ≤ D * R := by
  obtain ⟨cB, CB, hcB, hCB, hGram⟩ := anchoredGram_uniform_bounds (d := d) (ℓ := ℓ)
  let D := max 1 (Real.sqrt (Fintype.card (AnchoredIndex d ℓ)) * b / (a * cB))
  use D, by positivity
  intro u hu p g hpmeas hp hg c R hR hres
  have heq : anchoredDensityGram u p *ᵥ (anchoredPopulationFit u p g - c) =
    anchoredVectorMoment u p (g - anchoredFitPolynomial u c) := by
    rw [Matrix.mulVec_sub, anchoredPopulationFit_normal_equation u p g hpmeas a b ha hp,
      anchoredVectorMoment_sub u p g _ hpmeas b
        (hp.mono (by grind)) hg
        ((by
          apply continuous_finsetSum
          intro γ _
          exact ((anchoredMonomial_continuous γ).comp (continuous_id.sub continuous_const)).const_mul _ : Continuous (anchoredFitPolynomial u c))).continuousOn,
      (by
        classical
        ext γ
        unfold anchoredVectorMoment anchoredFitPolynomial
        simp [Finset.mul_sum]
        rw [integral_finsetSum]
        · change ∑ δ, ∫ w, p w * anchoredFeature u w γ * (c δ * anchoredFeature u w δ)
            ∂cubeVolume d = ∑ δ, anchoredDensityGram u p γ δ * c δ
          congr! with δ
          have he : (fun w => p w * anchoredFeature u w γ * (c δ * anchoredFeature u w δ)) =
              fun w => p w * (anchoredFeature u w γ * anchoredFeature u w δ) * c δ := by
            grind
          rw [he, integral_mul_const]
          rfl
        · intro δ _
          have he : (fun w => p w * anchoredFeature u w γ * (c δ * anchoredFeature u w δ)) =
              fun w => p w * (anchoredFeature u w γ * anchoredFeature u w δ) * c δ := by
            grind
          exact he ▸ (anchoredDensityGram_product_integrable u p hpmeas b ((hp.mono (by grind))) γ δ).mul_const _ : anchoredVectorMoment u p (anchoredFitPolynomial u c) = anchoredDensityGram u p *ᵥ c)]
  have anchoredDensityGram_solve_norm_bound (e r) (her : anchoredDensityGram u p *ᵥ e = r) : ‖(EuclideanSpace.equiv _ ℝ).symm e‖ ≤
    ‖(EuclideanSpace.equiv (AnchoredIndex d ℓ) ℝ).symm r‖ / (a * cB) := by
    let E := (EuclideanSpace.equiv _ ℝ).symm e
    let R := (EuclideanSpace.equiv _ ℝ).symm r
    have hinner : e ⬝ᵥ r ≤ ‖E‖ * ‖R‖ := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, E, R]
        using real_inner_le_norm E R
    have hcoer : a * cB * ‖E‖ ^ 2 ≤ e ⬝ᵥ r := by
      calc
        _ = _ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (((fun v => (hGram u hu v).1)) E) ha.le
        _ ≤ _ := by simpa [anchoredQuadratic, her, E] using (anchoredDensityGram_quadratic_bounds u p hpmeas a b ha.le hp e).1
    by_cases he : ‖E‖ = 0
    · rw [he]; positivity
    · have hpos : 0 < ‖E‖ := by positivity
      apply (le_div_iff₀ (by positivity)).2
      nlinarith
  have he := anchoredDensityGram_solve_norm_bound
     _ _ heq
  have hr := anchoredVectorMoment_norm_bound (ℓ := ℓ) u hu p _
    b R hb hR (hp.mono fun w hw => ⟨ha.le.trans hw.1, hw.2⟩) hres
  apply he.trans
  calc
    _ ≤ Real.sqrt _ * (b * R) / (a * cB) :=
      div_le_div_of_nonneg_right hr (mul_pos ha hcB).le
    _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hR

theorem anchoredFitPolynomial_sub (u w)
    (c e : AnchoredIndex d ℓ → ℝ) :
    anchoredFitPolynomial u (c - e) w = anchoredFitPolynomial u c w - anchoredFitPolynomial u e w := by
  simp [anchoredFitPolynomial, sub_mul]

/-- The coefficient estimate yields the spatial Lipschitz-at-anchor error term
needed by the actual population fit, without an assumed fitted-coefficient bound. -/
theorem anchoredPopulationFit_pointwise_error [Nonempty (AnchoredIndex d ℓ)]
    (a b) (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ D, 0 < D ∧ ∀ u ∈ unitCube d, ∀ p g,
      Measurable p → (∀ᵐ v ∂cubeVolume d, a ≤ p v ∧ p v ≤ b) →
      ContinuousOn g (unitCube d) → ∀ c : AnchoredIndex d ℓ → ℝ,
      ∀ R, 0 ≤ R → (∀ v ∈ unitCube d, |g v - anchoredFitPolynomial u c v| ≤ R) →
      ∀ w ∈ unitCube d,
      |g w - anchoredFitPolynomial u (anchoredPopulationFit (ℓ := ℓ) u p g) w| ≤
        |g w - anchoredFitPolynomial u c w| + D * R * euclideanNorm (w - u) := by
  obtain ⟨D, hD, hfit⟩ := anchoredPopulationFit_coefficient_error (d := d) (ℓ := ℓ) a b ha hb
  let E := max 1 (Fintype.card (AnchoredIndex d ℓ) * D)
  use E, by positivity
  intro u hu p g hpmeas hp hg c R hR hres w hw
  have hcoeff := hfit u hu p g hpmeas hp hg c R hR hres
  have hnonneg : 0 ≤ euclideanNorm (w - u) := by unfold euclideanNorm; positivity
  have habs : |anchoredFitPolynomial u (anchoredPopulationFit u p g - c) w| ≤
      E * R * euclideanNorm (w - u) := by
    apply ((by
      calc
        _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _γ : AnchoredIndex d ℓ,
            ‖(EuclideanSpace.equiv _ ℝ).symm (anchoredPopulationFit u p g - c)‖ * euclideanNorm _ := by
          gcongr with γ
          rw [abs_mul]
          apply mul_le_mul _ ((by
            apply anchoredMonomial_abs_le_euclideanNorm
            intro i
            change |w i - u i| ≤ 1
            rw [abs_le]
            constructor <;> linarith [(hu i).1, (hu i).2, (hw i).1, (hw i).2]))
            (abs_nonneg _) (norm_nonneg _)
          exact PiLp.norm_apply_le ((EuclideanSpace.equiv _ ℝ).symm (anchoredPopulationFit u p g - c)) γ
        _ = _ := by simp; ring : |anchoredFitPolynomial u (anchoredPopulationFit u p g - c) w| ≤ Fintype.card (AnchoredIndex d ℓ) *
      ‖(EuclideanSpace.equiv (AnchoredIndex d ℓ) ℝ).symm (anchoredPopulationFit u p g - c)‖ * euclideanNorm (w - u))).trans
    calc
      _ ≤ Fintype.card _ * (D * R) * euclideanNorm _ := by
        gcongr
      _ = Fintype.card _ * D * R * euclideanNorm _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hR) hnonneg
  have heq : g w - anchoredFitPolynomial u (anchoredPopulationFit (ℓ := ℓ) u p g) w =
      g w - anchoredFitPolynomial u c w -
        anchoredFitPolynomial u (anchoredPopulationFit u p g - c) w := by
    rw [anchoredFitPolynomial_sub]
    ring
  grind
end

section
open Matrix MvPolynomial
open scoped Matrix.Norms.L2Operator
def dyadicRegressionDifference (θ : RegressionParameter d) (j : ℕ)
    (x : Covariate d) : Covariate d → ℝ :=
  fun w => θ.regression (dyadicCellAffine j x w) - θ.regression x

/-- The actual local fit, formed from original-law response and density means. -/
def dyadicPopulationFit (θ : RegressionParameter d) (j : ℕ)
    (x : Covariate d) : AnchoredIndex d ℓ → ℝ :=
  (dyadicPopulationGram θ j x)⁻¹ *ᵥ
    (dyadicResponseMoment θ j x - θ.regression x • dyadicConstantMoment θ j x)

theorem dyadicCellAffine_continuous (j) (x : Covariate d) :
    Continuous (dyadicCellAffine j x) := by
  apply continuous_pi
  intro i
  exact continuous_const.add (by fun_prop)

theorem dyadicCellAffine_mem_cube (j x w)
    (hw : w ∈ unitCube d) : dyadicCellAffine j x w ∈ unitCube d := by
  apply gridClosedBox_subset_cube (2 ^ j) (by positivity) _
  change w ∈ gridAffine _ _ ⁻¹' gridClosedBox _ _
  rwa [gridAffine_preimage_box _ (by positivity) _]

theorem dyadicCellAffine_difference (j) (x w : Covariate d) :
    dyadicCellAffine j x w - x = ((2 : ℝ) ^ j)⁻¹ • (w - dyadicNormalizedAnchor j x) := by
  funext i
  simp [dyadicCellAffine, gridAffine, dyadicNormalizedAnchor, gridNormalizedAnchor]
  have hk : (2 : ℝ) ^ j ≠ 0 := by positivity
  grind

theorem admissible_regression_continuousOn_cube (C θ) (hθ : Admissible C θ) :
    ContinuousOn θ.regression (unitCube d) := by
  obtain ⟨F, hF, hreg, hNorm⟩ := hθ.2.2.2.2.1
  exact (hreg.continuousOn.mono C.cube_subset).congr fun x hx => by grind

theorem dyadicRegressionDifference_continuousOn (C θ) (hθ : Admissible C θ) (j x) :
    ContinuousOn (dyadicRegressionDifference θ j x) (unitCube d) := ((admissible_regression_continuousOn_cube C θ hθ).comp
    (dyadicCellAffine_continuous j x).continuousOn (dyadicCellAffine_mem_cube j x)).sub continuousOn_const

theorem dyadicPopulationFit_eq_normalized (C θ) (hθ : Admissible C θ) (j) (x : Covariate d) :
    dyadicPopulationFit (ℓ := ℓ) θ j x = anchoredPopulationFit (dyadicNormalizedAnchor j x)
      (dyadicNormalizedDensity θ j x) (dyadicRegressionDifference θ j x) := by
  unfold dyadicPopulationFit anchoredPopulationFit
  rw [dyadicPopulationGram_eq_normalized C θ hθ,
    dyadicResponseMoment_eq_normalized C θ hθ, dyadicConstantMoment_eq_normalized C θ hθ]
  congr 1
  rw [show dyadicRegressionDifference θ j x =
    θ.regression ∘ dyadicCellAffine j x - fun _ => θ.regression x by rfl,
    anchoredVectorMoment_sub _ _ _ _ (dyadicNormalizedDensity_measurable C θ hθ j x)
      C.densityUpper ((dyadicNormalizedDensity_bounds C θ hθ j x).mono
    fun w hw => ⟨C.densityLower_pos.le.trans hw.1, hw.2⟩) ((admissible_regression_continuousOn_cube C θ hθ).comp
      (dyadicCellAffine_continuous j x).continuousOn (dyadicCellAffine_mem_cube j x)) continuousOn_const]
  congr 1
  ext γ
  change θ.regression x * ∫ w, dyadicNormalizedDensity θ j x w *
    anchoredFeature _ w γ * 1 ∂cubeVolume d =
      ∫ w, dyadicNormalizedDensity θ j x w *
        anchoredFeature _ w γ * θ.regression x ∂cubeVolume d
  rw [integral_mul_const]
  rw [integral_mul_const]
  ring
end

section
open Matrix MvPolynomial
open scoped Matrix.Norms.L2Operator

def rowIncrementPolynomial (r a b T y m) (row : Fin r → ℝ) :=
  ∑ i, C (row i) * incrementFinPolynomial r a b T y m i

theorem rowIncrementPolynomial_eval (r a b T y m row z) :
    eval z (rowIncrementPolynomial r a b T y m row) = incrementFinScalar r a b T y m row z := by
  simp [rowIncrementPolynomial, incrementFinScalar, incrementFinVector, dotProduct]

theorem rowIncrementPolynomial_degree (r) [NeZero r] (a b T y m row) :
    (rowIncrementPolynomial r a b T y m row).totalDegree ≤ m + r + 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_mul _ _).trans
  simpa [incrementFinPolynomial] using
    (totalDegree_rename_le _ _).trans (incrementEntryPolynomial_degree r a b T y m i)

theorem anchoredFinNormalizedGram_one (u : Covariate d) :
    anchoredFinNormalizedGram (ℓ := ℓ) u (fun _ => 1) = 1 := by
  have hG : anchoredDensityGram (ℓ := ℓ) u (fun _ => 1) = anchoredGram u := by
    ext γ δ
    simp [anchoredDensityGram, anchoredGram]
  unfold anchoredFinNormalizedGram
  rw [hG, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (anchoredGram_posDef u).isUnit)]
  simp

theorem uniform_domain_admissible_dyadicFinPilotMoments_uniform_bound (C : ModelConstants d) :
    ∃ W, 0 < W ∧ ∀ Udom, ∀ θ, Admissible (C.withDomain Udom) θ →
      ∀ j, ∀ x ∈ unitCube d, ∀ t,
        ‖dyadicFinPilotMoments (ℓ := C.order) θ j x t‖ ≤ W := by
  obtain ⟨W, hW, hb⟩ := anchoredFinMomentFamilies_uniform_bound
    C.densityUpper C.holderBound (zero_le_one.trans C.one_lt_densityUpper.le) C.holderBound_pos.le
  refine ⟨W, hW, ?_⟩
  intro Udom θ hθ j x hx t
  rw [(by
    funext t i
    exact dyadicFinPilotMoments_eq_normalized (C.withDomain Udom) θ hθ j x hx t i : dyadicFinPilotMoments (ℓ := C.order) θ j x = anchoredFinMomentFamilies
    (dyadicNormalizedAnchor j x) (dyadicNormalizedDensity θ j x)
    (θ.regression ∘ dyadicCellAffine j x))]
  exact hb _ (gridNormalizedAnchor_mem_cube _ _ x hx) _ _
    ((dyadicNormalizedDensity_bounds _ θ hθ j x).mono
      fun w hw => ⟨C.densityLower_pos.le.trans hw.1, hw.2⟩)
    (fun w hw => admissible_regression_value_bound _ θ hθ _ (dyadicCellAffine_mem_cube j x w hw)) t

theorem dyadicIncrementRawMean_eq_with_virtual_parent (C θ) (hθ : Admissible C θ) (j x) (hx : x ∈ unitCube d) :
    dyadicIncrementRawMean θ j x = fun a =>
      incrementValuation
        (anchoredFinNormalizedGram (dyadicNormalizedAnchor j x) (dyadicNormalizedDensity θ j x))
        (anchoredFinNormalizedGram (dyadicNormalizedAnchor (j - 1) x)
          (if j = 0 then fun _ => 1 else dyadicNormalizedDensity θ (j - 1) x))
        (dyadicFinPilotMoments θ j x) (if j = 0 then 0 else dyadicFinPilotMoments θ (j - 1) x)
        ((Fintype.equivFin (incrementVariables (anchoredDimension d ℓ))).symm a) := by
  rw [dyadicIncrementRawMean_eq_population C θ hθ j x hx]
  unfold dyadicIncrementPopulation
  rw [dyadicFinPilotGram_eq_normalized C θ hθ j x]
  by_cases hj : j = 0
  · simp [hj, anchoredFinNormalizedGram_one]
  · simp [hj]
    rw [dyadicFinPilotGram_eq_normalized C θ hθ _ x]

/-- Uniform-domain U5(4) after arbitrary scalar feature-row postcomposition.
The constants precede the domain and all polynomial/derivative orders. -/
theorem uniform_domain_admissible_dyadic_increment_all_derivative_bound (C : ModelConstants d)
    [Nonempty (AnchoredIndex d C.order)] (Y) (hY : 0 ≤ Y) :
    ∃ D A, 0 < D ∧ 0 < A ∧
      ∀ Udom, ∀ θ, Admissible (C.withDomain Udom) θ →
      ∀ j, ∀ x ∈ unitCube d, ∀ y, |y| ≤ Y → ∀ m k,
      ∀ row,
        ‖iteratedFDeriv ℝ k
          (incrementFinScalar _ C.densityLower C.densityUpper
            (anchoredFinTransport d C.order) y m row)
          (dyadicIncrementRawMean θ j x)‖ ≤
          (∑ i, |row i|) * D * k.factorial * A ^ k := by
  obtain ⟨D, A, hD, hA, hder⟩ := (by
    obtain ⟨W, hW, hmom⟩ := uniform_domain_admissible_dyadicFinPilotMoments_uniform_bound C
    obtain ⟨B, A, hB, hA, hder⟩ := anchored_population_inverse_derivatives
      (d := d) (ℓ := C.order) C.densityLower C.densityUpper W Y C.densityLower_pos
      (C.densityLower_lt_one.trans C.one_lt_densityUpper) hW.le hY
    use B, A, hB, hA
    intro Udom θ hθ j x hx y hy m k directions
    let q := if j = 0 then fun _ => 1 else dyadicNormalizedDensity θ (j - 1) x
    have hqm : Measurable q := by
      by_cases hj : j = 0 <;> simpa [q, hj] using dyadicNormalizedDensity_measurable _ θ hθ _ x
    have hV (t : Bool) : ‖(if j = 0 then (0 : Bool → Fin (anchoredDimension d C.order) → ℝ)
        else dyadicFinPilotMoments θ (j - 1) x) t‖ ≤ W := by
      by_cases hj : j = 0
      · simpa [hj] using hW.le
      grind
    have hd := hder (dyadicNormalizedAnchor j x) (dyadicNormalizedAnchor _ x)
      (gridNormalizedAnchor_mem_cube _ _ x hx)
      (gridNormalizedAnchor_mem_cube (2 ^ (j - 1)) _ x hx)
      _ q
      (dyadicNormalizedDensity_measurable _ θ hθ j x) hqm
      (dyadicNormalizedDensity_bounds _ θ hθ j x) (by
      by_cases hj : j = 0
      · exact Filter.Eventually.of_forall (by grind [ModelConstants.withDomain])
      · simpa [q, hj, ModelConstants.withDomain] using dyadicNormalizedDensity_bounds _ θ hθ _ x)
      (dyadicFinPilotMoments θ j x) _
      (by grind) hV y hy m k directions
    rwa [← dyadicIncrementRawMean_eq_with_virtual_parent _ θ hθ j x hx] at hd : ∃ D A, 0 < D ∧ 0 < A ∧
    ∀ Udom, ∀ θ, Admissible (C.withDomain Udom) θ →
    ∀ j, ∀ x ∈ unitCube d, ∀ y, |y| ≤ Y → ∀ m k,
    ∀ directions,
      ‖iteratedFDeriv ℝ k
        (incrementFinVector _ C.densityLower C.densityUpper
          (anchoredFinTransport d C.order) y m)
        (dyadicIncrementRawMean θ j x) directions‖ ≤
        D * k.factorial * A ^ k * ∏ i, ‖directions i‖)
  use D, A, hD, hA
  intro Udom θ hθ j x hx y hy m k row
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro directions
  rw [incrementFinScalar_iteratedFDeriv]
  calc
    _ ≤ _ := (rowFunctional row).le_opNorm _
    _ ≤ _ :=
      mul_le_mul ((by
        apply ContinuousLinearMap.opNorm_le_bound
        · positivity
        intro z
        rw [rowFunctional_apply]
        calc
          _ ≤ _ := norm_sum_le _ _
          _ ≤ ∑ i, |row i| * ‖z‖ := by
            gcongr with i
            simpa using mul_le_mul_of_nonneg_left (norm_le_pi_norm z i) (abs_nonneg _)
          _ = _ := by rw [Finset.sum_mul] : ‖rowFunctional row‖ ≤ ∑ i, |row i|)) (hder Udom θ hθ j x hx y hy m k directions) (norm_nonneg _) (by positivity)
    _ = _ := by ring

def dyadicPolynomialPilot (C : ModelConstants d) (n j x y m row)
    (z : Fin n → Observation d) :=
  RoughRegime.Upper.polynomialLift
    (rowIncrementPolynomial _ C.densityLower C.densityUpper
      (anchoredFinTransport d C.order) y m row)
    (fun i z => dyadicIncrementRawVector j x (z i)) z

/-- The concrete coefficient lift is L² and exactly unbiased at its genuine
population polynomial, even though the observed responses are unbounded. -/
theorem dyadicPolynomialPilot_moment_facts (C)
    [Nonempty (AnchoredIndex d C.order)] (θ) (hθ : Admissible C θ)
    (n j x) (hx : x ∈ unitCube d) (y m row)
    (hdegree : m + anchoredDimension d C.order + 1 ≤ n) :
    MemLp (dyadicPolynomialPilot C n j x y m row) 2 (sampleLaw θ n) ∧
    ∫ z, dyadicPolynomialPilot C n j x y m row z ∂sampleLaw θ n =
      incrementFinScalar _ C.densityLower C.densityUpper
        (anchoredFinTransport d C.order) y m row (dyadicIncrementRawMean θ j x) := by
  let := sampleLaw_isProbability C θ hθ n
  obtain ⟨hind, hmeas, hid, hL2, hmean⟩ := dyadicIncrementRawVector_sample_facts C θ hθ j x hx
  refine ⟨LiftL2.polynomialLift_memLp_two_l2 _ _ (dyadicIncrementRawMean θ j x)
    (by simp [rowIncrementPolynomial_degree]) hdegree hind hmeas hL2, ?_⟩
  rw [← rowIncrementPolynomial_eval]
  exact LiftL2.polynomialLift_expectation_l2 _ _ _
    (by simp [rowIncrementPolynomial_degree]) hdegree hind hmeas hid hL2 hmean

theorem dyadicPolynomialPilot_variance_of_derivative (C)
    [Nonempty (AnchoredIndex d C.order)] (θ) (hθ : Admissible C θ)
    (D A) (hD : 0 < D) (hA : 0 < A)
    (hder : ∀ j, ∀ x ∈ unitCube d, ∀ y, |y| ≤ C.holderBound → ∀ m k,
      ∀ row,
        ‖iteratedFDeriv ℝ k (incrementFinScalar _
          C.densityLower C.densityUpper (anchoredFinTransport d C.order) y m row)
          (dyadicIncrementRawMean θ j x)‖ ≤ (∑ i, |row i|) * D * k.factorial * A ^ k) :
    ∀ n j,
      ∀ x ∈ unitCube d, ∀ y, |y| ≤ C.holderBound → ∀ m,
      ∀ row,
      m + anchoredDimension d C.order + 1 ≤ n →
      ∀ Λ, 0 < Λ → Λ ≤ (n : ℝ) - (m + anchoredDimension d C.order + 1) + 1 →
        variance (dyadicPolynomialPilot C n j x y m row) (sampleLaw θ n) ≤
          ((∑ i, |row i|) * D) ^ 2 *
            ∑ t : Fin (m + anchoredDimension d C.order + 1),
              (t.val + 1).factorial *
                (A ^ 2 * (Fintype.card (incrementVariables (anchoredDimension d C.order)) *
                  preconditionedPilotMomentConstant C C.order * dyadicPilotScale d j) / Λ) ^ (t.val + 1) := by
  intro n j x hx y hy m row hdegree Λ hΛ hΛn
  let := sampleLaw_isProbability C θ hθ n
  let F := rowIncrementPolynomial _ C.densityLower C.densityUpper
    (anchoredFinTransport d C.order) y m row
  let X i (z : Fin n → Observation d) := dyadicIncrementRawVector (ℓ := C.order) j x (z i)
  obtain ⟨hind, hmeas, hid, hL2, hmean⟩ := dyadicIncrementRawVector_sample_facts C θ hθ j x hx
  apply (LiftL2.polynomialLift_variance_le_raw_power_l2 F X _
    (rowIncrementPolynomial_degree _ _ _ _ _ _ _) hdegree hind hmeas hid hL2 hmean Λ hΛ
    (by grind)).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  have hFeval : (fun z => eval z F) = incrementFinScalar _
      C.densityLower C.densityUpper (anchoredFinTransport d C.order) y m row := by
    funext z
    exact rowIncrementPolynomial_eval _ _ _ _ _ _ _ _
  have hd : ‖iteratedFDeriv ℝ (t.val + 1) (fun z => eval z F) (dyadicIncrementRawMean θ j x)‖ ≤
      (∑ i, |row i|) * D * (t.val + 1).factorial * A ^ (t.val + 1) := by
    grind
  have hb := KernelMomentBounds.factorial_kernel_budget
    (iteratedFDeriv ℝ (t.val + 1) _ _)
    (fun i => X _) (hind.precomp (Fin.castLEEmb ((Nat.succ_le_of_lt t.isLt).trans hdegree)).injective) (by fun_prop)
    fun i a => by tauto (Fintype.card (incrementVariables (anchoredDimension d C.order)) *
    preconditionedPilotMomentConstant C C.order * dyadicPilotScale d j) _ A Λ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (preconditionedPilotMomentConstant_pos C _).le)
      (dyadicPilotScale_pos _ _).le) (mul_nonneg (Finset.sum_nonneg (by simp)) hD.le) hA.le hΛ
    (fun i => dyadicIncrementRawVector_sample_second_le C θ hθ j x hx _) hd
  linarith

end

section
open Matrix
open scoped Matrix.Norms.L2Operator
abbrev DyadicGlobalDimension (d ℓ j) :=
  Fintype.card (PilotBasisIndex (Fintype.card (DyadicPilotLabelIndex d j)) d (2 * ℓ))

abbrev IncrementGlobalIndex (d ℓ j) :=
  Unit ⊕ Fin (DyadicGlobalDimension d ℓ j) ⊕ Fin (DyadicGlobalDimension d ℓ (j - 1))

def incrementGlobalFeature (j) (a : IncrementGlobalIndex d ℓ j)
    (z : Observation d) :=
  match a with
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl i) => pilotRawVector (dyadicPilotLabel j) z i
  | Sum.inr (Sum.inr i) => pilotRawVector (dyadicPilotLabel _) z i

def incrementGlobalVector (j) (z : Observation d) :
    Fin (Fintype.card (IncrementGlobalIndex d ℓ j)) → ℝ :=
  fun a => incrementGlobalFeature j ((Fintype.equivFin _).symm a) z

def incrementGlobalMean (θ : RegressionParameter d) (j) :
    Fin (Fintype.card (IncrementGlobalIndex d ℓ j)) → ℝ :=
  fun a => ∫ z, incrementGlobalVector j z a ∂observationLaw θ

theorem incrementGlobalFeature_measurable (j)
    (a : IncrementGlobalIndex d ℓ j) : Measurable (incrementGlobalFeature j a) := by
  cases a with
  | inl _ => exact measurable_const
  | inr a =>
    cases a <;> exact pilotBasisFeature_measurable _ (dyadicPilotLabel_measurable _) _

theorem incrementGlobalVector_measurable (j) :
    Measurable (incrementGlobalVector (d := d) (ℓ := ℓ) j) :=
  measurable_pi_iff.mpr fun _ => incrementGlobalFeature_measurable j _

theorem incrementGlobalFeature_memLp_two (C θ) (hθ : Admissible C θ) (j)
    (a : IncrementGlobalIndex d ℓ j) : MemLp (incrementGlobalFeature j a) 2 (observationLaw θ) := by
  let := observationLaw_isProbability C θ hθ
  cases a with
  | inl _ => exact memLp_const _
  | inr a =>
    cases a <;> exact pilotBasisFeature_memLp_two C θ hθ _ (dyadicPilotLabel_measurable _) _

def incrementGlobalCurrent (j) :
    (Fin (Fintype.card (IncrementGlobalIndex d ℓ j)) → ℝ) →L[ℝ]
      Fin (DyadicGlobalDimension d ℓ j) → ℝ :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj
    (Fintype.equivFin (IncrementGlobalIndex d ℓ j) (Sum.inr (Sum.inl i)))

def incrementGlobalParent (j) :
    (Fin (Fintype.card (IncrementGlobalIndex d ℓ j)) → ℝ) →L[ℝ]
      Fin (DyadicGlobalDimension d ℓ (j - 1)) → ℝ :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj
    (Fintype.equivFin (IncrementGlobalIndex d ℓ j) (Sum.inr (Sum.inr i)))

def incrementGlobalOne (j) :
    (Fin (Fintype.card (IncrementGlobalIndex d ℓ j)) → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (Fintype.equivFin (IncrementGlobalIndex d ℓ j) (Sum.inl ()))

@[simp] theorem incrementGlobalCurrent_raw (j) (z : Observation d) :
    incrementGlobalCurrent j (incrementGlobalVector j z) =
      pilotRawVector (ℓ := 2 * ℓ) (dyadicPilotLabel j) z := by
  simp [incrementGlobalCurrent, incrementGlobalVector, incrementGlobalFeature]

@[simp] theorem incrementGlobalParent_raw (j) (z : Observation d) :
    incrementGlobalParent j (incrementGlobalVector j z) =
      pilotRawVector (ℓ := 2 * ℓ) (dyadicPilotLabel _) z := by
  simp [incrementGlobalParent, incrementGlobalVector, incrementGlobalFeature]

@[simp] theorem incrementGlobalOne_raw (j) (z : Observation d) :
    incrementGlobalOne (ℓ := ℓ) j (incrementGlobalVector j z) = 1 := by
  simp [incrementGlobalOne, incrementGlobalVector, incrementGlobalFeature]

def preconditionedPilotCoordinate (j) (x : Covariate d)
    (a : LocalPilotIndex d ℓ) : (Fin (DyadicGlobalDimension d ℓ j) → ℝ) →L[ℝ] ℝ :=
  ∑ β : AnchoredIndex d ℓ, (dyadicKnownGram j x)⁻¹ (localPilotRow a) β •
    dyadicPilotCoordinate j x (localPilotReplaceRow a β)

@[simp] theorem preconditionedPilotCoordinate_raw (j x)
    (a : LocalPilotIndex d ℓ) (z) :
    preconditionedPilotCoordinate j x a (pilotRawVector (dyadicPilotLabel j) z) =
      preconditionedPilotFeature j x a z := by
  simp [preconditionedPilotCoordinate, preconditionedPilotFeature, dyadicPilotCoordinate_raw_apply]

def incrementPilotFreeCoordinate (j x)
    (a : incrementVariables (anchoredDimension d ℓ)) :=
  match a with
  | Sum.inl (Sum.inl it) =>
    (preconditionedPilotCoordinate j x (Sum.inl (anchoredFinIndex it.1, anchoredFinIndex it.2))).comp
      (incrementGlobalCurrent j)
  | Sum.inl (Sum.inr it) =>
    if j = 0 then if it.2.1 = it.2.2 then incrementGlobalOne j else 0 else
      (preconditionedPilotCoordinate _ x (Sum.inl (anchoredFinIndex it.2.1, anchoredFinIndex it.2.2))).comp
        (incrementGlobalParent j)
  | Sum.inr pri =>
    if pri.1 && j == 0 then 0 else
      if pri.1 then
        (preconditionedPilotCoordinate _ x
          (if pri.2.1 then Sum.inr (Sum.inr (anchoredFinIndex pri.2.2))
            else Sum.inr (Sum.inl (anchoredFinIndex pri.2.2)))).comp (incrementGlobalParent j)
      else
        (preconditionedPilotCoordinate j x
          (if pri.2.1 then Sum.inr (Sum.inr (anchoredFinIndex pri.2.2))
            else Sum.inr (Sum.inl (anchoredFinIndex pri.2.2)))).comp (incrementGlobalCurrent j)

def incrementPilotCoordinate (j) (x : Covariate d) :
    (Fin (Fintype.card (IncrementGlobalIndex d ℓ j)) → ℝ) →L[ℝ]
      Fin (Fintype.card (incrementVariables (anchoredDimension d ℓ))) → ℝ :=
  ContinuousLinearMap.pi fun a => incrementPilotFreeCoordinate j x
    ((Fintype.equivFin _).symm a)

@[simp] theorem incrementPilotCoordinate_raw (j x)
    (z : Observation d) :
    incrementPilotCoordinate j x (incrementGlobalVector j z) = dyadicIncrementRawVector (ℓ := ℓ) j x z := by
  funext a
  have incrementPilotFreeCoordinate_raw (a : incrementVariables (anchoredDimension d ℓ)) : incrementPilotFreeCoordinate j x a (incrementGlobalVector j z) = dyadicIncrementFeature j x a z := by
    cases a with
    | inl a =>
      cases a with
      | inl a =>
        simp [incrementPilotFreeCoordinate, dyadicIncrementFeature]
      | inr a =>
        by_cases hj : j = 0 <;> by_cases hit : a.2.1 = a.2.2 <;> simp [incrementPilotFreeCoordinate, dyadicIncrementFeature, hj, hit]
    | inr a =>
      rcases a with ⟨parent, response, i⟩
      cases parent <;> cases response <;> by_cases hj : j = 0
      all_goals simp [incrementPilotFreeCoordinate, dyadicIncrementFeature, hj]
  exact incrementPilotFreeCoordinate_raw _

/-- Actual original-law population integration commutes with the exact
global-coordinate map. This is the common mean needed by field covariance. -/
theorem incrementPilotCoordinate_mean (C θ) (hθ : Admissible C θ) (j) (x : Covariate d) :
    incrementPilotCoordinate (ℓ := ℓ) j x (incrementGlobalMean θ j) = dyadicIncrementRawMean θ j x := by
  let := observationLaw_isProbability C θ hθ
  have hi := (KernelMomentBounds.vector_memLp_two (incrementGlobalVector (ℓ := ℓ) j)
    (incrementGlobalVector_measurable j) fun a => incrementGlobalFeature_memLp_two C θ hθ j _).integrable (by norm_num)
  have hm : ∫ z, incrementGlobalVector (ℓ := ℓ) j z ∂observationLaw θ = incrementGlobalMean θ j := by
    funext a
    exact ((ContinuousLinearMap.proj a :
      (Fin _ → ℝ) →L[ℝ] ℝ).integral_comp_comm hi).symm
  rw [← hm, ← (incrementPilotCoordinate j x).integral_comp_comm hi]
  funext a
  simpa [dyadicIncrementRawMean] using ((ContinuousLinearMap.proj a :
    (Fin _ → ℝ) →L[ℝ] ℝ).integral_comp_comm
    ((incrementPilotCoordinate j x).integrable_comp hi)).symm

theorem incrementGlobalVector_sample_facts (C θ) (hθ : Admissible C θ) (j) :
    iIndepFun (fun i z => incrementGlobalVector (ℓ := ℓ) j (z i)) (sampleLaw θ n) ∧
    (∀ i, Measurable fun z : Fin n → Observation d => incrementGlobalVector (ℓ := ℓ) j (z i)) ∧
    (∀ i t, IdentDistrib
      (fun z => incrementGlobalVector j (z i))
      (fun z => incrementGlobalVector (ℓ := ℓ) j (z t)) (sampleLaw θ n) (sampleLaw θ n)) ∧
    (∀ (i) a, MemLp (fun z => incrementGlobalVector (ℓ := ℓ) j (z i) a)
      2 (sampleLaw θ n)) ∧
    ∀ (i) a, ∫ z : Fin n → Observation d, incrementGlobalVector (ℓ := ℓ) j (z i) a ∂sampleLaw θ n =
      incrementGlobalMean θ j a := by
  let := observationLaw_isProbability C θ hθ
  have hm := incrementGlobalVector_measurable (d := d) (ℓ := ℓ) j
  have hp i : MeasurePreserving _
      (sampleLaw θ n) _ := measurePreserving_eval _ i
  refine ⟨iIndepFun_pi (by fun_prop),
    by fun_prop, ?_, ?_, ?_⟩
  · intro i t
    have ht : IdentDistrib _
        _ _ _ :=
      ⟨(hp i).aemeasurable, (hp t).aemeasurable, (hp i).map_eq.trans (hp t).map_eq.symm⟩
    exact ht.comp hm
  · intro i a
    exact (incrementGlobalFeature_memLp_two C θ hθ j _).comp_measurePreserving (hp i)
  · intro i a
    exact integral_comp_eval
      (incrementGlobalFeature_measurable j
        _).aestronglyMeasurable
end

section
attribute [local instance] Classical.propDecidable
section Partition
variable {X B : Type*} [MeasurableSpace X] [Fintype B] [MeasurableSpace B]
  [MeasurableSingletonClass B] [MeasurableEq B]
  (μ : Measure X) [IsProbabilityMeasure μ] (label : X → B) (hlabel : Measurable label)
include hlabel

theorem finite_label_integral (g : B → ℝ) :
    ∫ x, g (label x) ∂μ = ∑ c, μ.real (label ⁻¹' {c}) * g c := by
  rw [← integral_map (μ := μ) hlabel.aemeasurable
    (measurable_of_countable g).aestronglyMeasurable, integral_fintype Integrable.of_finite]
  congr! with c hc
  rw [measureReal_def, Measure.map_apply hlabel (measurableSet_singleton c)]
  rfl

def sameLabelKernel (z : X × X) : ℝ := if label z.1 = label z.2 then 1 else 0

theorem sameLabelKernel_measurable : Measurable (sameLabelKernel label) :=
  Measurable.ite (by measurability)
    measurable_const measurable_const

theorem sameLabelKernel_memLp : MemLp (sameLabelKernel label) 2 (μ.prod μ) := by
  apply MemLp.of_bound (sameLabelKernel_measurable label hlabel).aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro z
  unfold sameLabelKernel
  split_ifs <;> norm_num

theorem sameLabelKernel_integral :
    ∫ z, sameLabelKernel label z ∂μ.prod μ = ∑ c, μ.real (label ⁻¹' {c}) ^ 2 := by
  rw [integral_prod _ ((sameLabelKernel_memLp μ label hlabel).integrable (by norm_num))]
  have sameLabelKernel_row (x) : ∫ y, sameLabelKernel label (x, y) ∂μ = μ.real (label ⁻¹' {label x}) := by
    have he : (fun y => sameLabelKernel label (x, y)) =
        (label ⁻¹' {label x}).indicator fun _ => 1 := by
      grind [sameLabelKernel, Set.indicator]
    rw [he, integral_indicator (by measurability)]
    simp
  simp_rw [sameLabelKernel_row]
  rw [finite_label_integral μ label hlabel fun c => μ.real (label ⁻¹' {c})]
  ring

end Partition

theorem finite_probability_second_moment_le [Fintype B]
    (p : B → ℝ) (cap) (hp : ∀ c, 0 ≤ p c) (hsum : ∑ c, p c = 1)
    (hcap : ∀ c, p c ≤ cap) : ∑ c, p c ^ 2 ≤ cap := by
  calc
    _ ≤ ∑ c, cap * p c := by
      gcongr with c hc
      nlinarith [mul_le_mul_of_nonneg_right (hcap c) (hp c)]
    _ = cap := by rw [← Finset.mul_sum, hsum, mul_one]

def regularGridCollisionMass (θ : RegressionParameter d) (k hk) :=
  ∑ c, regularGridProbability θ k hk c ^ 2

theorem regularGridCollisionMass_upper (C)
    (θ : RegressionParameter d) (hθ : Admissible C θ) (k hk) :
    regularGridCollisionMass θ k hk ≤ C.densityUpper / k ^ d :=
  finite_probability_second_moment_le _ _ (regularGridProbability_nonneg θ k hk)
    (regularGridProbability_sum C θ hθ k hk) (regularGridProbability_cap C θ hθ k hk)

end

section Partition
variable {X I : Type*} [MeasurableSpace X] [Fintype I] [MeasurableSpace I]
  [MeasurableSingletonClass I] [MeasurableEq I]
variable (μ : Measure X) [IsProbabilityMeasure μ] (label : X → I)

def partitionPairMeasure (weight) :=
  ENNReal.ofReal weight • (μ.prod μ).restrict {z | label z.1 = label z.2}

instance partitionPairMeasure_isFinite (weight : ℝ) :
    IsFiniteMeasure (partitionPairMeasure μ label weight) := by
  exact ((μ.prod μ).restrict _).smul_finite ENNReal.ofReal_ne_top

theorem partitionPairMeasure_integral (hlabel : Measurable label)
     (hw : 0 ≤ weight) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X × X → E) :
    ∫ z, f z ∂partitionPairMeasure μ label weight =
      weight • ∫ z, sameLabelKernel label z • f z ∂μ.prod μ := by
  have he : (fun z => sameLabelKernel label z • f z) =
      {z : X × X | label z.1 = label z.2}.indicator f := by
    funext z
    by_cases hz : label z.1 = label z.2 <;> simp [sameLabelKernel, hz]
  rw [partitionPairMeasure, integral_smul_measure, ENNReal.toReal_ofReal hw, he,
    integral_indicator (by measurability)]

theorem partitionPairMeasure_real_univ (hlabel : Measurable label)
     (hw : 0 ≤ weight) :
    (partitionPairMeasure μ label weight).real univ =
      weight * ∑ i : I, μ.real (label ⁻¹' {i}) ^ 2 := by
  have hi := partitionPairMeasure_integral μ label hlabel hw fun _ => (1 : ℝ)
  simp at hi
  rwa [sameLabelKernel_integral μ label hlabel] at hi

end Partition

def regularPairDesignMeasure (θ : RegressionParameter d) (k) (hk : 0 < k) :=
  ENNReal.ofReal (k ^ d) • ((designLaw θ).prod (designLaw θ)).restrict
    {z | regularGridCell k hk z.1 = regularGridCell k hk z.2}

theorem regularPairDesignMeasure_isFinite (C)
    (θ : RegressionParameter d) (hθ : Admissible C θ) (k hk) :
    IsFiniteMeasure (regularPairDesignMeasure θ k hk) := by
  let := designLaw_isProbability C θ hθ
  change IsFiniteMeasure (partitionPairMeasure _ _ _)
  infer_instance

theorem regularPairDesignMeasure_integral (C θ) (hθ : Admissible C θ) (k hk)
     [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Covariate d × Covariate d → E) :
    ∫ z, f z ∂regularPairDesignMeasure θ k hk =
      (k : ℝ) ^ d • ∫ z, sameLabelKernel (regularGridCell k hk) z • f z
        ∂(designLaw θ).prod (designLaw θ) := by
  let := designLaw_isProbability C θ hθ
  exact partitionPairMeasure_integral _ _
    (regular_grid_cell_measurable k hk) (by simp) f

theorem regularPairDesignMeasure_mass_bounds (C)
    (θ : RegressionParameter d) (hθ : Admissible C θ) (k hk) :
    1 ≤ (regularPairDesignMeasure θ k hk).real univ ∧
      (regularPairDesignMeasure θ k hk).real univ ≤ C.densityUpper := by
  rw [(by
    let := designLaw_isProbability C θ hθ
    exact partitionPairMeasure_real_univ _ _
      (regular_grid_cell_measurable k hk) (by simp) : (regularPairDesignMeasure θ k hk).real univ =
    k ^ d * regularGridCollisionMass θ k hk)]
  have hkp : 0 < (k : ℝ) ^ d := by positivity
  constructor
  · have h := mul_le_mul_of_nonneg_left ((by
    have hmass : 1 ≤ partitionPairMass (regularGridProbability θ k hk) := by simpa [partitionPairMass, (regularGridProbability_sum C θ hθ k hk)] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := (regularGridProbability θ k hk))
    simp only [partitionPairMass, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hmass
    exact (div_le_iff₀ (by positivity)).2 (by grind [regularGridCollisionMass]) : 1 / k ^ d ≤ regularGridCollisionMass θ k hk)) hkp.le
    grind
  · simpa [hkp.ne', mul_div_cancel₀] using mul_le_mul_of_nonneg_left (regularGridCollisionMass_upper C θ hθ k hk) hkp.le

theorem partitionPairMeasure_fst_le
    [MeasurableSpace X] [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] [MeasurableEq I]
    (μ) [IsProbabilityMeasure μ] (label : X → I) (hlabel : Measurable label)
     (hw : 0 ≤ weight) (hcap : 0 ≤ cap)
    (hmass : ∀ i, μ.real (label ⁻¹' {i}) ≤ cap) :
    (partitionPairMeasure μ label weight).map Prod.fst ≤ ENNReal.ofReal (weight * cap) • μ := by
  apply Measure.le_iff.2
  intro A hA
  have hC : MeasurableSet {z : X × X | label z.1 = label z.2} :=
    by measurability
  rw [Measure.map_apply measurable_fst hA, partitionPairMeasure, Measure.smul_apply, Measure.restrict_apply (measurable_fst hA), Measure.prod_apply ((measurable_fst hA).inter hC), ENNReal.ofReal_mul hw]
  change ENNReal.ofReal weight *
    ∫⁻ x, μ _ ∂μ ≤
      ENNReal.ofReal weight * ENNReal.ofReal cap * μ A
  have hi : ∫⁻ x, μ (Prod.mk x ⁻¹'
      (Prod.fst ⁻¹' A ∩ {z : X × X | label z.1 = label z.2})) ∂μ ≤
      ENNReal.ofReal cap * μ A := by
    exact LE.le.trans_eq (by
        gcongr with x
        by_cases hx : x ∈ A
        · have he : Prod.mk x ⁻¹'
              (Prod.fst ⁻¹' A ∩ {z : X × X | label z.1 = label z.2}) =
              label ⁻¹' {label x} := by
            grind
          have hb := ENNReal.ofReal_le_ofReal (hmass (label x))
          simp_all
        · have he : Prod.mk x ⁻¹'
              (Prod.fst ⁻¹' A ∩ {z : X × X | label z.1 = label z.2}) = ∅ := by
            grind
          simp_all) (lintegral_indicator_const hA _)
  calc
    _ ≤ ENNReal.ofReal weight * (ENNReal.ofReal cap * μ A) := by gcongr
    _ = _ := by ring

section
open Matrix
open scoped Matrix.Norms.L2Operator
theorem preconditionedPilotFeature_zero_off_cell (j x)
    (a : LocalPilotIndex d ℓ) (z) (hz : z.1 ∉ dyadicPilotCell j x) :
    preconditionedPilotFeature j x a z = 0 := by
  simp [preconditionedPilotFeature, dyadicPilotFeature, hz]

theorem dyadic_increment_raw_kernel_zero_off_parent (j x)
    (H : ContinuousMultilinearMap ℝ
      (fun _ => Fin (Fintype.card (incrementVariables (anchoredDimension d ℓ))) → ℝ) ℝ)
    (z : Fin k → Observation d) (i) (hz : (z i).1 ∉ dyadicPilotCell (j - 1) x) :
    H (fun t => dyadicIncrementRawVector j x (z t)) = 0 :=
  H.map_coord_zero i ((by
    have hj : j ≠ 0 := by
      intro h
      subst j
      apply hz
      change regularGridCell 1 (by positivity) (z i).1 = regularGridCell 1 (by positivity) x
      grind
    have hcur : (z i).1 ∉ dyadicPilotCell j x := fun h => hz (dyadicPilotCell_subset_parent j x h)
    funext a
    change dyadicIncrementFeature j x
      _ (z i) = 0
    generalize (Fintype.equivFin _).symm a = v
    grind [preconditionedPilotFeature_zero_off_cell, dyadicIncrementFeature]))

/-- Each actual parent-anchor block has weighted-pair mass at most
`p₊² / K_parent`, the localization gain required by U7. -/
theorem regularPairDesignMeasure_parent_block_mass (C θ) (hθ : Admissible C θ) (k hk j c) :
    (regularPairDesignMeasure θ k hk).real
      {w : Covariate d × Covariate d | regularGridCell (2 ^ (j - 1)) (by positivity) w.1 = c} ≤
        C.densityUpper ^ 2 / dyadicPilotScale d (j - 1) := by
  let := cubeVolume_isProbability d
  let A := regularGridCell _ (by positivity) ⁻¹' {c}
  have hmap : (regularPairDesignMeasure θ k hk).map Prod.fst ≤
    ENNReal.ofReal (C.densityUpper ^ 2) • cubeVolume d := by
    calc
      _ ≤ _ :=
        (by
          let := designLaw_isProbability C θ hθ
          have hkp : 0 < (k : ℝ) ^ d := by positivity
          have h := partitionPairMeasure_fst_le _ _
            (regular_grid_cell_measurable k hk) hkp.le
            (div_nonneg (by linarith [C.one_lt_densityUpper]) hkp.le)
            (regularGridProbability_cap C θ hθ k hk)
          grind [regularPairDesignMeasure, partitionPairMeasure] : (regularPairDesignMeasure θ k hk).map Prod.fst ≤ ENNReal.ofReal C.densityUpper • designLaw θ)
      _ ≤ ENNReal.ofReal C.densityUpper • ENNReal.ofReal C.densityUpper • cubeVolume d := by
        gcongr
        exact admissible_designLaw_le_cubeVolume C θ hθ
      _ = _ := by rw [smul_smul, ← ENNReal.ofReal_mul (by linarith [C.one_lt_densityUpper]), ← pow_two]
  have hfirst : (regularPairDesignMeasure θ k hk).real (Prod.fst ⁻¹' A) ≤
      C.densityUpper ^ 2 * (cubeVolume d).real A := by
    rw [← map_measureReal_apply measurable_fst (measurableSet_singleton c |>.preimage (regular_grid_cell_measurable _ _))]
    simpa [measureReal_def, ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.toReal_mono
      (by
        simpa using ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (cubeVolume d) A))
      (hmap A)
  apply hfirst.trans
  apply (mul_le_mul_of_nonneg_left (by
    have hv := regular_grid_fiber_volume_le _ (by positivity) c
    simpa [measureReal_def] using ENNReal.toReal_mono (by simp) hv) (sq_nonneg _)).trans_eq
  simp [dyadicPilotScale, div_eq_mul_inv]
end

section
open Matrix MvPolynomial
open scoped Matrix.Norms.L2Operator
def dyadicIncrementKernel (C : ModelConstants d) (θ : RegressionParameter d)
    (j) (x : Covariate d) (y : ℝ) (m : ℕ)
    (row : Fin (anchoredDimension d C.order) → ℝ) (k) :
    ContinuousMultilinearMap ℝ
      (fun _ : Fin k => Fin (Fintype.card (IncrementGlobalIndex d C.order j)) → ℝ) ℝ :=
  (iteratedFDeriv ℝ k (incrementFinScalar _
    C.densityLower C.densityUpper (anchoredFinTransport d C.order) y m row)
      (dyadicIncrementRawMean θ j x)).compContinuousLinearMap
        fun _ => incrementPilotCoordinate j x

theorem dyadicIncrementKernel_raw (C θ j x y m row k) (z : Fin k → Observation d) :
    dyadicIncrementKernel C θ j x y m row k (fun i => incrementGlobalVector j (z i)) =
      iteratedFDeriv ℝ k (incrementFinScalar _
        C.densityLower C.densityUpper (anchoredFinTransport d C.order) y m row)
        (dyadicIncrementRawMean θ j x) fun i => dyadicIncrementRawVector j x (z i) := by
  simp [dyadicIncrementKernel]

theorem dyadicIncrementKernel_disjoint (C θ j k) (hk : 0 < k) (x v)
    (hxv : dyadicPilotLabel _ x ≠ dyadicPilotLabel (j - 1) v)
    (y t m l row s)
    (z : Fin k → Observation d) :
    dyadicIncrementKernel C θ j x y m row k (fun i => incrementGlobalVector j (z i)) *
      dyadicIncrementKernel C θ j v t l s k (fun i => incrementGlobalVector j (z i)) = 0 := by
  rw [dyadicIncrementKernel_raw, dyadicIncrementKernel_raw]
  let i : Fin k := ⟨0, hk⟩
  by_cases hz : (z i).1 ∈ dyadicPilotCell (j - 1) x
  · rw [dyadic_increment_raw_kernel_zero_off_parent j v (iteratedFDeriv ℝ k
  (incrementFinScalar (anchoredDimension d C.order) C.densityLower C.densityUpper
    (anchoredFinTransport d C.order) t l s)
  (dyadicIncrementRawMean θ j v)) z i (by
      intro h
      apply hxv
      exact ((dyadicPilotLabel_eq_iff _ x _).mpr hz).symm.trans
        ((dyadicPilotLabel_eq_iff _ v _).mpr h)), mul_zero]
  · rw [dyadic_increment_raw_kernel_zero_off_parent j x (iteratedFDeriv ℝ k
  (incrementFinScalar (anchoredDimension d C.order) C.densityLower C.densityUpper
    (anchoredFinTransport d C.order) y m row)
  (dyadicIncrementRawMean θ j x)) z i hz, zero_mul]

/-- Exact translation of the original coefficient pilot to a single fixed
global feature vector, with no covariance or mean premise. -/
theorem dyadicPolynomialPilot_centered_global (C)
    [Nonempty (AnchoredIndex d C.order)] (θ) (hθ : Admissible C θ)
    (n j x y m row)
    (hdegree : m + anchoredDimension d C.order + 1 ≤ n) (z) :
    LiftL2.centeredKernelExpansion 0
      (fun r : Fin (m + anchoredDimension d C.order + 1) =>
        dyadicIncrementKernel C θ j x y m row _)
      (fun i z => incrementGlobalVector j (z i) - incrementGlobalMean θ j) z =
      dyadicPolynomialPilot C n j x y m row z -
        incrementFinScalar _ C.densityLower C.densityUpper
          (anchoredFinTransport d C.order) y m row (dyadicIncrementRawMean θ j x) := by
  let F := rowIncrementPolynomial _ C.densityLower C.densityUpper
    (anchoredFinTransport d C.order) y m row
  have hF : (fun z => eval z F) = incrementFinScalar _
      C.densityLower C.densityUpper (anchoredFinTransport d C.order) y m row := by
    funext z
    exact rowIncrementPolynomial_eval _ _ _ _ _ _ _ _
  change _ = RoughRegime.Upper.polynomialLift F
    _ z - _
  rw [LiftL2.polynomialLift_centering_l2 F
    (fun i (z : Fin n → Observation d) => dyadicIncrementRawVector j x (z i))
    (dyadicIncrementRawMean θ j x) (rowIncrementPolynomial_degree _ _ _ _ _ _ _) hdegree]
  change _ = eval _ F + _ - _
  rw [rowIncrementPolynomial_eval, add_sub_cancel_left]
  simp [LiftL2.centeredKernelExpansion]
  congr with r
  unfold LiftL2.kernelStatistic LiftL2.kernelSum
  congr with e
  exact hF ▸ (by simp [dyadicIncrementKernel, incrementPilotCoordinate_mean C θ hθ])
end

section
open MvPolynomial
/-- A finite continuous scalar family has one positive bound on the cube. -/
theorem finiteContinuousFamily_uniform_cube_bound [Fintype ι]
    (f : Covariate d → ι → ℝ) (hf : ∀ i, Continuous fun x => f x i) :
    ∃ M, 0 < M ∧ ∀ x ∈ unitCube d, ∀ i, |f x i| ≤ M := by
  obtain ⟨M, hM⟩ := (unitCube_isCompact d).bddAbove_image (continuous_pi hf).norm.continuousOn
  use max 1 M, by simp
  intro x hx i
  exact (norm_le_pi_norm (f x) i).trans ((hM (by tauto)).trans (by simp))

theorem dyadicPilotPolynomial_coeff_continuous (j)
    (a : LocalPilotIndex d ℓ) (e) :
    Continuous fun x => (dyadicPilotPolynomial j x a).coeff e := by
  cases a with
  | inl a => have dyadicFeatureProduct_coeff_continuous : Continuous fun x =>
               (dyadicFeaturePolynomial j x a.1 * dyadicFeaturePolynomial j x a.2).coeff e := polynomialCoefficientContinuous_mul _ _ (dyadicFeaturePolynomial_coeff_continuous j a.1)
                 (dyadicFeaturePolynomial_coeff_continuous j a.2) e
             exact dyadicFeatureProduct_coeff_continuous
  | inr a => cases a <;> exact dyadicFeaturePolynomial_coeff_continuous j _ e

/-- The entire finite raw pilot polynomial family is uniformly bounded at a
fixed level. This bound has no claimed uniformity in the level. -/
theorem dyadicPilotPolynomial_coeff_uniform_bound (j) :
    ∃ M, 0 < M ∧ ∀ x ∈ unitCube d, ∀ a : LocalPilotIndex d ℓ,
      ∀ β : PolynomialBox d (2 * ℓ),
        |(dyadicPilotPolynomial j x a).coeff (polynomialBoxExponent β)| ≤ M := by
  obtain ⟨M, hM, hb⟩ := finiteContinuousFamily_uniform_cube_bound
    (fun x (i : LocalPilotIndex d ℓ × PolynomialBox d _) =>
      (dyadicPilotPolynomial j x i.1).coeff (polynomialBoxExponent i.2))
    (fun i => dyadicPilotPolynomial_coeff_continuous j i.1 _)
  exact ⟨M, hM, fun x hx a β => hb x hx (a, β)⟩
end

section
open Matrix MvPolynomial
open scoped Matrix.Norms.L2Operator
def dyadicTaylorCoefficients (c : AnchoredIndex d ℓ → ℝ) (j) := anchoredTransport d ℓ ^ j *ᵥ c

theorem dyadicTaylorCoefficients_succ (c j) :
    dyadicTaylorCoefficients c (j + 1) = anchoredTransport d ℓ *ᵥ dyadicTaylorCoefficients c j := by
  rw [dyadicTaylorCoefficients, pow_succ', ← Matrix.mulVec_mulVec]
  rfl

theorem euclideanNorm_smul (a) (v : Covariate d) :
    euclideanNorm (a • v) = |a| * euclideanNorm v := by
  unfold euclideanNorm
  simp [mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

theorem dyadicCellAffine_euclidean_distance (j) (x w : Covariate d) :
    euclideanNorm (dyadicCellAffine j x w - x) =
      (2 ^ j)⁻¹ * euclideanNorm (w - dyadicNormalizedAnchor j x) := by
  rw [dyadicCellAffine_difference, euclideanNorm_smul, abs_of_nonneg (by positivity)]

/-- One actual Taylor polynomial generates a coherent coefficient family at
every level and a genuine residual bound, uniformly in the original model. -/
theorem admissible_dyadic_taylor_family (C θ) (hθ : Admissible C θ) (x)
    (hx : x ∈ unitCube d) :
    ∃ c : AnchoredIndex d C.order → ℝ, ∀ j, ∀ w ∈ unitCube d,
      |dyadicRegressionDifference θ j x w -
        anchoredFitPolynomial (dyadicNormalizedAnchor j x) (dyadicTaylorCoefficients c j) w| ≤
          taylorErrorFactor C * C.holderBound * (2 ^ j)⁻¹ ^ C.smoothness ∧
      |dyadicRegressionDifference θ j x w -
        anchoredFitPolynomial (dyadicNormalizedAnchor j x) (dyadicTaylorCoefficients c j) w| ≤
          d ^ C.order * (2 * C.holderBound) / C.order.factorial *
            (2 ^ j)⁻¹ ^ C.smoothness *
              euclideanNorm (w - dyadicNormalizedAnchor j x) ^ C.smoothness := by
  obtain ⟨P, hP, herr⟩ := (by
    rcases hθ with ⟨_, _, _, _, ⟨F, hcube, hreg, hNorm⟩, _, _, _⟩
    refine ⟨modelTaylorPolynomial C F x, modelTaylorPolynomial_degree C F x, ?_⟩
    grind [modelTaylorPolynomial_error] : ∃ P, P.totalDegree ≤ C.order ∧
    ∀ y ∈ unitCube d, |θ.regression y - MvPolynomial.eval y P| ≤
      d ^ C.order * (2 * C.holderBound) / C.order.factorial *
        euclideanNorm (y - x) ^ C.smoothness)
  have hxP : eval x P = θ.regression x := by
    have h := herr x hx
    simp [euclideanNorm, Real.zero_rpow C.smoothness_pos.ne'] at h
    linarith
  have hP0 : (P - MvPolynomial.C (θ.regression x)).totalDegree ≤ C.order :=
    (MvPolynomial.totalDegree_sub _ _).trans (by simp_all)
  obtain ⟨c, hc⟩ := polynomial_centered_representation x _ hP0 (by
    simp_all)
  use c
  intro j w hw
  have heq : dyadicRegressionDifference θ j x w -
      anchoredFitPolynomial (dyadicNormalizedAnchor j x) (dyadicTaylorCoefficients c j) w =
        θ.regression (dyadicCellAffine j x w) - eval (dyadicCellAffine j x w) P := by
    rw [(by
      have dyadicTaylorCoefficients_evaluation (z) : dyadicAnchoredFeature j x z ⬝ᵥ dyadicTaylorCoefficients c j = anchoredFitPolynomial x c z := by
        induction j with
        | zero =>
          simp [dyadicTaylorCoefficients, dyadicAnchoredFeature, anchoredFeature, anchoredFitPolynomial, dotProduct]
          congr with γ
          rw [show (fun i => z i - x i) = z - x by rfl]
          ring
        | succ j ih =>
          rw [dyadicTaylorCoefficients_succ, dyadicAnchoredFeature_transport_dot, ih]
      have he := dyadicTaylorCoefficients_evaluation (dyadicCellAffine j x w)
      have hφ : dyadicAnchoredFeature (ℓ := C.order) j x (dyadicCellAffine j x w) =
          anchoredFeature (dyadicNormalizedAnchor j x) w := by
        funext γ
        exact dyadicAnchoredFeature_affine j x w γ
      rw [hφ] at he
      exact Eq.trans (by
          unfold anchoredFitPolynomial dotProduct
          grind) he : anchoredFitPolynomial (dyadicNormalizedAnchor j x) (dyadicTaylorCoefficients c j) w =
      anchoredFitPolynomial x c (dyadicCellAffine j x w)),
      show anchoredFitPolynomial x c _ =
        eval _ _ from (hc _).symm,
      map_sub, eval_C]
    unfold dyadicRegressionDifference
    ring
  rw [heq]
  have hy := dyadicCellAffine_mem_cube j x w hw
  constructor
  · have dyadicCellAffine_radius (i) : |dyadicCellAffine j x w i - x i| ≤ (2 ^ j)⁻¹ := by
      have hu : dyadicNormalizedAnchor j x ∈ unitCube d :=
        gridNormalizedAnchor_mem_cube _ _ x hx
      have hi : |w i - dyadicNormalizedAnchor j x i| ≤ 1 :=
        abs_le.mpr ⟨by linarith [(hw i).1, (hu i).2], by linarith [(hw i).2, (hu i).1]⟩
      have he := congrFun (dyadicCellAffine_difference j x w) i
      simp_all
    have hdist := euclideanNorm_le_coordinate_radius _
      _ (by positivity) (dyadicCellAffine_radius)
    apply (herr _ hy).trans
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by unfold euclideanNorm; positivity) hdist C.smoothness_pos.le) (div_nonneg (mul_nonneg (by simp)
      (mul_nonneg (by norm_num) C.holderBound_pos.le)) (Nat.cast_nonneg _))).trans_eq
    rw [Real.mul_rpow (Real.sqrt_nonneg _) (by positivity)]
    unfold taylorErrorFactor
    ring
  · convert herr _ hy using 1
    rw [dyadicCellAffine_euclidean_distance, Real.mul_rpow (by positivity)
      (by unfold euclideanNorm; positivity)]
    ring
end

section
open Matrix
open scoped Matrix.Norms.L2Operator
theorem bounded_rpow_le_linear (r M s : ℝ) (hr : 0 ≤ r) (hrM : r ≤ M) (hs : 1 ≤ s) :
    r ^ s ≤ max 1 (M ^ s) * r := by
  by_cases hr1 : r ≤ 1
  · exact (Real.rpow_le_self_of_le_one hr hr1 hs).trans
      (by simpa using mul_le_mul_of_nonneg_right (le_max_left 1 _) hr)
  · have h1r : 1 ≤ r := by linarith
    calc
      _ ≤ M ^ s := by gcongr
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left h1r (Real.rpow_nonneg (hr.trans hrM) s)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by simp) hr

theorem anchoredTransport_euclidean_norm (c) :
    ‖(EuclideanSpace.equiv _ ℝ).symm (anchoredTransport d ℓ *ᵥ c)‖ ≤
      1 / 2 * ‖(EuclideanSpace.equiv _ ℝ).symm c‖ := by
  have h := Matrix.l2_opNorm_mulVec (anchoredTransport d ℓ)
    ((EuclideanSpace.equiv _ ℝ).symm c)
  have h' : ‖(EuclideanSpace.equiv _ ℝ).symm (anchoredTransport d ℓ *ᵥ c)‖ ≤
      ‖anchoredTransport d ℓ‖ * ‖(EuclideanSpace.equiv _ ℝ).symm c‖ := by
    simp_all
  apply h'.trans
  exact mul_le_mul_of_nonneg_right (anchoredTransport_norm_le_half d ℓ) (norm_nonneg _)

def dyadicPopulationIncrement (θ : RegressionParameter d) (x : Covariate d) :
    ℕ → AnchoredIndex d ℓ → ℝ := anchoredIncrement fun j => dyadicPopulationFit θ j x

theorem dyadicPopulationIncrement_telescope (θ)
    (x z : Covariate d) (J) :
    dyadicAnchoredFeature J x z ⬝ᵥ dyadicPopulationFit (ℓ := ℓ) θ J x =
      ∑ j ∈ Finset.range (J + 1), dyadicAnchoredFeature j x z ⬝ᵥ dyadicPopulationIncrement (ℓ := ℓ) θ x j :=
  (anchored_increment_telescope (fun j => dyadicPopulationFit θ j x) x z J).symm
end

section
open Matrix
open scoped Matrix.Norms.L2Operator
theorem dyadicCellAffine_same_cell (j) (x y : Covariate d)
    (hcell : y ∈ dyadicPilotCell j x) :
    dyadicCellAffine j x (dyadicNormalizedAnchor j y) = y := by
  have hc : regularGridCell _ _ y =
      regularGridCell (2 ^ j) _ x := hcell
  simpa [dyadicCellAffine, hc] using (by
    funext i
    simp [dyadicCellAffine, gridAffine, dyadicNormalizedAnchor, gridNormalizedAnchor] : dyadicCellAffine j y (dyadicNormalizedAnchor j y) = y)

theorem positive_rpow_times_distance (h s r : ℝ) (hh : 0 < h) :
    h ^ s * r = h * r * h ^ (s - 1) := by
  have he : s = s - 1 + 1 := by ring
  conv_lhs => rw [he, Real.rpow_add hh, Real.rpow_one]
  ring

/-- The known preconditioner cancels in the genuine inverse population fit. -/
theorem dyadicPopulationFit_preconditioner_cancels (C θ) (hθ : Admissible C θ) (j) (x : Covariate d) :
    (dyadicPreconditionedGram (ℓ := ℓ) θ j x)⁻¹ *ᵥ
      (dyadicKnownGram j x)⁻¹ *ᵥ (dyadicResponseMoment θ j x - θ.regression x • dyadicConstantMoment θ j x) =
        dyadicPopulationFit θ j x := by
  have dyadicKnownGram_posDef : (dyadicKnownGram (ℓ := ℓ) j x).PosDef := by
    rw [dyadicKnownGram_eq_normalized]
    exact anchoredGram_posDef _
  letI := (dyadicKnownGram_posDef).isUnit.invertible
  unfold dyadicPreconditionedGram dyadicPopulationFit
  rw [Matrix.mul_inv_rev, Matrix.inv_inv_of_invertible, Matrix.mulVec_mulVec,
    Matrix.mul_assoc _ _ _,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (dyadicKnownGram_posDef).isUnit), Matrix.mul_one]
end

section
open Matrix
open scoped Matrix.Norms.L2Operator

theorem dyadicAnchoredFeature_joint_measurable (j) (γ : AnchoredIndex d ℓ) :
    Measurable fun z : Covariate d × Covariate d => dyadicAnchoredFeature j z.1 z.2 γ := by
  apply Continuous.measurable
  apply (anchoredMonomial_continuous γ).comp
  fun_prop

theorem matrix_nonsing_inverse_measurable [Fintype ι] [DecidableEq ι] :
    Measurable fun A : Matrix ι ι ℝ => A⁻¹ := by
  apply Measurable.of_eval_matrix
  intro i k
  have hd : Measurable fun A : Matrix ι ι ℝ => A.det := continuous_id.matrix_det.measurable
  convert hd.inv.mul continuous_id.matrix_adjugate.measurable.eval_matrix using 1
  funext A
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rfl

theorem dyadicKnownGram_inverse_measurable (j) :
    Measurable fun x : Covariate d => (dyadicKnownGram (ℓ := ℓ) j x)⁻¹ :=
  matrix_nonsing_inverse_measurable.comp ((funext (dyadicKnownGram_eq_normalized j) ▸ anchoredGram_continuous.measurable.comp ((by
      apply measurable_pi_iff.mpr
      intro i
      exact measurable_const.mul ((measurable_pi_apply i).sub
      ((measurable_of_countable fun c => regularGridCorner _ c i).comp
      (regular_grid_cell_measurable _ _)))))))

theorem preconditionedPilotFeature_joint_measurable (j) (a : LocalPilotIndex d ℓ) :
    Measurable fun v : Covariate d × Observation d => preconditionedPilotFeature j v.1 a v.2 := by
  apply Finset.measurable_sum
  intro β _
  have dyadicPilotFeature_joint_measurable (a : LocalPilotIndex d ℓ) : Measurable fun v : Covariate d × Observation d => dyadicPilotFeature j v.1 a v.2 := by
    have h : Measurable fun v => dyadicPilotScale d j *
        ({v : Covariate d × Observation d | v.2.1 ∈ dyadicPilotCell j v.1}).indicator _ v :=
      measurable_const.mul (((by
        have hpair : Measurable fun v : Covariate d × Observation d => (v.1, v.2.1) :=
          by fun_prop
        have hφ (γ : AnchoredIndex d ℓ) := (dyadicAnchoredFeature_joint_measurable j γ).comp hpair
        cases a with
        | inl a => exact (hφ a.1).mul (hφ a.2)
        | inr a =>
          cases a with
          | inl γ => exact (measurable_snd.comp measurable_snd).mul (hφ γ)
          | inr γ => measurability : Measurable fun v : Covariate d × Observation d => dyadicPilotScalar j v.1 a v.2)).indicator (((measurableSet_eq_fun ((regular_grid_cell_measurable _ _).comp measurable_snd)
  ((regular_grid_cell_measurable _ _).comp measurable_fst))).preimage
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))
    measurability
  exact ((dyadicKnownGram_inverse_measurable j).eval_matrix (j := β).comp
    measurable_fst).mul (dyadicPilotFeature_joint_measurable _)

theorem dyadicIncrementFeature_joint_measurable (j)
    (a : incrementVariables (anchoredDimension d ℓ)) :
    Measurable fun v : Covariate d × Observation d => dyadicIncrementFeature j v.1 a v.2 := by
  cases a with
  | inl a =>
    cases a with
    | inl a => exact preconditionedPilotFeature_joint_measurable j _
    | inr a =>
      change Measurable fun v : Covariate d × Observation d => if j = 0 then
        if a.2.1 = a.2.2 then 1 else 0 else
        preconditionedPilotFeature _ v.1
          _ v.2
      split_ifs <;> first | exact measurable_const | exact preconditionedPilotFeature_joint_measurable _ _
  | inr a =>
    rcases a with ⟨parent, response, i⟩
    change Measurable fun v : Covariate d × Observation d => if parent && j == 0 then 0 else
      preconditionedPilotFeature (if parent then j - 1 else j) v.1
        (if response then Sum.inr (Sum.inr (anchoredFinIndex i))
          else Sum.inr (Sum.inl (anchoredFinIndex i))) v.2
    split_ifs <;> first | exact measurable_const | exact preconditionedPilotFeature_joint_measurable _ _

theorem dyadicIncrementRawVector_joint_measurable (j) :
    Measurable fun v : Covariate d × Observation d => dyadicIncrementRawVector (ℓ := ℓ) j v.1 v.2 :=
  measurable_pi_iff.mpr fun _ => dyadicIncrementFeature_joint_measurable j _

theorem dyadicIncrementRawMean_measurable (C)
    (θ : RegressionParameter d) (hθ : Admissible C θ) (j) :
    Measurable (dyadicIncrementRawMean (ℓ := ℓ) θ j) := by
  let := observationLaw_isProbability C θ hθ
  apply measurable_pi_iff.mpr
  intro a
  exact (dyadicIncrementRawVector_joint_measurable j).eval (a := a).stronglyMeasurable.integral_prod_right'
    (ν := observationLaw θ).measurable
end

section
open Matrix
open scoped Matrix.Norms.L2Operator
theorem dyadicPilotCoordinate_measurable (j) (a : LocalPilotIndex d ℓ) :
    Measurable fun x => dyadicPilotCoordinate j x a := (measurable_const : Measurable fun _ => dyadicPilotScale d j).smul (by
    apply Finset.measurable_sum
    intro β _
    exact (dyadicPilotPolynomial_coeff_continuous j a _).measurable.smul
      ((measurable_of_countable fun c =>
        (ContinuousLinearMap.proj (Fintype.equivFin
          _
            ((c, β), dyadicPilotResponse a)) :
          (Fin _ → ℝ) →L[ℝ] ℝ)).comp (dyadicPilotLabel_measurable j)))

theorem preconditionedPilotCoordinate_measurable (j) (a : LocalPilotIndex d ℓ) :
    Measurable fun x => preconditionedPilotCoordinate j x a := Finset.measurable_sum Finset.univ fun β _ =>
    (dyadicKnownGram_inverse_measurable j).eval_matrix (j := β).smul
      (dyadicPilotCoordinate_measurable j _)

theorem incrementPilotFreeCoordinate_measurable (j)
    (a : incrementVariables (anchoredDimension d ℓ)) :
    Measurable fun x => incrementPilotFreeCoordinate j x a := by
  let pc : ((Fin _ → ℝ) →L[ℝ] ℝ) →L[ℝ]
      (Fin (Fintype.card (IncrementGlobalIndex d ℓ j)) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.precomp ℝ (incrementGlobalCurrent j)
  let pp : ((Fin _ → ℝ) →L[ℝ] ℝ) →L[ℝ]
      (Fin (Fintype.card (IncrementGlobalIndex d ℓ j)) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.precomp ℝ (incrementGlobalParent j)
  have hc a :=
    pc.measurable.comp
      (preconditionedPilotCoordinate_measurable j a)
  have hp a :=
    pp.measurable.comp
      (preconditionedPilotCoordinate_measurable _ a)
  cases a with
  | inl a =>
    cases a with
    | inl a => exact hc _
    | inr a =>
      change Measurable fun x => if j = 0 then
        if a.2.1 = a.2.2 then incrementGlobalOne j else 0 else _
      split_ifs
      · exact measurable_const
      · exact measurable_const
      · exact hp (Sum.inl (anchoredFinIndex a.2.1, anchoredFinIndex a.2.2))
  | inr a =>
    rcases a with ⟨parent, response, i⟩
    simp [incrementPilotFreeCoordinate]
    split_ifs
    · fun_prop
    · exact hp (Sum.inr (Sum.inr (anchoredFinIndex i)))
    · exact hp (Sum.inr (Sum.inl (anchoredFinIndex i)))
    · exact hc _
    · exact hc _

theorem real_pi_projection_norm_le [Fintype ι] (i) :
    ‖(ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simpa using norm_le_pi_norm v i

theorem dyadicPilotCoordinate_uniform_bound (j) :
    ∃ M, 0 < M ∧ ∀ x ∈ unitCube d, ∀ a : LocalPilotIndex d ℓ,
      ‖dyadicPilotCoordinate j x a‖ ≤ M := by
  obtain ⟨P, hP, hcap⟩ := dyadicPilotPolynomial_coeff_uniform_bound j
  use max 1 (dyadicPilotScale d j * (Fintype.card (PolynomialBox d (2 * ℓ)) * P)), by simp
  intro x hx a
  have hscale : 0 ≤ dyadicPilotScale d j := by unfold dyadicPilotScale; positivity
  rw [dyadicPilotCoordinate, norm_smul, Real.norm_eq_abs, abs_of_nonneg hscale]
  exact (mul_le_mul_of_nonneg_left ((by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _β : PolynomialBox d (2 * ℓ), P := by
        gcongr with β
        rw [norm_smul]
        exact (mul_le_mul ((hcap x hx a) β) (real_pi_projection_norm_le _) (norm_nonneg _) hP.le).trans_eq (mul_one P)
      _ = _ := by simp)) hscale).trans (le_max_right _ _)

theorem preconditionedPilotCoordinate_uniform_bound (j) :
    ∃ M, 0 < M ∧ ∀ x ∈ unitCube d, ∀ a : LocalPilotIndex d ℓ,
      ‖preconditionedPilotCoordinate j x a‖ ≤ M := by
  obtain ⟨L, hL, hLb⟩ := dyadicKnownGram_inverse_uniform_bound
  obtain ⟨P, hP, hPb⟩ := dyadicPilotCoordinate_uniform_bound j
  let B := Fintype.card (AnchoredIndex d ℓ) * (L * P)
  use max 1 B, by simp
  intro x hx a
  letI : Nonempty _ := ⟨localPilotRow a⟩
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _β : AnchoredIndex d ℓ, L * P := by
      gcongr with β
      rw [norm_smul]
      exact mul_le_mul ((matrix_real_entry_norm_le _ _ _).trans (hLb j x hx))
        (hPb x hx _) (norm_nonneg _) hL.le
    _ = B := by simp [B]
    _ ≤ _ := le_max_right _ _

theorem incrementPilotCoordinate_uniform_bound (j) :
    ∃ M, 0 < M ∧ ∀ x ∈ unitCube d, ‖incrementPilotCoordinate (ℓ := ℓ) j x‖ ≤ M := by
  obtain ⟨C, hC, hCb⟩ := preconditionedPilotCoordinate_uniform_bound j
  obtain ⟨P, hP, hPb⟩ := preconditionedPilotCoordinate_uniform_bound _
  let M := max 1 max C P
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  use M, hM
  intro x hx
  have hCM : C ≤ M := (le_max_left C P).trans (le_max_right 1 _)
  have hPM : P ≤ M := (le_max_right C P).trans (le_max_right 1 _)
  have hc (a : LocalPilotIndex d ℓ) :
      ‖(preconditionedPilotCoordinate j x a).comp _‖ ≤ M :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hCb x hx a) ((ContinuousLinearMap.norm_pi_le_of_le (fun _ => real_pi_projection_norm_le _) zero_le_one : ‖incrementGlobalCurrent (d := d) (ℓ := ℓ) j‖ ≤ 1)) (norm_nonneg _) hC.le).trans
        (by linarith))
  have hp (a : LocalPilotIndex d ℓ) :
      ‖(preconditionedPilotCoordinate _ x a).comp _‖ ≤ M :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hPb x hx a) ((ContinuousLinearMap.norm_pi_le_of_le (fun _ => real_pi_projection_norm_le _) zero_le_one : ‖incrementGlobalParent (d := d) (ℓ := ℓ) j‖ ≤ 1)) (norm_nonneg _) hP.le).trans
        (by linarith))
  apply ContinuousLinearMap.norm_pi_le_of_le _ hM.le
  intro i
  let a := (Fintype.equivFin _).symm i
  change ‖incrementPilotFreeCoordinate j x a‖ ≤ M
  cases a with
  | inl a =>
    cases a with
    | inl a => exact hc _
    | inr a =>
      simp only [incrementPilotFreeCoordinate]
      split_ifs
      · exact (real_pi_projection_norm_le _).trans (le_max_left _ _)
      · simpa using hM.le
      · exact hp _
  | inr a =>
    simp only [incrementPilotFreeCoordinate]
    split_ifs
    · simpa using hM.le
    · exact hp _
    · exact hp _
    · exact hc _
    · exact hc _
end

section
open Matrix
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxHeartbeats 200000
instance finiteInputMultilinearMeasurableSpace {p k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    MeasurableSpace (ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin p → ℝ) F) := borel _

instance finiteInputMultilinearBorelSpace {p k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    BorelSpace (ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin p → ℝ) F) := ⟨rfl⟩

instance finiteInputScalarMultilinearFiniteDimensional (p k : ℕ) :
    FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin p → ℝ) ℝ) := by
  let e : ContinuousMultilinearMap ℝ (fun _ => Fin p → ℝ) ℝ →L[ℝ]
      (Fin k → Fin p) → ℝ := ContinuousLinearMap.pi fun σ =>
    ContinuousMultilinearMap.apply ℝ (fun _ => Fin p → ℝ) ℝ
      fun i => Pi.single (σ i) 1
  apply FiniteDimensional.of_injective e.toLinearMap
  intro H G he
  ext v
  change H.toMultilinearMap v = G.toMultilinearMap v
  rw [LiftL2.multilinear_coordinate_expansion H.toMultilinearMap,
    LiftL2.multilinear_coordinate_expansion G.toMultilinearMap]
  congr with σ
  have hc := congrFun he σ
  change H _ = G _ at hc
  simp_all

theorem continuous_row_postcompose :
    Continuous fun z : (Fin r → ℝ) ×
      ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin p → ℝ) _ =>
        (rowFunctional z.1).compContinuousMultilinearMap z.2 := by
  change Continuous _
  exact ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => Fin p → ℝ)
    (Fin r → ℝ) ℝ).continuous.comp ((by
      unfold rowFunctional
      fun_prop : Continuous (rowFunctional (r := r))).comp continuous_fst)).clm_apply continuous_snd

theorem continuous_multilinear_pullback :
    Continuous fun z :
      ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin p → ℝ) ℝ ×
        ((Fin q → ℝ) →L[ℝ] Fin p → ℝ) =>
        z.1.compContinuousLinearMap fun _ => z.2 := by
  change Continuous fun z :
      ContinuousMultilinearMap ℝ (fun _ => Fin p → ℝ) ℝ ×
        ((Fin q → ℝ) →L[ℝ] Fin p → ℝ) =>
      ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
        _ _ ℝ (fun _ => z.2) z.1
  fun_prop

/-- The anchor and arbitrary measurable physical row determine a Borel
global derivative field under the original admissible population law. -/
theorem dyadicIncrementKernel_field_measurable (C)
    [Nonempty (AnchoredIndex d C.order)] (θ) (hθ : Admissible C θ)
    (j y m k row)
    (hrow : Measurable row) :
    Measurable fun w : Covariate d × Covariate d =>
      dyadicIncrementKernel C θ j w.1 y m (row w) k := by
  have hm : Measurable fun w : Covariate d × Covariate d =>
      dyadicIncrementRawMean θ j w.1 :=
    (dyadicIncrementRawMean_measurable (ℓ := C.order) C θ hθ j).comp measurable_fst
  have hscalar := continuous_row_postcompose.measurable.comp (hrow.prodMk (((incrementFinVector_contDiff _
    C.densityLower C.densityUpper (anchoredFinTransport d C.order) y m).continuous_iteratedFDeriv
      (show (k : WithTop ℕ∞) ≤ ⊤ from le_top)).measurable.comp hm))
  change Measurable fun w =>
    (rowFunctional (row w)).compContinuousMultilinearMap
      (iteratedFDeriv ℝ k _
        _) at hscalar
  have heq : (fun w =>
      (rowFunctional (row w)).compContinuousMultilinearMap
        (iteratedFDeriv ℝ k (incrementFinVector _
          C.densityLower C.densityUpper (anchoredFinTransport d C.order) y m)
          (dyadicIncrementRawMean θ j w.1))) =
      fun w => iteratedFDeriv ℝ k (incrementFinScalar _
        C.densityLower C.densityUpper (anchoredFinTransport d C.order) y m (row w))
        (dyadicIncrementRawMean θ j w.1) := by
    ext v
    exact (incrementFinScalar_iteratedFDeriv _ _ _ _ _ _ _ _ _ _).symm
  rw [heq] at hscalar
  exact continuous_multilinear_pullback.measurable.comp
    (hscalar.prodMk ((((ContinuousLinearMap.piEquivL ℝ
        _
        fun _ => ℝ).continuous.measurable.comp
        (measurable_pi_iff.mpr fun _ => incrementPilotFreeCoordinate_measurable j _))).comp measurable_fst))

/-- A finite level has a genuine bounded coefficient field on every
bounded-row, cube-supported parameter measure. This cap is used only to
justify Bochner integration; the sharper raw-energy estimate is separate. -/
theorem dyadicIncrementKernel_field_norm_bound (C)
    [Nonempty (AnchoredIndex d C.order)] (θ) (hθ : Admissible C θ)
    (j y) (hy : |y| ≤ C.holderBound) (m k)
    (row : Covariate d × Covariate d → Fin _ → ℝ)
    (M : Measure _) (R) (hR : 0 ≤ R)
    (hcube : ∀ᵐ w ∂M, w.1 ∈ unitCube d)
    (hrow : ∀ᵐ w ∂M, ∑ i, |row w i| ≤ R) :
    ∃ B, 0 < B ∧ ∀ᵐ w ∂M, ‖dyadicIncrementKernel C θ j w.1 y m (row w) k‖ ≤ B := by
  obtain ⟨D, A, hD, hA, hder⟩ := uniform_domain_admissible_dyadic_increment_all_derivative_bound C _ C.holderBound_pos.le
  obtain ⟨L, hL, hmap⟩ := incrementPilotCoordinate_uniform_bound j
  use max 1 (R * D * k.factorial * A ^ k * L ^ k), by simp
  filter_upwards [hcube, hrow] with w hw hr
  apply le_trans _ (le_max_right _ _)
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  exact mul_le_mul (by
    apply (hder C.originalDomain θ hθ j w.1 hw y hy m k _).trans
    gcongr) ((Finset.prod_le_prod₀ (by simp) fun i _ => hmap _ hw).trans_eq (by simp)) (Finset.prod_nonneg fun i _ => norm_nonneg _) (by positivity)

theorem dyadicIncrementKernel_weighted_integrable (C)
    [Nonempty (AnchoredIndex d C.order)] (θ) (hθ : Admissible C θ)
    (j y) (hy : |y| ≤ C.holderBound) (m k)
    (row : Covariate d × Covariate d → Fin _ → ℝ)
    (hrowMeas : Measurable row) (M : Measure _) [IsFiniteMeasure M]
    (R) (hR : 0 ≤ R) (hcube : ∀ᵐ w ∂M, w.1 ∈ unitCube d)
    (hrow : ∀ᵐ w ∂M, ∑ i, |row w i| ≤ R) (ν : Covariate d × Covariate d → ℝ)
    (hν : MemLp ν 2 M) :
    Integrable (fun w => ν w • dyadicIncrementKernel C θ j w.1 y m (row w) k) M := by
  obtain ⟨B, _, hcap⟩ := dyadicIncrementKernel_field_norm_bound C θ hθ j y hy m k row M R hR hcube hrow
  exact (hν.integrable (by norm_num)).smul_bdd B
    (dyadicIncrementKernel_field_measurable C θ hθ j y m k row hrowMeas).aestronglyMeasurable hcap
end

section
open Matrix
open scoped Matrix.Norms.L2Operator
theorem dyadicPilotCell_subset_coarser (j J) (hj : j ≤ J) (x : Covariate d) :
    dyadicPilotCell J x ⊆ dyadicPilotCell j x := by
  induction J with
  | zero =>
    grind
  | succ J ih =>
    by_cases he : j = J + 1
    · grind
    · intro z hz
      apply ih (by omega)
      exact dyadicPilotCell_subset_parent (J + 1) x hz

def dyadicPilotRow (j : ℕ) (x z : Covariate d) : Fin (anchoredDimension d ℓ) → ℝ :=
  fun i => dyadicAnchoredFeature j x z (anchoredFinIndex i)

theorem dyadicPilotRow_sum_abs_le_distance (j x z)
    (hx : x ∈ unitCube d) (hz : z ∈ unitCube d) (hc : z ∈ dyadicPilotCell j x) :
    ∑ i, |dyadicPilotRow (ℓ := ℓ) j x z i| ≤
      anchoredDimension d ℓ * 2 ^ j * euclideanNorm (z - x) := by
  apply (Finset.sum_le_sum fun i _ => (by
    have hv i' : |(2 : ℝ) ^ j • (z - x) i'| ≤ 1 := by
      have hr := regular_grid_same_cell_radius _ _ z x hz hx hc i'
      have he : (2 ^ j : ℕ) = (2 : ℝ) ^ j := by simp
      rw [he] at hr
      simpa using (mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq (by field_simp)
    have h := anchoredMonomial_abs_le_euclideanNorm (anchoredFinIndex i) ((2 : ℝ) ^ j • (z - x)) hv
    rwa [euclideanNorm_smul, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j)] at h : |dyadicAnchoredFeature j x z (anchoredFinIndex i)| ≤ 2 ^ j * euclideanNorm (z - x))).trans_eq
  simp [mul_assoc]

/-- Every feature row for a coarser pilot satisfies its genuine `h 2^j`
factor on the actual finest dyadic same-cell pair support. -/
theorem dyadicPilotRow_sum_abs_le_fine_cell (j J) (hj : j ≤ J)
    (x z) (hx : x ∈ unitCube d) (hz : z ∈ unitCube d)
    (hc : z ∈ dyadicPilotCell J x) :
    ∑ i, |dyadicPilotRow (ℓ := ℓ) j x z i| ≤
      anchoredDimension d ℓ * 2 ^ j * Real.sqrt d * (2 ^ J)⁻¹ := by
  apply (dyadicPilotRow_sum_abs_le_distance j x z hx hz
    (dyadicPilotCell_subset_coarser j J hj x hc)).trans
  apply (mul_le_mul_of_nonneg_left (euclideanNorm_le_coordinate_radius (z - x) _
    (by positivity) (regular_grid_same_cell_radius _ _ z x hz hx hc)) (by positivity)).trans_eq
  grind
end

end NearlyMinimax

namespace NearlyMinimax.PairUStatistic
section
attribute [local instance] Classical.propDecidable
def orderedPairs (n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 ≠ p.2

theorem sum_orderedPairs (f : Fin n × Fin n → ℝ) :
    ∑ p ∈ orderedPairs n, f p = ∑ i, ∑ j with j ≠ i, f (i, j) := by
  simp only [orderedPairs, Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  grind

theorem orderedPairs_card (n) : (orderedPairs n).card = n * (n - 1) := by
  have hfilter i :
      Finset.univ.filter fun j : Fin n => j ≠ i = Finset.univ.erase i := by
    grind
  have he := sum_orderedPairs (n := n) fun _ => 1
  simp [hfilter] at he
  exact_mod_cast he

theorem orderedPairs_first_count (i) :
    (∑ p ∈ orderedPairs n, if p.1 = i then (1 : ℝ) else 0) = (n - 1 : ℕ) := by
  rw [sum_orderedPairs, Finset.sum_eq_single i]
  · have hfilter :
        Finset.univ.filter fun k => k ≠ i = Finset.univ.erase i := by
      grind
    simp_all
  all_goals simp_all

theorem sum_orderedPairs_swap (f : Fin n × Fin n → ℝ) :
    ∑ p ∈ orderedPairs n, f p.swap = ∑ p ∈ orderedPairs n, f p := by
  apply Finset.sum_bij fun p _ => p.swap
  · grind [orderedPairs]
  · simp
  · intro b hb
    refine ⟨b.swap, ?_, by simp⟩
    grind [orderedPairs]
  simp

theorem orderedPairs_second_count (i) :
    (∑ p ∈ orderedPairs n, if p.2 = i then (1 : ℝ) else 0) = (n - 1 : ℕ) :=
  (sum_orderedPairs_swap _).trans
    (orderedPairs_first_count i)

theorem orderedPairs_single_count
    (hp : p ∈ orderedPairs n) :
    (∑ q ∈ orderedPairs n, if q = p then (1 : ℝ) else 0) = 1 := by
  simp_all

def overlapMajorant (p q : Fin n × Fin n) (A B : ℝ) :=
  B * ((if q.1 = p.1 then 1 else 0) + (if q.2 = p.1 then 1 else 0) +
    (if q.1 = p.2 then 1 else 0) + if q.2 = p.2 then 1 else 0) +
  A * ((if q = p then 1 else 0) + if q = p.swap then 1 else 0)

/-- Summing the four possible shared slots and two equal unordered pairs. -/
theorem overlap_majorant_sum
    (hp : p ∈ orderedPairs n) (A B) :
    ∑ q ∈ orderedPairs n, overlapMajorant p q A B =
      4 * (n - 1 : ℕ) * B + 2 * A := by
  have hps : p.swap ∈ orderedPairs n := by
    grind [orderedPairs]
  simp only [overlapMajorant, Finset.sum_add_distrib, ← Finset.mul_sum,
    orderedPairs_first_count, orderedPairs_second_count,
    orderedPairs_single_count hp, orderedPairs_single_count hps]
  ring

end
end NearlyMinimax.PairUStatistic
