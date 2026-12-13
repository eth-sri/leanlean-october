module

public import NearlyMinimax.UpperMasterRate

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open Filter MeasureTheory Set
open scoped RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false

namespace NearlyMinimax

/-! Actual population coefficient bounds on the genuine weighted pair design.
The fine grid may be any dyadic refinement of the population terminal level. -/

section
variable {d : ℕ} {C : ModelConstants d} (θ : RegressionParameter d) (J : ℕ)

theorem dyadicPopulationCoefficients_first
    {m : ℕ → ℕ} (w : Covariate d × Covariate d) :
    dyadicPopulationCoefficients C θ J m w 0 = 1 := rfl

theorem regularPairDesignMeasure_dyadic_cell_ae :
    ∀ᵐ w ∂regularPairDesignMeasure θ ((2 : ℕ) ^ J) (by positivity),
      w.2 ∈ dyadicPilotCell J w.1 := by
  apply regularPairDesignMeasure_ae_of_supported
  filter_upwards [] with w hw
  change regularGridCell (by positivity) w.2 =
    regularGridCell (by positivity) w.1
  by_contra h
  apply hw
  simp [sameLabelKernel, Ne.symm h]

end

section
/-! Uniform extension-domain constants for the actual population upper proof.
Numerical witnesses are chosen before the open domain; no extension theorem
or fixed-domain admissibility transfer is assumed. -/

open Matrix
open scoped Matrix.Norms.L2Operator

section
variable {d : ℕ} (C : ModelConstants d) [Nonempty (AnchoredIndex d C.order)]

theorem uniform_domain_admissible_dyadicPopulationFit_taylor_coefficients :
    ∃ D : ℝ, 0 < D ∧ ∀ Udom : ExtensionDomain d, ∀ θ : RegressionParameter d, Admissible (C.withDomain Udom) θ →
      ∀ x ∈ unitCube d, ∃ c : AnchoredIndex d C.order → ℝ, ∀ j : ℕ,
      ‖(EuclideanSpace.equiv (AnchoredIndex d C.order) ℝ).symm
        (dyadicPopulationFit θ j x - dyadicTaylorCoefficients c j)‖ ≤
          D * (((2 : ℝ) ^ j)⁻¹) ^ C.smoothness := by
  obtain ⟨D, hD, hfit⟩ := anchoredPopulationFit_coefficient_error (d := d) (ℓ := C.order) C.densityLower_pos (by linarith [C.one_lt_densityUpper])
  let E := max 1 (D * (taylorErrorFactor C * C.holderBound))
  refine ⟨E, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro Udom θ hθ x hx
  obtain ⟨c, hc⟩ := admissible_dyadic_taylor_family hθ x hx
  refine ⟨c, ?_⟩
  intro j
  let R := taylorErrorFactor C * C.holderBound * (((2 : ℝ) ^ j)⁻¹) ^ C.smoothness
  rw [dyadicPopulationFit_eq_normalized hθ]
  have h := hfit _ (gridNormalizedAnchor_mem_cube hx)
    _ _ (dyadicNormalizedDensity_measurable hθ) (dyadicNormalizedDensity_bounds hθ (j := j) x)
    (dyadicRegressionDifference_continuousOn hθ j x) (dyadicTaylorCoefficients c j)
    R
      (mul_nonneg (mul_nonneg (taylorErrorFactor_pos C).le C.holderBound_pos.le)
        (Real.rpow_nonneg (by positivity) _)) (fun w hw => (hc j w hw).1)
  apply h.trans
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _))
  ring

theorem uniform_domain_admissible_dyadicPopulationFit_spatial_error :
    ∃ E : ℝ, 0 < E ∧ ∀ Udom : ExtensionDomain d, ∀ θ : RegressionParameter d, Admissible (C.withDomain Udom) θ →
      ∀ j : ℕ, ∀ x ∈ unitCube d, ∀ w ∈ unitCube d,
      |dyadicRegressionDifference θ j x w - anchoredFitPolynomial (dyadicNormalizedAnchor j x)
        (dyadicPopulationFit (ℓ := C.order) θ j x) w| ≤
          E * (((2 : ℝ) ^ j)⁻¹) ^ C.smoothness * euclideanNorm (w - dyadicNormalizedAnchor j x) := by
  obtain ⟨D, hD, hpoint⟩ :
      ∃ D : ℝ, 0 < D ∧ ∀ u ∈ unitCube d, ∀ p g : Covariate d → ℝ,
        Measurable p → (∀ᵐ v ∂cubeVolume d, C.densityLower ≤ p v ∧ p v ≤ C.densityUpper) →
        ContinuousOn g (unitCube d) → ∀ c : AnchoredIndex d C.order → ℝ,
        ∀ R : ℝ, 0 ≤ R → (∀ v ∈ unitCube d, |g v - anchoredFitPolynomial u c v| ≤ R) →
        ∀ w ∈ unitCube d,
        |g w - anchoredFitPolynomial u (anchoredPopulationFit (ℓ := C.order) u p g) w| ≤
          |g w - anchoredFitPolynomial u c w| + D * R * euclideanNorm (w - u) := by
    obtain ⟨D, hD, hfit⟩ := anchoredPopulationFit_coefficient_error (d := d) (ℓ := C.order) C.densityLower_pos (by linarith [C.one_lt_densityUpper])
    let E := max 1 ((Fintype.card (AnchoredIndex d C.order) : ℝ) * D)
    refine ⟨E, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
    intro u hu p g hpmeas hp hg c R hR hres w hw
    have hcoeff := hfit u hu p g hpmeas hp hg c R hR hres
    have hpoly := anchoredFitPolynomial_abs_le_distance hu hw (anchoredPopulationFit u p g - c)
    have hnonneg : 0 ≤ euclideanNorm (w - u) := by unfold euclideanNorm; positivity
    have heq : g w - anchoredFitPolynomial u (anchoredPopulationFit (ℓ := C.order) u p g) w =
        (g w - anchoredFitPolynomial u c w) -
          anchoredFitPolynomial u (anchoredPopulationFit u p g - c) w := by
      rw [anchoredFitPolynomial_sub]
      ring
    rw [heq]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    apply hpoly.trans
    calc
      _ ≤ (Fintype.card (AnchoredIndex d C.order) : ℝ) * (D * R) * euclideanNorm (w - u) := by
        gcongr
      _ = ((Fintype.card (AnchoredIndex d C.order) : ℝ) * D) * R * euclideanNorm (w - u) := by ring
      _ ≤ E * R * euclideanNorm (w - u) := by
        bound
  let T := (d : ℝ) ^ C.order * (2 * C.holderBound) / C.order.factorial
  have hT : 0 ≤ T := div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg d) _)
    (mul_nonneg (by norm_num) C.holderBound_pos.le)) (Nat.cast_nonneg _)
  let E := max 1 (T * max 1 ((Real.sqrt (d : ℝ)) ^ C.smoothness) + D * (taylorErrorFactor C * C.holderBound))
  refine ⟨E, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro Udom θ hθ j x hx w hw
  obtain ⟨c, hc⟩ := admissible_dyadic_taylor_family hθ x hx
  let R := taylorErrorFactor C * C.holderBound * (((2 : ℝ) ^ j)⁻¹) ^ C.smoothness
  have hu : dyadicNormalizedAnchor j x ∈ unitCube d := gridNormalizedAnchor_mem_cube hx
  have hp := hpoint _ hu _ _ (dyadicNormalizedDensity_measurable hθ)
    (dyadicNormalizedDensity_bounds hθ (j := j) x) (dyadicRegressionDifference_continuousOn hθ j x)
    (dyadicTaylorCoefficients c j) R
      (mul_nonneg (mul_nonneg (taylorErrorFactor_pos C).le C.holderBound_pos.le)
        (Real.rpow_nonneg (by positivity) _)) (fun v hv => (hc j v hv).1) w hw
  rw [dyadicPopulationFit_eq_normalized hθ]
  apply hp.trans
  have hrad : euclideanNorm (w - dyadicNormalizedAnchor j x) ≤ Real.sqrt (d : ℝ) := by
    have h := @euclideanNorm_le_coordinate_radius _ (w - dyadicNormalizedAnchor j x) 1 (by norm_num)
      (fun i => by
        change |w i - dyadicNormalizedAnchor j x i| ≤ 1
        exact abs_le.mpr ⟨by linarith [(hw i).1, (hu i).2], by linarith [(hw i).2, (hu i).1]⟩)
    linarith
  have hs : 1 ≤ C.smoothness := by
    obtain ⟨γ⟩ := (inferInstance : Nonempty (AnchoredIndex d C.order))
    have hor : (1 : ℝ) ≤ C.order := by exact_mod_cast γ.property.1.trans_le γ.property.2
    exact hor.trans C.order_lt.le
  have hr0 : 0 ≤ euclideanNorm (w - dyadicNormalizedAnchor j x) := by unfold euclideanNorm; positivity
  let r := euclideanNorm (w - (dyadicNormalizedAnchor j x))
  let M := Real.sqrt (↑d)
  have hpow : r ^ C.smoothness ≤ max 1 (M ^ C.smoothness) * r := by
    by_cases hr1 : r ≤ 1
    · exact (Real.rpow_le_self_of_le_one hr0 hr1 hs).trans
        (by simpa using mul_le_mul_of_nonneg_right (le_max_left 1 (M ^ C.smoothness)) hr0)
    · refine le_trans (Real.rpow_le_rpow hr0 hrad (zero_le_one.trans hs)) <| le_trans ?_
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hr0)
      bound
  calc
    _ ≤ T * (((2 : ℝ) ^ j)⁻¹) ^ C.smoothness *
        euclideanNorm (w - dyadicNormalizedAnchor j x) ^ C.smoothness +
        D * R * euclideanNorm (w - dyadicNormalizedAnchor j x) := add_le_add (hc j w hw).2 le_rfl
    _ ≤ T * (((2 : ℝ) ^ j)⁻¹) ^ C.smoothness *
        (max 1 ((Real.sqrt (d : ℝ)) ^ C.smoothness) * euclideanNorm (w - dyadicNormalizedAnchor j x)) +
        D * R * euclideanNorm (w - dyadicNormalizedAnchor j x) := by gcongr
    _ = (T * max 1 ((Real.sqrt (d : ℝ)) ^ C.smoothness) + D * (taylorErrorFactor C * C.holderBound)) *
        (((2 : ℝ) ^ j)⁻¹) ^ C.smoothness * euclideanNorm (w - dyadicNormalizedAnchor j x) := by ring
    _ ≤ _ := by
      bound

theorem uniform_domain_admissible_dyadicPopulationIncrement_successor_bound :
    ∃ E : ℝ, 0 < E ∧ ∀ Udom : ExtensionDomain d, ∀ θ : RegressionParameter d, Admissible (C.withDomain Udom) θ →
      ∀ x ∈ unitCube d, ∀ j : ℕ,
      ‖(EuclideanSpace.equiv (AnchoredIndex d C.order) ℝ).symm (dyadicPopulationIncrement θ x (j + 1))‖ ≤
        E * (((2 : ℝ) ^ (j + 1))⁻¹) ^ C.smoothness := by
  obtain ⟨D, hD, hcoeff⟩ := uniform_domain_admissible_dyadicPopulationFit_taylor_coefficients C
  refine ⟨D * (1 + (1 / 2) * (2 : ℝ) ^ C.smoothness), mul_pos hD (by positivity), ?_⟩
  intro Udom θ hθ x hx j
  obtain ⟨c, hc⟩ := hcoeff Udom θ hθ x hx
  let e := fun i => dyadicPopulationFit θ i x - dyadicTaylorCoefficients c i
  have dyadicPopulationIncrement_error_identity :
      dyadicPopulationIncrement θ x (j + 1) =
        (dyadicPopulationFit θ (j + 1) x - dyadicTaylorCoefficients c (j + 1)) -
          anchoredTransport d C.order *ᵥ (dyadicPopulationFit θ j x - dyadicTaylorCoefficients c j) := by
    rw [dyadicTaylorCoefficients_succ, Matrix.mulVec_sub]
    unfold dyadicPopulationIncrement anchoredIncrement
    abel
  rw [dyadicPopulationIncrement_error_identity]
  have hsub : ‖(EuclideanSpace.equiv (AnchoredIndex d C.order) ℝ).symm
      (e (j + 1) - anchoredTransport d C.order *ᵥ e j)‖ ≤
      ‖(EuclideanSpace.equiv (AnchoredIndex d C.order) ℝ).symm (e (j + 1))‖ +
      ‖(EuclideanSpace.equiv (AnchoredIndex d C.order) ℝ).symm (anchoredTransport d C.order *ᵥ e j)‖ := by
    simpa [EuclideanSpace.equiv] using norm_sub_le
      ((EuclideanSpace.equiv (AnchoredIndex d C.order) ℝ).symm (e (j + 1)))
      ((EuclideanSpace.equiv (AnchoredIndex d C.order) ℝ).symm (anchoredTransport d C.order *ᵥ e j))
  apply hsub.trans
  have ht' := (anchoredTransport_euclidean_norm (e j)).trans (mul_le_mul_of_nonneg_left (hc j) (by norm_num : (0 : ℝ) ≤ 1 / 2))
  apply (add_le_add (hc (j + 1)) ht').trans_eq
  rw [(show ((2 : ℝ) ^ j)⁻¹ = 2 * ((2 : ℝ) ^ (j + 1))⁻¹ by ring), Real.mul_rpow (by norm_num) (by positivity)]
  ring

theorem uniform_domain_admissible_dyadicPopulationIncrement_root_bound :
    ∃ E : ℝ, 0 < E ∧ ∀ Udom : ExtensionDomain d, ∀ θ : RegressionParameter d, Admissible (C.withDomain Udom) θ →
      ∀ x ∈ unitCube d,
      ‖(EuclideanSpace.equiv (AnchoredIndex d C.order) ℝ).symm (dyadicPopulationIncrement θ x 0)‖ ≤ E := by
  obtain ⟨D, hD, hfit⟩ := anchoredPopulationFit_coefficient_error (d := d) (ℓ := C.order) C.densityLower_pos (by linarith [C.one_lt_densityUpper])
  let E := max 1 (D * (2 * C.holderBound))
  refine ⟨E, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro Udom θ hθ x hx
  have hres : ∀ w ∈ unitCube d, |dyadicRegressionDifference θ 0 x w -
      anchoredFitPolynomial (dyadicNormalizedAnchor 0 x) (0 : AnchoredIndex d C.order → ℝ) w| ≤
        2 * C.holderBound := by
    intro w hw
    simp only [anchoredFitPolynomial, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
    exact (abs_sub _ _).trans (by
      have ha := admissible_regression_value_bound hθ (dyadicCellAffine_mem_cube 0 x w hw)
      have hb := admissible_regression_value_bound hθ hx
      change |θ.regression (dyadicCellAffine 0 x w)| + |θ.regression x| ≤ _
      dsimp [ModelConstants.withDomain] at ha hb
      linarith)
  change ‖(EuclideanSpace.equiv (AnchoredIndex d C.order) ℝ).symm (dyadicPopulationFit θ 0 x)‖ ≤ E
  rw [dyadicPopulationFit_eq_normalized hθ]
  simpa only [sub_zero, dyadicNormalizedAnchor, E] using (hfit _ (gridNormalizedAnchor_mem_cube hx) _ _
      (dyadicNormalizedDensity_measurable hθ) (dyadicNormalizedDensity_bounds hθ x)
      (dyadicRegressionDifference_continuousOn hθ 0 x) 0 (2 * C.holderBound)
      (mul_nonneg (by norm_num) C.holderBound_pos.le) hres).trans (le_max_right 1 _)

theorem uniform_domain_admissible_dyadic_increment_polynomial_error :
    ∃ E : ℝ, 0 < E ∧ ∀ Udom : ExtensionDomain d, ∀ θ : RegressionParameter d, Admissible (C.withDomain Udom) θ →
      ∀ j : ℕ, ∀ x ∈ unitCube d, ∀ m : ℕ,
      ‖(EuclideanSpace.equiv (Fin (anchoredDimension d C.order)) ℝ).symm
        (incrementFinVector (anchoredDimension d C.order) C.densityLower C.densityUpper
          (anchoredFinTransport d C.order) (θ.regression x) m (dyadicIncrementRawMean θ j x) -
            anchoredFinVector (dyadicPopulationIncrement θ x j))‖ ≤
        E * (((2 : ℝ) ^ j)⁻¹) ^ C.smoothness * ((m + 1 : ℕ) : ℝ) ^ anchoredDimension d C.order *
          Real.exp (-(m : ℝ) * exteriorTau ((C.densityLower + C.densityUpper) / (C.densityUpper - C.densityLower))) := by
  obtain ⟨χ, hχ, hcond⟩ := anchoredFinSimilarityUnit_uniform_condition (d := d) (ℓ := C.order)
  obtain ⟨D, hD, hinc⟩ :
      ∃ E : ℝ, 0 < E ∧ ∀ Udom : ExtensionDomain d, ∀ θ : RegressionParameter d, Admissible (C.withDomain Udom) θ →
        ∀ x ∈ unitCube d, ∀ j : ℕ,
        ‖(EuclideanSpace.equiv (AnchoredIndex d C.order) ℝ).symm (dyadicPopulationIncrement θ x j)‖ ≤
          E * (((2 : ℝ) ^ j)⁻¹) ^ C.smoothness := by
    obtain ⟨E0, hE0, hroot⟩ := uniform_domain_admissible_dyadicPopulationIncrement_root_bound C
    obtain ⟨E1, hE1, hsucc⟩ := uniform_domain_admissible_dyadicPopulationIncrement_successor_bound C
    refine ⟨max E0 E1, hE0.trans_le (le_max_left _ _), ?_⟩
    intro Udom θ hθ x hx j
    cases j with
    | zero => simpa using (hroot Udom θ hθ x hx).trans (le_max_left E0 E1)
    | succ j =>
      exact (hsucc Udom θ hθ x hx j).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _))
  let E₀ := χ ^ 2 * C.densityUpper ^ (anchoredDimension d C.order + 1) *
    parentInverseErrorConstant C.densityLower C.densityUpper (anchoredDimension d C.order)
  let E := max 1 (E₀ * D)
  refine ⟨E, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro Udom θ hθ j x hx m
  let u := dyadicNormalizedAnchor j x
  let v := dyadicNormalizedAnchor (j - 1) x
  let p := dyadicNormalizedDensity θ j x
  let q := if j = 0 then (fun _ : Covariate d => (1 : ℝ)) else dyadicNormalizedDensity θ (j - 1) x
  let U := dyadicFinPilotMoments (ℓ := C.order) θ j x
  let V := if j = 0 then 0 else dyadicFinPilotMoments (ℓ := C.order) θ (j - 1) x
  have hqmeas : Measurable q := by
    by_cases hj : j = 0
    · simpa [q, hj, ModelConstants.withDomain] using (measurable_const : Measurable (fun _ : Covariate d => (1 : ℝ)))
    · simpa [q, hj, ModelConstants.withDomain] using dyadicNormalizedDensity_measurable hθ
  have hqb : ∀ᵐ w ∂cubeVolume d, C.densityLower ≤ q w ∧ q w ≤ C.densityUpper := by
    by_cases hj : j = 0
    · exact Filter.Eventually.of_forall (fun _ => by
        simpa [q, hj, ModelConstants.withDomain] using And.intro C.densityLower_lt_one.le C.one_lt_densityUpper.le)
    · simpa [q, hj, ModelConstants.withDomain] using dyadicNormalizedDensity_bounds hθ x
  have hparent : anchoredFinNormalizedGram (ℓ := C.order) v q =
      if j = 0 then 1 else dyadicFinPilotGram θ (j - 1) x := by
    by_cases hj : j = 0
    · simp [q, hj, anchoredFinNormalizedGram_one]
    · simp only [q, hj, ite_false]
      exact (dyadicFinPilotGram_eq_normalized hθ (j - 1) x).symm
  have hactual : (anchoredFinNormalizedGram (ℓ := C.order) u p)⁻¹ *ᵥ
      (U false - θ.regression x • U true) - anchoredFinTransport d C.order *ᵥ
        ((anchoredFinNormalizedGram v q)⁻¹ *ᵥ (V false - θ.regression x • V true)) =
        anchoredFinVector (dyadicPopulationIncrement θ x j) := by
    rw [hparent, ← dyadicFinPilotGram_eq_normalized hθ j x]
    change
      (dyadicFinPilotGram (ℓ := C.order) θ j x)⁻¹ *ᵥ
        (dyadicFinPilotMoments θ j x false - θ.regression x • dyadicFinPilotMoments θ j x true) -
        anchoredFinTransport d C.order *ᵥ
          ((if j = 0 then 1 else dyadicFinPilotGram θ (j - 1) x)⁻¹ *ᵥ
            ((if j = 0 then 0 else dyadicFinPilotMoments θ (j - 1) x) false -
              θ.regression x • (if j = 0 then 0 else dyadicFinPilotMoments θ (j - 1) x) true)) =
          anchoredFinVector (dyadicPopulationIncrement θ x j)
    let C' := C.withDomain Udom
    rw [dyadicFinPilot_fit hθ hx]
    cases j with
    | zero => simp [dyadicPopulationIncrement, anchoredIncrement]
    | succ j =>
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel_right]
      rw [dyadicFinPilot_fit hθ hx,
          anchoredFinTransport, anchoredFinReindex_mulVec, ← anchoredFinVector_sub]
      rfl
  have he := anchoredNormalized_increment_error
    (dyadicNormalizedDensity_measurable hθ) hqmeas (ε := D * (((2 : ℝ) ^ j)⁻¹) ^ C.smoothness)
    C.densityLower_pos (C.densityLower_lt_one.trans C.one_lt_densityUpper)
    (dyadicNormalizedDensity_bounds hθ x) hqb
    (hcond u (gridNormalizedAnchor_mem_cube hx)) (by
      rw [hactual, anchoredFinVector_norm]
      bound) m
  rw [hactual] at he
  have hval : dyadicIncrementRawMean (ℓ := C.order) θ j x = fun a =>
      incrementValuation (anchoredFinNormalizedGram u p) (anchoredFinNormalizedGram v q) U V
        ((Fintype.equivFin (incrementVariables (anchoredDimension d C.order))).symm a) := by
    rw [dyadicIncrementRawMean_eq_population hθ j x hx]
    have hcurrent : anchoredFinNormalizedGram (ℓ := C.order) u p = dyadicFinPilotGram θ j x :=
      (dyadicFinPilotGram_eq_normalized hθ j x).symm
    simp only [dyadicIncrementPopulation, hparent, hcurrent]
    rfl
  rw [hval, incrementFinVector_eval_population]
  calc
    _ ≤ _ := he
    _ = (E₀ * D) * (((2 : ℝ) ^ j)⁻¹) ^ C.smoothness * ((m + 1 : ℕ) : ℝ) ^ anchoredDimension d C.order *
        Real.exp (-(m : ℝ) * exteriorTau ((C.densityLower + C.densityUpper) / (C.densityUpper - C.densityLower))) := by ring
    _ ≤ _ := by
      bound

theorem uniform_domain_admissible_dyadic_polynomial_row_error :
    ∃ E : ℝ, 0 < E ∧ ∀ Udom : ExtensionDomain d, ∀ θ : RegressionParameter d, Admissible (C.withDomain Udom) θ →
      ∀ j : ℕ, ∀ x ∈ unitCube d, ∀ y ∈ unitCube d, y ∈ dyadicPilotCell j x → ∀ m : ℕ,
      |dyadicPilotRow j x y ⬝ᵥ dyadicPopulationPolynomial C θ j x (θ.regression x) m -
        dyadicAnchoredFeature j x y ⬝ᵥ dyadicPopulationIncrement (ℓ := C.order) θ x j| ≤
      E * euclideanNorm (y - x) * (((2 : ℝ) ^ j)⁻¹) ^ (C.smoothness - 1) *
        ((m + 1 : ℕ) : ℝ) ^ anchoredDimension d C.order * Real.exp (-(m : ℝ) * paperTau C) := by
  obtain ⟨B, hB, herror⟩ := uniform_domain_admissible_dyadic_increment_polynomial_error C
  let E := max 1 (B * (anchoredDimension d C.order : ℝ))
  refine ⟨E, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro Udom θ hθ j x hx y hy hcell m
  have hnorm := herror Udom θ hθ j x hx m
  rw [exteriorTau_sqrt_ratio C.densityLower_pos
    (C.densityLower_lt_one.trans C.one_lt_densityUpper)] at hnorm
  change ‖(EuclideanSpace.equiv (Fin (anchoredDimension d C.order)) ℝ).symm
    (dyadicPopulationPolynomial C θ j x (θ.regression x) m -
      anchoredFinVector (dyadicPopulationIncrement θ x j))‖ ≤
    B * (((2 : ℝ) ^ j)⁻¹) ^ C.smoothness * ((m + 1 : ℕ) : ℝ) ^ anchoredDimension d C.order *
      Real.exp (-(m : ℝ) * paperTau C) at hnorm
  rw [← dyadicPilotRow_dot_coefficients, ← dotProduct_sub]
  apply (finite_row_abs_dot_le_euclidean_norm).trans
  have hd : 0 ≤ euclideanNorm (y - x) := by unfold euclideanNorm; positivity
  calc
    _ ≤ _ := mul_le_mul
            (dyadicPilotRow_sum_abs_le_distance (ℓ := C.order) j hx hy hcell) hnorm (norm_nonneg _) (by positivity)
    _ = (B * (anchoredDimension d C.order : ℝ)) * euclideanNorm (y - x) *
        ((2 : ℝ) ^ j * (((2 : ℝ) ^ j)⁻¹) ^ C.smoothness) *
          ((m + 1 : ℕ) : ℝ) ^ anchoredDimension d C.order * Real.exp (-(m : ℝ) * paperTau C) := by ring
    _ = (B * (anchoredDimension d C.order : ℝ)) * euclideanNorm (y - x) *
        (((2 : ℝ) ^ j)⁻¹) ^ (C.smoothness - 1) *
          ((m + 1 : ℕ) : ℝ) ^ anchoredDimension d C.order * Real.exp (-(m : ℝ) * paperTau C) := by
      have dyadic_scale_rpow_cancel :
          (2 : ℝ) ^ j * (((2 : ℝ) ^ j)⁻¹) ^ C.smoothness = (((2 : ℝ) ^ j)⁻¹) ^ (C.smoothness - 1) := by
        simpa only [inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ j ≠ 0), one_mul, mul_comm] using positive_rpow_times_distance (((2 : ℝ) ^ j)⁻¹) C.smoothness ((2 : ℝ) ^ j) (by positivity)
      rw [dyadic_scale_rpow_cancel]
    _ ≤ _ := by
      gcongr
      order

end

variable {d : ℕ} (C : ModelConstants d) (hs : 1 < C.smoothness)
include hs in
theorem uniform_domain_admissible_dyadicPopulationResidual_bound :
    ∃ E : ℝ, 0 < E ∧ ∀ Udom : ExtensionDomain d, ∀ θ : RegressionParameter d, Admissible (C.withDomain Udom) θ →
      ∀ J : ℕ, ∀ m : ℕ → ℕ, ∀ x ∈ unitCube d, ∀ y ∈ unitCube d,
      y ∈ dyadicPilotCell J x →
        |dyadicPopulationResidual C θ J m x y| ≤
          E * euclideanNorm (y - x) * dyadicPopulationBiasBudget C J m := by
  let := anchoredIndex_nonempty_of_one_lt_smoothness hs
  obtain ⟨A, hA, hfit⟩ :
      ∃ E : ℝ, 0 < E ∧ ∀ Udom : ExtensionDomain d, ∀ θ : RegressionParameter d, Admissible (C.withDomain Udom) θ →
        ∀ j : ℕ, ∀ x ∈ unitCube d, ∀ y ∈ unitCube d, y ∈ dyadicPilotCell j x →
        |θ.regression y - θ.regression x - dyadicAnchoredFeature j x y ⬝ᵥ dyadicPopulationFit (ℓ := C.order) θ j x| ≤
          E * euclideanNorm (y - x) * (((2 : ℝ) ^ j)⁻¹) ^ (C.smoothness - 1) := by
    obtain ⟨E, hE, hfit⟩ := uniform_domain_admissible_dyadicPopulationFit_spatial_error C
    refine ⟨E, hE, ?_⟩
    intro Udom θ hθ j x hx y hy hcell
    have hw : dyadicNormalizedAnchor j y ∈ unitCube d := gridNormalizedAnchor_mem_cube hy
    have he := dyadicCellAffine_same_cell hcell
    have h := hfit Udom θ hθ j x hx _ hw
    rw [dyadicPopulationFit_physical_evaluation hcell] at h
    unfold dyadicRegressionDifference at h
    rw [he] at h
    apply h.trans_eq
    have hd := dyadicCellAffine_euclidean_distance j x (dyadicNormalizedAnchor j y)
    rw [he] at hd
    rw [mul_assoc, positive_rpow_times_distance _ _ _ (by positivity), ← hd]
    ring
  obtain ⟨B, hB, hpoly⟩ := uniform_domain_admissible_dyadic_polynomial_row_error C
  let E := max A B
  refine ⟨E, hA.trans_le (le_max_left _ _), ?_⟩
  intro Udom θ hθ J m x hx y hy hcell
  have hd : 0 ≤ euclideanNorm (y - x) := by unfold euclideanNorm; positivity
  have heq : dyadicPopulationResidual C θ J m x y =
      (θ.regression y - θ.regression x - dyadicAnchoredFeature J x y ⬝ᵥ dyadicPopulationFit (ℓ := C.order) θ J x) +
      ∑ j ∈ Finset.range (J + 1), (dyadicAnchoredFeature j x y ⬝ᵥ dyadicPopulationIncrement (ℓ := C.order) θ x j -
        dyadicPilotRow j x y ⬝ᵥ dyadicPopulationPolynomial C θ j x (θ.regression x) (m j)) := by
    rw [(show dyadicAnchoredFeature J x y ⬝ᵥ dyadicPopulationFit (ℓ := C.order) θ J x =
      ∑ j ∈ Finset.range (J + 1), dyadicAnchoredFeature j x y ⬝ᵥ dyadicPopulationIncrement (ℓ := C.order) θ x j from
        (anchored_increment_telescope (fun j => dyadicPopulationFit θ j x) x y J).symm), Finset.sum_sub_distrib]
    unfold dyadicPopulationResidual
    ring
  rw [heq]
  apply (abs_add_le _ _).trans
  apply (add_le_add (hfit Udom θ hθ J x hx y hy hcell) (Finset.abs_sum_le_sum_abs _ _)).trans
  calc
    _ ≤ A * euclideanNorm (y - x) * (((2 : ℝ) ^ J)⁻¹) ^ (C.smoothness - 1) +
        ∑ j ∈ Finset.range (J + 1), B * euclideanNorm (y - x) *
          (((2 : ℝ) ^ j)⁻¹) ^ (C.smoothness - 1) * ((m j + 1 : ℕ) : ℝ) ^ anchoredDimension d C.order *
            Real.exp (-(m j : ℝ) * paperTau C) := by
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_sub_comm]
      exact hpoly Udom θ hθ j x hx y hy
        (dyadicPilotCell_subset_coarser (by grind) x hcell) (m j)
    _ ≤ E * euclideanNorm (y - x) * (((2 : ℝ) ^ J)⁻¹) ^ (C.smoothness - 1) +
        ∑ j ∈ Finset.range (J + 1), E * euclideanNorm (y - x) *
          (((2 : ℝ) ^ j)⁻¹) ^ (C.smoothness - 1) * ((m j + 1 : ℕ) : ℝ) ^ anchoredDimension d C.order *
            Real.exp (-(m j : ℝ) * paperTau C) := by
      bound
    _ = _ := by
      unfold dyadicPopulationBiasBudget
      rw [mul_add, Finset.mul_sum]
      grind

theorem uniform_domain_admissible_dyadicFinPilotMoments_uniform_bound :
    ∃ W : ℝ, 0 < W ∧ ∀ Udom : ExtensionDomain d, ∀ θ : RegressionParameter d, Admissible (C.withDomain Udom) θ →
      ∀ j : ℕ, ∀ x ∈ unitCube d, ∀ t : Bool,
        ‖dyadicFinPilotMoments (ℓ := C.order) θ j x t‖ ≤ W := by
  obtain ⟨W, hW, hb⟩ := anchoredFinMomentFamilies_uniform_bound (d := d) (ℓ := C.order) (zero_le_one.trans C.one_lt_densityUpper.le) C.holderBound_pos.le
  refine ⟨W, hW, ?_⟩
  intro Udom θ hθ j x hx t
  rw [dyadicFinPilotMoments_eq_anchored hθ hx]
  exact hb _ (gridNormalizedAnchor_mem_cube hx) _ _
    ((dyadicNormalizedDensity_bounds hθ x).mono
      (fun w hw => ⟨C.densityLower_pos.le.trans hw.1, hw.2⟩))
    (fun w hw => admissible_regression_value_bound hθ (dyadicCellAffine_mem_cube j x w hw)) t

theorem uniform_domain_admissible_dyadicPopulationPolynomial_uniform_bound
    [Nonempty (AnchoredIndex d C.order)] {Y : ℝ} (hY : 0 ≤ Y) :
    ∃ B : ℝ, 0 < B ∧ ∀ Udom : ExtensionDomain d, ∀ θ : RegressionParameter d, Admissible (C.withDomain Udom) θ →
      ∀ j : ℕ, ∀ x ∈ unitCube d, ∀ y : ℝ, |y| ≤ Y → ∀ m : ℕ,
        ‖dyadicPopulationPolynomial C θ j x y m‖ ≤ B := by
  obtain ⟨W, hW, hmom⟩ := uniform_domain_admissible_dyadicFinPilotMoments_uniform_bound C
  obtain ⟨B, A, hB, hA, hder⟩ := anchored_population_inverse_derivatives
    (d := d) (ℓ := C.order) C.densityLower_pos
    (C.densityLower_lt_one.trans C.one_lt_densityUpper) hW.le hY
  refine ⟨B, hB, ?_⟩
  intro Udom θ hθ j x hx y hy m
  let q := if j = 0 then (fun _ : Covariate d => (1 : ℝ)) else dyadicNormalizedDensity θ (j - 1) x
  have hqm : Measurable q := by
    by_cases hj : j = 0
    · simpa [q, hj, ModelConstants.withDomain] using (measurable_const : Measurable (fun _ : Covariate d => (1 : ℝ)))
    · simpa [q, hj, ModelConstants.withDomain] using dyadicNormalizedDensity_measurable hθ
  have hqb : ∀ᵐ w ∂cubeVolume d, C.densityLower ≤ q w ∧ q w ≤ C.densityUpper := by
    by_cases hj : j = 0
    · exact Filter.Eventually.of_forall (fun _ => by
        simpa [q, hj, ModelConstants.withDomain] using And.intro C.densityLower_lt_one.le C.one_lt_densityUpper.le)
    · simpa [q, hj, ModelConstants.withDomain] using dyadicNormalizedDensity_bounds hθ x
  have hV (t : Bool) : ‖(if j = 0 then (0 : Bool → Fin (anchoredDimension d C.order) → ℝ)
      else dyadicFinPilotMoments θ (j - 1) x) t‖ ≤ W := by
    by_cases hj : j = 0
    · simpa [hj] using hW.le
    grind
  have hd := hder (dyadicNormalizedAnchor j x) (dyadicNormalizedAnchor (j - 1) x)
    (gridNormalizedAnchor_mem_cube hx)
    (gridNormalizedAnchor_mem_cube hx)
    (dyadicNormalizedDensity θ j x) q
    (dyadicNormalizedDensity_measurable hθ) hqm
    (dyadicNormalizedDensity_bounds hθ x) hqb
    (dyadicFinPilotMoments θ j x) (if j = 0 then 0 else dyadicFinPilotMoments θ (j - 1) x)
    (hmom Udom θ hθ j x hx) hV y hy m 0 (fun i => Fin.elim0 i)
  rw [← dyadicIncrementRawMean_eq_with_virtual_parent θ hθ j x hx] at hd
  simpa only [dyadicPopulationPolynomial, iteratedFDeriv_zero_apply, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one,
    Fin.prod_univ_zero] using hd

include hs

theorem uniform_domain_admissible_dyadicPopulationPilotSum_uniform_bound :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ Udom : ExtensionDomain d, ∀ θ : RegressionParameter d, Admissible (C.withDomain Udom) θ →
      ∀ J : ℕ, ∀ m : ℕ → ℕ, ∀ x ∈ unitCube d, ∀ y ∈ unitCube d,
      y ∈ dyadicPilotCell J x → ∀ t : Bool, |dyadicPopulationPilotSum C θ J m t (x, y)| ≤ R := by
  obtain ⟨B, hB, hb⟩ :
      ∃ B : ℝ, 0 < B ∧ ∀ Udom : ExtensionDomain d, ∀ θ : RegressionParameter d, Admissible (C.withDomain Udom) θ →
        ∀ j : ℕ, ∀ x ∈ unitCube d, ∀ t : Bool, ∀ m : ℕ,
          ‖dyadicPopulationRawPolynomial C θ j x t m‖ ≤ B := by
    let := anchoredIndex_nonempty_of_one_lt_smoothness hs
    obtain ⟨B, hB, hb⟩ := uniform_domain_admissible_dyadicPopulationPolynomial_uniform_bound C zero_le_one
    refine ⟨2 * B, mul_pos (by norm_num) hB, ?_⟩
    intro Udom θ hθ j x hx t m
    have h0 := hb Udom θ hθ j x hx 0 (by norm_num) m
    have h1 := hb Udom θ hθ j x hx 1 (by norm_num) m
    have he0 : dyadicPopulationRawPolynomial C θ j x false m = dyadicPopulationPolynomial C θ j x 0 m := by
      rw [dyadicPopulationPolynomial_affine, zero_smul, sub_zero]
    cases t
    · grind
    · have he : dyadicPopulationRawPolynomial C θ j x true m =
          dyadicPopulationPolynomial C θ j x 0 m - dyadicPopulationPolynomial C θ j x 1 m := by
        rw [dyadicPopulationPolynomial_affine, dyadicPopulationPolynomial_affine]
        simp
      rw [he]
      exact (norm_sub_le _ _).trans (by linarith)
  let R := (2 * (anchoredDimension d C.order : ℝ) * Real.sqrt (d : ℝ)) * B
  refine ⟨R, by positivity, ?_⟩
  intro Udom θ hθ J m x hx y hy hcell t
  unfold dyadicPopulationPilotSum
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have dyadicPilotRow_total_abs_le :
      (∑ j ∈ Finset.range (J + 1), ∑ i, |dyadicPilotRow (ℓ := C.order) j x y i|) ≤
        2 * (anchoredDimension d C.order : ℝ) * Real.sqrt (d : ℝ) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (J + 1),
        (anchoredDimension d C.order : ℝ) * (2 : ℝ) ^ j * Real.sqrt (d : ℝ) * ((2 : ℝ) ^ J)⁻¹ := by
        apply Finset.sum_le_sum
        intro j hj
        exact dyadicPilotRow_sum_abs_le_fine_cell j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hx hy hcell
      _ = ((anchoredDimension d C.order : ℝ) * Real.sqrt (d : ℝ) * ((2 : ℝ) ^ J)⁻¹) *
        ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j := by
        rw [Finset.mul_sum]
        ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left (dyadic_geometric_sum_le J) (by positivity)
      _ = _ := by rw [pow_succ]; field_simp
  trans ∑ j ∈ Finset.range (J + 1), (∑ i, |dyadicPilotRow (ℓ := C.order) j x y i|) * B
  · apply Finset.sum_le_sum
    intro j hj
    exact (finite_row_abs_dot_le_pi_norm).trans
      (mul_le_mul_of_nonneg_left (hb Udom θ hθ j x hx t (m j)) (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
  trans (∑ j ∈ Finset.range (J + 1), ∑ i, |dyadicPilotRow (ℓ := C.order) j x y i|) * B
  · rw [Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right dyadicPilotRow_total_abs_le hB.le

theorem uniform_domain_admissible_dyadicPopulationCoefficients_uniform_bound :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ Udom : ExtensionDomain d, ∀ θ : RegressionParameter d, Admissible (C.withDomain Udom) θ →
      ∀ J : ℕ, ∀ m : ℕ → ℕ, ∀ x ∈ unitCube d, ∀ y ∈ unitCube d,
      y ∈ dyadicPilotCell J x → ‖dyadicPopulationCoefficients C θ J m (x, y)‖ ≤ Cp := by
  obtain ⟨R, hR, hb⟩ := uniform_domain_admissible_dyadicPopulationPilotSum_uniform_bound C hs
  refine ⟨Real.sqrt 3 * (1 + R), mul_pos (by positivity) (by positivity), ?_⟩
  intro Udom θ hθ J m x hx y hy hc
  have hcoord (i : Fin 3) : |dyadicPopulationCoefficients C θ J m (x, y) i| ≤ 1 + R := by
    fin_cases i
    · simpa [dyadicPopulationCoefficients] using hR
    · change |-1 + dyadicPopulationPilotSum C θ J m true (x, y)| ≤ 1 + R
      grind
    · change |-dyadicPopulationPilotSum C θ J m false (x, y)| ≤ 1 + R
      grind
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _i : Fin 3, (1 + R) ^ 2 := by
      bound
    _ = 3 * (1 + R) ^ 2 := by simp
    _ = _ := by grind
end

/-! Uniform-domain population witnesses at the actual weighted pair design. -/

section
variable {d : ℕ} {C : ModelConstants d} (hs : 1 < C.smoothness)
include hs

theorem uniform_domain_admissible_dyadicPopulationCoefficients_supported_bound :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ Udom : ExtensionDomain d, ∀ θ : RegressionParameter d, Admissible (C.withDomain Udom) θ →
      ∀ J Jh : ℕ, J ≤ Jh → ∀ m : ℕ → ℕ,
      ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
        sameLabelKernel (regularGridCell (k := (2 : ℕ) ^ Jh) (by positivity)) w ≠ 0 →
          ‖dyadicPopulationCoefficients C θ J m w‖ ≤ Cp := by
  obtain ⟨Cp, hCp, hb⟩ := uniform_domain_admissible_dyadicPopulationCoefficients_uniform_bound C hs
  refine ⟨Cp, hCp, ?_⟩
  intro Udom θ hθ J Jh hJJh m
  let := designLaw_isProbability (C.withDomain Udom) θ hθ
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := designLaw θ) (ν := designLaw θ)).ae
      (designLaw_cube_ae θ),
    (Measure.quasiMeasurePreserving_snd (μ := designLaw θ) (ν := designLaw θ)).ae
      (designLaw_cube_ae θ)] with w hx hy hw
  refine hb Udom θ hθ J m w.1 hx w.2 hy (dyadicPilotCell_subset_coarser hJJh w.1 ?_)
  change regularGridCell (by positivity) w.2 =
    regularGridCell (by positivity) w.1
  by_contra h
  apply hw
  simp [sameLabelKernel, Ne.symm h]

omit hs

/-- The population witnesses consumed by the concrete sharp upper estimator,
with all constants and the eventual sample cutoff uniform over extension domains. -/
theorem uniform_domain_allocated_population_pair_witnesses
    (hreg : highSmoothnessRegime C) {H : ℝ} (hH : 0 < H) :
    ∃ Cp B : ℝ, 0 < Cp ∧ 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ Udom : ExtensionDomain d, ∀ θ : RegressionParameter d, Admissible (C.withDomain Udom) θ →
      let J := paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H n
      let m := paperDyadicApproximationDegree C (paperUpperSaddle C) (paperUpperShift C) H n
      let Jh := paperAllocatedFinestLevel C H n
      Measurable (dyadicPopulationCoefficients C θ J m) ∧
      (∀ w, dyadicPopulationCoefficients C θ J m w 0 = 1) ∧
      (∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
        sameLabelKernel (regularGridCell (k := (2 : ℕ) ^ Jh) (by positivity)) w ≠ 0 →
          ‖dyadicPopulationCoefficients C θ J m w‖ ≤ Cp) ∧
      (∀ᵐ w ∂regularPairDesignMeasure θ ((2 : ℕ) ^ Jh) (by positivity),
        |⟪dyadicPopulationCoefficients C θ J m w,
          pairResponseVector (θ.regression w.1) (θ.regression w.2)⟫| ≤
          B * Real.sqrt (d : ℝ) * paperAllocatedSide C H n *
            (dyadicPilotScale d J) ^ (-paperSpatialExponent C)) := by
  obtain ⟨Cp, hCp, hc⟩ := uniform_domain_admissible_dyadicPopulationCoefficients_supported_bound hreg.1
  let a := paperUpperSaddle C
  let offset := paperUpperShift C
  obtain ⟨B, hB, hb⟩ :
      ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
        ∀ Udom : ExtensionDomain d, ∀ θ : RegressionParameter d, Admissible (C.withDomain Udom) θ →
        ∀ Jh : ℕ, paperDyadicTerminalLevel C a offset H n ≤ Jh →
        ∀ᵐ w ∂regularPairDesignMeasure θ ((2 : ℕ) ^ Jh) (by positivity),
          |⟪dyadicPopulationCoefficients C θ (paperDyadicTerminalLevel C a offset H n)
              (paperDyadicApproximationDegree C a offset H n) w,
            pairResponseVector (θ.regression w.1) (θ.regression w.2)⟫| ≤
            B * Real.sqrt (d : ℝ) * ((2 : ℝ) ^ Jh)⁻¹ *
              (dyadicPilotScale d (paperDyadicTerminalLevel C a offset H n)) ^ (-paperSpatialExponent C) := by
    obtain ⟨E, hE, he⟩ := uniform_domain_admissible_dyadicPopulationResidual_bound C hreg.1
    obtain ⟨B, hB, hb⟩ := eventually_paper_dyadic_bias_budget C hreg.1 a offset H (paperUpperSaddle_pos hreg) hH
    refine ⟨E * B, mul_pos hE hB, ?_⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hb] with n hn
    intro Udom θ hθ Jh hJJh
    filter_upwards [regularPairDesignMeasure_cube_ae hθ (by positivity),
      regularPairDesignMeasure_dyadic_cell_ae θ Jh] with w hw hc
    rw [dyadicPopulationCoefficients_residual]
    have hr : euclideanNorm (w.2 - w.1) ≤ Real.sqrt (d : ℝ) * ((2 : ℝ) ^ Jh)⁻¹ := by
      simpa [Nat.cast_pow, one_div] using euclideanNorm_le_coordinate_radius (x := w.2 - w.1) (by positivity)
          (regular_grid_same_cell_radius hw.2 hw.1 hc)
    apply (he Udom θ hθ _ _ w.1 hw.1 w.2 hw.2
      (dyadicPilotCell_subset_coarser hJJh w.1 hc)).trans
    have hdist : 0 ≤ euclideanNorm (w.2 - w.1) := by unfold euclideanNorm; positivity
    apply le_trans (mul_le_mul_of_nonneg_left hn (mul_nonneg hE.le hdist))
    apply LE.le.trans_eq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hE.le)
      (mul_nonneg hB.le (Real.rpow_nonneg (dyadicPilotScale_pos _ _).le _)))
    ring
  have hg :=
    tendsto_natCast_atTop_atTop.eventually ((eventually_paper_allocated_grid_guard hreg hH).mono fun _ h => h.2)
  refine ⟨Cp, B, hCp, hB, ?_⟩
  filter_upwards [hb, hg] with n hb hg
  intro Udom θ hθ
  dsimp only
  refine ⟨?_, dyadicPopulationCoefficients_first θ _, hc Udom θ hθ _ _ hg _, ?_⟩
  · exact dyadicPopulationCoefficients_measurable θ hθ _ _
  · simpa only [paperAllocatedSide, dyadicRoundedSide_eq_inv_pow, paperAllocatedFinestLevel] using
      hb Udom θ hθ (paperAllocatedFinestLevel C H n) hg

end

section
/-! Genuine all-order inverse-pilot derivative witnesses chosen before every
extension domain, including the actual identity/zero virtual parent at root. -/

open Matrix
open scoped Matrix.Norms.L2Operator

theorem pilotModelConstants_withDomain {d : ℕ} (C : ModelConstants d) (U : ExtensionDomain d) :
    pilotModelConstants (C.withDomain U) = (pilotModelConstants C).withDomain U := rfl

variable {d : ℕ} (C : ModelConstants d) [Nonempty (AnchoredIndex d C.order)] {Y : ℝ}
  (hY : 0 ≤ Y)
include hY

/-- A common genuine vector derivative bound at all actual population means. -/
theorem uniform_domain_dyadic_increment_vector_derivative_bound :
    ∃ D A : ℝ, 0 < D ∧ 0 < A ∧
      ∀ Udom : ExtensionDomain d, ∀ θ : RegressionParameter d, Admissible (C.withDomain Udom) θ →
      ∀ j : ℕ, ∀ x ∈ unitCube d, ∀ y : ℝ, |y| ≤ Y → ∀ m k : ℕ,
      ∀ directions : Fin k → Fin (Fintype.card (incrementVariables (anchoredDimension d C.order))) → ℝ,
        ‖iteratedFDeriv ℝ k
          (incrementFinVector (anchoredDimension d C.order) C.densityLower C.densityUpper
            (anchoredFinTransport d C.order) y m)
          (dyadicIncrementRawMean θ j x) directions‖ ≤
          D * (k.factorial : ℝ) * A ^ k * ∏ i, ‖directions i‖ := by
  obtain ⟨W, hW, hmom⟩ := uniform_domain_admissible_dyadicFinPilotMoments_uniform_bound C
  obtain ⟨B, A, hB, hA, hder⟩ := anchored_population_inverse_derivatives
    (d := d) (ℓ := C.order) C.densityLower_pos
    (C.densityLower_lt_one.trans C.one_lt_densityUpper) hW.le hY
  refine ⟨B, A, hB, hA, ?_⟩
  intro Udom θ hθ j x hx y hy m k directions
  let q := if j = 0 then (fun _ : Covariate d => (1 : ℝ)) else dyadicNormalizedDensity θ (j - 1) x
  have hqm : Measurable q := by
    by_cases hj : j = 0
    · simpa [q, hj, ModelConstants.withDomain] using (measurable_const : Measurable (fun _ : Covariate d => (1 : ℝ)))
    · simpa [q, hj, ModelConstants.withDomain] using dyadicNormalizedDensity_measurable hθ
  have hqb : ∀ᵐ w ∂cubeVolume d, C.densityLower ≤ q w ∧ q w ≤ C.densityUpper := by
    by_cases hj : j = 0
    · exact Filter.Eventually.of_forall (fun _ => by
        simpa [q, hj, ModelConstants.withDomain] using And.intro C.densityLower_lt_one.le C.one_lt_densityUpper.le)
    · simpa [q, hj, ModelConstants.withDomain] using dyadicNormalizedDensity_bounds hθ x
  have hV (t : Bool) : ‖(if j = 0 then (0 : Bool → Fin (anchoredDimension d C.order) → ℝ)
      else dyadicFinPilotMoments θ (j - 1) x) t‖ ≤ W := by
    by_cases hj : j = 0
    · simpa [hj] using hW.le
    · simpa only [hj, ite_false] using hmom Udom θ hθ (j - 1) x hx t
  have hd := hder (dyadicNormalizedAnchor j x) (dyadicNormalizedAnchor (j - 1) x)
    (gridNormalizedAnchor_mem_cube hx)
    (gridNormalizedAnchor_mem_cube hx)
    (dyadicNormalizedDensity θ j x) q
    (dyadicNormalizedDensity_measurable hθ) hqm
    (dyadicNormalizedDensity_bounds hθ x) hqb
    (dyadicFinPilotMoments θ j x) (if j = 0 then 0 else dyadicFinPilotMoments θ (j - 1) x)
    (hmom Udom θ hθ j x hx) hV y hy m k directions
  rw [← dyadicIncrementRawMean_eq_with_virtual_parent θ hθ j x hx] at hd
  order

/-- Uniform-domain U5(4) after arbitrary scalar feature-row postcomposition.
The constants precede the domain and all polynomial/derivative orders. -/
theorem uniform_domain_admissible_dyadic_increment_all_derivative_bound :
    ∃ D A : ℝ, 0 < D ∧ 0 < A ∧
      ∀ Udom : ExtensionDomain d, ∀ θ : RegressionParameter d, Admissible (C.withDomain Udom) θ →
      ∀ j : ℕ, ∀ x ∈ unitCube d, ∀ y : ℝ, |y| ≤ Y → ∀ m k : ℕ,
      ∀ row : Fin (anchoredDimension d C.order) → ℝ,
        ‖iteratedFDeriv ℝ k
          (incrementFinScalar C.densityLower C.densityUpper
            (anchoredFinTransport d C.order) y m row)
          (dyadicIncrementRawMean θ j x)‖ ≤
          (∑ i, |row i|) * D * (k.factorial : ℝ) * A ^ k := by
  obtain ⟨D, A, hD, hA, hder⟩ := uniform_domain_dyadic_increment_vector_derivative_bound C hY
  refine ⟨D, A, hD, hA, ?_⟩
  intro Udom θ hθ j x hx y hy m k row
  have hrow : 0 ≤ ∑ i, |row i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro directions
  rw [incrementFinScalar_iteratedFDeriv]
  apply le_trans ((rowFunctional row).le_opNorm _)
  apply LE.le.trans_eq (mul_le_mul (rowFunctional_norm_le row) (hder Udom θ hθ j x hx y hy m k directions)
    (norm_nonneg _) hrow)
  ring
end

end NearlyMinimax
