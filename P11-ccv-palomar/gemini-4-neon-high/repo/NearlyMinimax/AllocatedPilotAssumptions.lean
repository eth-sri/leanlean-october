module

public import NearlyMinimax.PopulationPilotCoefficients
public import NearlyMinimax.PilotCommonBounds
public import NearlyMinimax.PairPilotFromScalars
public import NearlyMinimax.UpperMasterRate

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Matrix MvPolynomial Filter Set
open scoped BigOperators ENNReal Topology RealInnerProductSpace Matrix.Norms.L2Operator

namespace NearlyMinimax
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

private lemma uniform_domain_dyadic_increment_vector_deriv {d : ℕ} (C : ModelConstants d)
    [Nonempty (AnchoredIndex d C.order)] (Y : ℝ) (hY : 0 ≤ Y) :
    ∃ D A : ℝ, 0 < D ∧ 0 < A ∧
      ∀ Udom : ExtensionDomain d, ∀ θ : RegressionParameter d, Admissible (C.withDomain Udom) θ →
      ∀ j : ℕ, ∀ x ∈ unitCube d, ∀ y : ℝ, |y| ≤ Y → ∀ m k : ℕ,
      ∀ dirs : Fin k → Fin (Fintype.card (incrementVariables (anchoredDimension d C.order))) → ℝ,
        ‖iteratedFDeriv ℝ k (incrementFinVector (anchoredDimension d C.order) C.densityLower C.densityUpper
            (anchoredFinTransport d C.order) y m) (dyadicIncrementRawMean θ j x) dirs‖ ≤
          D * (k.factorial : ℝ) * A ^ k * ∏ i, ‖dirs i‖ := by
  obtain ⟨W, hW, hmom⟩ := anchoredFinMomentFamilies_uniform_bound (d := d) (ℓ := C.order)
    C.densityUpper C.holderBound (zero_le_one.trans C.one_lt_densityUpper.le) C.holderBound_pos.le
  obtain ⟨B, A, hB, hA, hder⟩ := anchored_population_inverse_derivatives (d := d) (ℓ := C.order)
    C.densityLower C.densityUpper W Y C.densityLower_pos (C.densityLower_lt_one.trans C.one_lt_densityUpper) hW.le hY
  refine ⟨B, A, hB, hA, fun Udom θ hθ j x hx y hy m k dirs => ?_⟩
  have hM (j' : ℕ) (t : Bool) : ‖dyadicFinPilotMoments (ℓ := C.order) θ j' x t‖ ≤ W := by
    rw [dyadicFinPilotMoments_eq_anchored (C.withDomain Udom) θ hθ j' x hx]
    exact hmom _ (gridNormalizedAnchor_mem_cube _ (by positivity) x hx) _ _
      ((dyadicNormalizedDensity_bounds (C.withDomain Udom) θ hθ j' x).mono fun _ hw => ⟨C.densityLower_pos.le.trans hw.1, hw.2⟩)
      (fun w hw => admissible_regression_value_bound (C.withDomain Udom) θ hθ _ (dyadicCellAffine_mem_cube j' x w hw)) t
  let q := if j = 0 then (fun _ : Covariate d => (1 : ℝ)) else dyadicNormalizedDensity θ (j - 1) x
  have hqm : Measurable q := by
    by_cases hj : j = 0
    · simpa [q, hj] using (measurable_const : Measurable fun _ : Covariate d => (1 : ℝ))
    · simpa [q, hj] using dyadicNormalizedDensity_measurable (C.withDomain Udom) θ hθ (j - 1) x
  have hqb : ∀ᵐ w ∂cubeVolume d, C.densityLower ≤ q w ∧ q w ≤ C.densityUpper := by
    by_cases hj : j = 0
    · exact Eventually.of_forall fun _ => by simpa [q, hj] using And.intro C.densityLower_lt_one.le C.one_lt_densityUpper.le
    · simpa [q, hj, ModelConstants.withDomain] using dyadicNormalizedDensity_bounds (C.withDomain Udom) θ hθ (j - 1) x
  have hV (t : Bool) : ‖(if j = 0 then (0 : Bool → Fin (anchoredDimension d C.order) → ℝ) else dyadicFinPilotMoments θ (j - 1) x) t‖ ≤ W := by
    by_cases hj : j = 0
    · simpa [hj] using hW.le
    · simpa only [hj, ite_false] using hM (j - 1) t
  have hd := hder (dyadicNormalizedAnchor j x) (dyadicNormalizedAnchor (j - 1) x)
    (gridNormalizedAnchor_mem_cube ((2 : ℕ) ^ j) (by positivity) x hx)
    (gridNormalizedAnchor_mem_cube ((2 : ℕ) ^ (j - 1)) (by positivity) x hx)
    (dyadicNormalizedDensity θ j x) q (dyadicNormalizedDensity_measurable (C.withDomain Udom) θ hθ j x) hqm
    (dyadicNormalizedDensity_bounds (C.withDomain Udom) θ hθ j x) hqb
    (dyadicFinPilotMoments θ j x) (if j = 0 then 0 else dyadicFinPilotMoments θ (j - 1) x) (hM j) hV y hy m k dirs
  rwa [← dyadicIncrementRawMean_eq_with_virtual_parent (C.withDomain Udom) θ hθ j x hx] at hd

private lemma uniform_domain_population_coeff_bound {d : ℕ} (C : ModelConstants d) (hs : 1 < C.smoothness) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ Udom : ExtensionDomain d, ∀ θ : RegressionParameter d, Admissible (C.withDomain Udom) θ →
      ∀ J Jh : ℕ, J ≤ Jh → ∀ m : ℕ → ℕ,
      ∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
        sameLabelKernel (regularGridCell ((2 : ℕ) ^ Jh) (by positivity)) w ≠ 0 →
          ‖dyadicPopulationCoefficients C θ J m w‖ ≤ Cp := by
  have := anchoredIndex_nonempty_of_one_lt_smoothness C hs
  obtain ⟨B, _, hB, _, hder⟩ := uniform_domain_dyadic_increment_vector_deriv C 1 zero_le_one
  let R := (2 * (anchoredDimension d C.order : ℝ) * Real.sqrt (d : ℝ)) * (2 * B)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  refine ⟨Real.sqrt 3 * (1 + R), by positivity, fun Udom θ hθ J Jh hJJh m => ?_⟩
  have := designLaw_isProbability (C.withDomain Udom) θ hθ
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := designLaw θ) (ν := designLaw θ)).ae (designLaw_cube_ae θ),
    (Measure.quasiMeasurePreserving_snd (μ := designLaw θ) (ν := designLaw θ)).ae (designLaw_cube_ae θ)] with w hx hy hne
  have hcell : w.2 ∈ dyadicPilotCell J w.1 :=
    dyadicPilotCell_subset_coarser J Jh hJJh w.1 (by
      change regularGridCell ((2 : ℕ) ^ Jh) (by positivity) w.2 = regularGridCell ((2 : ℕ) ^ Jh) (by positivity) w.1
      by_contra h; exact hne (by simp [sameLabelKernel, Ne.symm h]))
  have hpoly (j : ℕ) (y : ℝ) (hy' : |y| ≤ 1) (m' : ℕ) : ‖dyadicPopulationPolynomial C θ j w.1 y m'‖ ≤ B := by
    simpa only [dyadicPopulationPolynomial, iteratedFDeriv_zero_apply, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one,
      Fin.prod_univ_zero] using hder Udom θ hθ j w.1 hx y hy' m' 0 Fin.elim0
  have hsum (t : Bool) : |dyadicPopulationPilotSum C θ J m t w| ≤ R := by
    have hraw (j : ℕ) : ‖dyadicPopulationRawPolynomial C θ j w.1 t (m j)‖ ≤ 2 * B := by
      have h0 := hpoly j 0 (by norm_num) (m j); have h1 := hpoly j 1 (by norm_num) (m j)
      cases t
      · rw [show dyadicPopulationRawPolynomial C θ j w.1 false (m j) = dyadicPopulationPolynomial C θ j w.1 0 (m j) by
          rw [dyadicPopulationPolynomial_affine, zero_smul, sub_zero]]; linarith
      · rw [show dyadicPopulationRawPolynomial C θ j w.1 true (m j) = dyadicPopulationPolynomial C θ j w.1 0 (m j) - dyadicPopulationPolynomial C θ j w.1 1 (m j) by
          rw [dyadicPopulationPolynomial_affine, dyadicPopulationPolynomial_affine]; simp only [zero_smul, sub_zero, one_smul]; abel]
        exact (norm_sub_le _ _).trans (by linarith)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => (finite_row_abs_dot_le_pi_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hraw j) (Finset.sum_nonneg fun _ _ => abs_nonneg _))).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (dyadicPilotRow_total_abs_le J w.1 w.2 hx hy hcell) (by positivity)
  have hcoord (i : Fin 3) : |dyadicPopulationCoefficients C θ J m w i| ≤ 1 + R := by
    fin_cases i
    · simpa [dyadicPopulationCoefficients] using hR
    · change |-1 + dyadicPopulationPilotSum C θ J m true w| ≤ 1 + R
      exact (abs_add_le _ _).trans (by simpa using add_le_add_left (hsum true) 1)
    · change |-dyadicPopulationPilotSum C θ J m false w| ≤ 1 + R
      rw [abs_neg]; exact (hsum false).trans (by linarith)
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, (Finset.sum_le_sum (g := fun _ => (1 + R) ^ 2) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (by simpa only [Real.norm_eq_abs] using hcoord i) 2).trans_eq
    (by simp [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)])⟩

theorem uniform_domain_allocated_population_pair_witnesses {d : ℕ} (C : ModelConstants d)
    (hreg : highSmoothnessRegime C) {H : ℝ} (hH : 0 < H) :
    ∃ Cp B : ℝ, 0 < Cp ∧ 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ Udom : ExtensionDomain d, ∀ θ : RegressionParameter d, Admissible (C.withDomain Udom) θ →
      let J := paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H n
      let m := paperDyadicApproximationDegree C (paperUpperSaddle C) (paperUpperShift C) H n
      let Jh := paperAllocatedFinestLevel C H n
      Measurable (dyadicPopulationCoefficients C θ J m) ∧
      (∀ w, dyadicPopulationCoefficients C θ J m w 0 = 1) ∧
      (∀ᵐ w ∂(designLaw θ).prod (designLaw θ),
        sameLabelKernel (regularGridCell ((2 : ℕ) ^ Jh) (by positivity)) w ≠ 0 →
          ‖dyadicPopulationCoefficients C θ J m w‖ ≤ Cp) ∧
      (∀ᵐ w ∂regularPairDesignMeasure θ ((2 : ℕ) ^ Jh) (by positivity),
        |⟪dyadicPopulationCoefficients C θ J m w,
          pairResponseVector (θ.regression w.1) (θ.regression w.2)⟫| ≤
          B * Real.sqrt (d : ℝ) * paperAllocatedSide C H n *
            (dyadicPilotScale d J) ^ (-paperSpatialExponent C)) := by
  have := anchoredIndex_nonempty_of_one_lt_smoothness C hreg.1
  obtain ⟨Cp, hCp, hc⟩ := uniform_domain_population_coeff_bound C hreg.1
  obtain ⟨Dfit, hDfit, hfit⟩ := anchoredPopulationFit_coefficient_error (d := d) (ℓ := C.order)
    C.densityLower C.densityUpper C.densityLower_pos (by linarith [C.one_lt_densityUpper])
  obtain ⟨Dpt, hDpt, hpt⟩ := anchoredPopulationFit_pointwise_error (d := d) (ℓ := C.order)
    C.densityLower C.densityUpper C.densityLower_pos (by linarith [C.one_lt_densityUpper])
  obtain ⟨χ, hχ, hcond⟩ := anchoredFinSimilarityUnit_uniform_condition (d := d) (ℓ := C.order)
  let T := (d : ℝ) ^ C.order * (2 * C.holderBound) / C.order.factorial
  have hT : 0 ≤ T := by dsimp [T]; have := C.holderBound_pos; positivity
  let Efit := max 1 (T * max 1 ((Real.sqrt (d : ℝ)) ^ C.smoothness) + Dpt * (taylorErrorFactor C * C.holderBound))
  let Dtay := max 1 (Dfit * (taylorErrorFactor C * C.holderBound))
  let Einc := max (max 1 (Dfit * (2 * C.holderBound))) (Dtay * (1 + (1 / 2) * (2 : ℝ) ^ C.smoothness))
  let E₀ := χ ^ 2 * C.densityUpper ^ (anchoredDimension d C.order + 1) *
    parentInverseErrorConstant C.densityLower C.densityUpper (anchoredDimension d C.order)
  let Epoly := max 1 (max 1 (E₀ * Einc) * (anchoredDimension d C.order : ℝ))
  let E := max Efit Epoly
  have hE : 0 < E := (zero_lt_one.trans_le (le_max_left _ _)).trans_le (le_max_left _ _)
  obtain ⟨B₀, hB₀, hb0⟩ := eventually_paper_dyadic_bias_budget C hreg.1 (paperUpperSaddle C) (paperUpperShift C) H (paperUpperSaddle_pos C hreg) hH
  refine ⟨Cp, E * B₀, hCp, mul_pos hE hB₀, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hb0,
    tendsto_natCast_atTop_atTop.eventually ((eventually_paper_allocated_grid_guard C hreg hH).mono fun _ h => h.2)] with n hbn hg
  intro Udom θ hθ; dsimp only
  let J := paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) H n
  let m := paperDyadicApproximationDegree C (paperUpperSaddle C) (paperUpperShift C) H n
  let Jh := paperAllocatedFinestLevel C H n
  refine ⟨dyadicPopulationCoefficients_measurable (C.withDomain Udom) θ hθ J m, fun _ => rfl, hc Udom θ hθ J Jh hg m, ?_⟩
  have hcell_ae : ∀ᵐ w ∂regularPairDesignMeasure θ ((2 : ℕ) ^ Jh) (by positivity), w.2 ∈ dyadicPilotCell Jh w.1 :=
    regularPairDesignMeasure_ae_of_supported _ _ _ (Eventually.of_forall fun w hw => by
      change regularGridCell ((2 : ℕ) ^ Jh) (by positivity) w.2 = regularGridCell ((2 : ℕ) ^ Jh) (by positivity) w.1
      by_contra h; exact hw (by simp [sameLabelKernel, Ne.symm h]))
  filter_upwards [regularPairDesignMeasure_cube_ae (C.withDomain Udom) θ hθ ((2 : ℕ) ^ Jh) (by positivity), hcell_ae] with w hw hcw
  rw [dyadicPopulationCoefficients_residual]
  have hcellJ : w.2 ∈ dyadicPilotCell J w.1 := dyadicPilotCell_subset_coarser J Jh hg w.1 hcw
  obtain ⟨c, hc_tay⟩ := admissible_dyadic_taylor_family (C.withDomain Udom) θ hθ w.1 hw.1
  have htay (j : ℕ) : ‖(EuclideanSpace.equiv (AnchoredIndex d C.order) ℝ).symm
      (dyadicPopulationFit θ j w.1 - dyadicTaylorCoefficients c j)‖ ≤ Dtay * (((2 : ℝ) ^ j)⁻¹) ^ C.smoothness := by
    let R := taylorErrorFactor C * C.holderBound * (((2 : ℝ) ^ j)⁻¹) ^ C.smoothness
    rw [dyadicPopulationFit_eq_normalized (C.withDomain Udom) θ hθ]
    have h := hfit _ (gridNormalizedAnchor_mem_cube _ (by positivity) w.1 hw.1) _ _
      (dyadicNormalizedDensity_measurable (C.withDomain Udom) θ hθ j w.1) (dyadicNormalizedDensity_bounds (C.withDomain Udom) θ hθ j w.1)
      (dyadicRegressionDifference_continuousOn (C.withDomain Udom) θ hθ j w.1) (dyadicTaylorCoefficients c j) R
      (mul_nonneg (mul_nonneg (taylorErrorFactor_pos C).le C.holderBound_pos.le) (Real.rpow_nonneg (by positivity) _))
      (fun v hv => (hc_tay j v hv).1)
    exact h.trans ((by dsimp [R]; ring : _ = _).trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)))
  have hinc (j : ℕ) : ‖(EuclideanSpace.equiv (AnchoredIndex d C.order) ℝ).symm (dyadicPopulationIncrement θ w.1 j)‖ ≤
      Einc * (((2 : ℝ) ^ j)⁻¹) ^ C.smoothness := by
    cases j with
    | zero =>
      have hres (v : Covariate d) (hv : v ∈ unitCube d) :
          |dyadicRegressionDifference θ 0 w.1 v - anchoredFitPolynomial (dyadicNormalizedAnchor 0 w.1) (0 : AnchoredIndex d C.order → ℝ) v| ≤ 2 * C.holderBound := by
        simp only [anchoredFitPolynomial, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
        have ha := admissible_regression_value_bound (C.withDomain Udom) θ hθ _ (dyadicCellAffine_mem_cube 0 w.1 v hv)
        have hb := admissible_regression_value_bound (C.withDomain Udom) θ hθ w.1 hw.1
        dsimp [ModelConstants.withDomain] at ha hb
        exact (abs_sub _ _).trans (by linarith)
      have h := hfit _ (gridNormalizedAnchor_mem_cube _ (by positivity) w.1 hw.1) _ _
        (dyadicNormalizedDensity_measurable (C.withDomain Udom) θ hθ 0 w.1) (dyadicNormalizedDensity_bounds (C.withDomain Udom) θ hθ 0 w.1)
        (dyadicRegressionDifference_continuousOn (C.withDomain Udom) θ hθ 0 w.1) 0 (2 * C.holderBound) (by linarith [C.holderBound_pos]) hres
      change ‖(EuclideanSpace.equiv (AnchoredIndex d C.order) ℝ).symm (dyadicPopulationFit θ 0 w.1)‖ ≤ _
      rw [dyadicPopulationFit_eq_normalized (C.withDomain Udom) θ hθ]
      simpa only [sub_zero, dyadicNormalizedAnchor, pow_zero, inv_one, Real.one_rpow, mul_one] using h.trans ((le_max_right 1 _).trans (le_max_left _ _))
    | succ j =>
      let c' : AnchoredIndex d C.order → ℝ := c
      let e := fun i => dyadicPopulationFit (ℓ := C.order) θ i w.1 - dyadicTaylorCoefficients c' i
      rw [dyadicPopulationIncrement_error_identity θ w.1 c' j]
      have hsub : ‖(EuclideanSpace.equiv (AnchoredIndex d C.order) ℝ).symm (e (j + 1) - anchoredTransport d C.order *ᵥ e j)‖ ≤
          ‖(EuclideanSpace.equiv (AnchoredIndex d C.order) ℝ).symm (e (j + 1))‖ +
          ‖(EuclideanSpace.equiv (AnchoredIndex d C.order) ℝ).symm (anchoredTransport d C.order *ᵥ e j)‖ := by
        simpa [EuclideanSpace.equiv] using norm_sub_le ((EuclideanSpace.equiv (AnchoredIndex d C.order) ℝ).symm (e (j + 1)))
          ((EuclideanSpace.equiv (AnchoredIndex d C.order) ℝ).symm (anchoredTransport d C.order *ᵥ e j))
      have ht' := (anchoredTransport_euclidean_norm (e j)).trans (mul_le_mul_of_nonneg_left (htay j) (by norm_num : (0 : ℝ) ≤ 1 / 2))
      refine (hsub.trans (add_le_add (htay (j + 1)) ht')).trans ?_
      rw [dyadic_inverse_scale_succ j, Real.mul_rpow (by norm_num) (by positivity)]
      exact (by ring : _ = Dtay * (1 + (1 / 2) * (2 : ℝ) ^ C.smoothness) * (((2 : ℝ) ^ (j + 1))⁻¹) ^ C.smoothness).trans_le
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _))
  have hfit_err : |θ.regression w.2 - θ.regression w.1 - dyadicAnchoredFeature J w.1 w.2 ⬝ᵥ dyadicPopulationFit (ℓ := C.order) θ J w.1| ≤
      Efit * euclideanNorm (w.2 - w.1) * (((2 : ℝ) ^ J)⁻¹) ^ (C.smoothness - 1) := by
    have hv : dyadicNormalizedAnchor J w.2 ∈ unitCube d := gridNormalizedAnchor_mem_cube _ (by positivity) w.2 hw.2
    have hu : dyadicNormalizedAnchor J w.1 ∈ unitCube d := gridNormalizedAnchor_mem_cube _ (by positivity) w.1 hw.1
    let R := taylorErrorFactor C * C.holderBound * (((2 : ℝ) ^ J)⁻¹) ^ C.smoothness
    have hp := hpt _ hu _ _ (dyadicNormalizedDensity_measurable (C.withDomain Udom) θ hθ J w.1)
      (dyadicNormalizedDensity_bounds (C.withDomain Udom) θ hθ J w.1) (dyadicRegressionDifference_continuousOn (C.withDomain Udom) θ hθ J w.1)
      (dyadicTaylorCoefficients c J) R (mul_nonneg (mul_nonneg (taylorErrorFactor_pos C).le C.holderBound_pos.le) (Real.rpow_nonneg (by positivity) _))
      (fun v' hv' => (hc_tay J v' hv').1) (dyadicNormalizedAnchor J w.2) hv
    rw [← dyadicPopulationFit_eq_normalized (C.withDomain Udom) θ hθ, dyadicPopulationFit_physical_evaluation J w.1 w.2 hcellJ] at hp
    unfold dyadicRegressionDifference at hp; rw [dyadicCellAffine_same_cell J w.1 w.2 hcellJ] at hp
    have hrad : euclideanNorm (dyadicNormalizedAnchor J w.2 - dyadicNormalizedAnchor J w.1) ≤ Real.sqrt (d : ℝ) := by
      simpa only [mul_one] using euclideanNorm_le_coordinate_radius (dyadicNormalizedAnchor J w.2 - dyadicNormalizedAnchor J w.1) 1 (by norm_num)
        fun i => by change |dyadicNormalizedAnchor J w.2 i - dyadicNormalizedAnchor J w.1 i| ≤ 1; exact abs_le.mpr ⟨by linarith [(hv i).1, (hu i).2], by linarith [(hv i).2, (hu i).1]⟩
    have hpow := bounded_rpow_le_linear _ _ _ (by unfold euclideanNorm; positivity) hrad hreg.1.le
    have hT0 : 0 ≤ T * (((2 : ℝ) ^ J)⁻¹) ^ C.smoothness := mul_nonneg hT (Real.rpow_nonneg (by positivity) _)
    have hhc : |θ.regression w.2 - θ.regression w.1 - anchoredFitPolynomial (dyadicNormalizedAnchor J w.1) (dyadicTaylorCoefficients c J) (dyadicNormalizedAnchor J w.2)| ≤
        T * (((2 : ℝ) ^ J)⁻¹) ^ C.smoothness * euclideanNorm (dyadicNormalizedAnchor J w.2 - dyadicNormalizedAnchor J w.1) ^ C.smoothness := by
      have h2 := (hc_tay J (dyadicNormalizedAnchor J w.2) hv).2
      unfold dyadicRegressionDifference at h2; rw [dyadicCellAffine_same_cell J w.1 w.2 hcellJ] at h2
      simpa only [T, ModelConstants.withDomain, mul_assoc] using h2
    have h1 : |θ.regression w.2 - θ.regression w.1 - dyadicAnchoredFeature J w.1 w.2 ⬝ᵥ dyadicPopulationFit (ℓ := C.order) θ J w.1| ≤
        Efit * (((2 : ℝ) ^ J)⁻¹) ^ C.smoothness * euclideanNorm (dyadicNormalizedAnchor J w.2 - dyadicNormalizedAnchor J w.1) := by
      calc _ ≤ |θ.regression w.2 - θ.regression w.1 - anchoredFitPolynomial (dyadicNormalizedAnchor J w.1) (dyadicTaylorCoefficients c J) (dyadicNormalizedAnchor J w.2)| +
              Dpt * R * euclideanNorm (dyadicNormalizedAnchor J w.2 - dyadicNormalizedAnchor J w.1) := hp
        _ ≤ T * (((2 : ℝ) ^ J)⁻¹) ^ C.smoothness * (max 1 ((Real.sqrt (d : ℝ)) ^ C.smoothness) * euclideanNorm (dyadicNormalizedAnchor J w.2 - dyadicNormalizedAnchor J w.1)) +
              Dpt * R * euclideanNorm (dyadicNormalizedAnchor J w.2 - dyadicNormalizedAnchor J w.1) :=
              add_le_add (hhc.trans (mul_le_mul_of_nonneg_left hpow hT0)) le_rfl
        _ = (T * max 1 ((Real.sqrt (d : ℝ)) ^ C.smoothness) + Dpt * (taylorErrorFactor C * C.holderBound)) *
              (((2 : ℝ) ^ J)⁻¹) ^ C.smoothness * euclideanNorm (dyadicNormalizedAnchor J w.2 - dyadicNormalizedAnchor J w.1) := by dsimp [R]; ring
        _ ≤ Efit * (((2 : ℝ) ^ J)⁻¹) ^ C.smoothness * euclideanNorm (dyadicNormalizedAnchor J w.2 - dyadicNormalizedAnchor J w.1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)) (by unfold euclideanNorm; positivity)
    refine h1.trans_eq ?_
    have hd := dyadicCellAffine_euclidean_distance J w.1 (dyadicNormalizedAnchor J w.2)
    rw [dyadicCellAffine_same_cell J w.1 w.2 hcellJ] at hd
    rw [mul_assoc, positive_rpow_times_distance _ _ _ (by positivity), ← hd]; ring
  have hpoly_err (j : ℕ) (hj : j ≤ J) :
      |dyadicPilotRow j w.1 w.2 ⬝ᵥ dyadicPopulationPolynomial C θ j w.1 (θ.regression w.1) (m j) -
        dyadicAnchoredFeature j w.1 w.2 ⬝ᵥ dyadicPopulationIncrement (ℓ := C.order) θ w.1 j| ≤
      Epoly * euclideanNorm (w.2 - w.1) * (((2 : ℝ) ^ j)⁻¹) ^ (C.smoothness - 1) *
        ((m j + 1 : ℕ) : ℝ) ^ anchoredDimension d C.order * Real.exp (-(m j : ℝ) * paperTau C) := by
    let u := dyadicNormalizedAnchor j w.1; let v := dyadicNormalizedAnchor (j - 1) w.1
    let p := dyadicNormalizedDensity θ j w.1
    let q := if j = 0 then (fun _ : Covariate d => (1 : ℝ)) else dyadicNormalizedDensity θ (j - 1) w.1
    let U := dyadicFinPilotMoments (ℓ := C.order) θ j w.1
    let V := if j = 0 then 0 else dyadicFinPilotMoments (ℓ := C.order) θ (j - 1) w.1
    have hqm : Measurable q := by
      by_cases hj0 : j = 0
      · simpa [q, hj0] using (measurable_const : Measurable fun _ : Covariate d => (1 : ℝ))
      · simpa [q, hj0] using dyadicNormalizedDensity_measurable (C.withDomain Udom) θ hθ (j - 1) w.1
    have hqb : ∀ᵐ z ∂cubeVolume d, C.densityLower ≤ q z ∧ q z ≤ C.densityUpper := by
      by_cases hj0 : j = 0
      · exact Eventually.of_forall fun _ => by simpa [q, hj0] using And.intro C.densityLower_lt_one.le C.one_lt_densityUpper.le
      · simpa [q, hj0, ModelConstants.withDomain] using dyadicNormalizedDensity_bounds (C.withDomain Udom) θ hθ (j - 1) w.1
    have hpar : anchoredFinNormalizedGram (ℓ := C.order) v q = if j = 0 then 1 else dyadicFinPilotGram θ (j - 1) w.1 := by
      by_cases hj0 : j = 0
      · simp [q, hj0, anchoredFinNormalizedGram_one]
      · simp only [q, hj0, ite_false]; exact (dyadicFinPilotGram_eq_normalized (C.withDomain Udom) θ hθ (j - 1) w.1).symm
    have hact : (anchoredFinNormalizedGram (ℓ := C.order) u p)⁻¹ *ᵥ (U false - θ.regression w.1 • U true) -
        anchoredFinTransport d C.order *ᵥ ((anchoredFinNormalizedGram v q)⁻¹ *ᵥ (V false - θ.regression w.1 • V true)) =
        anchoredFinVector (dyadicPopulationIncrement θ w.1 j) := by
      rw [hpar, ← dyadicFinPilotGram_eq_normalized (C.withDomain Udom) θ hθ j w.1]
      exact dyadicFinite_increment_eq_actual (C.withDomain Udom) θ hθ j w.1 hw.1
    have he := anchoredNormalized_increment_error u v p q (dyadicNormalizedDensity_measurable (C.withDomain Udom) θ hθ j w.1) hqm
      C.densityLower C.densityUpper χ (Einc * (((2 : ℝ) ^ j)⁻¹) ^ C.smoothness) C.densityLower_pos
      (C.densityLower_lt_one.trans C.one_lt_densityUpper) (dyadicNormalizedDensity_bounds (C.withDomain Udom) θ hθ j w.1) hqb
      (hcond u (gridNormalizedAnchor_mem_cube _ (by positivity) w.1 hw.1)) U V (θ.regression w.1) (anchoredFinTransport d C.order)
      (by rw [hact, anchoredFinVector_norm]; exact hinc j) (m j)
    rw [hact, exteriorTau_sqrt_ratio C.densityLower C.densityUpper C.densityLower_pos (C.densityLower_lt_one.trans C.one_lt_densityUpper)] at he
    have hval : dyadicIncrementRawMean (ℓ := C.order) θ j w.1 = fun a =>
        incrementValuation (anchoredFinNormalizedGram u p) (anchoredFinNormalizedGram v q) U V
          ((Fintype.equivFin (incrementVariables (anchoredDimension d C.order))).symm a) := by
      rw [dyadicIncrementRawMean_eq_population (C.withDomain Udom) θ hθ j w.1 hw.1]
      have hcur : anchoredFinNormalizedGram (ℓ := C.order) u p = dyadicFinPilotGram θ j w.1 :=
        (dyadicFinPilotGram_eq_normalized (C.withDomain Udom) θ hθ j w.1).symm
      simp only [dyadicIncrementPopulation, hpar, hcur]; rfl
    have hnorm : ‖(EuclideanSpace.equiv (Fin (anchoredDimension d C.order)) ℝ).symm
        (dyadicPopulationPolynomial C θ j w.1 (θ.regression w.1) (m j) - anchoredFinVector (dyadicPopulationIncrement θ w.1 j))‖ ≤
        max 1 (E₀ * Einc) * (((2 : ℝ) ^ j)⁻¹) ^ C.smoothness * ((m j + 1 : ℕ) : ℝ) ^ anchoredDimension d C.order * Real.exp (-(m j : ℝ) * paperTau C) := by
      unfold dyadicPopulationPolynomial; rw [hval, incrementFinVector_eval_population]
      calc _ ≤ E₀ * (Einc * (((2 : ℝ) ^ j)⁻¹) ^ C.smoothness) * ((m j + 1 : ℕ) : ℝ) ^ anchoredDimension d C.order * Real.exp (-(m j : ℝ) * paperTau C) := he
        _ = (E₀ * Einc) * (((2 : ℝ) ^ j)⁻¹) ^ C.smoothness * ((m j + 1 : ℕ) : ℝ) ^ anchoredDimension d C.order * Real.exp (-(m j : ℝ) * paperTau C) := by ring
        _ ≤ _ := by gcongr; exact le_max_right _ _
    rw [← dyadicPilotRow_dot_coefficients, ← dotProduct_sub]
    refine (finite_row_abs_dot_le_euclidean_norm _ _).trans ?_
    have hr := dyadicPilotRow_sum_abs_le_distance (ℓ := C.order) j w.1 w.2 hw.1 hw.2 (dyadicPilotCell_subset_coarser j J hj w.1 hcellJ)
    have hd : 0 ≤ euclideanNorm (w.2 - w.1) := by unfold euclideanNorm; positivity
    calc _ ≤ ((anchoredDimension d C.order : ℝ) * (2 : ℝ) ^ j * euclideanNorm (w.2 - w.1)) *
            (max 1 (E₀ * Einc) * (((2 : ℝ) ^ j)⁻¹) ^ C.smoothness * ((m j + 1 : ℕ) : ℝ) ^ anchoredDimension d C.order * Real.exp (-(m j : ℝ) * paperTau C)) :=
          mul_le_mul hr hnorm (norm_nonneg _) (by positivity)
      _ = (max 1 (E₀ * Einc) * (anchoredDimension d C.order : ℝ)) * euclideanNorm (w.2 - w.1) *
            ((2 : ℝ) ^ j * (((2 : ℝ) ^ j)⁻¹) ^ C.smoothness) * ((m j + 1 : ℕ) : ℝ) ^ anchoredDimension d C.order * Real.exp (-(m j : ℝ) * paperTau C) := by ring
      _ = (max 1 (E₀ * Einc) * (anchoredDimension d C.order : ℝ)) * euclideanNorm (w.2 - w.1) *
            (((2 : ℝ) ^ j)⁻¹) ^ (C.smoothness - 1) * ((m j + 1 : ℕ) : ℝ) ^ anchoredDimension d C.order * Real.exp (-(m j : ℝ) * paperTau C) := by
          rw [dyadic_scale_rpow_cancel]
      _ ≤ _ := by gcongr; exact le_max_right _ _
  have hres : |dyadicPopulationResidual C θ J m w.1 w.2| ≤ E * euclideanNorm (w.2 - w.1) * dyadicPopulationBiasBudget C J m := by
    have heq : dyadicPopulationResidual C θ J m w.1 w.2 =
        (θ.regression w.2 - θ.regression w.1 - dyadicAnchoredFeature J w.1 w.2 ⬝ᵥ dyadicPopulationFit (ℓ := C.order) θ J w.1) +
        ∑ j ∈ Finset.range (J + 1), (dyadicAnchoredFeature j w.1 w.2 ⬝ᵥ dyadicPopulationIncrement (ℓ := C.order) θ w.1 j -
          dyadicPilotRow j w.1 w.2 ⬝ᵥ dyadicPopulationPolynomial C θ j w.1 (θ.regression w.1) (m j)) := by
      rw [dyadicPopulationIncrement_telescope, Finset.sum_sub_distrib]; unfold dyadicPopulationResidual; ring
    rw [heq]; have hd : 0 ≤ euclideanNorm (w.2 - w.1) := by unfold euclideanNorm; positivity
    refine ((abs_add_le _ _).trans (add_le_add hfit_err (Finset.abs_sum_le_sum_abs _ _))).trans ?_
    have hsum := Finset.sum_le_sum (s := Finset.range (J + 1))
      (f := fun j => |dyadicAnchoredFeature j w.1 w.2 ⬝ᵥ dyadicPopulationIncrement (ℓ := C.order) θ w.1 j -
          dyadicPilotRow j w.1 w.2 ⬝ᵥ dyadicPopulationPolynomial C θ j w.1 (θ.regression w.1) (m j)|)
      (g := fun j => E * euclideanNorm (w.2 - w.1) * (((2 : ℝ) ^ j)⁻¹) ^ (C.smoothness - 1) * ((m j + 1 : ℕ) : ℝ) ^ anchoredDimension d C.order * Real.exp (-(m j : ℝ) * paperTau C))
      fun j hj => by rw [abs_sub_comm]; exact (hpoly_err j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans (by gcongr; exact le_max_right _ _)
    refine (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left Efit Epoly) hd)
      (Real.rpow_nonneg (by positivity) _)) hsum).trans_eq ?_
    unfold dyadicPopulationBiasBudget; rw [mul_add, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  have hrad : euclideanNorm (w.2 - w.1) ≤ Real.sqrt (d : ℝ) * ((2 : ℝ) ^ Jh)⁻¹ := by
    simpa [Nat.cast_pow, one_div] using euclideanNorm_le_coordinate_radius (w.2 - w.1) (1 / (((2 : ℕ) ^ Jh : ℕ) : ℝ)) (by positivity)
      (regular_grid_same_cell_radius ((2 : ℕ) ^ Jh) (by positivity) w.2 w.1 hw.2 hw.1 hcw)
  have hd : 0 ≤ euclideanNorm (w.2 - w.1) := by unfold euclideanNorm; positivity
  refine hres.trans ((mul_le_mul_of_nonneg_left hbn (mul_nonneg hE.le hd)).trans ?_)
  change E * euclideanNorm (w.2 - w.1) * (B₀ * (dyadicPilotScale d J) ^ (-paperSpatialExponent C)) ≤
    E * B₀ * Real.sqrt (d : ℝ) * paperAllocatedSide C H n * (dyadicPilotScale d J) ^ (-paperSpatialExponent C)
  rw [paperAllocatedSide, dyadicRoundedSide_eq_inv_pow]
  have hrad' : euclideanNorm (w.2 - w.1) ≤ Real.sqrt (d : ℝ) * ((2 : ℝ) ^ paperAllocatedFinestLevel C H n)⁻¹ := hrad
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrad' hE.le)
    (mul_nonneg hB₀.le (Real.rpow_nonneg (dyadicPilotScale_pos _ _).le _))).trans_eq (by unfold paperAllocatedFinestLevel; push_cast; ring)

theorem uniform_domain_eventually_allocated_pair_pilot_assumptions {d : ℕ}
    (C : ModelConstants d) (hreg : highSmoothnessRegime C) :
    ∃ A Cp : ℝ, 0 < A ∧ 0 < Cp ∧ ∀ C₀ C_D : ℝ, 0 < C₀ → 0 < C_D →
      ∀ᶠ n : ℕ in atTop, ∀ U : ExtensionDomain d, ∀ θ : RegressionParameter d,
      Admissible (C.withDomain U) θ →
      PairPilotAssumptions θ ((2 : ℕ) ^ paperAllocatedFinestLevel C (C₀ * C_D) n)
        (by positivity) (sampleLaw θ (threeBlockSize n))
        (dyadicPopulationCoefficients C θ
          (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n)
          (paperDyadicApproximationDegree C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n))
        (fun z w => twoScalarPilotVector
          (dyadicMultilevelErrorField C θ (threeBlockSize n)
            (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n)
            0 (paperDyadicApproximationDegree C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n) z w)
          (dyadicMultilevelErrorField C θ (threeBlockSize n)
            (paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n)
            1 (paperDyadicApproximationDegree C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n) z w))
        Cp (paperAllocatedPilotBudget (pilotModelConstants C) A C₀ C_D n)
        (Cp ^ 2 * paperAllocatedPilotBudget (pilotModelConstants C) A C₀ C_D n / (n : ℝ)) := by
  haveI : Nonempty (AnchoredIndex d C.order) := anchoredIndex_nonempty_of_one_lt_smoothness C hreg.1
  haveI : Nonempty (AnchoredIndex d (pilotModelConstants C).order) := inferInstanceAs (Nonempty (AnchoredIndex d C.order))
  obtain ⟨D, A, hD, hA, hder_vec⟩ := uniform_domain_dyadic_increment_vector_deriv (pilotModelConstants C)
    (pilotModelConstants C).holderBound (pilotModelConstants C).holderBound_pos.le
  obtain ⟨Cp₀, _, hbar⟩ := uniform_domain_population_coeff_bound C hreg.1
  let point : ℝ := 4 * ((anchoredDimension d C.order : ℝ) * D) ^ 2 * (d : ℝ)
  let test : ℝ := 4 * C.densityUpper ^ 2 * (2 : ℝ) ^ d * ((anchoredDimension d C.order : ℝ) * D) ^ 2 * (d : ℝ)
  let Cp : ℝ := max Cp₀ (max 1 (5 * point + 72 * test + 1))
  have hp0 : 0 ≤ point := by dsimp [point]; positivity
  have ht0 : 0 ≤ test := by dsimp [test]; positivity
  have hC1 : 1 ≤ Cp := (le_max_left _ _).trans (le_max_right _ _)
  have hCall : 5 * point + 72 * test + 1 ≤ Cp := (le_max_right _ _).trans (le_max_right _ _)
  have hCp : 0 < Cp := zero_lt_one.trans_le hC1
  refine ⟨A, Cp, hA, hCp, fun C₀ C_D hC hD_pos => ?_⟩
  have hH : 0 < C₀ * C_D := mul_pos hC hD_pos
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ((eventually_paper_allocated_grid_guard C hreg hH).mono fun _ h => h.2),
    eventually_paper_degree_three_block_guards C hreg.1 (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) (paperUpperSaddle_pos C hreg) hH,
    eventually_ge_atTop (6 : ℕ)] with n hJL hdeg h6 U θ hθ
  let N := threeBlockSize n
  let J := paperDyadicTerminalLevel C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n
  let m := paperDyadicApproximationDegree C (paperUpperSaddle C) (paperUpperShift C) (C₀ * C_D) n
  let L := paperAllocatedFinestLevel C (C₀ * C_D) n
  let Λ : ℝ := (N : ℝ) / 2
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hΛ : 0 < Λ := (hdeg 0 (Nat.zero_le _)).2.1
  have hΛn : (n : ℝ) / 12 ≤ Λ := by dsimp only [Λ, N]; linarith only [threeBlockSize_fraction h6, hn]
  have hdegree (j : Fin (J + 1)) : m j.val + anchoredDimension d C.order + 1 ≤ N := (hdeg j.val (Nat.le_of_lt_succ j.isLt)).1
  have hΛdegree (j : Fin (J + 1)) : Λ ≤ (N : ℝ) - (m j.val + anchoredDimension d C.order + 1) + 1 := by
    simpa only [paperDyadicTotalDegree, Nat.cast_add, Nat.cast_one, m, N, Λ] using (hdeg j.val (Nat.le_of_lt_succ j.isLt)).2.2
  let CU := C.withDomain U; let CE := (pilotModelConstants C).withDomain U
  haveI : Nonempty (AnchoredIndex d CU.order) := inferInstanceAs (Nonempty (AnchoredIndex d C.order))
  haveI : Nonempty (AnchoredIndex d CE.order) := inferInstanceAs (Nonempty (AnchoredIndex d C.order))
  have hθe : Admissible CE θ := admissible_pilotModelConstants CU θ hθ
  have := sampleLaw_isProbability CU θ hθ N; have := designLaw_isProbability CU θ hθ
  have hder (j : ℕ) (x : Covariate d) (hx : x ∈ unitCube d) (y : ℝ) (hy : |y| ≤ CE.holderBound) (m' k : ℕ)
      (row : Fin (anchoredDimension d CE.order) → ℝ) :
      ‖iteratedFDeriv ℝ k (incrementFinScalar (anchoredDimension d CE.order) CE.densityLower CE.densityUpper
        (anchoredFinTransport d CE.order) y m' row) (dyadicIncrementRawMean θ j x)‖ ≤ (∑ i, |row i|) * D * (k.factorial : ℝ) * A ^ k := by
    have hrow : 0 ≤ ∑ i, |row i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun dirs => ?_
    rw [incrementFinScalar_iteratedFDeriv]
    exact (((rowFunctional row).le_opNorm _).trans (mul_le_mul (rowFunctional_norm_le row)
      (hder_vec U θ hθe j x hx y hy m' k dirs) (norm_nonneg _) hrow)).trans_eq (by ring)
  let Henv := dyadicSeriesEnvelope (pilotModelConstants C) A Λ J m
  have hHenv : 0 ≤ Henv := dyadicSeriesEnvelope_nonneg _ _ _ hΛ.le J m
  let W := dyadicMultilevelBudget Henv J L
  have hW : 0 ≤ W := mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hHenv
  have hpt_bnd (y : ℝ) (hy : |y| ≤ max C.holderBound 1) (x : Covariate d) (hx : x ∈ unitCube d)
      (z : Covariate d) (hz : z ∈ unitCube d) (hc : regularGridCell ((2 : ℕ) ^ L) (by positivity) x = regularGridCell ((2 : ℕ) ^ L) (by positivity) z) :
      (∫ t, dyadicMultilevelErrorField C θ N J y m t (x, z) ^ 2 ∂sampleLaw θ N) ≤ point * W := by
    let B := ((anchoredDimension d C.order : ℝ) * D) ^ 2 * (d : ℝ) * (((2 : ℝ) ^ L)⁻¹) ^ 2 * Henv
    have hE (j : Fin (J + 1)) : (∫ t, dyadicPilotErrorField C θ N j.val y (m j.val) t (x, z) ^ 2 ∂sampleLaw θ N) ≤ B * ((2 : ℝ) ^ j.val) ^ 2 := by
      let row := dyadicPilotRow (ℓ := C.order) j.val x z
      let F := rowIncrementPolynomial (anchoredDimension d CE.order) CE.densityLower CE.densityUpper (anchoredFinTransport d CE.order) y (m j.val) row
      let X (i : Fin N) (s : Fin N → Observation d) := dyadicIncrementRawVector (ℓ := CE.order) j.val x (s i)
      obtain ⟨hind, hmeas, hid, hL2, hmean⟩ := dyadicIncrementRawVector_sample_facts CE θ hθe j.val x hx
      obtain ⟨hL2p, hmp⟩ := dyadicPolynomialPilot_moment_facts CE θ hθe N j.val x hx y (m j.val) row (hdegree j)
      have hΛd : Λ ≤ (N : ℝ) - ((m j.val + anchoredDimension d CE.order + 1 : ℕ) : ℝ) + 1 := by
        dsimp only [CE, ModelConstants.withDomain, pilotModelConstants]; simpa only [Nat.cast_add, Nat.cast_one] using hΛdegree j
      have hv := LiftL2.polynomialLift_variance_le_raw_power_l2 F X (dyadicIncrementRawMean θ j.val x)
        (rowIncrementPolynomial_degree ..) (hdegree j) hind hmeas hid hL2 hmean Λ hΛ hΛd
      change variance (dyadicPolynomialPilot CE N j.val x y (m j.val) row) (sampleLaw θ N) ≤ _ at hv
      rw [variance_eq_integral hL2p.aemeasurable, hmp] at hv
      have hterm : (∑ t : Fin (m j.val + anchoredDimension d CE.order + 1),
            (((t.val + 1).factorial : ℝ) * Λ ^ (t.val + 1))⁻¹ *
              ∫ s, (iteratedFDeriv ℝ (t.val + 1) (fun u => eval u F) (dyadicIncrementRawMean θ j.val x)
                (fun i => X (Fin.castLEEmb ((Nat.succ_le_of_lt t.isLt).trans (hdegree j)) i) s)) ^ 2 ∂sampleLaw θ N) ≤
          ((∑ i, |row i|) * D) ^ 2 * dyadicPilotSeries (pilotModelConstants C) A Λ j.val (m j.val) := by
        rw [dyadicPilotSeries, Finset.mul_sum]
        refine Finset.sum_le_sum fun t _ => ?_
        let e := Fin.castLEEmb ((Nat.succ_le_of_lt t.isLt).trans (hdegree j))
        have hFeq : (fun u => eval u F) = incrementFinScalar (anchoredDimension d CE.order) CE.densityLower CE.densityUpper
            (anchoredFinTransport d CE.order) y (m j.val) row := funext fun u => rowIncrementPolynomial_eval ..
        have hb := KernelMomentBounds.factorial_kernel_budget
          (iteratedFDeriv ℝ (t.val + 1) (fun u => eval u F) (dyadicIncrementRawMean θ j.val x))
          (fun i => X (e i)) (hind.precomp e.injective) (fun i => hmeas (e i)) (fun i a => hL2 (e i) a)
          ((Fintype.card (incrementVariables (anchoredDimension d CE.order)) : ℝ) * preconditionedPilotMomentConstant CE CE.order * dyadicPilotScale d j.val)
          ((∑ i, |row i|) * D) A Λ
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (preconditionedPilotMomentConstant_pos CE _).le) (dyadicPilotScale_pos _ _).le)
          (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hD.le) hA.le hΛ
          (fun i => dyadicIncrementRawVector_sample_second_le CE θ hθe j.val x hx (e i))
          (by rw [hFeq]; exact hder j.val x hx y hy (m j.val) (t.val + 1) row)
        exact hb.trans_eq (by
          change _ = ((∑ i, |row i|) * D) ^ 2 * (((t.val + 1).factorial : ℝ) *
            (A ^ 2 * ((Fintype.card (incrementVariables (anchoredDimension d CE.order)) : ℝ) *
              preconditionedPilotMomentConstant CE CE.order * dyadicPilotScale d j.val) / Λ) ^ (t.val + 1))
          ring)
      have hr := dyadicPilotRow_sum_abs_le_fine_cell (ℓ := C.order) j.val L ((Nat.le_of_lt_succ j.isLt).trans hJL) x z hx hz hc.symm
      refine (hv.trans (hterm.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hD.le) (mul_le_mul_of_nonneg_right hr hD.le) 2)
        (dyadicPilotSeries_nonneg _ _ _ hΛ.le _ _)))).trans ?_
      refine (mul_le_mul_of_nonneg_left (dyadicPilotSeries_le_envelope (pilotModelConstants C) A Λ hΛ.le J m j) (sq_nonneg _)).trans_eq ?_
      dsimp [B]; ring_nf; rw [Real.sq_sqrt (Nat.cast_nonneg d)]; ring
    exact (secondMoment_dyadic_sum_le (sampleLaw θ N) J _ (fun j => (dyadicPilotErrorField_point_moment_facts CE θ hθe N j.val x hx z y (m j.val) (hdegree j)).1)
      B (by dsimp [B]; positivity) hE).trans_eq (by dsimp [B, W, point, dyadicMultilevelBudget]; ring)
  have htest_bnd (y : ℝ) (hy : |y| ≤ max C.holderBound 1) (ν : Covariate d × Covariate d → ℝ)
      (hν : MemLp ν 2 (regularPairDesignMeasure θ ((2 : ℕ) ^ L) (by positivity))) :
      (∫ t, (∫ w, ν w * dyadicMultilevelErrorField C θ N J y m t w ∂regularPairDesignMeasure θ ((2 : ℕ) ^ L) (by positivity)) ^ 2 ∂sampleLaw θ N) ≤
        (test * W / Λ) * ∫ w, ν w ^ 2 ∂regularPairDesignMeasure θ ((2 : ℕ) ^ L) (by positivity) := by
    let M := regularPairDesignMeasure θ ((2 : ℕ) ^ L) (by positivity)
    have := regularPairDesignMeasure_isFinite CE θ hθe ((2 : ℕ) ^ L) (by positivity)
    let I := ∫ w, ν w ^ 2 ∂M
    have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
    let B := C.densityUpper ^ 2 * (2 : ℝ) ^ d * ((anchoredDimension d C.order : ℝ) * D) ^ 2 * (d : ℝ) * (((2 : ℝ) ^ L)⁻¹) ^ 2 * (Henv / Λ) * I
    have hf (j : Fin (J + 1)) := dyadicPilotErrorField_test_moment_facts CE θ hθe N j.val L ((Nat.le_of_lt_succ j.isLt).trans hJL) y hy (m j.val) (hdegree j) ν hν
    have hE (j : Fin (J + 1)) : (∫ t, (∫ w, ν w * dyadicPilotErrorField C θ N j.val y (m j.val) t w ∂M) ^ 2 ∂sampleLaw θ N) ≤ B * ((2 : ℝ) ^ j.val) ^ 2 := by
      let R := m j.val + anchoredDimension d CE.order + 1
      let X (i : Fin N) (s : Fin N → Observation d) := incrementGlobalVector (ℓ := CE.order) j.val (s i)
      let K (w : Covariate d × Covariate d) (r : Fin R) := dyadicIncrementKernel CE θ j.val w.1 y (m j.val) (dyadicPilotRow j.val w.1 w.2) (r.val + 1)
      let rowcap := dyadicPilotRowCap d CE.order j.val L
      have hcube : ∀ᵐ w ∂M, w.1 ∈ unitCube d := (regularPairDesignMeasure_cube_ae CE θ hθe ((2 : ℕ) ^ L) (by positivity)).mono fun _ h => h.1
      have hrow := dyadicPilotRow_pair_cap (ℓ := CE.order) CE θ hθe j.val L ((Nat.le_of_lt_succ j.isLt).trans hJL)
      have hKmeas (r : Fin R) : AEStronglyMeasurable (fun w => K w r) M :=
        (dyadicIncrementKernel_field_measurable CE θ hθe j.val y (m j.val) (r.val + 1) _ (dyadicPilotRow_field_measurable j.val)).aestronglyMeasurable
      obtain ⟨hind, hmeas, hid, hL2, hmean⟩ := incrementGlobalVector_sample_facts (ℓ := CE.order) CE θ hθe j.val
      let e (r : Fin R) := Fin.castLEEmb ((Nat.succ_le_of_lt r.isLt).trans (hdegree j))
      let Op (r : Fin R) := FieldLiftCovariance.rawKernelOperator (e r) X hind hmeas hL2
      have hcaps (r : Fin R) := dyadicIncrementKernel_field_norm_bound CE θ hθe j.val y hy (m j.val) (r.val + 1) _ M rowcap (dyadicPilotRowCap_nonneg ..) hcube hrow
      let Bc (r : Fin R) := Classical.choose (hcaps r)
      have hblock (c : Fin (Fintype.card (DyadicPilotLabelIndex d (j.val - 1)))) :
          M.real {w | dyadicPilotLabel (j.val - 1) w.1 = c} ≤ CE.densityUpper ^ 2 / dyadicPilotScale d (j.val - 1) := by
        rw [show {w : Covariate d × Covariate d | dyadicPilotLabel (j.val - 1) w.1 = c} =
            {w | regularGridCell ((2 : ℕ) ^ (j.val - 1)) (by positivity) w.1 = (Fintype.equivFin (DyadicPilotLabelIndex d (j.val - 1))).symm c} from
          Set.ext fun _ => (Fintype.equivFin _).apply_eq_iff_eq_symm_apply]
        exact regularPairDesignMeasure_parent_block_mass CE θ hθe ((2 : ℕ) ^ L) (by positivity) j.val _
      have hΛd : Λ ≤ (N : ℝ) - ((m j.val + anchoredDimension d CE.order + 1 : ℕ) : ℝ) + 1 := by
        dsimp only [CE, ModelConstants.withDomain, pilotModelConstants]; simpa only [Nat.cast_add, Nat.cast_one] using hΛdegree j
      have hu := FieldLiftCovariance.integrated_centered_lift_variance_localized (μ := sampleLaw θ N) (M := M) (n := N)
        (p := Fintype.card (IncrementGlobalIndex d CE.order j.val)) (R := R) (q := Fintype.card (DyadicPilotLabelIndex d (j.val - 1)))
        K ν hν (fun r => dyadicIncrementKernel_weighted_integrable CE θ hθe j.val y hy (m j.val) (r.val + 1) _ (dyadicPilotRow_field_measurable j.val)
          M rowcap (dyadicPilotRowCap_nonneg ..) hcube hrow ν hν) hKmeas
        (fun w r σ v => dyadicIncrementKernel_symmetric CE θ j.val w.1 y (m j.val) (dyadicPilotRow j.val w.1 w.2) _ σ v)
        X (incrementGlobalMean θ j.val) (hdegree j) hind hmeas hid hL2 hmean Λ hΛ hΛd
        (fun w => dyadicPilotLabel (j.val - 1) w.1) ((dyadicPilotLabel_measurable _).comp measurable_fst)
        (fun r => ‖Op r‖ * Bc r) (fun r => mul_nonneg (norm_nonneg (Op r)) (Classical.choose_spec (hcaps r)).1.le)
        (fun r => (Classical.choose_spec (hcaps r)).2.mono fun _ hw => ((Op r).le_opNorm _).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _)))
        (fun r w v hv => Eventually.of_forall fun z => dyadicIncrementKernel_disjoint CE θ j.val (r.val + 1) (by omega) w.1 v.1 hv y y (m j.val) (m j.val)
          (dyadicPilotRow j.val w.1 w.2) (dyadicPilotRow j.val v.1 v.2) fun i => z (e r i))
        (CE.densityUpper ^ 2 / dyadicPilotScale d (j.val - 1)) hblock
      let δ (r : Fin R) := (((r.val + 1).factorial : ℝ) * Λ ^ (r.val + 1))⁻¹
      let S (w : Covariate d × Covariate d) := ∑ r : Fin R, δ r * ‖Op r (K w r)‖ ^ 2
      let P := (rowcap * D) ^ 2 * dyadicPilotSeries (pilotModelConstants C) A Λ j.val (m j.val)
      have hSb : ∀ᵐ w ∂M, S w ≤ P := by
        filter_upwards [hcube, hrow] with w hw hr
        unfold S P dyadicPilotSeries; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r _ => ?_
        rw [FieldLiftCovariance.raw_kernel_operator_norm_sq (e r) X hind hmeas hL2 (K w r)]
        obtain ⟨hind', hmeas', _, hL2', _⟩ := dyadicIncrementRawVector_sample_facts CE θ hθe j.val w.1 hw
        let X' (i : Fin N) (s : Fin N → Observation d) := dyadicIncrementRawVector (ℓ := CE.order) j.val w.1 (s i)
        have hraw := KernelMomentBounds.factorial_kernel_budget
          (iteratedFDeriv ℝ (r.val + 1) (incrementFinScalar (anchoredDimension d CE.order) CE.densityLower CE.densityUpper
            (anchoredFinTransport d CE.order) y (m j.val) (dyadicPilotRow j.val w.1 w.2)) (dyadicIncrementRawMean θ j.val w.1))
          (fun i => X' (e r i)) (hind'.precomp (e r).injective) (fun i => hmeas' (e r i)) (fun i a => hL2' (e r i) a)
          ((Fintype.card (incrementVariables (anchoredDimension d CE.order)) : ℝ) * preconditionedPilotMomentConstant CE CE.order * dyadicPilotScale d j.val)
          ((∑ i, |dyadicPilotRow j.val w.1 w.2 i|) * D) A Λ
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (preconditionedPilotMomentConstant_pos CE _).le) (dyadicPilotScale_pos _ _).le)
          (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hD.le) hA.le hΛ
          (fun i => dyadicIncrementRawVector_sample_second_le CE θ hθe j.val w.1 hw (e r i))
          (hder j.val w.1 hw y hy (m j.val) (r.val + 1) (dyadicPilotRow j.val w.1 w.2))
        have hKeq : (fun s : Fin N → Observation d => K w r (fun i => X (e r i) s) ^ 2) =
            fun s => iteratedFDeriv ℝ (r.val + 1) (incrementFinScalar (anchoredDimension d CE.order) CE.densityLower CE.densityUpper
              (anchoredFinTransport d CE.order) y (m j.val) (dyadicPilotRow j.val w.1 w.2)) (dyadicIncrementRawMean θ j.val w.1)
              (fun i => X' (e r i) s) ^ 2 := funext fun s => by rw [dyadicIncrementKernel_raw]
        rw [hKeq]
        have hraw' : δ r * ∫ s, (iteratedFDeriv ℝ (r.val + 1) (incrementFinScalar (anchoredDimension d CE.order) CE.densityLower CE.densityUpper
            (anchoredFinTransport d CE.order) y (m j.val) (dyadicPilotRow j.val w.1 w.2)) (dyadicIncrementRawMean θ j.val w.1)
            (fun i => X' (e r i) s)) ^ 2 ∂sampleLaw θ N ≤
            ((∑ i, |dyadicPilotRow j.val w.1 w.2 i|) * D) ^ 2 * (((r.val + 1).factorial : ℝ) *
              (A ^ 2 * ((Fintype.card (incrementVariables (anchoredDimension d CE.order)) : ℝ) *
                preconditionedPilotMomentConstant CE CE.order * dyadicPilotScale d j.val) / Λ) ^ (r.val + 1)) :=
          hraw.trans_eq (by ring)
        refine hraw'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hD.le)
          (mul_le_mul_of_nonneg_right hr hD.le) 2) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (div_nonneg (mul_nonneg (sq_nonneg _)
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (preconditionedPilotMomentConstant_pos CE _).le) (dyadicPilotScale_pos _ _).le)) hΛ.le) _)))
      have hSmeas : AEStronglyMeasurable S M := by
        have hm := Finset.aestronglyMeasurable_sum (s := (Finset.univ : Finset (Fin R))) fun r _ =>
          (((Op r).continuous.comp_aestronglyMeasurable (hKmeas r)).norm.pow 2).const_mul (δ r)
        convert hm using 1; funext w; simp only [S, Finset.sum_apply, Pi.pow_apply]
      have hStop : MemLp S ∞ M := memLp_top_of_bound hSmeas P (hSb.mono fun w hw => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun r _ => mul_nonneg (by dsimp [δ]; positivity) (sq_nonneg _))]; exact hw)
      have hi : Integrable (fun w => ν w ^ 2 * S w) M := by convert hν.integrable_sq.mul_of_top_right hStop using 1; funext w; exact mul_comm _ _
      have hile := integral_mono_ae hi (hν.integrable_sq.const_mul P) (hSb.mono fun w hw => (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans_eq (mul_comm _ _))
      rw [integral_const_mul] at hile
      have herr : (fun s : Fin N → Observation d => ∫ w, ν w * LiftL2.centeredKernelExpansion 0 (K w) (fun i s => X i s - incrementGlobalMean θ j.val) s ∂M) =
          fun s => ∫ w, ν w * dyadicPilotErrorField C θ N j.val y (m j.val) s w ∂M :=
        funext fun s => integral_congr_ae (Eventually.of_forall fun w => congrArg (ν w * ·)
          (dyadicPolynomialPilot_centered_global CE θ hθe N j.val w.1 y (m j.val) (dyadicPilotRow j.val w.1 w.2) (hdegree j) s))
      have hrhs : (∫ w, ν w ^ 2 * ∑ r : Fin R, δ r * ∫ s, K w r (fun i => X (e r i) s) ^ 2 ∂sampleLaw θ N ∂M) = ∫ w, ν w ^ 2 * S w ∂M :=
        integral_congr_ae (Eventually.of_forall fun w => congrArg (ν w ^ 2 * ·)
          (Finset.sum_congr rfl fun r _ => by rw [← FieldLiftCovariance.raw_kernel_operator_norm_sq (e r) X hind hmeas hL2 (K w r)]))
      have hfj : MemLp (fun s => ∫ w, ν w * dyadicPilotErrorField C θ N j.val y (m j.val) s w ∂M) 2 (sampleLaw θ N) ∧
          (∫ s, ∫ w, ν w * dyadicPilotErrorField C θ N j.val y (m j.val) s w ∂M ∂sampleLaw θ N) = 0 := hf j
      rw [herr, hrhs, variance_of_integral_eq_zero hfj.1.aemeasurable hfj.2] at hu
      have hvar := hu.trans (mul_le_mul_of_nonneg_left hile (div_nonneg (sq_nonneg _) (dyadicPilotScale_pos _ _).le))
      refine hvar.trans ?_; dsimp [P, rowcap]; rw [dyadicPilotRowCap_square]
      have hrat : dyadicPilotScale d j.val / dyadicPilotScale d (j.val - 1) ≤ (2 : ℝ) ^ d :=
        (div_le_iff₀ (dyadicPilotScale_pos _ _)).mpr dyadicPilotScale_parent_ratio_le
      have hs := dyadicPilotSeries_div_scale_le_envelope (pilotModelConstants C) A Λ hΛ J m j
      have hsn := div_nonneg (dyadicPilotSeries_nonneg (pilotModelConstants C) A Λ hΛ.le j.val (m j.val)) (dyadicPilotScale_pos d j.val).le
      calc _ = (C.densityUpper ^ 2 * ((anchoredDimension d C.order : ℝ) * D) ^ 2 * (d : ℝ) * (((2 : ℝ) ^ L)⁻¹) ^ 2 * ((2 : ℝ) ^ j.val) ^ 2) *
              (dyadicPilotScale d j.val / dyadicPilotScale d (j.val - 1)) * (dyadicPilotSeries (pilotModelConstants C) A Λ j.val (m j.val) / dyadicPilotScale d j.val) * I := by
            dsimp only [CE, ModelConstants.withDomain, pilotModelConstants, I]
            field_simp [(dyadicPilotScale_pos d j.val).ne', (dyadicPilotScale_pos d (j.val - 1)).ne']
        _ ≤ (C.densityUpper ^ 2 * ((anchoredDimension d C.order : ℝ) * D) ^ 2 * (d : ℝ) * (((2 : ℝ) ^ L)⁻¹) ^ 2 * ((2 : ℝ) ^ j.val) ^ 2) *
              ((2 : ℝ) ^ d) * (Henv / Λ) * I :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hrat (by positivity)) hs hsn (by positivity)) hI
        _ = _ := by dsimp [B]; ring
    have hsum := secondMoment_dyadic_sum_le (sampleLaw θ N) J (fun j t => ∫ w, ν w * dyadicPilotErrorField C θ N j.val y (m j.val) t w ∂M)
      (fun j => (hf j).1) B (by dsimp [B]; positivity) hE
    have heq : (fun t => ∑ j : Fin (J + 1), ∫ w, ν w * dyadicPilotErrorField C θ N j.val y (m j.val) t w ∂M) =
        fun t => ∫ w, ν w * dyadicMultilevelErrorField C θ N J y m t w ∂M :=
      funext fun t => (dyadicMultilevelErrorField_test_integral_sum CE θ hθe N J L hJL y hy m hdegree ν hν t).symm
    have hsum' : (∫ t, (∫ w, ν w * dyadicMultilevelErrorField C θ N J y m t w ∂M) ^ 2 ∂sampleLaw θ N) ≤ 4 * B * ((2 : ℝ) ^ J) ^ 2 := by
      simpa only [congrFun heq] using hsum
    exact hsum'.trans_eq (by dsimp [B, W, test, dyadicMultilevelBudget]; ring)
  have hy0 : |(0 : ℝ)| ≤ max C.holderBound 1 := by simpa only [abs_zero] using zero_le_one.trans (le_max_right C.holderBound 1)
  have hy1 : |(1 : ℝ)| ≤ max C.holderBound 1 := by simpa only [abs_one] using le_max_right C.holderBound 1
  have hcubes : ∀ᵐ w ∂(designLaw θ).prod (designLaw θ), w.1 ∈ unitCube d ∧ w.2 ∈ unitCube d := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := designLaw θ) (ν := designLaw θ)).ae (designLaw_cube_ae θ),
      (Measure.quasiMeasurePreserving_snd (μ := designLaw θ) (ν := designLaw θ)).ae (designLaw_cube_ae θ)] with w hx hz; exact ⟨hx, hz⟩
  have hpoint : 5 * point ≤ Cp := by linarith only [hCall, ht0]
  have hp := pairPilotAssumptions_of_two_scalars (sampleLaw θ N) θ ((2 : ℕ) ^ L) (by positivity)
    (dyadicPopulationCoefficients C θ J m) (dyadicMultilevelErrorField C θ N J 0 m) (dyadicMultilevelErrorField C θ N J 1 m)
    hCp.le hW ht0 hΛ hpoint (dyadicPopulationCoefficients_measurable CU θ hθ J m)
    (dyadicMultilevelErrorField_joint_measurable CU θ hθ N J 0 m hdegree)
    (dyadicMultilevelErrorField_joint_measurable CU θ hθ N J 1 m hdegree)
    ((hbar U θ hθ J L hJL m).mono fun _ hw hs => (hw hs).trans (le_max_left _ _))
    (hcubes.mono fun w hw _ => ⟨(dyadicMultilevelErrorField_point_moment_facts CU θ hθ N J w.1 hw.1 w.2 0 m hdegree).1,
      (dyadicMultilevelErrorField_point_moment_facts CU θ hθ N J w.1 hw.1 w.2 1 m hdegree).1⟩)
    (hcubes.mono fun w hw hs => by
      have hc : regularGridCell ((2 : ℕ) ^ L) (by positivity) w.1 = regularGridCell ((2 : ℕ) ^ L) (by positivity) w.2 := by
        by_contra h; exact hs (by simp [sameLabelKernel, h])
      exact ⟨hpt_bnd 0 hy0 w.1 hw.1 w.2 hw.2 hc, hpt_bnd 1 hy1 w.1 hw.1 w.2 hw.2 hc⟩)
    ((regularPairDesignMeasure_cube_ae CU θ hθ ((2 : ℕ) ^ L) (by positivity)).mono fun w hw =>
      ⟨(dyadicMultilevelErrorField_point_moment_facts CU θ hθ N J w.1 hw.1 w.2 0 m hdegree).2,
       (dyadicMultilevelErrorField_point_moment_facts CU θ hθ N J w.1 hw.1 w.2 1 m hdegree).2⟩)
    (dyadicMultilevelErrorField_envelope_weighted_integrable CU θ hθ N J L hJL 0 hy0 m hdegree)
    (dyadicMultilevelErrorField_envelope_weighted_integrable CU θ hθ N J L hJL 1 hy1 m hdegree)
    (fun ν hν => (dyadicMultilevelErrorField_envelope_test_moment_facts CU θ hθ N J L hJL 0 hy0 m hdegree ν hν).1)
    (fun ν hν => (dyadicMultilevelErrorField_envelope_test_moment_facts CU θ hθ N J L hJL 1 hy1 m hdegree ν hν).1)
    (htest_bnd 0 hy0) (htest_bnd 1 hy1)
  exact hp.mono_lam (scalarPilot_covariance_sample_budget hn hW ht0 hΛn (by
    have h72 : 72 * test ≤ Cp := by linarith only [hCall, hp0]
    nlinarith only [hC1, h72]))

end NearlyMinimax
