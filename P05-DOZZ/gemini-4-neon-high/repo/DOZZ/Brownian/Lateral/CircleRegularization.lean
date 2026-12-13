/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Lateral.CircleProjection
public import DOZZ.GMC.CircleAverage

/-! # Local orthogonal circle regularization -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Distributions InnerProductSpace RealInnerProductSpace

namespace DOZZ.Proofs

/-- Local punctured-plane chart on which every circle of radius at most `ρ` avoids the
clamping disk of radius `ρ`. These charts exhaust the punctured plane as `ρ` decreases. -/
def originLateralChart (ρ : ℝ) : Set ℂ := {x | 2 * ρ < ‖x‖}

/-- The actual orthogonal circle regularizer, parameterized by Euclidean cutoff radius. -/
noncomputable def originLateralCircleRegularization
    {Ω : Type*} (Xc : Ω → ℂ → ℝ → ℝ) (ρ : ℝ) : Ω → ℝ → ℂ → ℝ :=
  fun ω ε x => clampedCircleLateralSample Xc ρ ω x (Real.log (1 / ε))

/-- The local chart is open. -/
theorem isOpen_originLateralChart (ρ : ℝ) : IsOpen (originLateralChart ρ) :=
  isOpen_lt continuous_const continuous_norm

/-- The chart contains no origin when the clamp is positive. -/
theorem originLateralChart_ne_zero (ρ : ℝ) (hρ : 0 < ρ) (x : ℂ)
    (hx : x ∈ originLateralChart ρ) : x ≠ 0 := fun hzero => by
  rw [hzero, originLateralChart, mem_ofPred_eq, norm_zero] at hx; linarith

/-- Every allowed local cutoff stays outside the clamping disk. -/
theorem originLateralChart_cutoff_lower (ρ ε : ℝ) (x : ℂ)
    (hx : x ∈ originLateralChart ρ) (hε : 0 < ε) (hερ : ε ≤ ρ) :
    ρ ≤ ‖x‖ - Real.exp (-Real.log (1 / ε)) := by
  rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε]; change 2 * ρ < ‖x‖ at hx; linarith

/-- The global regularizer is jointly measurable at every cutoff radius, including
radii outside the range used by the local admissibility statement. -/
theorem originLateralCircleRegularization_measurableAtScale
    {Ω : Type*} [MeasurableSpace Ω] (Xc : Ω → ℂ → ℝ → ℝ)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (ρ : ℝ) (hρ : 0 < ρ) (ε : ℝ) :
    Measurable (fun p : Ω × ℂ => originLateralCircleRegularization Xc ρ p.1 ε p.2) :=
  (measurable_clampedCircleLateralSample Xc hm ρ hρ).comp
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))

/-- The exact finite Gaussian requirement holds for all centers and all cutoff radii;
it does not require restricting the Gaussian family to the local chart. -/
theorem originLateralCircleRegularization_gaussian
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (ρ : ℝ) (hρ : 0 < ρ) (n : ℕ) (q : Fin n → ℝ × ℂ) :
    IsCenteredJointlyGaussian P
      (fun ω i => originLateralCircleRegularization Xc ρ ω (q i).1 (q i).2) :=
  clampedCircleLateralSample_centeredJointlyGaussian P X Xc hX hc hm ρ hρ n
    (fun i => ((q i).2, Real.log (1 / (q i).1)))

/-- The second moment of the scalar regularizer is the covariance of its actual
centered L² representatives. -/
theorem originLateralCircleRegularization_gaussianCovariance
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (ρ : ℝ) (hρ : 0 < ρ) (ε δ : ℝ) (x y : ℂ) :
    gaussianCovariance P (fun ω => originLateralCircleRegularization Xc ρ ω ε x)
      (fun ω => originLateralCircleRegularization Xc ρ ω δ y) =
      covariance (originCircleLateralL2 hc ρ x (Real.log (1 / ε)))
        (originCircleLateralL2 hc ρ y (Real.log (1 / δ))) P := by
  unfold gaussianCovariance
  rw [integral_congr_ae <| by
      filter_upwards [clampedCircleLateralSample_ae_eq P X Xc hX hc hm ρ hρ x (Real.log (1 / ε)),
        clampedCircleLateralSample_ae_eq P X Xc hX hc hm ρ hρ y (Real.log (1 / δ))] with ω hx hy
      change clampedCircleLateralSample Xc ρ ω x (Real.log (1 / ε)) *
        clampedCircleLateralSample Xc ρ ω y (Real.log (1 / δ)) = _; rw [← hx, ← hy]]
  simp only [ProbabilityTheory.covariance, originCircleLateralL2_integral_eq_zero P X Xc hX hc ρ hρ, sub_zero]

/-- The full circle second moment likewise agrees with its centered Hilbert covariance. -/
theorem gaussianCovariance_circleL2_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (x y : ℂ) (r t : ℝ) :
    gaussianCovariance P (fun ω => Xc ω x r) (fun ω => Xc ω y t) =
      covariance (circleAverageL2 hc (x, r)) (circleAverageL2 hc (y, t)) P := by
  unfold gaussianCovariance
  rw [integral_congr_ae <| by
      filter_upwards [circleAverageL2_ae_eq hc (x, r), circleAverageL2_ae_eq hc (y, t)] with ω hx hy
      rw [hx, hy]]
  simp only [ProbabilityTheory.covariance, circleAverageL2_integral_eq_zero P X Xc hX hc, sub_zero]

/-- Reference density of the plane lateral chaos before logarithmic-radius pushforward. -/
noncomputable def originLateralPlaneDensity (x : ℂ) : ℝ := ‖x‖ ^ (-2 : ℝ)

/-- The deterministic radial Wick correction converts the reference density to
exactly the flat cylinder density in plane coordinates. -/
theorem originLateralPlaneDensity_radial_identity (x : ℂ) (hx : x ≠ 0) :
    normPlus x ^ (-4 : ℝ) * Real.exp (2 * |Real.log ‖x‖|) =
      originLateralPlaneDensity x := by
  rw [originLateralPlaneDensity, Real.rpow_def_of_pos (normPlus_pos x),
    Real.rpow_def_of_pos (norm_pos_iff.2 hx), ← Real.exp_add, log_normPlus_eq_max_log hx]
  congr 1; rcases le_total 0 (Real.log ‖x‖) with h | h
  · rw [max_eq_right h, abs_of_nonneg h]; ring
  · rw [max_eq_left h, abs_of_nonpos h]; ring

/-- Enlarging the excluded disk shrinks the corresponding chart. -/
theorem originLateralChart_antitone {ρ σ : ℝ} (h : ρ ≤ σ) :
    originLateralChart σ ⊆ originLateralChart ρ := fun _ hx => by
  change 2 * σ < _ at hx; change 2 * ρ < _; linarith

/-- The covariance kernel of the clamped radial point variables. -/
noncomputable def clampedRadialPointCovariance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ}
    (hc : IsCircleAverage P X Xc) (ρ : ℝ) (x y : ℂ) : ℝ :=
  covariance (circleAverageL2 hc (0, clampedLogRadius ρ x))
    (circleAverageL2 hc (0, clampedLogRadius ρ y)) P

private lemma radial_point_and_circle_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ : ℝ) (hρ : 0 < ρ) (K : Set ℂ) (hK : IsCompact K) :
    ∃ L : ℝ, 0 < L ∧ (∀ x ∈ K, ‖circleAverageL2 hc (0, clampedLogRadius ρ x)‖ ≤ L) ∧
      ∀ ε, 0 < ε → ε ≤ ρ → ∀ x ∈ K, ‖originCircleRadialL2 hc ρ x (Real.log (1 / ε))‖ ≤ L := by
  obtain ⟨S, hS⟩ := hK.bddAbove_image continuous_norm.continuousOn
  let R := max S 0 + ρ
  have hF := continuous_clampedRadialCircleL2 P X Xc hX hc ρ hρ
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : ℂ) R).bddAbove_image hF.norm.continuousOn
  have hB : ∀ z : ℂ, ‖z‖ ≤ R → ‖circleAverageL2 hc (0, clampedLogRadius ρ z)‖ ≤ max L 0 + 1 := fun z hz =>
    (hL (mem_image_of_mem _ (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz))).trans
      ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨max L 0 + 1, by positivity, fun x hx =>
      hB x (((hS (mem_image_of_mem _ hx)).trans (le_max_left _ _)).trans (le_add_of_nonneg_right hρ.le)),
    fun ε hε hερ x hx => ?_⟩
  let _ := circleMeasure_isProbability x (Real.log (1 / ε))
  have h := norm_integral_le_of_norm_le_const <| (ae_norm_sub_center_circleMeasure x (Real.log (1 / ε))).mono
    fun z hz => hB z <| by
      rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε] at hz
      have htri : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by simpa only [sub_add_cancel] using norm_add_le (z - x) x
      linarith [hS (mem_image_of_mem _ hx), le_max_left S 0]
  rwa [probReal_univ, mul_one] at h

private lemma radial_uniform_cov_approx
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ : ℝ) (hρ : 0 < ρ) (K : Set ℂ) (hK : IsCompact K)
    (L : ℝ) (hL : 0 < L) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 < ε → ε ≤ δ → ∀ x ∈ K, ∀ V : Lp ℝ 2 P, ‖V‖ ≤ L →
      |covariance (originCircleRadialL2 hc ρ x (Real.log (1 / ε))) V P -
        covariance (circleAverageL2 hc (0, clampedLogRadius ρ x)) V P| < η := by
  let _ := hX.1
  obtain ⟨δ, hδ, happrox⟩ := integral_circleMeasure_uniform_approx
    (fun z => circleAverageL2 hc (0, clampedLogRadius ρ z))
    (continuous_clampedRadialCircleL2 P X Xc hX hc ρ hρ) K hK (η / L) (div_pos hη hL)
  refine ⟨δ, hδ, fun ε hε hεδ x hx V hV => ?_⟩
  have hb : |covariance (originCircleRadialL2 hc ρ x (Real.log (1 / ε))) V P -
      covariance (circleAverageL2 hc (0, clampedLogRadius ρ x)) V P| ≤
      ‖originCircleRadialL2 hc ρ x (Real.log (1 / ε)) - circleAverageL2 hc (0, clampedLogRadius ρ x)‖ * ‖V‖ := by
    rw [covariance_L2_eq, covariance_L2_eq, originCircleRadialL2_integral_eq_zero P X Xc hX hc ρ hρ,
      circleAverageL2_integral_eq_zero P X Xc hX hc, zero_mul, sub_zero, sub_zero, ← inner_sub_left, ← Real.norm_eq_abs]
    exact norm_inner_le_norm _ _
  have ha := happrox (Real.log (1 / ε)) (by rwa [one_div, Real.log_inv, neg_neg, Real.exp_log hε]) x hx
  have hmul := mul_lt_mul_of_pos_right ha hL
  rw [div_mul_cancel₀ _ hL.ne'] at hmul
  exact (hb.trans (mul_le_mul_of_nonneg_left hV (norm_nonneg _))).trans_lt hmul

/-- Both radial cutoff covariances converge to the continuous point kernel uniformly on
compact sets, without requiring the two cutoff radii to be equal. -/
theorem originCircleRadialL2_uniform_mixed_covariance_approx
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ : ℝ) (hρ : 0 < ρ) (K : Set ℂ) (hK : IsCompact K)
    (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ε', 0 < ε → ε ≤ min δ ρ → 0 < ε' → ε' ≤ min δ ρ →
      ∀ x ∈ K, ∀ y ∈ K,
        |covariance (originCircleRadialL2 hc ρ x (Real.log (1 / ε)))
            (originCircleRadialL2 hc ρ y (Real.log (1 / ε'))) P -
          clampedRadialPointCovariance hc ρ x y| < η := by
  obtain ⟨L, hL, hpoint, hcircle⟩ := radial_point_and_circle_bound P X Xc hX hc ρ hρ K hK
  obtain ⟨δ, hδ, happrox⟩ := radial_uniform_cov_approx P X Xc hX hc ρ hρ K hK L hL (η / 2) (half_pos hη)
  refine ⟨δ, hδ, fun ε ε' hε hεδ hε' hε'δ x hx y hy => ?_⟩
  have h1 := happrox ε hε (hεδ.trans (min_le_left _ _)) x hx _ (hcircle ε' hε' (hε'δ.trans (min_le_right _ _)) y hy)
  have h2 := happrox ε' hε' (hε'δ.trans (min_le_left _ _)) y hy _ (hpoint x hx)
  rw [covariance_comm (originCircleRadialL2 hc ρ y _),
    covariance_comm (circleAverageL2 hc (0, clampedLogRadius ρ y))] at h2
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves η))

/-- The actual clamped orthogonal circle regularizer is admissible on each local chart,
with the flat cylinder reference density in plane coordinates. -/
theorem originLateralCircleRegularization_admissible
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (ρ : ℝ) (hρ : 0 < ρ) :
    IsAdmissibleLogRegularization P (originLateralChart ρ) originLateralPlaneDensity
      (min ρ 1) (originLateralCircleRegularization Xc ρ) := by
  let _ := hX.1
  have hCircle := isCircleAverage_admissible P X hX Xc hc (originLateralChart ρ) (isOpen_originLateralChart ρ)
  have hcovBd (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ originLateralChart ρ) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ε δ, 0 < ε → ε ≤ min ρ 1 → 0 < δ → δ ≤ min ρ 1 → ∀ x ∈ K, ∀ y ∈ K,
        |gaussianCovariance P (fun ω => originLateralCircleRegularization Xc ρ ω ε x)
          (fun ω => originLateralCircleRegularization Xc ρ ω δ y) -
            Real.log (1 / max ‖x - y‖ (max ε δ))| ≤ C := by
    obtain ⟨C, hC, hcov⟩ := hCircle.covarianceBound K hK hKU
    obtain ⟨L, hL, _, hbound⟩ := radial_point_and_circle_bound P X Xc hX hc ρ hρ K hK
    refine ⟨C + L ^ 2, add_nonneg hC (sq_nonneg _), fun ε δ hε hερ hδ hδρ x hx y hy => ?_⟩
    rw [originLateralCircleRegularization_gaussianCovariance P X Xc hX hc hm ρ hρ,
      originCircleLateralL2_covariance_expansion P X Xc hX hc ρ ρ hρ hρ x y _ _
        (originLateralChart_cutoff_lower ρ ε x (hKU hx) hε (hερ.trans (min_le_left _ _)))
        (originLateralChart_cutoff_lower ρ δ y (hKU hy) hδ (hδρ.trans (min_le_left _ _))),
      ← gaussianCovariance_circleL2_eq P X Xc hX hc, sub_right_comm]
    have hRad : |covariance (originCircleRadialL2 hc ρ x (Real.log (1 / ε)))
        (originCircleRadialL2 hc ρ y (Real.log (1 / δ))) P| ≤ L ^ 2 := by
      rw [covariance_L2_eq, originCircleRadialL2_integral_eq_zero P X Xc hX hc ρ hρ,
        zero_mul, sub_zero, ← Real.norm_eq_abs]
      exact (norm_inner_le_norm _ _).trans ((mul_le_mul (hbound ε hε (hερ.trans (min_le_left _ _)) x hx)
        (hbound δ hδ (hδρ.trans (min_le_left _ _)) y hy) (norm_nonneg _) hL.le).trans_eq (pow_two L).symm)
    exact (abs_sub _ _).trans (add_le_add
      (hcov ε δ hε (hερ.trans (min_le_right _ _)) hδ (hδρ.trans (min_le_right _ _)) x hx y hy) hRad)
  have hmixedBd (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ originLateralChart ρ) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, Real.exp (-(k : ℝ)) ≤ min ρ 1 → ∀ ε, 0 < ε → ε ≤ Real.exp (-(k : ℝ)) → ∀ x ∈ K,
        |gaussianCovariance P (fun ω => originLateralCircleRegularization Xc ρ ω (Real.exp (-(k : ℝ))) x)
            (fun ω => originLateralCircleRegularization Xc ρ ω ε x) - (k : ℝ)| ≤ C := by
    obtain ⟨C, hC, hcov⟩ := hcovBd K hK hKU
    exact ⟨C, hC, fun k hk ε hε hεk x hx => by
      simpa only [sub_self, norm_zero, max_eq_left hεk, max_eq_right (Real.exp_pos _).le,
        one_div, Real.log_inv, Real.log_exp, neg_neg] using
        hcov (Real.exp (-(k : ℝ))) ε (Real.exp_pos _) hk hε (hεk.trans hk) x hx x hx⟩
  refine {
    measurableAtScale := originLateralCircleRegularization_measurableAtScale Xc hm ρ hρ
    openChart := isOpen_originLateralChart ρ
    densityContinuous := continuous_norm.continuousOn.rpow_const fun x hx =>
      Or.inl (norm_ne_zero_iff.2 (originLateralChart_ne_zero ρ hρ x hx))
    densityPositive := fun x hx => Real.rpow_pos_of_pos (norm_pos_iff.2 (originLateralChart_ne_zero ρ hρ x hx)) _
    cutoffPositive := lt_min hρ zero_lt_one
    gaussian := fun n q _ => originLateralCircleRegularization_gaussian P X Xc hX hc hm ρ hρ n q
    covarianceBound := hcovBd
    coarseVarianceBound := fun K hK hKU => by
      obtain ⟨C, hC, hcov⟩ := hmixedBd K hK hKU
      exact ⟨C, hC, fun k hk x hx => hcov k hk _ (Real.exp_pos _) le_rfl x hx⟩
    coarseMixedBound := hmixedBd
    offDiagonalLimit := ?_
    fixedCoarseLimit := ?_ }
  · obtain ⟨H, hH, hlim⟩ := hCircle.offDiagonalLimit
    have hcontK : Continuous (Function.uncurry (clampedRadialPointCovariance hc ρ)) := by
      have heq : Function.uncurry (clampedRadialPointCovariance hc ρ) = fun p : ℂ × ℂ =>
          ⟪circleAverageL2 hc (0, clampedLogRadius ρ p.1), circleAverageL2 hc (0, clampedLogRadius ρ p.2)⟫_ℝ :=
        funext fun p => by
          rw [Function.uncurry, clampedRadialPointCovariance, covariance_L2_eq,
            circleAverageL2_integral_eq_zero P X Xc hX hc, zero_mul, sub_zero]
      rw [heq]; have hF := continuous_clampedRadialCircleL2 P X Xc hX hc ρ hρ
      exact (hF.comp continuous_fst).inner (hF.comp continuous_snd)
    refine ⟨fun x y => H x y - clampedRadialPointCovariance hc ρ x y, hH.sub hcontK.continuousOn,
      fun K hK hKU s hs η hη => ?_⟩
    obtain ⟨δC, hδC, hC⟩ := hlim K hK hKU s hs (η / 2) (half_pos hη)
    obtain ⟨δR, hδR, hR⟩ := originCircleRadialL2_uniform_mixed_covariance_approx P X Xc hX hc ρ hρ K hK (η / 2) (half_pos hη)
    refine ⟨min δC δR, lt_min hδC hδR, fun ε ε' hε hεδ hε' hε'δ x hx y hy hxy => ?_⟩
    have h1 := hC ε ε' hε (le_min (hεδ.trans ((min_le_left _ _).trans (min_le_left _ _)))
      (hεδ.trans ((min_le_right _ _).trans (min_le_right _ _)))) hε'
      (le_min (hε'δ.trans ((min_le_left _ _).trans (min_le_left _ _)))
      (hε'δ.trans ((min_le_right _ _).trans (min_le_right _ _)))) x hx y hy hxy
    have h2 := hR ε ε' hε (le_min (hεδ.trans ((min_le_left _ _).trans (min_le_right _ _)))
      (hεδ.trans ((min_le_right _ _).trans (min_le_left _ _)))) hε'
      (le_min (hε'δ.trans ((min_le_left _ _).trans (min_le_right _ _)))
      (hε'δ.trans ((min_le_right _ _).trans (min_le_left _ _)))) x hx y hy
    rw [originLateralCircleRegularization_gaussianCovariance P X Xc hX hc hm ρ hρ,
      originCircleLateralL2_covariance_expansion P X Xc hX hc ρ ρ hρ hρ x y _ _
        (originLateralChart_cutoff_lower ρ ε x (hKU hx) hε (hεδ.trans ((min_le_right _ _).trans (min_le_left _ _))))
        (originLateralChart_cutoff_lower ρ ε' y (hKU hy) hε' (hε'δ.trans ((min_le_right _ _).trans (min_le_left _ _)))),
      ← gaussianCovariance_circleL2_eq P X Xc hX hc,
      show ∀ a b c d e : ℝ, (a - b) - (c + (d - e)) = (a - (c + d)) - (b - e) by intros; ring]
    exact (abs_sub _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves η))
  · obtain ⟨C, hlim⟩ := hCircle.fixedCoarseLimit
    refine ⟨fun k x y => C k x y -
        covariance (circleAverageL2 hc (0, clampedLogRadius ρ x)) (originCircleRadialL2 hc ρ y k) P,
      fun K hK hKU k hk η hη => ?_⟩
    obtain ⟨δC, hδC, hC⟩ := hlim K hK hKU k (hk.trans (min_le_right _ _)) (η / 2) (half_pos hη)
    obtain ⟨L, hL, _, hcircle⟩ := radial_point_and_circle_bound P X Xc hX hc ρ hρ K hK
    obtain ⟨δR, hδR, hR⟩ := radial_uniform_cov_approx P X Xc hX hc ρ hρ K hK L hL (η / 2) (half_pos hη)
    refine ⟨min δC δR, lt_min hδC hδR, fun ε hε hεδ x hx y hy => ?_⟩
    have h1 := hC ε hε (le_min (hεδ.trans ((min_le_left _ _).trans (min_le_left _ _)))
      (hεδ.trans ((min_le_right _ _).trans (min_le_right _ _)))) x hx y hy
    have h2 := hR ε hε (hεδ.trans ((min_le_left _ _).trans (min_le_right _ _))) x hx (originCircleRadialL2 hc ρ y k)
      (by simpa only [one_div, Real.log_inv, Real.log_exp, neg_neg] using
        hcircle (Real.exp (-(k : ℝ))) (Real.exp_pos _) (hk.trans (min_le_left _ _)) y hy)
    rw [originLateralCircleRegularization_gaussianCovariance P X Xc hX hc hm ρ hρ,
      originCircleLateralL2_covariance_expansion P X Xc hX hc ρ ρ hρ hρ x y _ _
        (originLateralChart_cutoff_lower ρ ε x (hKU hx) hε (hεδ.trans ((min_le_right _ _).trans (min_le_left _ _))))
        (originLateralChart_cutoff_lower ρ (Real.exp (-(k : ℝ))) y (hKU hy) (Real.exp_pos _) (hk.trans (min_le_left _ _))),
      ← gaussianCovariance_circleL2_eq P X Xc hX hc]
    simp only [one_div, Real.log_inv, Real.log_exp, neg_neg] at h1 h2 ⊢
    rw [show ∀ a b c d : ℝ, (a - b) - (c - d) = (a - c) - (b - d) by intros; ring]
    exact (abs_sub _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves η))

/-- The radial cutoff variance converges uniformly on the local chart to the literal
Brownian variance. This is the deterministic correction in the polar Wick limit. -/
theorem originCircleRadialL2_uniform_variance_approx
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ : ℝ) (hρ : 0 < ρ) (K : Set ℂ) (hK : IsCompact K)
    (hKU : K ⊆ originLateralChart ρ) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 < ε → ε ≤ min δ ρ → ∀ x ∈ K,
      |gaussianVariance P (originCircleRadialL2 hc ρ x (Real.log (1 / ε))) -
        (|Real.log ‖x‖|)| < η := by
  obtain ⟨δ, hδ, happrox⟩ := originCircleRadialL2_uniform_mixed_covariance_approx P X Xc hX hc ρ hρ K hK η hη
  refine ⟨δ, hδ, fun ε hε hεδ x hx => ?_⟩
  have h := happrox ε ε hε hεδ hε hεδ x hx x hx
  have hself : clampedRadialPointCovariance hc ρ x x = |Real.log ‖x‖| := by
    have hxρ : ρ ≤ ‖x‖ := by have : 2 * ρ < ‖x‖ := hKU hx; linarith
    rw [clampedRadialPointCovariance, clampedLogRadius_eq ρ x hxρ,
      covariance_congr_ae (circleAverageL2_ae_eq hc _) (circleAverageL2_ae_eq hc _),
      origin_circle_radial_covariance X Xc hX hc, originRadialCovariance, min_self, neg_neg]
    rcases le_total 0 (Real.log ‖x‖) with h' | h'
    · rw [max_eq_right h', abs_of_nonneg h']; ring
    · rw [max_eq_left h', abs_of_nonpos h']; ring
  rw [hself] at h
  simpa only [gaussianVariance, gaussianCovariance, ProbabilityTheory.covariance,
    originCircleRadialL2_integral_eq_zero P X Xc hX hc ρ hρ, sub_zero] using h

/-- Start the local path at a scale whose Euclidean circle radius is below both the
clamping radius and one. -/
noncomputable def originLateralCutoffBaseTime (ρ : ℝ) : ℝ := |Real.log ρ| + 1

/-- The base cutoff and every subsequent cutoff are in the allowed chart range. -/
theorem originLateralCutoffBaseTime_radius_le (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ≥0) :
    Real.exp (-(originLateralCutoffBaseTime ρ + (t : ℝ))) ≤ min ρ 1 :=
  le_min ((Real.exp_le_exp.2 (by dsimp [originLateralCutoffBaseTime]; linarith [neg_abs_le (Real.log ρ), t.coe_nonneg])).trans_eq (Real.exp_log hρ))
    (Real.exp_le_one_iff.2 (by dsimp [originLateralCutoffBaseTime]; linarith [abs_nonneg (Real.log ρ), t.coe_nonneg]))

/-- The local cutoff path uses every chart center and all subsequent nonnegative times. -/
abbrev OriginLateralCutoffDomain (ρ : ℝ) := originLateralChart ρ × ℝ≥0

instance originLateralChart_locallyCompactSpace (ρ : ℝ) :
    LocallyCompactSpace (originLateralChart ρ) :=
  (isOpen_originLateralChart ρ).locallyCompactSpace

/-- Pack the whole local cutoff field as a continuous function on its locally compact
domain. On the common continuity event this agrees at every coordinate. -/
noncomputable def originLateralCutoffPath
    {Ω : Type*} (Xc : Ω → ℂ → ℝ → ℝ) (ρ : ℝ) (ω : Ω) :
    C(OriginLateralCutoffDomain ρ, ℝ) :=
  ContinuousMap.mkD (fun p => clampedCircleLateralSample Xc ρ ω p.1.val
    (originLateralCutoffBaseTime ρ + (p.2 : ℝ))) 0

/-- One probability-one event identifies every coordinate of the packed cutoff path. -/
theorem originLateralCutoffPath_eval_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᵐ ω ∂P, ∀ p : OriginLateralCutoffDomain ρ,
      originLateralCutoffPath Xc ρ ω p = clampedCircleLateralSample Xc ρ ω p.1.val
        (originLateralCutoffBaseTime ρ + (p.2 : ℝ)) :=
  hcont.mono fun ω hω p => ContinuousMap.mkD_apply_of_continuous <|
    (continuous_clampedCircleLateralSample Xc ρ hρ ω hω).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_const.add (NNReal.continuous_coe.comp continuous_snd)))

/-- Dense coordinate evaluations give almost-everywhere measurability of the full local
cutoff path as a continuous-function-valued random variable. -/
theorem originLateralCutoffPath_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (ρ : ℝ) (hρ : 0 < ρ) : AEMeasurable (originLateralCutoffPath Xc ρ) P := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (OriginLateralCutoffDomain ρ)
  let _ := hDc.to_subtype
  let E : C(OriginLateralCutoffDomain ρ, ℝ) → (D → ℝ) := fun f p => f p.val
  have hEmb := (Measurable.of_eval fun p : D => ContinuousMap.measurable_eval p.val).measurableEmbedding
    (fun f g hfg => ContinuousMap.ext <| congrFun (hDd.denseRange_val.equalizer f.continuous g.continuous hfg))
  refine hEmb.aemeasurable_comp_iff.1 (AEMeasurable.of_eval fun p => ?_)
  exact ((measurable_clampedCircleLateralSample Xc hm ρ hρ).comp
    (measurable_id.prodMk (measurable_const : Measurable fun _ : Ω =>
      (p.val.1.val, originLateralCutoffBaseTime ρ + (p.val.2 : ℝ))))).aemeasurable.congr
    ((originLateralCutoffPath_eval_ae P Xc hcont ρ hρ).mono fun _ hω => (hω p.val).symm)

/-- The entire continuous cutoff path is independent of the full radial Brownian path.
This makes continuous spatial integrals measurable functionals of independent carriers. -/
theorem originRadialPath_lateralCutoffPath_indepFun
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (ρ : ℝ) (hρ : 0 < ρ) :
    IndepFun (originRadialPath Xc) (originLateralCutoffPath Xc ρ) P := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (OriginLateralCutoffDomain ρ)
  let _ := hDc.to_subtype
  let E : C(OriginLateralCutoffDomain ρ, ℝ) → (D → ℝ) := fun f p => f p.val
  have hEmb := (Measurable.of_eval fun p : D => ContinuousMap.measurable_eval p.val).measurableEmbedding
    (fun f g hfg => ContinuousMap.ext <| congrFun (hDd.denseRange_val.equalizer f.continuous g.continuous hfg))
  let toCut (p : D) : OriginCircleCutoff :=
    ⟨(ρ, (p.val.1.val, originLateralCutoffBaseTime ρ + (p.val.2 : ℝ))), hρ, by
      have h := originLateralChart_cutoff_lower ρ (Real.exp (-(originLateralCutoffBaseTime ρ + (p.val.2 : ℝ))))
        p.val.1.val p.val.1.property (Real.exp_pos _)
        ((originLateralCutoffBaseTime_radius_le ρ hρ p.val.2).trans (min_le_left _ _))
      simpa only [one_div, Real.log_inv, Real.log_exp, neg_neg] using h⟩
  have hi := (originRadialPath_circleLateralCutoff_indepFun P X Xc hX hc hm hcont).comp
    measurable_id (Measurable.of_eval fun p : D => measurable_pi_apply (toCut p))
  have heq : (fun ω => fun p : D => originCircleLateralCutoff Xc (toCut p) ω) =ᵐ[P]
      E ∘ originLateralCutoffPath Xc ρ :=
    (originLateralCutoffPath_eval_ae P Xc hcont ρ hρ).mono fun ω hω => funext fun p => by
      change originCircleLateralCutoff Xc (toCut p) ω = originLateralCutoffPath Xc ρ ω p.val
      rw [hω p.val]
      unfold originCircleLateralCutoff clampedCircleLateralSample clampedCircleRadialSample
      congr 1
      refine integral_congr_ae ((circle_norm_lower_ae _ _ ρ (toCut p).property.2).mono fun z hz => ?_)
      rw [clampedLogRadius_eq ρ z hz]
  have hi' := hi.congr EventuallyEq.rfl heq
  rw [IndepFun_iff_Indep, ← MeasurableSpace.comap_comp, hEmb.comap_eq] at hi'
  exact (IndepFun_iff_Indep _ _ P).2 hi'

end DOZZ.Proofs
