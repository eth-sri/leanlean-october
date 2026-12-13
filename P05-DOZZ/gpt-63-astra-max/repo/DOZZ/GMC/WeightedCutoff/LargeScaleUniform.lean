/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Moments.WeightedCutoffPositiveSubunit

public section

namespace DOZZ.Proofs

open MeasureTheory _root_.ProbabilityTheory
open scoped _root_.ENNReal _root_.NNReal

/-! # Coupling comparison for convex cutoff moments -/

/-- Convex cutoff moments increase with the coupling on sets with nonnegative covariance. -/
theorem regularizedGMC_convex_moment_le_of_gamma_le
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ g r : ℝ) (hγ : 0 < γ)
    (hγg : γ ≤ g) (A : Set ℂ) (hA : MeasurableSet A) (hAtop : gmcReferenceMeasure A ≠ ⊤)
    (hnn : ∀ x ∈ A, ∀ y ∈ A, 0 ≤ ∫ ω, Xc ω x r * Xc ω y r ∂P) (p : ℝ) (hp : p ≤ 0 ∨ 1 ≤ p) :
    ∫⁻ ω, (regularizedGMC P Xc γ r ω A) ^ p ∂P ≤
      ∫⁻ ω, (regularizedGMC P Xc g r ω A) ^ p ∂P := by
  have hg : 0 < g := lt_of_lt_of_le hγ hγg
  set c : ℝ := γ / g with hc
  have hc0 : 0 ≤ c := div_nonneg hγ.le hg.le
  have hc1 : c ≤ 1 := (div_le_one hg).mpr hγg
  have hc2 : c ^ 2 ≤ 1 := by nlinarith
  set ν : Measure ℂ := gmcReferenceMeasure.restrict A with hν
  have hνfin : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hAtop
  have hΦ := circleAverage_smul_isCenteredGaussianField P X hX Xc hXc r c
  have hΨ := circleAverage_isCenteredGaussianField P X hX Xc hXc r
  have hmemA : ∀ᵐ x ∂ν, x ∈ A := by
    exact ae_restrict_mem hA
  have hcov : ∀ᵐ q ∂ν.prod ν,
      ∫ ω, c * Xc ω q.1 r * (c * Xc ω q.2 r) ∂P ≤ ∫ ω, Xc ω q.1 r * Xc ω q.2 r ∂P := by
    rw [show ν.prod ν = (gmcReferenceMeasure.prod gmcReferenceMeasure).restrict (A ×ˢ A) by
      have : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
      rw [hν, Measure.prod_restrict]]
    filter_upwards [ae_restrict_mem (hA.prod hA)] with q hq
    conv_lhs => rhs; equals fun ω => c ^ 2 * (Xc ω q.1 r * Xc ω q.2 r) =>
      funext ω
      ring
    rw [integral_const_mul]
    have h0 := hnn _ hq.1 _ hq.2
    nlinarith
  have hdiag : ∀ᵐ x ∂ν, ∫ ω, (c * Xc ω x r) ^ 2 ∂P ≤ ∫ ω, Xc ω x r ^ 2 ∂P := by
    filter_upwards [] with x
    conv_lhs => rhs; ext ω; ring
    rw [integral_const_mul]
    have h0 : 0 ≤ ∫ ω, Xc ω x r ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
    nlinarith
  have hk := kahane_field_power_convex P P (fun ω x => c * Xc ω x r) (fun ω x => Xc ω x r)
    hΦ hΨ ν (fun _ => 1) measurable_const ⟨1, fun _ => le_rfl⟩ g p hp
    hcov hdiag
  have hleft : ∀ ω, regularizedGMC P Xc γ r ω A =
      fieldChaosMass P (fun ω x => c * Xc ω x r) ν (fun _ => 1) g ω :=
    fun ω => regularizedGMC_apply_eq_fieldChaosMass_scaled P X hX Xc hXc γ g r hg.ne' A hA ω
  have hright : ∀ ω, regularizedGMC P Xc g r ω A =
      fieldChaosMass P (fun ω x => Xc ω x r) ν (fun _ => 1) g ω :=
    fun ω => regularizedGMC_apply_eq_fieldChaosMass P X hX Xc hXc g r A hA ω
  grind

/-- At fine cutoffs, a single reference-disk positive moment bound works for every coupling
in a compact family below its critical moment threshold. -/
theorem regularizedGMC_reference_positive_moment_compact_gamma
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (Γ : Set ℝ) (hΓ : IsCompact Γ) (hΓpos : ∀ γ ∈ Γ, 0 < γ)
    (p : ℝ) (hp : 1 < p) (hcrit : ∀ γ ∈ Γ, p < 4 / γ ^ 2) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Γ, ∀ r : ℝ, 1 ≤ r →
      (∫⁻ ω, (regularizedGMC P Xc γ r ω (Metric.ball 0 (1 / 8))) ^ p ∂P) ≤ C := by
  classical
  rcases Set.eq_empty_or_nonempty Γ with hEmpty | hNonempty
  · refine ⟨0, by simp, ?_⟩
    simp [hEmpty]
  obtain ⟨g, hg, hmax⟩ := hΓ.exists_isMaxOn hNonempty continuousOn_id
  obtain ⟨C, hC, hbound⟩ := regularizedGMC_reference_positive_moment_uniform
    P X hX Xc hXc g p (hΓpos g hg) hp (hcrit g hg)
    (R := (1 / 8)) (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro γ hγ r hr
  exact (regularizedGMC_convex_moment_le_of_gamma_le P X hX Xc hXc γ g r
    (hΓpos γ hγ) (hmax hγ) (Metric.ball 0 (1 / 8)) Metric.isOpen_ball.measurableSet (ne_top_of_le_ne_top gmcReferenceMeasure_univ_ne_top (measure_mono (Set.subset_univ _)))
    (fun x hx y hy => circleField_covariance_nonneg_reference P X hX Xc hXc r hr x hx y hy)
    p (Or.inr hp.le)).trans (hbound r (by linarith))

/-! # Uniform reference moments at all nonnegative cutoff times -/

/-- Lower nonnegative moments are bounded by the mass of the probability space plus a higher moment. -/
theorem lintegral_rpow_le_measure_add_larger_order
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ≥0∞)
    (hf : AEMeasurable f P) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    (∫⁻ ω, ENNReal.rpow (f ω) p ∂P) ≤
      P Set.univ + ∫⁻ ω, ENNReal.rpow (f ω) q ∂P := by
  have hqmeas : AEMeasurable (fun ω => ENNReal.rpow (f ω) q) P := ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hf
  have hpoint (ω : Ω) : ENNReal.rpow (f ω) p ≤ 1 + ENNReal.rpow (f ω) q := by
    by_cases hω : f ω ≤ 1
    · exact (ENNReal.rpow_le_one hω hp).trans (le_add_of_nonneg_right (by positivity))
    · exact le_trans (ENNReal.rpow_le_rpow_of_exponent_le (le_of_not_ge hω) hpq) (le_add_of_nonneg_left (by positivity))
  refine le_of_le_of_eq (lintegral_mono hpoint) ?_
  simp

/-! # Exact small-ball scale bounds uniform in the coupling and moment order -/

/-- Reference moment uniformity combined with the exact local scaling law, including the
order one endpoint. -/
theorem regularizedGMC_openBall_root_bound_compact_gamma_small_chart
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (Γ : Set ℝ) (hΓ : IsCompact Γ) (hΓpos : ∀ γ ∈ Γ, 0 < γ)
    (q : ℝ) (hq : 1 < q) (hcrit : ∀ γ ∈ Γ, q < 4 / γ ^ 2) :
    ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ γ ∈ Γ, ∀ p : ℝ, 1 ≤ p → p ≤ q →
      ∀ (z : ℂ) (R δ : ℝ), 0 < R → R ≤ 1 / 8 → 0 < δ → δ ≤ R →
      ‖z‖ + 2 * R ≤ 1 →
      ((∫⁻ ω, (regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z R)) ^ p ∂P) ^
        (1 / p) ≤ A * ENNReal.ofReal ((R / (1 / 8)) ^
          ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p))) ∧
      (∫⁻ ω, (regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z R)) ^ p ∂P) < ⊤ := by
  have regularizedGMC_reference_positive_moment_compact_gamma_all_cutoffs :
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Γ, ∀ r : ℝ, 0 ≤ r →
        (∫⁻ ω, (regularizedGMC P Xc γ r ω (Metric.ball 0 (1 / 8))) ^ q ∂P) ≤ C := by
    classical
    rcases Set.eq_empty_or_nonempty Γ with hEmpty | hNonempty
    · refine ⟨0, by simp, ?_⟩
      simp [hEmpty]
    obtain ⟨g, hg, hmax⟩ := hΓ.exists_isMaxOn hNonempty continuousOn_id
    obtain ⟨D, hD, hfine⟩ := regularizedGMC_reference_positive_moment_compact_gamma
      P X hX Xc hXc Γ hΓ hΓpos q hq hcrit
    let A := (q ^ 2 - q) / 2 * (1 + gmcCircleChartRemainder 1)
    have hA : 0 ≤ A := by
      have hrem := gmcCircleChartRemainder_nonneg (R := 1) (by norm_num)
      exact mul_nonneg (by nlinarith) (by linarith)
    let E := gmcReferenceMeasure (Metric.ball 0 (1 / 8)) ^ q *
      ENNReal.ofReal (Real.exp (g ^ 2 * A))
    have htop : gmcReferenceMeasure (Metric.ball 0 (1 / 8)) ≠ ⊤ :=
      ne_top_of_le_ne_top gmcReferenceMeasure_univ_ne_top (measure_mono (Set.subset_univ _))
    refine ⟨D + E, ENNReal.add_lt_top.mpr ⟨hD, ?_⟩, ?_⟩
    · finiteness
    intro γ hγ r hr
    by_cases hr1 : 1 ≤ r
    · exact (hfine γ hγ r hr1).trans (le_add_of_nonneg_right (by positivity))
    have hγsq : γ ^ 2 ≤ g ^ 2 := by
      have hγpos := hΓpos γ hγ
      have hγg : γ ≤ g := hmax hγ
      nlinarith
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    apply (regularizedGMC_coarse_chart_moment_upper P X hX Xc hXc γ 1 1 q
      (by norm_num) hq.le _ Metric.isOpen_ball.measurableSet
      (by
        intro x hx
        have hx' : ‖x‖ < 1 / 8 := by simpa using hx
        linarith)
      r hr (le_of_not_ge hr1)).trans
    apply mul_le_mul_right
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right hγsq hA)
      ring))
  let _ := hX.1
  obtain ⟨Cref, hCref, hRef⟩ := regularizedGMC_reference_positive_moment_compact_gamma_all_cutoffs
  let R₀ : ℝ := 1 / 8
  let Csmall := 1 + Cref
  let A := Csmall
  have hCsmall := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hCref⟩
  have hCsmallOne : 1 ≤ Csmall := le_add_of_nonneg_right (by positivity)
  refine ⟨A, hCsmall, ?_⟩
  intro γ hγ p hp hpq z R δ hR hRsmall hδ hδR hchart
  have hp0 := lt_of_lt_of_le zero_lt_one hp
  let beta := (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p
  let t := Real.log (1 / δ)
  have hR₀pos : 0 < R₀ := by positivity
  have hR₀one : R₀ < 1 := by norm_num
  have hδeq : Real.exp (-t) = δ := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  have hratio : δ * (R₀ / R) ≤ R₀ := by
    have hmul := mul_le_mul_of_nonneg_right hδR (div_nonneg (le_of_lt hR₀pos) hR.le)
    refine le_of_le_of_eq hmul ?_
    field_simp
  have hbase : R₀ + Real.exp (-t) * (R₀ / R) ≤ 1 := by
    rw [hδeq]
    trans R₀ + R₀
    · gcongr
    norm_num
  have htbase : 0 ≤ t + Real.log (R / R₀) := by
    have hlog := Real.log_nonneg (by
      apply (le_div_iff₀ (mul_pos hδ hR₀pos)).2
      have hδR₀ : δ * R₀ ≤ R * R₀ :=
        mul_le_mul_of_nonneg_right hδR (le_of_lt hR₀pos)
      have hR₀le : R * R₀ ≤ R := by nlinarith [hRsmall]
      simpa using hδR₀.trans hR₀le)
    have hlogmul : Real.log (R / (δ * R₀)) = t + Real.log (R / R₀) := by
      have hmul : (1 / δ) * (R / R₀) = R / (δ * R₀) := by
        ring
      rw [← hmul, Real.log_mul (by positivity) (by positivity)]
    rw [← hlogmul]
    exact hlog
  let massQ : Ω → ℝ≥0∞ := fun ω =>
    regularizedGMC P Xc γ (t + Real.log (R / R₀)) ω (Metric.ball 0 R₀)
  have hqbound := hRef γ hγ _ htbase
  have hRefp : (∫⁻ ω, ENNReal.rpow (massQ ω) p ∂P) ≤ Csmall := by
    trans 1 + gmcMassMoment P
      (regularizedGMC P Xc γ (t + Real.log (R / R₀)))
      (Metric.ball 0 R₀) q
    · refine le_of_le_of_eq (lintegral_rpow_le_measure_add_larger_order P massQ (regularizedGMC_mass_aemeasurable P X hX Xc hXc γ
        (t + Real.log (R / R₀)) (Metric.ball 0 R₀) Metric.isOpen_ball.measurableSet)
        (by linarith) (hpq)) ?_
      change P Set.univ + gmcMassMoment P
        (regularizedGMC P Xc γ (t + Real.log (R / R₀)))
        (Metric.ball 0 R₀) q = _
      simp
    bound
  have hRefpMass : gmcMassMoment P
      (regularizedGMC P Xc γ (t + Real.log (R / R₀))) (Metric.ball 0 R₀) p ≤ Csmall := by
    assumption
  have hscale := regularizedGMC_local_ball_moment_scale P X hX γ Xc hXc z
    (s := R) (R := R₀) (t := t) hR hRsmall hR₀pos hR₀one
    (by linarith) hbase (by
      linarith [hchart, hδR]) p
  have hmoment : (∫⁻ ω, ENNReal.rpow
      (regularizedGMC P Xc γ t ω (Metric.ball z R)) p ∂P) ≤
        Csmall * ENNReal.ofReal ((R / R₀) ^
          (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2)) := by
    change gmcMassMoment P (regularizedGMC P Xc γ t) (Metric.ball z R) p ≤ _
    rw [hscale]
    refine le_of_eq_of_le ?_ (mul_le_mul' hRefpMass le_rfl)
    ac_rfl
  have hroot :
      (∫⁻ ω, ENNReal.rpow
        (regularizedGMC P Xc γ t ω (Metric.ball z R)) p ∂P) ^ (1 / p) ≤
        Csmall * ENNReal.ofReal ((R / R₀) ^ beta) := by
    refine le_trans (ENNReal.rpow_le_rpow hmoment (one_div_nonneg.mpr hp0.le)) ?_
    rw [ennreal_root_mul_ofReal_rpow_eq Csmall hCsmall
      (R / R₀) (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) p
      (div_pos hR hR₀pos) hp0]
    exact mul_le_mul_of_nonneg_right (by
      calc
        Csmall ^ (1 / p) ≤ Csmall ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le hCsmallOne
            ((div_le_iff₀ hp0).2 (by linarith))
        _ = Csmall := by simp) (by positivity)
  refine ⟨?_, hmoment.trans_lt (ENNReal.mul_lt_top hCsmall ENNReal.ofReal_lt_top)⟩
  refine le_trans hroot ?_
  exact mul_le_mul_of_nonneg_right le_rfl (by positivity)

/-! # Uniform moments on larger finite-chart balls -/

theorem regularizedGMC_openBall_moment_compact_gamma_large_chart
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (Γ : Set ℝ) (hΓ : IsCompact Γ) (hΓpos : ∀ γ ∈ Γ, 0 < γ)
    (p : ℝ) (hp : 1 < p) (hpcrit : ∀ γ ∈ Γ, p < 4 / γ ^ 2) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Γ, ∀ (z : ℂ) (R δ : ℝ),
      1 / 8 ≤ R → R ≤ 1 / 2 → 0 < δ → δ ≤ R → ‖z‖ + 2 * R ≤ 1 →
      (∫⁻ ω, ENNReal.rpow
        (regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z R)) p ∂P) ≤ C := by
  classical
  rcases Set.eq_empty_or_nonempty Γ with hEmpty | hNonempty
  · refine ⟨0, by simp, ?_⟩
    simp [hEmpty]
  obtain ⟨g, hg, hmax⟩ := hΓ.exists_isMaxOn hNonempty continuousOn_id
  let r₀ : ℝ := 1 / 32
  let K : Set ℂ := Metric.closedBall 0 (7 / 8)
  let U : Type := {w : ℂ // w ∈ K}
  obtain ⟨S, hcover⟩ := (isCompact_closedBall (0 : ℂ) (7 / 8 : ℝ)).elim_finite_subcover
    (fun w : U => Metric.ball (w : ℂ) r₀) (fun _ => Metric.isOpen_ball)
    (by
      intro x hx
      exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (by positivity)⟩)
  have hSne : S.Nonempty := by
    have hzero : 0 ∈ K := by simp [K]; positivity
    have hc := hcover hzero
    simp only [Set.mem_iUnion] at hc
    obtain ⟨w, hwS, _⟩ := hc
    exact ⟨w, hwS⟩
  have hsmallChart : ∀ w : U, ‖(w : ℂ)‖ + 2 * r₀ ≤ 1 := by
    intro w
    have hw : ‖(w : ℂ)‖ ≤ 7 / 8 := by
      have hwmem : (w : ℂ) ∈ Metric.closedBall 0 (7 / 8) := w.property
      simpa only [Metric.mem_closedBall, dist_zero_right] using hwmem
    norm_num [r₀] at hw ⊢
    linarith
  obtain ⟨A, hA, hsmall⟩ := regularizedGMC_openBall_root_bound_compact_gamma_small_chart
    P X hX Xc hXc Γ hΓ hΓpos p hp hpcrit
  let Hcover := A ^ p
  let Ccover := S.card ^ p * S.card * Hcover
  have hCcover : Ccover < ⊤ := by
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by linarith)
      (ENNReal.natCast_ne_top S.card))) (lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top S.card))) (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by linarith) hA.ne))
  let T := Real.log 32
  let Ccoarse :=
    gmcReferenceMeasure Set.univ ^ p * ENNReal.ofReal
      (Real.exp (g ^ 2 * (p ^ 2 - p) / 2 * (T + gmcCircleChartRemainder 1)))
  have hCcoarse : Ccoarse < ⊤ := by
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by linarith)
      gmcReferenceMeasure_univ_ne_top)) ENNReal.ofReal_lt_top
  let C := Ccover + Ccoarse
  refine ⟨C, (by
    exact ENNReal.add_lt_top.mpr ⟨hCcover, hCcoarse⟩), ?_⟩
  intro γ hγ z R δ hRlo hRhi hδ hδR hchart
  let t := Real.log (1 / δ)
  have ht0 : 0 ≤ t := by
    apply Real.log_nonneg
    exact (one_le_div₀ hδ).2 (by linarith)
  by_cases hδcoarse : 1 / 32 < δ
  · have htT : t ≤ T := by
      exact Real.log_le_log (one_div_pos.mpr hδ) (by
        apply (div_le_iff₀ hδ).2
        linarith)
    have hballChart : ∀ x ∈ Metric.ball z R, ‖x‖ ≤ 1 := by
      intro x hx
      have hdist : ‖x - z‖ < R := by
        simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hnorm : ‖x‖ ≤ ‖z‖ + ‖x - z‖ := by
        refine le_of_eq_of_le (b := ‖(x - z) + z‖) ?_ ?_
        · congr 1; abel
        refine le_of_le_of_eq (norm_add_le _ _) ?_
        ring
      exact le_trans hnorm (by linarith)
    have hcoarse := regularizedGMC_coarse_chart_moment_upper P X hX Xc hXc γ 1 T p
      (by norm_num) (by linarith) (Metric.ball z R) Metric.isOpen_ball.measurableSet
      hballChart t ht0 htT
    have hmeasure : gmcReferenceMeasure (Metric.ball z R) ≤ gmcReferenceMeasure Set.univ :=
      measure_mono (Set.subset_univ _)
    have hpow := ENNReal.rpow_le_rpow hmeasure (by linarith : 0 ≤ p)
    have hrem := gmcCircleChartRemainder_nonneg (R := 1) (by norm_num)
    have hTpos : 0 ≤ T := Real.log_nonneg (by norm_num)
    have hexp : γ ^ 2 * (p ^ 2 - p) / 2 * (T + gmcCircleChartRemainder 1) ≤
        g ^ 2 * (p ^ 2 - p) / 2 * (T + gmcCircleChartRemainder 1) := by
      have hcoef : 0 ≤ (p ^ 2 - p) / 2 * (T + gmcCircleChartRemainder 1) :=
        mul_nonneg
          (by bound)
          (add_nonneg hTpos hrem)
      linarith only [mul_le_mul_of_nonneg_right (by
        have hpos := hΓpos γ hγ
        have hle : γ ≤ g := hmax hγ
        exact pow_le_pow_left₀ hpos.le hle 2) hcoef]
    have hcoarse' : (∫⁻ ω, (regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z R)) ^ p ∂P) ≤ Ccoarse := by
      apply hcoarse.trans
      apply mul_le_mul'
      · exact hpow
      · gcongr
    exact hcoarse'.trans (le_add_of_nonneg_left (by positivity))
  · have hδsmall : δ ≤ r₀ := by
      dsimp [r₀]
      linarith
    have htargetDisk : Metric.ball z R ⊆ K := by
      intro x hx
      have hdist : ‖x - z‖ < R := by
        simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hnorm : ‖x‖ ≤ ‖z‖ + ‖x - z‖ := by
        refine le_of_eq_of_le (b := ‖(x - z) + z‖) ?_ ?_
        · congr 1; abel
        refine le_of_le_of_eq (norm_add_le _ _) ?_
        ring
      have hRnorm : ‖z‖ + R ≤ 7 / 8 := by
        have : 1 / 8 ≤ R := hRlo
        linarith [hchart]
      have hxnorm : ‖x‖ ≤ 7 / 8 := le_trans hnorm (by linarith)
      simpa [K, Metric.mem_closedBall, dist_zero_right] using hxnorm
    let μ := regularizedGMC P Xc γ t
    let f : U → Ω → ℝ≥0∞ := fun w ω => μ ω (Metric.ball w r₀)
    have hmass : ∀ ω, μ ω (Metric.ball z R) ≤ ∑ w ∈ S, f w ω := by
      intro ω
      refine le_trans ?_ (measure_biUnion_finset_le _ _)
      apply measure_mono
      exact htargetDisk.trans hcover
    have hmeas (w : U) : AEMeasurable (fun ω => f w ω ^ p) P := by
      exact ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
        (regularizedGMC_mass_aemeasurable P X hX Xc hXc γ t
          _ Metric.isOpen_ball.measurableSet)
    have hlocal (w : U) : (∫⁻ ω, f w ω ^ p ∂P) ≤ Hcover := by
      have hroot := (hsmall γ hγ p hp.le le_rfl _ r₀ δ (by positivity) (by norm_num)
        hδ hδsmall (hsmallChart w)).1
      have hxi : 0 < 2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2 := by
        have hcrit' := (lt_div_iff₀ (sq_pos_of_pos (hΓpos γ hγ))).mp (hpcrit γ hγ)
        have hfac : 0 < 2 + γ ^ 2 / 2 - γ ^ 2 * p / 2 := by linarith only [hcrit', sq_nonneg γ]
        linarith only [mul_pos (lt_trans zero_lt_one hp) hfac]
      have hscale : ENNReal.ofReal ((r₀ / (1 / 8)) ^
          ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p)) ≤ 1 := by
        apply ENNReal.ofReal_le_one.mpr
        apply Real.rpow_le_one (by positivity) (by norm_num)
        exact (div_pos hxi (lt_trans zero_lt_one hp)).le
      exact (ENNReal.rpow_inv_le_iff (lt_trans zero_lt_one hp)).mp (by
        change (∫⁻ ω, regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball w r₀) ^ p ∂P) ^ _ ≤ A
        simpa only [one_div] using hroot.trans (by simpa using mul_le_mul_right hscale A))
    trans S.card ^ p * ∑ _w ∈ S, Hcover
    · trans ∫⁻ ω, (S.card ^ p) * ∑ w ∈ S, f w ω ^ p ∂P
      · apply lintegral_mono
        intro ω
        exact (ENNReal.rpow_le_rpow (hmass ω) (by linarith)).trans
          (ennreal_finset_sum_rpow_le_card_rpow_sum S hSne _ p
            (by linarith))
      rw [lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum _ fun w hw => hmeas w),
        lintegral_finsetSum' S (f := fun w ω => (f w ω) ^ p)
          (fun w hw => hmeas w)]
      gcongr
      exact hlocal _
    refine le_of_eq_of_le (b := Ccover) ?_ ?_
    · simp [Ccover]; ac_rfl
    bound

/-! # Uniform root estimates through the whole finite chart -/

theorem regularizedGMC_openBall_root_bound_compact_gamma_chart
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (Γ : Set ℝ) (hΓ : IsCompact Γ) (hΓpos : ∀ γ ∈ Γ, 0 < γ)
    (q : ℝ) (hq : 1 < q) (hcrit : ∀ γ ∈ Γ, q < 4 / γ ^ 2) :
    ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ γ ∈ Γ, ∀ p : ℝ, 1 ≤ p → p ≤ q →
      ∀ (z : ℂ) (R δ : ℝ), 0 < R → R ≤ 1 / 2 → 0 < δ → δ ≤ R →
      ‖z‖ + 2 * R ≤ 1 →
      ((∫⁻ ω, (regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z R)) ^ p ∂P) ^
        (1 / p) ≤ A * ENNReal.ofReal ((R / (1 / 8)) ^
          ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p))) ∧
      (∫⁻ ω, (regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z R)) ^ p ∂P) < ⊤ := by
  let _ := hX.1
  obtain ⟨Asmall, hAsmall, hsmall⟩ := regularizedGMC_openBall_root_bound_compact_gamma_small_chart
    P X hX Xc hXc Γ hΓ hΓpos q hq hcrit
  obtain ⟨D, hD, hlarge⟩ := regularizedGMC_openBall_moment_compact_gamma_large_chart
    P X hX Xc hXc Γ hΓ hΓpos q hq hcrit
  let B : ℝ≥0∞ := 1 + D
  have hB := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hD⟩
  let A : ℝ≥0∞ := Asmall + B
  refine ⟨A, ENNReal.add_lt_top.mpr ⟨hAsmall, hB⟩, ?_⟩
  intro γ hγ p hp hpq z R δ hR hRhalf hδ hδR hchart
  have hp0 := lt_of_lt_of_le zero_lt_one hp
  by_cases hRsmall : R ≤ 1 / 8
  · obtain ⟨hs, htop⟩ := hsmall γ hγ p hp hpq z R δ hR hRsmall hδ hδR hchart
    refine ⟨hs.trans ?_, htop⟩
    bound
  have hRlo := le_of_not_ge hRsmall
  let f : Ω → ℝ≥0∞ := fun ω =>
    regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z R)
  have hmoment : (∫⁻ ω, f ω ^ p ∂P) ≤ B := by
    refine le_trans (lintegral_rpow_le_measure_add_larger_order P f (regularizedGMC_mass_aemeasurable P X hX Xc hXc γ
      _ _ Metric.isOpen_ball.measurableSet) hp0.le hpq) ?_
    bound
  have hroot : (∫⁻ ω, f ω ^ p ∂P) ^ (1 / p) ≤ B := by
    refine le_trans (ENNReal.rpow_le_rpow hmoment (by positivity)) ?_
    exact le_of_le_of_eq (ENNReal.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity))
      ((div_le_iff₀ hp0).mpr (by simpa using hp))) (ENNReal.rpow_one B)
  have hcritp : γ ^ 2 * p < 4 := by
    have hcritq := (lt_div_iff₀ (sq_pos_of_pos (hΓpos γ hγ))).mp (hcrit γ hγ)
    nlinarith [mul_le_mul_of_nonneg_left hpq (sq_nonneg γ)]
  have hxi : 0 < 2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2 := by
    have hfac : 0 < 2 + γ ^ 2 / 2 - γ ^ 2 * p / 2 := by nlinarith
    nlinarith [mul_pos hp0 hfac]
  have hscale : 1 ≤ ENNReal.ofReal ((R / (1 / 8)) ^
      ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p)) := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    apply Real.one_le_rpow (by linarith)
    exact (div_pos hxi hp0).le
  refine ⟨?_, hmoment.trans_lt hB⟩
  refine le_trans hroot ?_
  trans A
  · exact le_add_of_nonneg_left (by positivity)
  simpa using mul_le_mul_right hscale A

/-! # Uniform weighted cutoff estimates at nonpositive charges -/

theorem cutoffWeightedGmcBallMoment_nonpos_compact_gamma_chart
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (Γ : Set ℝ) (hΓ : IsCompact Γ) (hΓpos : ∀ γ ∈ Γ, 0 < γ)
    (T : Set (ℝ × ℝ)) (hT : IsCompact T) (horders : ∀ t ∈ T, 1 ≤ t.2)
    (q : ℝ) (hq : 1 < q) (hcrit : ∀ γ ∈ Γ, q < 4 / γ ^ 2)
    (hordersBound : ∀ t ∈ T, t.2 ≤ q) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Γ, ∀ t ∈ T, t.1 ≤ 0 →
      ∀ z : ℂ, ∀ R : ℝ, 0 < R → R ≤ 1 / 2 → ‖z‖ + 2 * R ≤ 1 →
      ∀ δ : ℝ, 0 < δ → δ ≤ R →
      (∫⁻ ω, cutoffWeightedGmcBallMass P Xc γ t.1 z R δ ω ^ t.2 ∂P) ≤
        C * ENNReal.ofReal (R ^ weightedCutoffMomentScaleExponent γ t.1 t.2) := by
  classical
  rcases Set.eq_empty_or_nonempty (Γ ×ˢ T) with hEmpty | hNonempty
  · refine ⟨0, by simp, ?_⟩
    intro γ hγ t ht
    have : (γ, t) ∈ Γ ×ˢ T := ⟨hγ, ht⟩
    simp [hEmpty] at this
  obtain ⟨A, hA, hroot⟩ := regularizedGMC_openBall_root_bound_compact_gamma_chart
    P X hX Xc hXc Γ hΓ hΓpos q hq hcrit
  let B := max 1 A
  let beta : ℝ × (ℝ × ℝ) → ℝ := fun u =>
    2 * u.2.2 + u.1 ^ 2 * u.2.2 / 2 - u.1 ^ 2 * u.2.2 ^ 2 / 2
  let coeff : ℝ × (ℝ × ℝ) → ℝ := fun u =>
    2 ^ (-u.1 * u.2.1 * u.2.2) * (1 / 8) ^ (-beta u)
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  have heighth : (1 / 8 : ℝ) ≠ 0 := by norm_num
  have hcoeff : Continuous coeff := by fun_prop
  obtain ⟨umax, humax, hmax⟩ := (hΓ.prod hT).exists_isMaxOn hNonempty hcoeff.continuousOn
  let C := ENNReal.ofReal (coeff umax) * B ^ q
  refine ⟨C, ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by linarith) (max_lt_iff.mpr ⟨ENNReal.one_lt_top, hA⟩).ne)), ?_⟩
  intro γ hγ t ht hα z R hR hRhalf hchart δ hδ hδR
  have hp := horders t ht
  have hp0 := lt_of_lt_of_le zero_lt_one hp
  have hγpos := hΓpos γ hγ
  have hmoment : (∫⁻ ω, (regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z R)) ^ t.2 ∂P) ≤
      B ^ q * ENNReal.ofReal ((R / (1 / 8 : ℝ)) ^ beta (γ, t)) := by
    have hm : (∫⁻ ω, (regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z R)) ^ t.2 ∂P) ≤
        (A * ENNReal.ofReal ((R / (1 / 8 : ℝ)) ^ (beta (γ, t) / t.2))) ^ t.2 := by
      apply (ENNReal.rpow_inv_le_iff hp0).mp
      simpa only [one_div, beta] using (hroot γ hγ _ hp (hordersBound t ht) z R δ hR hRhalf hδ hδR hchart).1
    have hratio : 0 < R / (1 / 8) := by positivity
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hratio _)] at hm
    conv at hm => rhs; rhs; rhs; rw [← Real.rpow_mul hratio.le, div_mul_cancel₀ _ hp0.ne']
    exact hm.trans (mul_le_mul_left ((ENNReal.rpow_le_rpow (le_max_right 1 A) hp0.le).trans
      (ENNReal.rpow_le_rpow_of_exponent_le (le_max_left _ _) (hordersBound t ht))) _)
  have hbetaeta : -γ * t.1 * t.2 + beta (γ, t) = weightedCutoffMomentScaleExponent γ t.1 t.2 := by
    dsimp [beta, weightedCutoffMomentScaleExponent, Q]
    field_simp [hγpos.ne']
   ; ring
  calc
    _ ≤ ENNReal.ofReal ((2 * R) ^ (-γ * t.1)) ^ t.2 *
        (B ^ q * ENNReal.ofReal ((R / (1 / 8 : ℝ)) ^ beta (γ, t))) :=
      (cutoffWeightedGmcBallMoment_le_outer_scale_moment
        P X hX Xc hXc γ t.1 hγpos hα z R δ hδ hδR t.2 hp0.le).trans (mul_le_mul_right hmoment _)
    _ = (ENNReal.ofReal ((2 * R) ^ (-γ * t.1)) ^ t.2 *
        ENNReal.ofReal ((R / (1 / 8)) ^ beta (γ, t))) * B ^ q := by ac_rfl
    _ = (ENNReal.ofReal (coeff (γ, t)) * ENNReal.ofReal
        (R ^ weightedCutoffMomentScaleExponent γ t.1 t.2)) * B ^ q := by rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                                                                         conv_lhs => lhs; rhs; equals coeff (γ, t) * R ^ weightedCutoffMomentScaleExponent γ t.1 t.2 =>
                                                                           rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * R), Real.mul_rpow (by norm_num) hR.le,
                                                                             div_eq_mul_inv, Real.mul_rpow hR.le (by positivity),
                                                                             Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 1 / 8),
                                                                             ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 8), ← hbetaeta, Real.rpow_add hR]
                                                                           ring
                                                                         rw [ENNReal.ofReal_mul (by positivity)]
  simp only [C, mul_right_comm]
  apply mul_le_mul_left
  apply mul_le_mul_left
  exact ENNReal.ofReal_le_ofReal (hmax ⟨hγ, ht⟩)

/-! # A common subcritical order cap for compact parameter families -/

theorem exists_weighted_cutoff_order_cap
    (Γ : Set ℝ) (hΓ : IsCompact Γ) (hΓn : Γ.Nonempty)
    (hΓ2 : Γ ⊆ Set.Ioo 0 2)
    (T : Set (ℝ × ℝ)) (hT : IsCompact T) (hTn : T.Nonempty)
    (hcrit : ∀ γ ∈ Γ, ∀ t ∈ T, t.2 < 4 / γ ^ 2) :
    ∃ q : ℝ, 1 < q ∧ (∀ γ ∈ Γ, q < 4 / γ ^ 2) ∧ ∀ t ∈ T, t.2 ≤ q := by
  obtain ⟨g, hg, hγmax⟩ := hΓ.exists_isMaxOn hΓn continuousOn_id
  obtain ⟨tmax, htmax, hpmax⟩ := hT.exists_isMaxOn hTn continuous_snd.continuousOn
  have hgpos := (hΓ2 hg).1
  have hg2 := (hΓ2 hg).2
  have hone : 1 < 4 / g ^ 2 := by
    apply (lt_div_iff₀ (sq_pos_of_pos hgpos)).mpr
    nlinarith
  obtain ⟨q, hqlo, hqhi⟩ := exists_between (max_lt_iff.mpr ⟨hone, hcrit g hg tmax htmax⟩)
  refine ⟨q, lt_of_le_of_lt (le_max_left _ _) hqlo, ?_, ?_⟩
  · intro γ hγ
    have hγpos := (hΓ2 hγ).1
    have hγg : γ ≤ g := hγmax hγ
    have hγsq : γ ^ 2 ≤ g ^ 2 := by nlinarith
    exact hqhi.trans_le (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hγpos) hγsq)
  · intro t ht
    exact (hpmax ht).trans ((le_max_right _ _).trans hqlo.le)

theorem lintegral_lower_rpow_const_mul_le
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ≥0∞)
    (hf : AEMeasurable f P) (c D : ℝ≥0∞) (p q : ℝ)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hD : (∫⁻ ω, f ω ^ q ∂P) ≤ D) :
    (∫⁻ ω, (c * f ω) ^ p ∂P) ≤ 1 + c ^ q * D := by
  have hq : 0 ≤ q := hp.trans hpq
  have hmeas : AEMeasurable (f · ^ q) P :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hf
  calc
    _ ≤ P Set.univ + ∫⁻ ω, (c * f ω) ^ q ∂P :=
      lintegral_rpow_le_measure_add_larger_order P _ (hf.const_mul c) hp hpq
    _ = 1 + c ^ q * ∫⁻ ω, f ω ^ q ∂P := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq]
      rw [measure_univ, lintegral_const_mul'' _ hmeas]
  exact add_le_add le_rfl (mul_le_mul_right hD _)

/-! # Location comparison for weighted cutoff moments -/

/-! # Uniform location comparison on compact parameter sets -/

/-- Moving the center to the origin costs a single finite factor on compact families.
No moment admissibility is required for this comparison. -/
theorem cutoffWeightedGmcBallMoment_translate_compact
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (Γ : Set ℝ) (hΓ : IsCompact Γ) (T : Set (ℝ × ℝ)) (hT : IsCompact T)
    (K : Set ℂ) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ ∈ Γ, ∀ t ∈ T, ∀ z ∈ K, ∀ ρ δ : ℝ,
      0 < ρ → ρ ≤ 1 / 2 → 0 < δ → δ ≤ ρ →
      (∫⁻ ω, cutoffWeightedGmcBallMass P Xc γ t.1 z ρ δ ω ^ t.2 ∂P) ≤
        ENNReal.ofReal C *
          ∫⁻ ω, cutoffWeightedGmcBallMass P Xc γ t.1 0 ρ δ ω ^ t.2 ∂P := by
  classical
  rcases Set.eq_empty_or_nonempty K with hKe | hKn
  · refine ⟨1, by norm_num, ?_⟩
    simp [hKe]
  rcases Set.eq_empty_or_nonempty (Γ ×ˢ T) with hUe | hUn
  · refine ⟨1, by norm_num, ?_⟩
    intro γ hγ t ht
    have : (γ, t) ∈ Γ ×ˢ T := ⟨hγ, ht⟩
    simp [hUe] at this
  obtain ⟨zmax, hzmax, hzbound⟩ := hK.exists_isMaxOn hKn continuous_norm.continuousOn
  let B := ‖zmax‖ + 1
  have hB : 0 ≤ B := by positivity
  have hB1 : 0 < 1 + B := by linarith
  let f : ℝ × (ℝ × ℝ) → ℝ := fun u =>
    Real.exp (u.1 ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + B))) / 2 *
      |u.2.2 ^ 2 - u.2.2|) * ((1 + B) ^ 4) ^ |u.2.2|
  have hbase := ne_of_gt (pow_pos hB1 4)
  have hf : Continuous f := by
    fun_prop
  obtain ⟨umax, humax, hmax⟩ := (hΓ.prod hT).exists_isMaxOn hUn hf.continuousOn
  refine ⟨f umax, (by positivity), ?_⟩
  intro γ hγ t ht z hz ρ δ hρ hρhalf hδ hδρ
  /- The distance weight can be clipped outside the integration ball. Consequently the
bounded-weight location comparison applies even when the insertion charge is negative. -/
  have hcmp :
      (∫⁻ ω, cutoffWeightedGmcBallMass P Xc γ t.1 z ρ δ ω ^ t.2 ∂P) ≤
        ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + B))) / 2 *
          |t.2 ^ 2 - t.2|)) * ENNReal.ofReal ((1 + B) ^ 4) ^ |t.2| *
          ∫⁻ ω, cutoffWeightedGmcBallMass P Xc γ t.1 0 ρ δ ω ^ t.2 ∂P := by
    have hδ₁ : δ ≤ 1 := by linarith
    let f : ℝ → ℝ≥0 := fun s => ((s + δ) ^ (-γ * t.1)).toNNReal
    have hf : ContinuousOn f (Set.Icc 0 ρ) := by
      apply continuous_real_toNNReal.comp_continuousOn
      apply ContinuousOn.rpow_const
      · fun_prop
      · intro s hs
        exact Or.inl (ne_of_gt (by linarith [hs.1]))
    obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr hρ.le) hf
    let w : ℂ → ℝ≥0 := fun y => f (min ‖y‖ ρ)
    have heq (a : ℂ) (ω : Ω) :
        (∫⁻ x in Metric.ball a ρ, (w (x - a) : ℝ≥0∞)
          ∂regularizedGMC P Xc γ (Real.log (1 / δ)) ω) =
        cutoffWeightedGmcBallMass P Xc γ t.1 a ρ δ ω := by
      apply setLIntegral_congr_fun Metric.isOpen_ball.measurableSet
      intro x hx
      have hx' := hx
      simp [Metric.mem_ball, dist_eq_norm] at hx'
      simp [w, f, min_eq_left hx'.le, ENNReal.ofReal]
    simpa only [heq] using cutoff_translate_moment_le P X hX Xc hXc γ
      (Real.log (1 / δ)) (Real.log_nonneg (by bound)) z 0 ρ B hB (by
        have hn : ‖z‖ ≤ ‖zmax‖ := hzbound hz
        linarith) (by
        simp only [norm_zero, zero_add]
        linarith [norm_nonneg zmax]) w (by
        fun_prop) _ (by
        intro y
        exact hmax ⟨le_min (norm_nonneg _) hρ.le, min_le_right _ _⟩) t.2
  have hfactor :
      ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + B))) / 2 *
        |t.2 ^ 2 - t.2|)) * ENNReal.ofReal ((1 + B) ^ 4) ^ |t.2| =
      ENNReal.ofReal (f (γ, t)) := by
    rw [ENNReal.ofReal_rpow_of_pos (pow_pos hB1 4),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [hfactor] at hcmp
  apply hcmp.trans
  apply mul_le_mul_left
  exact ENNReal.ofReal_le_ofReal (hmax ⟨hγ, ht⟩)

/-! # The weighted annulus estimate including the order one endpoint -/

theorem cutoffWeightedGmcBallMoment_positive_scale_of_root_bound_ge_one
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ α p : ℝ) (hγ : 0 < γ) (hα : 0 < α)
    (hp : 1 ≤ p)
    (hpRange : p < min (4 / γ ^ 2) (2 / γ * (Q γ - α)))
    (ε : ℝ) (hε : 0 < ε)
    (hεbeta : ε ≤ weightedCutoffMomentScaleExponent γ α p / p)
    (A : ℝ≥0∞) (hA : A < ⊤)
    (hballRoot : ∀ (z : ℂ) (R δ : ℝ),
      0 < R → R ≤ 1 / 2 → 0 < δ → δ ≤ R → ‖z‖ + 2 * R ≤ 1 →
      (((∫⁻ ω, ENNReal.rpow
        (regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z R)) p ∂P) ^
          (1 / p) ≤ A * ENNReal.ofReal ((R / (1 / 8 : ℝ)) ^
            ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p))) ∧
        (∫⁻ ω, ENNReal.rpow
          (regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z R)) p ∂P) < ⊤)) :
    cutoffWeightedPositiveScaleRootBoundConstant A γ p ε ^ p < ⊤ ∧
      ∀ z : ℂ, ∀ R : ℝ,
      0 < R → R ≤ 1 / 2 → ‖z‖ + 2 * R ≤ 1 →
      ∀ δ : ℝ, 0 < δ → δ ≤ R →
      (∫⁻ ω, ENNReal.rpow
        (cutoffWeightedGmcBallMass P Xc γ α z R δ ω) p ∂P) ≤
        cutoffWeightedPositiveScaleRootBoundConstant A γ p ε ^ p * ENNReal.ofReal
          (R ^ weightedCutoffMomentScaleExponent γ α p) := by
  classical
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let xi := 2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2
  let beta := weightedCutoffMomentScaleExponent γ α p / p
  have hbeta := div_pos (weightedGmcMomentExponent_pos_of_sharp_range hγ hp0 hpRange) hp0
  have hxi : 0 < xi := by
    dsimp [xi]
    have hcrit' : γ ^ 2 * p < 4 := by
      have h := (lt_div_iff₀ (sq_pos_of_pos hγ)).mp (lt_of_lt_of_le hpRange (min_le_left _ _))
      linarith only [h]
    have hfactor : 0 < 2 + γ ^ 2 / 2 - γ ^ 2 * p / 2 := by
      linarith only [hcrit', sq_pos_of_pos hγ]
    linarith only [mul_pos hp0 hfactor]
  let halfRatioReal := (1 / 2 : ℝ) ^ beta
  let halfRatio := ENNReal.ofReal halfRatioReal
  let halfRatio0Real : ℝ := (1 / 2) ^ ε
  let halfRatio0 := ENNReal.ofReal halfRatio0Real
  let coreCoefReal := ((1 / 8 : ℝ)⁻¹) ^ (xi / p)
  let shellCoefReal := (2 / (1 / 8 : ℝ)) ^ (xi / p)
  have hhalfRatioPos : 0 < halfRatioReal := by
    exact Real.rpow_pos_of_pos (by norm_num) beta
  have hhalfRatioLt : halfRatioReal < 1 := by
    exact Real.rpow_lt_one (by norm_num) (by norm_num) hbeta
  have hhalfRatio :=
    ENNReal.ofReal_lt_one.mpr (by assumption)
  have hhalfRatio0Lt : halfRatio0Real < 1 := by
    exact Real.rpow_lt_one (by norm_num) (by norm_num) hε
  have hhalfRatio0 : halfRatio0 < 1 :=
    ENNReal.ofReal_lt_one.mpr (by assumption)
  have hratioReal : halfRatioReal ≤ halfRatio0Real := by
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by assumption)
  have hratio := ENNReal.ofReal_le_ofReal hratioReal
  have hden : 1 - halfRatio0 ≠ 0 := by
    intro h
    exact (not_le_of_gt hhalfRatio0) (tsub_eq_zero_iff_le.mp h)
  have hcoreCoefPos : 0 < coreCoefReal := by
    exact Real.rpow_pos_of_pos (by norm_num) _
  let D := ENNReal.ofReal coreCoefReal +
    ENNReal.ofReal shellCoefReal * halfRatio0 * (1 - halfRatio0)⁻¹
  let K := A * D
  have hD : D < ⊤ := by
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hden))⟩
  have hK : K < ⊤ := by
    exact ENNReal.mul_lt_top hA hD
  refine ⟨?_, ?_⟩
  · conv_lhs => arg 1; equals K =>
      symm
      rfl
    exact lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg hp0.le hK.ne)
  · intro z R hR hRsmall hchart δ hδ hδR
    obtain ⟨N, hNlo, hNhi⟩ : ∃ N : ℕ,
        cutoffDyadicBallRadius R (N + 1) ≤ δ ∧ δ ≤ cutoffDyadicBallRadius R N := by
      by_cases hδeq : δ = R
      · refine ⟨0, ?_, ?_⟩
        · have hRhalf : R / 2 ≤ R := by
            apply (div_le_iff₀ (by norm_num)).2
            linarith only [hR]
          simpa [cutoffDyadicBallRadius, hδeq] using hRhalf
        · simp [hδeq, cutoffDyadicBallRadius]
      · obtain ⟨N, hlow, hhigh⟩ := exists_dyadic_shell_index hδ (lt_of_le_of_ne hδR hδeq)
        exact ⟨N, hlow, hhigh.le⟩
    have hcoreBase := hballRoot z δ δ hδ (le_trans hδR hRsmall) hδ le_rfl (by linarith)
    let coreMass : Ω → ℝ≥0∞ := fun ω =>
      regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z δ)
    let coreCoeff := ENNReal.ofReal (δ ^ (-γ * α))
    have hcoreRoot :
        (∫⁻ ω, (coreCoeff * coreMass ω) ^ p ∂P) ^ (1 / p) ≤
          A * ENNReal.ofReal coreCoefReal * ENNReal.ofReal (R ^ beta) := by
      have hrootEq := ennreal_lintegral_rpow_const_mul_root_eq p hp0 coreCoeff
        ENNReal.ofReal_lt_top coreMass (regularizedGMC_mass_aemeasurable P X hX Xc hXc γ (Real.log (1 / δ))
          (Metric.ball z δ) Metric.isOpen_ball.measurableSet) hcoreBase.2
      have hrealBound :
          δ ^ (-γ * α) * (δ / (1 / 8)) ^ (xi / p) ≤
            coreCoefReal * R ^ beta := by
        conv_lhs => equals coreCoefReal * δ ^ beta =>
          simpa [xi, beta, coreCoefReal] using
            (weighted_cutoff_core_rpow_identity γ α p δ hγ hp0 hδ)
        have hmon :=
          Real.rpow_le_rpow hδ.le hδR hbeta.le
        exact mul_le_mul_of_nonneg_left hmon (le_of_lt hcoreCoefPos)
      have hrealNonneg : 0 ≤ δ ^ (-γ * α) := Real.rpow_nonneg hδ.le _
      have hscaleRealNonneg : 0 ≤ (δ / (1 / 8)) ^ (xi / p) := by positivity
      calc
        _ = coreCoeff * (∫⁻ ω, ENNReal.rpow (coreMass ω) p ∂P) ^ (1 / p) := hrootEq
        _ ≤ coreCoeff * (A * ENNReal.ofReal ((δ / (1 / 8)) ^ (xi / p))) :=
          mul_le_mul_of_nonneg_left hcoreBase.1 (by positivity)
        _ = A * (coreCoeff * ENNReal.ofReal
            ((δ / (1 / 8)) ^ (xi / p))) := by ac_rfl
        _ ≤ A * ENNReal.ofReal (coreCoefReal * R ^ beta) :=
          mul_le_mul_of_nonneg_left (by
            rw [← ENNReal.ofReal_mul hrealNonneg]
            exact ENNReal.ofReal_le_ofReal hrealBound) (by positivity)
        _ = A * ENNReal.ofReal coreCoefReal * ENNReal.ofReal (R ^ beta) := by
          rw [ENNReal.ofReal_mul (le_of_lt hcoreCoefPos)]
          ac_rfl
    let shellMass (n : ℕ) (ω : Ω) :=
      regularizedGMC P Xc γ (Real.log (1 / δ)) ω
        (Metric.ball z (cutoffDyadicBallRadius R n))
    let shellCoeff (n : ℕ) := cutoffDyadicBallWeight γ α R N n
    have hshellRoot (n : ℕ) (hn : n ∈ Finset.range (N + 1)) :
        (∫⁻ ω, (shellCoeff n * shellMass n ω) ^ p ∂P) ^ (1 / p) ≤
          A * ENNReal.ofReal shellCoefReal * ENNReal.ofReal (R ^ beta) *
            halfRatio ^ (n + 1) := by
      have hnle : n ≤ N := by
        have hnlt := Finset.mem_range.mp hn
        omega
      have hradN : cutoffDyadicBallRadius R N ≤ cutoffDyadicBallRadius R n := by
        exact div_le_div_of_nonneg_left hR.le (by positivity) (pow_le_pow_right₀ (by norm_num) hnle)
      have hRn : cutoffDyadicBallRadius R n ≤ R := by
        apply (div_le_iff₀ (by positivity)).2
        exact le_mul_of_one_le_right hR.le (one_le_pow₀ (by norm_num))
      have hmassBase := hballRoot z _ δ
        (by
          dsimp [cutoffDyadicBallRadius]
          positivity) (hRn.trans hRsmall) hδ (hNhi.trans hradN) (by linarith)
      have hρnext : 0 < cutoffDyadicBallRadius R (n + 1) := by
        dsimp [cutoffDyadicBallRadius]
        positivity
      rw [show shellCoeff n = ENNReal.ofReal
        (cutoffDyadicBallRadius R (n + 1) ^ (-γ * α)) by
        simp [shellCoeff, cutoffDyadicBallWeight, hnle]]
      have hrootEq := ennreal_lintegral_rpow_const_mul_root_eq p hp0
        (ENNReal.ofReal (cutoffDyadicBallRadius R (n + 1) ^ (-γ * α)))
        ENNReal.ofReal_lt_top (shellMass n) (regularizedGMC_mass_aemeasurable P X hX Xc hXc γ (Real.log (1 / δ))
          (Metric.ball z (cutoffDyadicBallRadius R n)) Metric.isOpen_ball.measurableSet) hmassBase.2
      calc
        _ = ENNReal.ofReal
            (cutoffDyadicBallRadius R (n + 1) ^ (-γ * α)) *
              (∫⁻ ω, ENNReal.rpow (shellMass n ω) p ∂P) ^ (1 / p) := hrootEq
        _ ≤ ENNReal.ofReal
            (cutoffDyadicBallRadius R (n + 1) ^ (-γ * α)) *
              (A * ENNReal.ofReal
                ((cutoffDyadicBallRadius R n / (1 / 8)) ^ (xi / p))) :=
          mul_le_mul_of_nonneg_left hmassBase.1 (by positivity)
        _ = A * (ENNReal.ofReal
              (cutoffDyadicBallRadius R (n + 1) ^ (-γ * α)) *
                ENNReal.ofReal
                  ((cutoffDyadicBallRadius R n / (1 / 8)) ^ (xi / p))) := by ac_rfl
        _ = A * (ENNReal.ofReal shellCoefReal * ENNReal.ofReal (R ^ beta) *
              halfRatio ^ (n + 1)) := by conv_lhs => arg 2; equals ENNReal.ofReal shellCoefReal * ENNReal.ofReal (R ^ beta) *
                                           halfRatio ^ (n + 1) =>
                                           rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hρnext.le _), weighted_cutoff_shell_rpow_identity γ α p R hγ hp0 hR n]
                                           dsimp [shellCoefReal, halfRatio, halfRatioReal, beta, xi]
                                           rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
                                             ENNReal.ofReal_pow (by positivity)]
        _ = _ := by ac_rfl
    have hshellSumActual :
        (∑ n ∈ Finset.range (N + 1),
          (∫⁻ ω, (shellCoeff n * shellMass n ω) ^ p ∂P) ^ (1 / p)) ≤
          A * ENNReal.ofReal shellCoefReal * ENNReal.ofReal (R ^ beta) *
            (halfRatio * (1 - halfRatio)⁻¹) := by
      trans ∑ n ∈ Finset.range (N + 1),
        A * ENNReal.ofReal shellCoefReal * ENNReal.ofReal (R ^ beta) *
          halfRatio ^ (n + 1)
      · apply Finset.sum_le_sum
        assumption
      refine le_of_le_of_eq (ENNReal.sum_le_tsum _) ?_
      calc
        _ = ∑' n : ℕ,
            (A * ENNReal.ofReal shellCoefReal * ENNReal.ofReal (R ^ beta) * halfRatio) *
              halfRatio ^ n := by
          ring
        _ = (A * ENNReal.ofReal shellCoefReal * ENNReal.ofReal (R ^ beta) * halfRatio) *
            ∑' n : ℕ, halfRatio ^ n := ENNReal.tsum_mul_left
        _ = _ := by rw [ENNReal.tsum_geometric]; ac_rfl
    have hgeomCompare : halfRatio * (1 - halfRatio)⁻¹ ≤
        halfRatio0 * (1 - halfRatio0)⁻¹ := by
      have hdenom :=
        tsub_le_tsub_left hratio 1
      exact le_trans (mul_le_mul_of_nonneg_right hratio (by positivity)) (mul_le_mul_of_nonneg_left (by
        apply ENNReal.inv_le_inv'
        exact hdenom) (by positivity))
    have hrootBound :
        (∫⁻ ω, ENNReal.rpow
          (cutoffWeightedGmcBallMass P Xc γ α z R δ ω) p ∂P) ^ (1 / p) ≤
          K * ENNReal.ofReal (R ^ beta) := by
      refine le_trans (cutoffWeightedGmcBallMoment_positive_lp_shell_bound
        P X hX Xc hXc γ α hγ hα z R δ p N hR hδ hNlo hp) ?_
      refine le_of_le_of_eq (add_le_add hcoreRoot (hshellSumActual.trans
        (mul_le_mul_of_nonneg_left hgeomCompare (by positivity)))) ?_
      ring
    have hleftPow :
        ((∫⁻ ω, ENNReal.rpow
          (cutoffWeightedGmcBallMass P Xc γ α z R δ ω) p ∂P) ^ (1 / p)) ^ p =
            ∫⁻ ω, ENNReal.rpow
              (cutoffWeightedGmcBallMass P Xc γ α z R δ ω) p ∂P := by
      rw [← ENNReal.rpow_mul]
      field_simp
      rw [ENNReal.rpow_one]
    have hrightPow : (K * ENNReal.ofReal (R ^ beta)) ^ p =
        K ^ p * ENNReal.ofReal (R ^ weightedCutoffMomentScaleExponent γ α p) := by
      rw [ENNReal.mul_rpow_of_ne_top hK.ne ENNReal.ofReal_ne_top]
      have hscalePow := ENNReal.ofReal_rpow_of_pos
        (p := p) (Real.rpow_pos_of_pos hR beta)
      rw [hscalePow]
      conv_lhs => arg 2; arg 1; equals R ^ weightedCutoffMomentScaleExponent γ α p =>
        rw [← Real.rpow_mul hR.le]
        dsimp [beta]
        field_simp [ne_of_gt hp0]
    refine le_of_eq_of_le hleftPow.symm ?_
    exact le_of_le_of_eq (ENNReal.rpow_le_rpow hrootBound hp0.le) hrightPow

/-! # Coarse cutoff control without a sign restriction on the cutoff time -/

/-! # Gaussian Jensen bound for cutoff masses with uniformly bounded variance -/

theorem regularizedGMC_moment_upper_of_variance_bound
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ r p V : ℝ) (hp : 1 ≤ p)
    (O : Set ℂ) (hO : MeasurableSet O)
    (hvar : ∀ x ∈ O, gaussianVariance P (fun ω => Xc ω x r) ≤ V) :
    gmcMassMoment P (regularizedGMC P Xc γ r) O p ≤
      (gmcReferenceMeasure O) ^ p * ENNReal.ofReal
        (Real.exp (γ ^ 2 * (p ^ 2 - p) / 2 * V)) := by
  let _ := hX.1
  let _ : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
  have hW := measurable_gmcCircleWickDensity P X Xc hXc γ r
  have hWp : Measurable (fun q : Ω × ℂ => (gmcCircleWickDensity P Xc γ r q.1 q.2) ^ p) :=
    ENNReal.continuous_rpow_const.measurable.comp hW
  have hf (ω : Ω) : AEMeasurable (gmcCircleWickDensity P Xc γ r ω)
      (gmcReferenceMeasure.restrict O) :=
    (hW.comp (measurable_const.prodMk measurable_id)).aemeasurable
  trans ∫⁻ ω, (gmcReferenceMeasure O) ^ (p - 1) *
    ∫⁻ x in O, (gmcCircleWickDensity P Xc γ r ω x) ^ p ∂gmcReferenceMeasure ∂P
  · apply lintegral_mono
    intro ω
    change (regularizedGMC P Xc γ r ω O) ^ p ≤ _ *
      _
    rw [regularizedGMC_mass_eq_wick_lintegral P X Xc hXc γ r O hO ω]
    simpa using ennreal_lintegral_rpow_le_mass_rpow_mul_lintegral_rpow
      _ _ (hf ω) p hp
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
    (measure_ne_top _ _)), lintegral_lintegral_swap hWp.aemeasurable]
  refine le_of_le_of_eq (b := (gmcReferenceMeasure O) ^ (p - 1) * (gmcReferenceMeasure O *
    ENNReal.ofReal (Real.exp (γ ^ 2 * (p ^ 2 - p) / 2 * V)))) ?_ ?_
  · apply mul_le_mul' le_rfl
    calc
      _ ≤ ∫⁻ _x in O, ENNReal.ofReal (Real.exp
          (γ ^ 2 * (p ^ 2 - p) / 2 * V)) ∂gmcReferenceMeasure := by
        apply setLIntegral_mono' hO
        intro x hx
        rw [gmcCircleWickDensity_moment P X hX Xc hXc γ r p x]
        bound
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
  rw [← mul_assoc, show gmcReferenceMeasure O ^ (p - 1) * gmcReferenceMeasure O =
      gmcReferenceMeasure O ^ p by
    calc
      _ = (gmcReferenceMeasure O) ^ (p - 1) * (gmcReferenceMeasure O) ^ (1 : ℝ) :=
        by simp
      _ = gmcReferenceMeasure O ^ ((p - 1) + 1) :=
        (ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num)).symm
      _ = _ := by ring]

end DOZZ.Proofs
