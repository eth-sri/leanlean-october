/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Moments.RhoCoulomb
public import DOZZ.GMC.SharpMoments.InverseGamma
public import DOZZ.GMC.SharpMoments.WeightedScale

public section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # Moments of small disks at arbitrary centers

At every center the location transfer compares cutoff moments of a small disk with those of the
same disk at the origin, where the cutoff-uniform positive moments (below `4/γ²`) and the
inverse moments are known. Fatou passes these bounds to every `IsGMCOf` limit. In particular every
disk has almost surely positive mass, which discharges the positivity hypothesis of the critical
endpoint on the logarithmic chart. -/

/-- Cutoff-uniform moments of every order below `4/γ²` of a small disk at an arbitrary center. -/
theorem regularizedGMC_ball_moment_uniform_any_center
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (z : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hρ8 : ρ ≤ 1 / 8) (p : ℝ) (hp : p < 4 / γ ^ 2) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ r : ℝ, 0 ≤ r →
      gmcMassMoment P (regularizedGMC P Xc γ r) (Metric.ball z ρ) p ≤ K := by
  -- the reference bound at the origin
  obtain ⟨K₀, hK₀, hK₀bound⟩ : ∃ K₀ : ℝ≥0∞, K₀ < ⊤ ∧ ∀ r : ℝ, 0 ≤ r →
      gmcMassMoment P (regularizedGMC P Xc γ r) (Metric.ball 0 ρ) p ≤ K₀ := by
    rcases le_or_gt 0 p with hp0 | hp0
    · exact regularizedGMC_reference_moment_uniform_nonnegative P X hX Xc hXc γ p hγ hp0 hp hρ
        hρ8
    · obtain ⟨K, hK⟩ := regularizedGMC_ball_inverse_moment_uniform_gamma P X hX Xc hXc _ isCompact_singleton (by
        simpa using ⟨hγ, hγ2⟩)
        (-p) (by linarith) ρ hρ hρ8
      refine ⟨ENNReal.ofReal K, ENNReal.ofReal_lt_top, fun r hr => ?_⟩
      have := hK γ (Set.mem_singleton γ) r hr
      rwa [neg_neg] at this
  set R : ℝ := ‖z‖ + ρ with hRdef
  set T : ℝ≥0∞ := ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + R))) /
      2 * |p ^ 2 - p|)) * ENNReal.ofReal ((1 + R) ^ 4) ^ |p| with hT
  refine ⟨T * K₀, ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (abs_nonneg p) ENNReal.ofReal_ne_top))) hK₀, fun r hr => ?_⟩
  have htr := cutoff_translate_moment_le P X hX Xc hXc γ r hr z 0 ρ R (by positivity) le_rfl (by simp [hRdef])
    (fun _ => 1) measurable_const 1 (fun _ => le_rfl) p
  have hone : ∀ (c : ℂ) (ω : Ω), (∫⁻ x in Metric.ball c ρ, ((fun _ : ℂ => (1 : ℝ≥0)) (x - c) :
      ℝ≥0∞) ∂regularizedGMC P Xc γ r ω) = regularizedGMC P Xc γ r ω (Metric.ball c ρ) := by
    intro c ω
    simp
  simp only [hone] at htr
  refine le_trans htr ?_
  bound

/-- Every `IsGMCOf` limit has finite moments of every order below `4/γ²` on small disks at
arbitrary centers. -/
theorem gmc_ball_moment_lt_top_any_center
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (z : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hρ8 : ρ ≤ 1 / 8) (p : ℝ) (hp : p < 4 / γ ^ 2) :
    gmcMassMoment P M (Metric.ball z ρ) p < ⊤ := by
  obtain ⟨Xc, hXc, -⟩ := hM.2
  obtain ⟨K, hK, hKbound⟩ := regularizedGMC_ball_moment_uniform_any_center P X hX Xc hXc γ hγ hγ2
    z ρ hρ hρ8 p hp
  exact (gmcMassMoment_le_of_cutoff_uniform P X hX γ hγ hγ2 M hM Xc hXc (Metric.ball z ρ)
    Metric.isOpen_ball.measurableSet (‖z‖ + ρ) (by
      intro x hx
      rw [Metric.mem_ball, dist_eq_norm] at hx
      rw [Metric.mem_closedBall, dist_zero_right]
      trans ‖x - z‖ + ‖z‖
      · refine le_of_eq_of_le ?_ (norm_add_le _ _)
        ring
      linarith) p K hKbound).trans_lt hK

/-- Every disk has almost surely positive mass. -/
theorem gmc_ball_mass_pos_ae
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (z : ℂ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᵐ ω ∂P, 0 < M ω (Metric.ball z ρ) := by
  set ρ' : ℝ := min ρ (1 / 8) with hρ'
  have hρ'pos : 0 < ρ' := lt_min hρ (by norm_num)
  have hmeas : AEMeasurable (M · (Metric.ball z ρ') ^ (-1 : ℝ)) P :=
    (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _
      Metric.isOpen_ball.measurableSet).pow_const _
  have hae := ae_lt_top' hmeas (gmc_ball_moment_lt_top_any_center P X hX γ hγ hγ2 M hM z ρ' hρ'pos
    (min_le_right _ _) (-1) (by
      have : 0 < 4 / γ ^ 2 := by positivity
      linarith)).ne
  filter_upwards [hae] with ω hω
  exact lt_of_lt_of_le (by
    by_contra h0
    push Not at h0
    rw [le_antisymm h0 zero_le, ENNReal.zero_rpow_of_neg (by norm_num)] at hω
    exact lt_irrefl _ hω) (measure_mono (Metric.ball_subset_ball (min_le_left _ _)))

/-- Every bounded set has finite moments of every nonnegative order below `4/γ²`. -/
theorem gmc_bounded_moment_lt_top
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (O : Set ℂ) (hO : Bornology.IsBounded O) (p : ℝ) (hp0 : 0 ≤ p) (hp : p < 4 / γ ^ 2) :
    gmcMassMoment P M O p < ⊤ := by
  let _ : IsProbabilityMeasure P := hX.1
  rcases le_or_gt p 1 with hp1 | hp1
  · have : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
    exact (gmc_mass_subunit_moment_bound P X hX γ M hM O hp0 hp1).trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, measure_lt_top _ _⟩)
  -- cover the closure by finitely many small disks
  obtain ⟨t, -, htfin, hcover⟩ := finite_cover_balls_of_compact hO.isCompact_closure (by norm_num : (0 : ℝ) < 1 / 16)
  set S : Finset ℂ := htfin.toFinset with hS
  have hOS : O ⊆ ⋃ c ∈ S, Metric.ball c (1 / 16) := by
    intro x hx
    have := hcover (subset_closure hx)
    simpa [hS] using this
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · have hOe : O = ∅ := by
      rw [hSe] at hOS
      simpa using hOS
    subst hOe
    unfold gmcMassMoment
    simp [ENNReal.zero_rpow_of_pos (by linarith : 0 < p)]
  have hmeas : ∀ c ∈ S, AEMeasurable (M · (Metric.ball c (1 / 16)) ^ p) P :=
    fun c _ => (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _
      Metric.isOpen_ball.measurableSet).pow_const _
  refine lt_of_eq_of_lt rfl ?_
  refine lt_of_le_of_lt (lintegral_mono (by
    intro ω
    calc M ω O ^ p ≤ (∑ c ∈ S, M ω (Metric.ball c (1 / 16))) ^ p := by
          apply ENNReal.rpow_le_rpow _ hp0
          exact (measure_mono hOS).trans (measure_biUnion_finset_le _ _)
      _ ≤ _ := ennreal_finset_sum_rpow_le_card_rpow_sum S hSne _ p hp0)) ?_
  rw [lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum S hmeas),
    lintegral_finsetSum' S hmeas]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0 (ENNReal.natCast_ne_top _))
    (ENNReal.sum_lt_top.mpr (fun c _ =>
      gmc_ball_moment_lt_top_any_center P X hX γ hγ hγ2 M hM c (1 / 16) (by norm_num) (by norm_num) p
        hp))

/-! # Location transfer of small-disk moments for limiting chaos

Cutoff masses of bounded sets converge in probability, and small disks have cutoff-uniform moments
beyond every subcritical order, so moments of small-disk masses converge along the cutoffs. The
finite-cutoff location transfer therefore passes to every `IsGMCOf` limit: every subcritical moment
of a small disk at one center is bounded by an explicit constant times the same moment at another
center. -/

/-- Cutoff masses of a bounded measurable set converge in probability along the integer
cutoffs. -/
theorem regularizedGMC_mass_toReal_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (A : Set ℂ) (hA : MeasurableSet A) (R : ℝ) (hAR : A ⊆ Metric.closedBall 0 R) :
    TendstoInMeasure P (fun (n : ℕ) ω => (regularizedGMC P Xc γ n ω A).toReal) atTop
      (fun ω => (M ω A).toReal) := by
  let _ : IsProbabilityMeasure P := hX.1
  set f : ℕ → Ω → ℝ := fun n ω => (regularizedGMC P Xc γ n ω A).toReal with hf
  set g : Ω → ℝ := fun ω => (M ω A).toReal with hg
  have hfmeas : ∀ n, Measurable (f n) := fun n =>
    measurable_regularizedGMC_apply_toReal P X hX Xc hXc γ n A hA
  have hgmeas :=
    ENNReal.measurable_toReal.comp_aemeasurable
      (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM A hA)
  have hL1nat :=
    (equatorGFF_GMC_bounded_mass_l1_of_uniform_L1 P X hX γ hγ hγ2 M hM Xc hXc A hA R hAR).comp tendsto_natCast_atTop_atTop
  intro ε hε
  by_cases hεtop : ε = ⊤
  · have hzero : ∀ n, P {ω | ε ≤ edist (f n ω) (g ω)} = 0 := by
      intro n
      rw [hεtop]
      conv_lhs => arg 2; equals ∅ =>
        ext ω
        simp [edist_ne_top]
      rw [measure_empty]
    simp [hzero]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      have := ENNReal.Tendsto.div_const hL1nat (Or.inr hε.ne')
      simpa using this)
      (fun _ => zero_le) ?_
    intro n
    refine le_trans (measure_mono ?_) (meas_ge_le_lintegral_div (ENNReal.measurable_ofReal.comp_aemeasurable (continuous_abs.measurable.comp_aemeasurable
      ((hfmeas n).aemeasurable.sub hgmeas))) hε.ne' hεtop)
    intro ω hω
    change ε ≤ _ at hω
    rwa [edist_dist, Real.dist_eq] at hω

theorem ball_subset_closedBall_norm_add (z : ℂ) (ρ : ℝ) :
    Metric.ball z ρ ⊆ Metric.closedBall 0 (‖z‖ + ρ) := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  trans ‖x - z‖ + ‖z‖
  · refine le_of_eq_of_le ?_ (norm_add_le _ _)
    ring
  linarith

/-- Moments of every subcritical order of a small disk converge along the integer cutoffs. -/
theorem gmc_ball_moment_tendsto
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hρ8 : ρ ≤ 1 / 8) (p : ℝ) (hp : p < 4 / γ ^ 2) :
    Tendsto (fun n : ℕ => gmcMassMoment P (regularizedGMC P Xc γ n) (Metric.ball c ρ) p) atTop
      (𝓝 (gmcMassMoment P M (Metric.ball c ρ) p)) := by
  let _ : IsProbabilityMeasure P := hX.1
  have hball : MeasurableSet (Metric.ball c ρ) := Metric.isOpen_ball.measurableSet
  rcases lt_trichotomy p 0 with hpneg | hp0 | hppos
  · obtain ⟨K, hK, hKb⟩ := regularizedGMC_ball_moment_uniform_any_center P X hX Xc hXc γ hγ hγ2
      c ρ hρ hρ8 (p - 1) (by linarith)
    exact lintegral_rpow_tendsto_of_uniform_moment P
      (fun (n : ℕ) ω => regularizedGMC P Xc γ n ω (Metric.ball c ρ))
      (M · (Metric.ball c ρ))
      (fun n => ((Measure.measurable_coe hball).comp
        (regularizedGMC_measurable P X hX Xc hXc γ n)).aemeasurable)
      (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _ hball)
      (fun n => by
        filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ n] with ω hω
        finiteness)
      (Eventually.of_forall fun ω => by
        have := hM.1 ω
        finiteness)
      (regularizedGMC_mass_toReal_tendstoInMeasure P X hX γ hγ hγ2 M hM Xc hXc _ hball _
        (ball_subset_closedBall_norm_add c ρ))
      p (p - 1) (Or.inr ⟨by linarith, hpneg⟩) K hK.ne (fun n => hKb n (Nat.cast_nonneg n))
  · subst hp0
    have h0 : ∀ x : ℝ≥0∞, ENNReal.rpow x 0 = 1 := fun x => ENNReal.rpow_zero
    simp only [gmcMassMoment, h0, lintegral_const, measure_univ, mul_one]
    exact tendsto_const_nhds
  · set p' : ℝ := (p + 4 / γ ^ 2) / 2 with hp'
    obtain ⟨K, hK, hKb⟩ := regularizedGMC_ball_moment_uniform_any_center P X hX Xc hXc γ hγ hγ2
      c ρ hρ hρ8 p' (by linarith)
    exact lintegral_rpow_tendsto_of_uniform_moment P
      (fun (n : ℕ) ω => regularizedGMC P Xc γ n ω (Metric.ball c ρ))
      (M · (Metric.ball c ρ))
      (fun n => ((Measure.measurable_coe hball).comp
        (regularizedGMC_measurable P X hX Xc hXc γ n)).aemeasurable)
      (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _ hball)
      (fun n => by
        filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ n] with ω hω
        finiteness)
      (Eventually.of_forall fun ω => by
        have := hM.1 ω
        finiteness)
      (regularizedGMC_mass_toReal_tendstoInMeasure P X hX γ hγ hγ2 M hM Xc hXc _ hball _
        (ball_subset_closedBall_norm_add c ρ))
      p p' (Or.inl ⟨hppos, by linarith⟩) K hK.ne (fun n => hKb n (Nat.cast_nonneg n))

/-- The location transfer of every subcritical moment of a small disk, for `IsGMCOf` limits. -/
theorem gmc_ball_moment_transfer
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (z z₀ : ℂ) (ρ R : ℝ) (hρ : 0 < ρ) (hρ8 : ρ ≤ 1 / 8) (hR : 0 ≤ R) (hzR : ‖z‖ + ρ ≤ R)
    (hz₀R : ‖z₀‖ + ρ ≤ R) (p : ℝ) (hp : p < 4 / γ ^ 2) :
    gmcMassMoment P M (Metric.ball z ρ) p ≤
      ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + R))) / 2 *
          |p ^ 2 - p|)) * ENNReal.ofReal ((1 + R) ^ 4) ^ |p| *
        gmcMassMoment P M (Metric.ball z₀ ρ) p := by
  obtain ⟨Xc, hXc, -⟩ := hM.2
  set T : ℝ≥0∞ := ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + R))) /
      2 * |p ^ 2 - p|)) * ENNReal.ofReal ((1 + R) ^ 4) ^ |p| with hT
  have hTtop : T ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (abs_nonneg p) ENNReal.ofReal_ne_top)
  have h1 := gmc_ball_moment_tendsto P X hX γ hγ hγ2 M hM Xc hXc z ρ hρ hρ8 p hp
  refine le_of_tendsto_of_tendsto' h1 (ENNReal.Tendsto.const_mul
    (gmc_ball_moment_tendsto P X hX γ hγ hγ2 M hM Xc hXc z₀ ρ hρ hρ8 p hp) (Or.inr hTtop)) ?_
  intro n
  have htr := cutoff_translate_moment_le P X hX Xc hXc γ n (Nat.cast_nonneg n) z z₀ ρ R hR hzR
    hz₀R (fun _ => 1) measurable_const 1 (fun _ => le_rfl) p
  have hone : ∀ (c : ℂ) (ω : Ω), (∫⁻ x in Metric.ball c ρ, ((fun _ : ℂ => (1 : ℝ≥0)) (x - c) :
      ℝ≥0∞) ∂regularizedGMC P Xc γ n ω) = regularizedGMC P Xc γ n ω (Metric.ball c ρ) := by
    intro c ω
    simp
  simp only [hone] at htr
  exact htr

/-- Sharp upper bound for subcritical moments of small disks at a fixed center:
`E M(B(z,ρ))^p ≤ C ρ^{ξ(p)}` for all `0 < ρ ≤ 1/8`. -/
theorem gmc_ball_moment_sharp_upper_center
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (z : ℂ) (p : ℝ) (hp : p < 4 / γ ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 8 →
      gmcMassMoment P M (Metric.ball z ρ) p ≤
        ENNReal.ofReal (C * ρ ^ (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2)) := by
  set ξ : ℝ := 2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2 with hξ
  set R : ℝ := ‖z‖ + 1 / 8 with hRdef
  have hR : 0 ≤ R := by positivity
  set T : ℝ≥0∞ := ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + R))) /
      2 * |p ^ 2 - p|)) * ENNReal.ofReal ((1 + R) ^ 4) ^ |p| with hT
  have hTtop : T ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (abs_nonneg p) ENNReal.ofReal_ne_top)
  set m₀ : ℝ≥0∞ := gmcMassMoment P M (Metric.ball 0 (1 / 8)) p with hm₀
  have hm₀top : m₀ ≠ ⊤ := (gmc_ball_moment_lt_top_any_center P X hX γ hγ hγ2 M hM 0 (1 / 8)
    (by norm_num) le_rfl p hp).ne
  set C : ℝ := T.toReal * m₀.toReal * 8 ^ ξ + 1 with hC
  have hC0 : 0 < C := by
    have : 0 ≤ T.toReal * m₀.toReal * 8 ^ ξ := by positivity
    linarith
  refine ⟨C, hC0, fun ρ hρ hρ8 => ?_⟩
  have htr := gmc_ball_moment_transfer P X hX γ hγ hγ2 M hM z 0 ρ R hρ hρ8 hR
    (by linarith) (by bound) p hp
  have hscale := gmc_affine_openBall_moment_scale P X hX γ hγ hγ2 M hM (a := 0) (c := 8 * ρ)
    (R := 1 / 8) (by positivity) (by linarith) (by norm_num) (by norm_num) (by simp; linarith) p
  conv at hscale => lhs; arg 3; rhs; ring
  trans ENNReal.ofReal (T.toReal * m₀.toReal * 8 ^ ξ * ρ ^ ξ)
  · refine le_of_le_of_eq htr ?_
    trans T * (ENNReal.ofReal ((8 * ρ) ^ ξ) * m₀)
    · rw [hscale]
    rw [← ENNReal.ofReal_toReal hTtop, ← ENNReal.ofReal_toReal hm₀top,
      Real.mul_rpow (by norm_num) hρ.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    congr 1
    ring
  bound

/-! # The sharp unweighted moment range

On every bounded nonempty open set the moment of the limiting chaos mass is finite exactly below
`4/γ²`, including all negative orders. Finiteness below the threshold comes from inverse moments
of an inscribed disk and from a finite cover by small disks; divergence at and above the
threshold comes from the critical endpoint on the logarithmic chart. At an arbitrary center the
divergence is transported by the location transfer at subcritical orders `p' ↑ 4/γ²`, whose
constants stay bounded, and Fatou. See [KRV, (condmom)]. -/

/-- Powers of a fixed extended real are continuous in a positive exponent. -/
theorem ennreal_rpow_tendsto_of_exponent_tendsto (x : ℝ≥0∞) (y : ℕ → ℝ) (y₀ : ℝ)
    (hy : Tendsto y atTop (𝓝 y₀)) (hy0 : 0 < y₀) (hypos : ∀ n, 0 < y n) :
    Tendsto (x ^ y ·) atTop (𝓝 (x ^ y₀)) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp only [ENNReal.zero_rpow_of_pos (hypos _), ENNReal.zero_rpow_of_pos hy0]
    exact tendsto_const_nhds
  rcases eq_or_ne x ⊤ with rfl | hxtop
  · simp only [ENNReal.top_rpow_of_pos (hypos _), ENNReal.top_rpow_of_pos hy0]
    exact tendsto_const_nhds
  have hxpos := ENNReal.toReal_pos hx0 hxtop
  have hrepr : ∀ t : ℝ, x ^ t = ENNReal.ofReal (x.toReal ^ t) := by
    intro t
    rw [← ENNReal.ofReal_rpow_of_pos hxpos, ENNReal.ofReal_toReal hxtop]
  simp only [hrepr]
  apply (ENNReal.continuous_ofReal.tendsto _).comp
  exact ((Real.continuousAt_const_rpow hxpos.ne').tendsto).comp hy

theorem gmcOpenSquare_subset_ball (ρ : ℝ) :
    gmcOpenSquare (ρ / 2) ⊆ Metric.ball 0 ρ := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  have := Complex.norm_le_abs_re_add_abs_im x
  linarith [hx.1, hx.2]

/-- At and above `4/γ²` every disk has infinite moment. -/
theorem gmc_ball_moment_eq_top_of_critical_le
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (z : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (p : ℝ) (hp : 4 / γ ^ 2 ≤ p) :
    gmcMassMoment P M (Metric.ball z ρ) p = ⊤ := by
  let _ : IsProbabilityMeasure P := hX.1
  set pc : ℝ := 4 / γ ^ 2 with hpcdef
  have hpc1 : 1 < pc := by
    rw [hpcdef, lt_div_iff₀ (by positivity)]
    linarith only [mul_lt_mul'' hγ2 hγ2 hγ.le hγ.le]
  have hp0 : 0 < p := by linarith
  set ρ' : ℝ := min ρ (1 / 8) with hρ'def
  have hρ' : 0 < ρ' := lt_min hρ (by norm_num)
  have hρ'8 : ρ' ≤ 1 / 8 := min_le_right _ _
  -- it suffices to treat the smaller disk and the critical order
  have hmono : gmcMassMoment P M (Metric.ball z ρ') p ≤ gmcMassMoment P M (Metric.ball z ρ) p := by
    apply lintegral_mono
    intro ω
    exact ENNReal.rpow_le_rpow (measure_mono (Metric.ball_subset_ball (min_le_left _ _))) hp0.le
  suffices hcrit : gmcMassMoment P M (Metric.ball z ρ') pc = ⊤ by
    apply top_unique
    refine le_trans ?_ hmono
    -- `x^pc ≤ 1 + x^p`, so a finite `p`-th moment would make the critical moment finite
    by_contra hlt
    push Not at hlt
    have hpoint : ∀ ω, M ω (Metric.ball z ρ') ^ pc ≤ 1 + M ω (Metric.ball z ρ') ^ p := by
      intro ω
      rcases le_or_gt (M ω (Metric.ball z ρ')) 1 with h1 | h1
      · exact le_trans (ENNReal.rpow_le_one h1 (by linarith)) le_self_add
      · exact le_trans (ENNReal.rpow_le_rpow_of_exponent_le h1.le hp) le_add_self
    have hfin : gmcMassMoment P M (Metric.ball z ρ') pc < ⊤ := by
      refine lt_of_le_of_lt (lintegral_mono hpoint) ?_
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hlt⟩
    rw [hcrit] at hfin
    exact lt_irrefl _ hfin
  -- the reference disk at the origin has infinite critical moment
  have href : gmcMassMoment P M (Metric.ball 0 ρ') pc = ⊤ := by
    /- The critical moment of a small open square in the logarithmic chart is infinite. -/
    have gmc_openSquare_critical_moment_eq_top_of_chart (s : ℝ) (hs : 0 < s) (hs2 : s < 1 / 4) :
        gmcMassMoment P M (gmcOpenSquare s) (4 / γ ^ 2) = ⊤ := by
      have hball : ∀ σ₁ σ₂ : ℝ, Metric.ball ⟨σ₁ * s / 2, σ₂ * s / 2⟩ (s / 2) ⊆
          gmcSubSquare s σ₁ σ₂ := by
        intro σ₁ σ₂ x hx
        rw [mem_gmcSubSquare_iff]
        rw [Metric.mem_ball, dist_eq_norm] at hx
        constructor
        · have := Complex.abs_re_le_norm (x - ⟨σ₁ * s / 2, σ₂ * s / 2⟩)
          simp only [Complex.sub_re] at this
          linarith
        · have := Complex.abs_im_le_norm (x - ⟨σ₁ * s / 2, σ₂ * s / 2⟩)
          simp only [Complex.sub_im] at this
          linarith
      have hpos : ∀ σ₁ σ₂ : ℝ, ∀ᵐ ω ∂P, 0 < M ω (gmcSubSquare s σ₁ σ₂) := by
        intro σ₁ σ₂
        filter_upwards [gmc_ball_mass_pos_ae P X hX γ hγ hγ2 M hM _ (s / 2) (by positivity)]
          with ω hω
        exact lt_of_lt_of_le hω (measure_mono (hball σ₁ σ₂))
      apply gmc_openSquare_critical_moment_eq_top P X hX γ hγ hγ2 M hM s hs hs2
      filter_upwards [hpos 1 1, hpos (-1) 1, hpos (-1) (-1), hpos 1 (-1)] with ω h1 h2 h3 h4
      grind
    have hsq := gmc_openSquare_critical_moment_eq_top_of_chart (ρ' / 2)
      (by positivity) (by linarith)
    apply top_unique
    rw [← hsq]
    apply lintegral_mono
    intro ω
    exact ENNReal.rpow_le_rpow (measure_mono (gmcOpenSquare_subset_ball ρ')) (by linarith)
  by_contra hne
  have hA : gmcMassMoment P M (Metric.ball z ρ') pc < ⊤ := lt_top_iff_ne_top.mpr hne
  -- subcritical orders increasing to `pc`
  set y : ℕ → ℝ := fun n => pc - (pc - 1) / (n + 2) with hydef
  have hy1 : ∀ n, 1 ≤ y n := by
    intro n
    have hpos : 0 < (n : ℝ) + 2 := by positivity
    have : (pc - 1) / (n + 2) ≤ pc - 1 := by
      rw [div_le_iff₀ hpos]
      linarith only [mul_nonneg (sub_nonneg.2 hpc1.le) (by positivity : (0 : ℝ) ≤ n + 1)]
    linarith
  have hylt : ∀ n, y n < pc := by
    intro n
    have : 0 < (pc - 1) / (n + 2) := by
      positivity
    linarith
  have hylim : Tendsto y atTop (𝓝 pc) := by
    have h : Tendsto (fun n : ℕ => (pc - 1) / (n + 2)) atTop (𝓝 0) := by
      exact (tendsto_const_nhds).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    have := (tendsto_const_nhds (x := pc)).sub h
    simpa [hydef] using this
  -- uniform transfer constant on `[1, pc]`
  set R : ℝ := ‖z‖ + ρ' with hRdef
  have hR : 0 ≤ R := by positivity
  set Tstar : ℝ≥0∞ := ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + R))) /
      2 * (pc ^ 2 + pc))) * ENNReal.ofReal ((1 + R) ^ 4) ^ pc with hTstar
  have hTstartop : Tstar ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
  have hbound : ∀ n, gmcMassMoment P M (Metric.ball 0 ρ') (y n) ≤
      Tstar * (1 + gmcMassMoment P M (Metric.ball z ρ') pc) := by
    intro n
    have htr := gmc_ball_moment_transfer P X hX γ hγ hγ2 M hM 0 z ρ' R hρ' hρ'8 hR
      (by simp [hRdef]) le_rfl (y n) (hylt n)
    have hyn0 : 0 ≤ y n := le_trans zero_le_one (hy1 n)
    have hfac : ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + R))) / 2 *
        |y n ^ 2 - y n|)) * ENNReal.ofReal ((1 + R) ^ 4) ^ |y n| ≤ Tstar := by
      have habs1 : |y n ^ 2 - y n| ≤ pc ^ 2 + pc := by
        rw [abs_of_nonneg (by bound)]
        linarith only [pow_le_pow_left₀ hyn0 (hylt n).le 2, hyn0, hpc1]
      have habs2 : |y n| ≤ pc := by rw [abs_of_nonneg hyn0]; exact (hylt n).le
      have hC : 0 ≤ γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + R))) / 2 := by
        have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
        have h1 : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
        positivity
      have hbase : 1 ≤ ENNReal.ofReal ((1 + R) ^ 4) := by
        simpa using ENNReal.ofReal_le_ofReal (one_le_pow₀ (by linarith))
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left habs1 hC))) (ENNReal.rpow_le_rpow_of_exponent_le hbase habs2)
    have hmom : gmcMassMoment P M (Metric.ball z ρ') (y n) ≤
        1 + gmcMassMoment P M (Metric.ball z ρ') pc := by
      have hpoint : ∀ ω, M ω (Metric.ball z ρ') ^ y n ≤ 1 + M ω (Metric.ball z ρ') ^ pc := by
        intro ω
        rcases le_or_gt (M ω (Metric.ball z ρ')) 1 with h1 | h1
        · exact le_trans (ENNReal.rpow_le_one h1 hyn0) le_self_add
        · exact le_trans (ENNReal.rpow_le_rpow_of_exponent_le h1.le (hylt n).le) le_add_self
      refine le_of_le_of_eq (lintegral_mono hpoint) ?_
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
      rfl
    refine le_trans htr ?_
    gcongr
  -- Fatou along the exponents
  have hfatou : gmcMassMoment P M (Metric.ball 0 ρ') pc ≤
      Tstar * (1 + gmcMassMoment P M (Metric.ball z ρ') pc) := by
    have hlim : ∀ ω, Tendsto (M ω (Metric.ball 0 ρ') ^ y ·) atTop
        (𝓝 (M ω (Metric.ball 0 ρ') ^ pc)) := fun ω =>
      ennreal_rpow_tendsto_of_exponent_tendsto _ y pc hylim (by linarith)
        (fun n => lt_of_lt_of_le zero_lt_one (hy1 n))
    have hmeas : ∀ n, AEMeasurable (M · (Metric.ball 0 ρ') ^ y n) P := fun n =>
      (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _
        Metric.isOpen_ball.measurableSet).pow_const _
    calc gmcMassMoment P M (Metric.ball 0 ρ') pc
        = ∫⁻ ω, liminf (fun n => M ω (Metric.ball 0 ρ') ^ y n) atTop ∂P := by
          apply lintegral_congr
          intro ω
          exact ((hlim ω).liminf_eq).symm
      _ ≤ liminf (fun n => ∫⁻ ω, M ω (Metric.ball 0 ρ') ^ y n ∂P) atTop :=
          lintegral_liminf_le' hmeas
    exact liminf_le_of_le (by isBoundedDefault) (fun b hb => by
      obtain ⟨n, hn⟩ := hb.exists
      exact hn.trans (hbound n))
  rw [href] at hfatou
  exact (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hTstartop)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hA⟩)).not_ge hfatou

/-- On each bounded nonempty open set the moment is finite exactly for `p < 4/γ²`, including all
negative `p`; at and above the endpoint it diverges. See [KRV, (condmom)]. -/
theorem equatorGFF_GMC_moment_range
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (O : Set ℂ)
    (hOopen : IsOpen O) (hObounded : Bornology.IsBounded O) (hOne : O.Nonempty)
    (p : ℝ) :
    (gmcMassMoment P M O p < ⊤) ↔ p < 4 / γ ^ 2 := by
  obtain ⟨z, hz⟩ := hOne
  obtain ⟨ρ₀, hρ₀, hballO⟩ := Metric.isOpen_iff.mp hOopen z hz
  constructor
  · intro hfin
    by_contra hge
    push Not at hge
    have hp0 := le_trans (by positivity) hge
    have hle : gmcMassMoment P M (Metric.ball z ρ₀) p ≤ gmcMassMoment P M O p := by
      apply lintegral_mono
      intro ω
      exact ENNReal.rpow_le_rpow (measure_mono hballO) hp0
    rw [gmc_ball_moment_eq_top_of_critical_le P X hX γ hγ hγ2 M hM z ρ₀ hρ₀ p hge] at hle
    grind
  · intro hp
    rcases le_or_gt 0 p with hp0 | hpneg
    · exact gmc_bounded_moment_lt_top P X hX γ hγ hγ2 M hM O hObounded p hp0 hp
    · set ρ : ℝ := min ρ₀ (1 / 8) with hρdef
      refine lt_of_le_of_lt ?_ (gmc_ball_moment_lt_top_any_center P X hX γ hγ hγ2 M hM z ρ (lt_min hρ₀ (by norm_num))
        (min_le_right _ _) p hp)
      apply lintegral_mono
      intro ω
      exact ennreal_rpow_antitone_of_nonpos (measure_mono ((Metric.ball_subset_ball (min_le_left _ _)).trans hballO)) hpneg.le

/-! # Elementary bounds for weighted local masses

A weighted local mass dominates a fixed multiple of the mass of an off-center subdisk, so it
inherits the divergence of unweighted moments at and above `4/γ²`. For nonpositive charges the
weight is bounded on the disk and the unweighted moment range gives finiteness below `4/γ²`. -/

theorem offcenter_ball_subset (z : ℂ) {r : ℝ} (hr : 0 < r) :
    Metric.ball (z + (r / 2 : ℝ)) (r / 4) ⊆ Metric.ball z r := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
  have hc : ‖((r / 2 : ℝ) : ℂ)‖ = r / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  refine lt_of_eq_of_lt (b := ‖(x - (z + ((r / 2 : ℝ) : ℂ))) + ((r / 2 : ℝ) : ℂ)‖) ?_ ?_
  · ring
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  linarith

theorem offcenter_dist_bounds (z : ℂ) {r : ℝ} (hr : 0 < r) {x : ℂ}
    (hx : x ∈ Metric.ball (z + (r / 2 : ℝ)) (r / 4)) :
    r / 4 ≤ ‖x - z‖ ∧ ‖x - z‖ ≤ 3 * r / 4 := by
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hc : ‖((r / 2 : ℝ) : ℂ)‖ = r / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  constructor
  · have h2 : ((r / 2 : ℝ) : ℂ) = (x - z) - (x - (z + ((r / 2 : ℝ) : ℂ))) := by ring
    have h3 := norm_sub_le (x - z) (x - (z + ((r / 2 : ℝ) : ℂ)))
    grind
  · rw [show x - z = (x - (z + ((r / 2 : ℝ) : ℂ))) + ((r / 2 : ℝ) : ℂ) by ring]
    linarith [norm_add_le (x - (z + ((r / 2 : ℝ) : ℂ))) ((r / 2 : ℝ) : ℂ)]

/-- The weight of a weighted local mass is bounded below on the off-center subdisk. -/
theorem weightedGmcBallMass_ge_offcenter (μ : Measure ℂ) (γ α : ℝ) (z : ℂ) {r : ℝ}
    (hr : 0 < r) :
    min (ENNReal.rpow (ENNReal.ofReal (r / 4)) (-γ * α))
        (ENNReal.rpow (ENNReal.ofReal (3 * r / 4)) (-γ * α)) *
        μ (Metric.ball (z + (r / 2 : ℝ)) (r / 4)) ≤
      weightedGmcBallMass γ μ α z r := by
  set B : Set ℂ := Metric.ball (z + (r / 2 : ℝ)) (r / 4) with hB
  unfold weightedGmcBallMass
  refine le_of_eq_of_le (b := ∫⁻ _x in B, min (ENNReal.rpow (ENNReal.ofReal (r / 4)) (-γ * α))
    (ENNReal.rpow (ENNReal.ofReal (3 * r / 4)) (-γ * α)) ∂μ) ?_ ?_
  · simp
  refine le_trans ?_ (lintegral_mono_set (offcenter_ball_subset z hr))
  apply setLIntegral_mono' Metric.isOpen_ball.measurableSet
  intro x hx
  obtain ⟨h1, h2⟩ := offcenter_dist_bounds z hr hx
  rcases le_or_gt 0 (-γ * α) with hs | hs
  · refine (min_le_left _ _).trans ?_
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h1) hs
  · refine (min_le_right _ _).trans ?_
    exact ennreal_rpow_antitone_of_nonpos (ENNReal.ofReal_le_ofReal h2) hs.le

/-! # Finiteness of weighted local moments in the sharp range

Below both the bulk threshold `4/γ²` and the insertion threshold `2(Q-α)/γ`, the weighted local
moment is finite at every center and radius. For small radii the dyadic shell sum is controlled by
the sharp ball upper bound at the center; larger radii add a bounded weight times the mass of a
bounded disk. -/

/-- Integrals of a fixed measurable function over a fixed measurable set against an `IsGMCOf`
version are a.e. measurable. -/
theorem gmc_setLIntegral_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (f : ℂ → ℝ≥0∞) (hf : Measurable f) (s : Set ℂ) (hs : MeasurableSet s) :
    AEMeasurable (fun ω => ∫⁻ x in s, f x ∂M ω) P := by
  obtain ⟨N, hN, _, hMN⟩ := equatorGFF_GMC_measurable_version P X hX γ hγ hγ2 M hM
  have hNint : Measurable (fun ω => ∫⁻ x, s.indicator f x ∂N ω) :=
    (Measure.measurable_lintegral (hf.indicator hs)).comp hN
  refine hNint.aemeasurable.congr ?_
  filter_upwards [hMN] with ω hω
  rw [lintegral_indicator hs, hω]

/-- Weighted local masses of an `IsGMCOf` version are a.e. measurable. -/
theorem gmc_weighted_mass_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α : ℝ) (z : ℂ) (r : ℝ) :
    AEMeasurable (fun ω => weightedGmcBallMass γ (M ω) α z r) P :=
  gmc_setLIntegral_aemeasurable P X hX γ hγ hγ2 M hM
    (fun x => ENNReal.rpow (ENNReal.ofReal ‖x - z‖) (-γ * α))
    ((ENNReal.continuous_rpow_const (y := -γ * α)).measurable.comp
      (ENNReal.measurable_ofReal.comp (measurable_id.sub_const z).norm)) _
    Metric.isOpen_ball.measurableSet

/-- Weighted local moments with a positive charge are finite in the sharp range on disks of
radius at most `1/8`. -/
theorem weightedGmcBallMoment_lt_top_of_pos_charge_small
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α : ℝ) (hα : 0 < α) (z : ℂ) (r : ℝ) (hr : 0 < r) (hr8 : r ≤ 1 / 8) (p : ℝ) (hp : 0 < p)
    (hpRange : p < min (4 / γ ^ 2) (2 / γ * (Q γ - α))) :
    weightedGmcBallMoment P M γ α z r p < ⊤ := by
  let _ : IsProbabilityMeasure P := hX.1
  obtain ⟨C, -, hC⟩ := gmc_ball_moment_sharp_upper_center P X hX γ hγ hγ2 M hM z p
    (lt_min_iff.mp hpRange).1
  exact weightedGmcBallMoment_lt_top_of_ball_upper P M
    (fun s hs => gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM s hs)
    γ α p _ C r z hγ hα hp hr (hr8.trans (by norm_num)) (by
      /- The exponent of the sharp ball bound minus the insertion loss is the weighted exponent. -/
      have sharpBallExponent_sub_insertion :
          2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2 - γ * α * p =
            γ * (Q γ - α) * p - γ ^ 2 * p ^ 2 / 2 := by
        rw [Q]
        field_simp
        ring
      exact sharpBallExponent_sub_insertion ▸ weightedGmcMomentExponent_pos_of_sharp_range hγ hp hpRange)
    (fun ρ hρ hρr => hC ρ hρ (hρr.trans hr8))

/-- Weighted local moments are finite in the sharp range at every center and radius. -/
theorem weightedGmcBallMoment_lt_top_of_sharp_range
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α : ℝ) (z : ℂ) (r : ℝ) (hr : 0 < r) (p : ℝ) (hp : 0 < p)
    (hpRange : p < min (4 / γ ^ 2) (2 / γ * (Q γ - α))) :
    weightedGmcBallMoment P M γ α z r p < ⊤ := by
  let _ : IsProbabilityMeasure P := hX.1
  have hpBulk := (lt_min_iff.mp hpRange).1
  rcases le_or_gt α 0 with hα | hα
  · have hs : 0 ≤ -γ * α := by nlinarith
    set c : ℝ≥0∞ := ENNReal.rpow (ENNReal.ofReal r) (-γ * α) with hc
    have hbound : ∀ ω, weightedGmcBallMass γ (M ω) α z r ≤ c * M ω (Metric.ball z r) := by
      intro ω
      unfold weightedGmcBallMass
      rw [← setLIntegral_const _ _]
      apply setLIntegral_mono' Metric.isOpen_ball.measurableSet
      intro x hx
      rw [Metric.mem_ball, dist_eq_norm] at hx
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx.le) hs
    calc weightedGmcBallMoment P M γ α z r p
        ≤ ∫⁻ ω, (c * M ω (Metric.ball z r)) ^ p ∂P := by
          apply lintegral_mono
          intro ω
          exact ENNReal.rpow_le_rpow (hbound ω) hp.le
      _ = c ^ p * gmcMassMoment P M (Metric.ball z r) p := by
          rw [lintegral_congr (fun ω => ENNReal.mul_rpow_of_nonneg c _
            hp.le), lintegral_const_mul'' _ ((gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _
              Metric.isOpen_ball.measurableSet).pow_const _)]
          rfl
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp.le (ENNReal.rpow_ne_top_of_nonneg hs ENNReal.ofReal_ne_top)) (gmc_bounded_moment_lt_top P X hX γ hγ hγ2 M hM _
      Metric.isBounded_ball p hp.le hpBulk)
  rcases le_or_gt r (1 / 8) with hr8 | hr8
  · exact weightedGmcBallMoment_lt_top_of_pos_charge_small P X hX γ hγ hγ2 M hM α hα z r hr hr8
      p hp hpRange
  set ρ : ℝ := 1 / 8 with hρ
  set c : ℝ≥0∞ := ENNReal.ofReal (ρ ^ (-γ * α)) with hc
  have hW := gmc_weighted_mass_aemeasurable P X hX γ hγ hγ2 M hM α z ρ
  have hB := gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM (Metric.ball z r)
    Metric.isOpen_ball.measurableSet
  set L : ℝ≥0∞ := ENNReal.LpAddConst (ENNReal.ofReal p)⁻¹ with hL
  calc weightedGmcBallMoment P M γ α z r p
      ≤ ∫⁻ ω, L * (weightedGmcBallMass γ (M ω) α z ρ ^ p +
          c ^ p * M ω (Metric.ball z r) ^ p) ∂P := by
        apply lintegral_mono
        intro ω
        refine le_of_le_of_eq (b := L * (weightedGmcBallMass γ (M ω) α z ρ ^ p + (c * M ω (Metric.ball z r)) ^ p)) ?_ ?_
        · exact le_trans (ENNReal.rpow_le_rpow (weightedGmcBallMass_le_inner_add_total _ γ α z r ρ
            (mul_pos hγ hα) (by norm_num)) hp.le) (ENNReal.rpow_add_le_mul_rpow_add_rpow' _ _ hp.le)
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    _ = L * (weightedGmcBallMoment P M γ α z ρ p +
          c ^ p * gmcMassMoment P M (Metric.ball z r) p) := by
        have hsum : AEMeasurable (fun ω => weightedGmcBallMass γ (M ω) α z ρ ^ p +
            c ^ p * M ω (Metric.ball z r) ^ p) P :=
          (hW.pow_const p).add ((hB.pow_const p).const_mul _)
        rw [lintegral_const_mul'' _ hsum, lintegral_add_left' (hW.pow_const p),
          lintegral_const_mul'' _ (hB.pow_const p)]
        rfl
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top _).ne.lt_top (ENNReal.add_lt_top.mpr
        ⟨weightedGmcBallMoment_lt_top_of_pos_charge_small P X hX γ hγ hγ2 M hM α hα z ρ
          (by norm_num) le_rfl p hp hpRange, ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top).lt_top (gmc_bounded_moment_lt_top P X hX γ hγ hγ2 M hM (Metric.ball z r)
          Metric.isBounded_ball p hp.le hpBulk)⟩)

/-! # Location transfer of boundedly weighted small-disk moments for limiting chaos

Cutoff integrals of bounded Borel functions with bounded support converge in `L¹`, so boundedly
weighted cutoff masses of a disk converge in probability. Their moments of every positive
subcritical order are uniformly bounded beyond that order, hence converge. The finite-cutoff
location transfer of weighted masses therefore passes to every `IsGMCOf` limit. -/

/-- Cutoff integrals of a bounded Borel function supported in a closed disk converge in `L¹` to
the integral against any `IsGMCOf` version. -/
theorem regularizedGMC_integral_l1_tendsto
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (f : ℂ → ℝ) (hf : Measurable f) (Lb : ℝ) (hfb : ∀ x, |f x| ≤ Lb) (R : ℝ)
    (hfR : ∀ x ∉ Metric.closedBall 0 R, f x = 0) :
    Tendsto (fun r => ∫⁻ ω, ENNReal.ofReal
      |∫ x, f x ∂regularizedGMC P Xc γ r ω - ∫ x, f x ∂M ω| ∂P) atTop (𝓝 0) := by
  classical
  let I : Set ℝ := {γ}
  let K := Metric.closedBall (0 : ℂ) R
  have hExists : ∀ η ∈ Set.Ioo (0 : ℝ) 2, ∃ N : Ω → Measure ℂ, IsGMCOf P X η N := by
    intro η hη
    obtain ⟨_, N, _, hN⟩ := equatorGFF_circle_average_GMC_exists P X hX η hη.1 hη.2
    exact ⟨N, hN⟩
  let Mfam : ℝ → Ω → Measure ℂ := fun η =>
    if hη : η ∈ Set.Ioo (0 : ℝ) 2 then Classical.choose (hExists η hη) else 0
  have hMfam : ∀ η ∈ Set.Ioo (0 : ℝ) 2, IsGMCOf P X η (Mfam η) := by
    intro η hη
    simp only [Mfam, dite_eq_left hη]
    exact Classical.choose_spec (hExists η hη)
  let S : ℝ → ℝ≥0∞ := fun r => ⨆ η ∈ I, ⨆ (g : ℂ → ℝ) (_ : Measurable g)
      (_ : ∀ x, |g x| ≤ Lb) (_ : ∀ x ∉ K, g x = 0),
      ∫⁻ ω, ENNReal.ofReal
        |∫ x, g x ∂regularizedGMC P Xc η r ω - ∫ x, g x ∂Mfam η ω| ∂P
  have hbound (r : ℝ) :
      ∫⁻ ω, ENNReal.ofReal
        |∫ x, f x ∂regularizedGMC P Xc γ r ω - ∫ x, f x ∂M ω| ∂P ≤ S r := by
    rw [show ∫⁻ ω, ENNReal.ofReal |∫ x, f x ∂regularizedGMC P Xc γ r ω - ∫ x, f x ∂M ω| ∂P =
      ∫⁻ ω, ENNReal.ofReal
        |∫ x, f x ∂regularizedGMC P Xc γ r ω - ∫ x, f x ∂Mfam γ ω| ∂P by
      apply lintegral_congr_ae
      filter_upwards [(equatorGFF_GMC_unique_ae P X hX γ M (Mfam γ) hM (hMfam γ ⟨hγ, hγ2⟩))] with ω hω
      rw [hω]]
    refine le_iSup_of_le γ ?_
    refine le_iSup_of_le (Set.mem_singleton γ) ?_
    refine le_iSup_of_le f ?_
    refine le_iSup_of_le hf ?_
    refine le_iSup_of_le hfb ?_
    exact le_iSup_of_le hfR le_rfl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (equatorGFF_GMC_uniform_L1 P X hX Xc hXc Mfam hMfam I (by simp [I]) (by
    intro η hη
    have hη' : η = γ := by assumption
    simpa [hη'] using ⟨hγ, hγ2⟩) K (isCompact_closedBall _ _) Lb)
    (fun _ => zero_le) hbound

/-- A boundedly weighted disk mass, as a real number, is the integral of the weighted
indicator. -/
theorem weightedSetLIntegral_toReal_eq_integral (μ : Measure ℂ) (z : ℂ) (ρ : ℝ)
    (w : ℂ → ℝ≥0) (hw : Measurable w) :
    (∫⁻ x in Metric.ball z ρ, w (x - z) ∂μ).toReal =
      ∫ x, (Metric.ball z ρ).indicator (fun x => (w (x - z) : ℝ)) x ∂μ := by
  have hB : MeasurableSet (Metric.ball z ρ) := Metric.isOpen_ball.measurableSet
  have hmeas : Measurable fun x => (Metric.ball z ρ).indicator (fun x => (w (x - z) : ℝ)) x :=
    (measurable_coe_nnreal_real.comp (hw.comp (measurable_id.sub_const z))).indicator hB
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => by
      by_cases hx : x ∈ Metric.ball z ρ <;> simp [hx]) hmeas.aestronglyMeasurable,
    ← lintegral_indicator hB]
  congr 1
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ Metric.ball z ρ <;> simp [hx]

/-- Boundedly weighted cutoff masses of a disk converge in probability along the integer
cutoffs. -/
theorem regularizedGMC_weighted_mass_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (z : ℂ) (ρ : ℝ) (w : ℂ → ℝ≥0) (hw : Measurable w) (c : ℝ≥0) (hwc : ∀ y, w y ≤ c) :
    TendstoInMeasure P (fun (n : ℕ) ω => (∫⁻ x in Metric.ball z ρ, (w (x - z) : ℝ≥0∞)
        ∂regularizedGMC P Xc γ n ω).toReal) atTop
      (fun ω => (∫⁻ x in Metric.ball z ρ, (w (x - z) : ℝ≥0∞) ∂M ω).toReal) := by
  have hB : MeasurableSet (Metric.ball z ρ) := Metric.isOpen_ball.measurableSet
  set f : ℂ → ℝ := fun x => (Metric.ball z ρ).indicator (fun x => w (x - z)) x with hfdef
  have hwm :=
    measurable_coe_nnreal_ennreal.comp (hw.comp (measurable_id.sub_const z))
  have hL1 := regularizedGMC_integral_l1_tendsto P X hX γ hγ hγ2 M hM Xc hXc f ((measurable_coe_nnreal_real.comp (hw.comp (measurable_id.sub_const z))).indicator hB) c (by
    intro x
    by_cases hx : x ∈ Metric.ball z ρ
    · simp only [hfdef, Set.indicator_of_mem hx, NNReal.abs_eq]
      exact_mod_cast hwc _
    · simp [hfdef, hx])
    (‖z‖ + ρ) (by
      intro x hx
      have hxB : x ∉ Metric.ball z ρ := fun h => hx (ball_subset_closedBall_norm_add z ρ h)
      simp [hfdef, hxB])
  refine DOZZ.Assembly.tendstoInMeasure_of_tendsto_lintegral_ofReal_abs P _ _ ?_ (ENNReal.measurable_toReal.comp_aemeasurable
    (gmc_setLIntegral_aemeasurable P X hX γ hγ hγ2 M hM _ hwm _ hB)).aestronglyMeasurable ?_
  · intro n
    have hm : Measurable fun ω => ∫⁻ x, (Metric.ball z ρ).indicator
        (fun x => (w (x - z) : ℝ≥0∞)) x ∂regularizedGMC P Xc γ n ω :=
      (Measure.measurable_lintegral (hwm.indicator hB)).comp
        (regularizedGMC_measurable P X hX Xc hXc γ n)
    refine (ENNReal.measurable_toReal.comp hm).aestronglyMeasurable.congr
      (Eventually.of_forall fun ω => ?_)
    simp only [Function.comp_apply, lintegral_indicator hB]
  refine (hL1.comp tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp [Function.comp_apply, weightedSetLIntegral_toReal_eq_integral _ z ρ w hw, hfdef]

/-- Boundedly weighted masses are dominated by the bound times the mass of the disk. -/
theorem weightedSetLIntegral_le_const_mul (μ : Measure ℂ) (z : ℂ) (ρ : ℝ) (w : ℂ → ℝ≥0)
    (c : ℝ≥0) (hwc : ∀ y, w y ≤ c) :
    ∫⁻ x in Metric.ball z ρ, w (x - z) ∂μ ≤ c * μ (Metric.ball z ρ) := by
  rw [← setLIntegral_const _ _]
  exact lintegral_mono fun x => ENNReal.coe_le_coe.mpr (hwc _)

/-- Moments of every positive subcritical order of a boundedly weighted small-disk mass converge
along the integer cutoffs. -/
theorem gmc_weighted_ball_moment_tendsto
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (z : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hρ8 : ρ ≤ 1 / 8) (w : ℂ → ℝ≥0) (hw : Measurable w)
    (c : ℝ≥0) (hwc : ∀ y, w y ≤ c) (p : ℝ) (hp : 0 < p) (hp4 : p < 4 / γ ^ 2) :
    Tendsto (fun n : ℕ => ∫⁻ ω, (∫⁻ x in Metric.ball z ρ, (w (x - z) : ℝ≥0∞)
        ∂regularizedGMC P Xc γ n ω) ^ p ∂P) atTop
      (𝓝 (∫⁻ ω, (∫⁻ x in Metric.ball z ρ, (w (x - z) : ℝ≥0∞) ∂M ω) ^ p ∂P)) := by
  let _ : IsProbabilityMeasure P := hX.1
  have hB : MeasurableSet (Metric.ball z ρ) := Metric.isOpen_ball.measurableSet
  have hwm :=
    measurable_coe_nnreal_ennreal.comp (hw.comp (measurable_id.sub_const z))
  set p' : ℝ := (p + 4 / γ ^ 2) / 2 with hp'
  have hpp' : p < p' := by linarith
  have hp'0 := hp.trans hpp'
  obtain ⟨K, hK, hKb⟩ := regularizedGMC_ball_moment_uniform_any_center P X hX Xc hXc γ hγ hγ2
    z ρ hρ hρ8 p' (by linarith)
  refine lintegral_rpow_tendsto_of_uniform_moment P
    (fun (n : ℕ) ω => ∫⁻ x in Metric.ball z ρ, (w (x - z) : ℝ≥0∞) ∂regularizedGMC P Xc γ n ω)
    (fun ω => ∫⁻ x in Metric.ball z ρ, w (x - z) ∂M ω)
    (fun n => ?_) (gmc_setLIntegral_aemeasurable P X hX γ hγ hγ2 M hM _ hwm _ hB)
    (fun n => ?_) ?_
    (regularizedGMC_weighted_mass_tendstoInMeasure P X hX γ hγ hγ2 M hM Xc hXc z ρ w hw c hwc)
    p p' (Or.inl ⟨hp, hpp'⟩) (c ^ p' * K) (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp'0.le ENNReal.coe_ne_top) hK.ne) (fun n => ?_)
  · refine ((Measure.measurable_lintegral (hwm.indicator hB)).comp
      (regularizedGMC_measurable P X hX Xc hXc γ n)).aemeasurable.congr (Eventually.of_forall fun ω => ?_)
    simp [lintegral_indicator hB]
  · filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ n] with ω hω
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
      (weightedSetLIntegral_le_const_mul _ z ρ w c hwc)
  · refine Eventually.of_forall fun ω => ?_
    have := hM.1 ω
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
      (weightedSetLIntegral_le_const_mul _ z ρ w c hwc)
  · have hmass : AEMeasurable (fun ω => regularizedGMC P Xc γ n ω (Metric.ball z ρ) ^ p') P :=
      (((Measure.measurable_coe hB).comp
        (regularizedGMC_measurable P X hX Xc hXc γ n)).pow_const p').aemeasurable
    refine le_trans (lintegral_mono fun ω => ENNReal.rpow_le_rpow
      (weightedSetLIntegral_le_const_mul _ z ρ w c hwc) hp'0.le) ?_
    rw [lintegral_congr fun ω => ENNReal.mul_rpow_of_nonneg _ _ hp'0.le,
      lintegral_const_mul'' _ hmass]
    exact mul_le_mul' le_rfl (hKb n (Nat.cast_nonneg n))

/-- The location transfer of positive subcritical moments of boundedly weighted small-disk
masses, for `IsGMCOf` limits. -/
theorem gmc_weighted_ball_moment_transfer
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (z z₀ : ℂ) (ρ R : ℝ) (hρ : 0 < ρ) (hρ8 : ρ ≤ 1 / 8) (hR : 0 ≤ R) (hzR : ‖z‖ + ρ ≤ R)
    (hz₀R : ‖z₀‖ + ρ ≤ R) (w : ℂ → ℝ≥0) (hw : Measurable w) (c : ℝ≥0) (hwc : ∀ y, w y ≤ c)
    (p : ℝ) (hp : 0 < p) (hp4 : p < 4 / γ ^ 2) :
    ∫⁻ ω, (∫⁻ x in Metric.ball z ρ, w (x - z) ∂M ω) ^ p ∂P ≤
      ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + R))) / 2 *
          |p ^ 2 - p|)) * ENNReal.ofReal ((1 + R) ^ 4) ^ |p| *
        ∫⁻ ω, (∫⁻ x in Metric.ball z₀ ρ, w (x - z₀) ∂M ω) ^ p ∂P := by
  obtain ⟨Xc, hXc, -⟩ := hM.2
  set T : ℝ≥0∞ := ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + R))) /
      2 * |p ^ 2 - p|)) * ENNReal.ofReal ((1 + R) ^ 4) ^ |p| with hT
  exact le_of_tendsto_of_tendsto' (gmc_weighted_ball_moment_tendsto P X hX γ hγ hγ2 M hM Xc hXc z ρ hρ hρ8 w hw c hwc
    p hp hp4) (ENNReal.Tendsto.const_mul (gmc_weighted_ball_moment_tendsto P X hX γ hγ hγ2 M hM Xc
    hXc z₀ ρ hρ hρ8 w hw c hwc p hp hp4) (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (abs_nonneg p) ENNReal.ofReal_ne_top)))) (fun n =>
    cutoff_translate_moment_le P X hX Xc hXc γ n (Nat.cast_nonneg n) z z₀ ρ R hR hzR hz₀R w hw c
      hwc p)

/-! # Probabilistic pieces of the global extended moment

Limiting chaos has almost surely no atom at any given point, because the moments of order `1/2`
of shrinking disks tend to zero. The power weight at infinity integrated over the exterior of a
disk is the weighted local mass of the inverted measure at the origin, so the inversion law turns
its moments into weighted local moments at the origin. -/

/-- Every `IsGMCOf` version almost surely has no atom at a given point. -/
theorem gmc_singleton_mass_eq_zero_ae
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (z : ℂ) :
    ∀ᵐ ω ∂P, M ω {z} = 0 := by
  have hγsq : γ ^ 2 < 4 := by nlinarith
  have hp4 : (1 / 2) < 4 / γ ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  obtain ⟨C, -, hCb⟩ := gmc_ball_moment_sharp_upper_center P X hX γ hγ hγ2 M hM z _ hp4
  set ξ : ℝ := 2 * (1 / 2) + γ ^ 2 * (1 / 2) / 2 - γ ^ 2 * (1 / 2) ^ 2 / 2 with hξ
  have hξpos : 0 < ξ := by
    rw [hξ]
    nlinarith
  have hle : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 8 →
      ∫⁻ ω, M ω {z} ^ (1 / 2 : ℝ) ∂P ≤ ENNReal.ofReal (C * ρ ^ ξ) := by
    intro ρ hρ hρ8
    refine le_trans ?_ (hCb ρ hρ hρ8)
    apply lintegral_mono
    intro ω
    exact ENNReal.rpow_le_rpow
      (measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hρ))) (by norm_num)
  have hzero : ∫⁻ ω, M ω {z} ^ (1 / 2 : ℝ) ∂P = 0 := by
    refine le_antisymm (ge_of_tendsto (by
      have h1 : Tendsto (C * · ^ ξ) (𝓝[>] 0) (𝓝 (C * 0 ^ ξ)) :=
        (((Real.continuousAt_rpow_const 0 ξ (Or.inr hξpos.le)).tendsto).const_mul C).mono_left
          nhdsWithin_le_nhds
      rw [Real.zero_rpow hξpos.ne', mul_zero] at h1
      simpa using ENNReal.tendsto_ofReal h1) ?_) zero_le
    filter_upwards [Ioo_mem_nhdsGT (show 0 < 1 / 8 by norm_num)] with ρ hρ
    exact hle ρ hρ.1 hρ.2.le
  filter_upwards [((lintegral_eq_zero_iff' ((gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM {z} (measurableSet_singleton z)).pow_const _)).mp hzero)] with ω hω
  rcases ENNReal.rpow_eq_zero_iff.mp hω with h | h
  · exact h.1
  · exact absurd h.2 (by norm_num)

/-- Every positive power of a finite sum is bounded by the sum of the powers times a power of the
cardinality. -/
theorem ennreal_finset_sum_rpow_le_card_rpow_sum_of_pos
    {ι : Type*} (S : Finset ι) (f : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (∑ i ∈ S, f i) ^ p ≤ S.card ^ p * ∑ i ∈ S, f i ^ p := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS, ENNReal.zero_rpow_of_pos hp]
  · exact ennreal_finset_sum_rpow_le_card_rpow_sum S hS f p hp.le

/-- The power weight at infinity, integrated over the exterior of a disk, is bounded by the
weighted local mass of the inverted measure at the origin. -/
theorem exterior_lintegral_le_inversion_weighted (μ : Measure ℂ) (γ αinf : ℝ) {Rr : ℝ}
    (hRr : 0 < Rr) :
    ∫⁻ x in {x : ℂ | Rr < ‖x‖}, ENNReal.rpow (ENNReal.ofReal ‖x‖) (γ * αinf) ∂μ ≤
      weightedGmcBallMass γ (μ.map (fun x => x⁻¹)) αinf 0 (1 / Rr) := by
  have hE : MeasurableSet {x : ℂ | Rr < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  have hB : MeasurableSet (Metric.ball (0 : ℂ) (1 / Rr)) := Metric.isOpen_ball.measurableSet
  set g : ℂ → ℝ≥0∞ := (Metric.ball 0 (1 / Rr)).indicator
    (fun u => ENNReal.rpow (ENNReal.ofReal ‖u - 0‖) (-γ * αinf)) with hg
  have hgm : Measurable g :=
    ((ENNReal.continuous_rpow_const).measurable.comp
      (ENNReal.measurable_ofReal.comp (measurable_id.sub_const 0).norm)).indicator hB
  unfold weightedGmcBallMass
  rw [← lintegral_indicator hB, lintegral_map hgm measurable_inv, ← lintegral_indicator hE]
  apply lintegral_mono
  intro x
  by_cases hx : Rr < ‖x‖
  · have hxpos := hRr.trans hx
    dsimp only
    rw [Set.indicator_of_mem (show x ∈ {x : ℂ | Rr < ‖x‖} from hx), hg,
      Set.indicator_of_mem (by
        simpa using (inv_lt_inv₀ hxpos hRr).mpr hx), sub_zero, norm_inv, ENNReal.ofReal_inv_of_pos hxpos]
    conv_rhs => rhs; ring
    rw [ENNReal.rpow_eq_pow, ENNReal.rpow_eq_pow, ENNReal.rpow_neg, ENNReal.inv_rpow, inv_inv]
  · rw [Set.indicator_of_notMem (show x ∉ {x : ℂ | Rr < ‖x‖} from hx)]
    exact zero_le

/-- Positive moments of the exterior power-weight integral are bounded by the weighted local
moment at the origin with the charge at infinity. -/
theorem gmc_exterior_moment_le_weighted
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (αinf : ℝ) {Rr : ℝ} (hRr : 0 < Rr) (t : ℝ) (ht : 0 ≤ t) :
    ∫⁻ ω, (∫⁻ x in {x : ℂ | Rr < ‖x‖}, ENNReal.rpow (ENNReal.ofReal ‖x‖) (γ * αinf) ∂M ω) ^ t
        ∂P ≤ weightedGmcBallMoment P M γ αinf 0 (1 / Rr) t := by
  set H : Measure ℂ → ℝ≥0∞ := fun μ =>
    ENNReal.rpow (weightedGmcBallMass γ μ αinf 0 (1 / Rr)) t with hH
  have hB : MeasurableSet (Metric.ball (0 : ℂ) (1 / Rr)) := Metric.isOpen_ball.measurableSet
  have hHm : Measurable H := by
    apply (ENNReal.continuous_rpow_const).measurable.comp
    have heq : (weightedGmcBallMass γ · αinf 0 (1 / Rr)) = fun μ =>
        ∫⁻ u, (Metric.ball 0 (1 / Rr)).indicator
          (fun u => ENNReal.rpow (ENNReal.ofReal ‖u - 0‖) (-γ * αinf)) u ∂μ := by
      funext μ
      exact (lintegral_indicator hB _).symm
    exact heq ▸ Measure.measurable_lintegral (((ENNReal.continuous_rpow_const).measurable.comp
      (ENNReal.measurable_ofReal.comp (measurable_id.sub_const 0).norm)).indicator hB)
  refine le_of_le_of_eq ?_ (equatorGFF_GMC_inversion_law P X hX γ hγ hγ2 M hM H hHm)
  apply lintegral_mono
  intro ω
  exact ENNReal.rpow_le_rpow (exterior_lintegral_le_inversion_weighted _ γ αinf hRr) ht

end DOZZ.Proofs
