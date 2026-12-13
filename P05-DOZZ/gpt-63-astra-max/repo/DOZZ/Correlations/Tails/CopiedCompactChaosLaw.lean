/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Lateral.ReflectionJointLaw
public import DOZZ.Brownian.Reflection.LastCut
public import DOZZ.Correlations.Symmetry.ReflectionChaosMeasure
public import DOZZ.Correlations.Tails.GMCRandomExponentialTest
public import DOZZ.ShiftEquations.Mobius.RepinField

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-! Source-space identification of the translated unpinned chaos, by unique cutoff limits. -/

/-- A compact test supported in the open unit disk has a strict radial margin. -/
theorem compact_test_unit_margin (f : BoundedContinuousFunction ℂ ℝ)
    (hfc : HasCompactSupport f)
    (hfU : tsupport f ⊆ Metric.ball 0 1) :
    ∃ ρ : ℝ, ρ < 1 ∧ ∀ x, f x ≠ 0 → ‖x‖ ≤ ρ := by
  by_cases hne : (tsupport f).Nonempty
  · obtain ⟨x, hx, hmax⟩ := hfc.exists_isMaxOn hne continuous_norm.continuousOn
    refine ⟨‖x‖, ?_, fun y hy => hmax (subset_tsupport _ (Function.mem_support.mpr hy))⟩
    simpa using hfU hx
  · refine ⟨0, by norm_num, ?_⟩
    intro x hx
    exact False.elim (hne ⟨x, subset_tsupport _ (Function.mem_support.mpr hx)⟩)

/-- Pin removal identifies the constructed chaos with deterministic tests of the actual GMC.
The two random quantities live on the same source space; independence is not assumed. -/
theorem unpinned_source_test_identity
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (z : ℂ) (hz : 2 ≤ ‖z‖) (γ : ℝ)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (N : Ω → Measure ℂ)
    (hN : IsAdmissibleGMCVersion P (Metric.ball 0 1) (fun x => normPlus x ^ (-4 : ℝ))
      (fun ω ε x => Xc ω (z+x) (Real.log (1/ε)) - Xc ω z 0) γ N)
    (ρ : ℝ) (hρ : ρ < 1) (f g : BoundedContinuousFunction ℂ ℝ)
    (hfc : HasCompactSupport f) (hfU : tsupport f ⊆ Metric.ball 0 1)
    (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ ρ)
    (hg : ∀ w, g w = f (w-z) * Real.exp ((γ ^ 2 + 4) * Real.log (normPlus w))) :
    (fun ω => ∫ x, f x ∂N ω) =ᵐ[P]
      fun ω => Real.exp (-γ * Xc ω z 0) * ∫ w, g w ∂M ω := by
  let : IsProbabilityMeasure P := hX.1
  have hT : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have heps : Tendsto (fun n : ℕ => Real.exp (-n)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hT
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    (heps.eventually (gt_mem_nhds (show 0 < 1-ρ by linarith)))
  let t : ℕ → ℝ := fun n => (L+n : ℕ)
  have ht : Tendsto t atTop atTop := by
    simpa [t, Nat.add_comm, Function.comp_def] using hT.comp (tendsto_add_atTop_nat L)
  have hb n : ρ + Real.exp (-t n) ≤ 1 := by
    have h := hL _ (Nat.le_add_right L n)
    linarith
  let A : ℕ → Ω → ℝ := fun n ω => ∫ w, g w ∂regularizedGMC P Xc γ (t n) ω
  let W : Ω → ℝ := fun ω => Real.exp (-γ * Xc ω z 0)
  have hA n : AEStronglyMeasurable (A n) P :=
    (DOZZ.Assembly.regularizedGMC_integral_measurable P X hX Xc hc γ (t n)
      g g.continuous.measurable).aestronglyMeasurable
  /- A finite measurable random scalar preserves convergence in measure on the source space. -/
  have hScaled :
      TendstoInMeasure P (fun n ω => W ω * A n ω) atTop (fun ω => W ω * (fun ω => ∫ w, g w ∂M ω) ω) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (((hc.1 0).comp (measurable_id.prodMk measurable_const)).const_mul (-γ)).exp.aestronglyMeasurable.mul (hA n))).mpr
    intro ns hns
    obtain ⟨ks, hks, hae⟩ := (((DOZZ.Assembly.isGMCOf_tendstoInMeasure P X hX Xc hc γ M hM g).comp ht).comp hns.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ks, hks, ?_⟩
    filter_upwards [hae] with ω hω
    exact tendsto_const_nhds.mul hω
  have hEq n := ae_of_all P fun ω =>
      (unpinned_cutoff_test_identity P X Xc hX hc z hz γ (t n) ρ (hb n) f g hf hg ω).symm
  exact tendstoInMeasure_ae_unique ((hN.2.2.2 f hfc hfU).comp ht) (hScaled.congr_left hEq)

/-! The source measure obtained by translating and removing the equator pin. -/

/-- The unpinned source measure, carried by the open unit insertion chart. -/
def transferredMeasure (μ : Measure ℂ) (z : ℂ) (γ N : ℝ) : Measure ℂ :=
  ((μ.restrict (Metric.ball z 1)).withDensity (fun w => ENNReal.ofReal
    (Real.exp (-γ * N) * Real.exp ((γ ^ 2 + 4) * Real.log (normPlus w))))).map (fun w => w-z)

/-- The pin-removal density is measurable and bounded on the translated unit chart. -/
theorem transferred_measure_density_bound (z : ℂ) (γ N : ℝ) :
    ∀ w ∈ Metric.ball z 1,
      Real.exp (-γ * N) * Real.exp ((γ ^ 2 + 4) * Real.log (normPlus w)) ≤
        Real.exp (-γ * N) * Real.exp ((γ ^ 2 + 4) * Real.log (normPlus z + 1)) := by
  intro w hw
  have hwz := hw
  simp [Metric.mem_ball, dist_eq_norm] at hwz
  have hn : normPlus w ≤ normPlus z + 1 := by
    unfold normPlus
    apply max_le
    · bound
    · have htri : ‖w‖ ≤ ‖w-z‖ + ‖z‖ := by
        simpa using norm_add_le (w-z) z
      grind
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.log_le_log (by unfold normPlus; positivity) hn

/-- The transferred measure assigns no mass outside the unit chart. -/
theorem transferred_measure_carried (μ : Measure ℂ) (z : ℂ) (γ N : ℝ) :
    transferredMeasure μ z γ N (Metric.ball 0 1)ᶜ = 0 := by
  rw [transferredMeasure, Measure.map_apply (by fun_prop)
    (Metric.isOpen_ball (x := (0 : ℂ)) (ε := (1 : ℝ))).measurableSet.compl]
  conv_lhs => rhs; equals (Metric.ball z 1)ᶜ =>
    ext w
    simp only [mem_preimage, mem_compl_iff, Metric.mem_ball, dist_eq_norm, sub_zero]
  rw [withDensity_apply _ Metric.isOpen_ball.measurableSet.compl,
    Measure.restrict_restrict Metric.isOpen_ball.measurableSet.compl]
  simp

/-- Every compact test integral of the transferred measure has the exact source-GMC formula. -/
theorem transferred_measure_test_integral (μ : Measure ℂ) (z : ℂ) (γ N : ℝ)
    (f g : BoundedContinuousFunction ℂ ℝ)
    (hfU : tsupport f ⊆ Metric.ball 0 1)
    (hg : ∀ w, g w = f (w-z) * Real.exp ((γ ^ 2 + 4) * Real.log (normPlus w))) :
    (∫ x, f x ∂transferredMeasure μ z γ N) =
      Real.exp (-γ * N) * ∫ w, g w ∂μ := by
  rw [transferredMeasure, integral_map (Measurable.aemeasurable (by fun_prop))
    f.continuous.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul (by
      unfold normPlus
      fun_prop)
    (ae_of_all _ fun w => ENNReal.ofReal_lt_top)]
  have heq : (fun w => (ENNReal.ofReal
      (Real.exp (-γ * N) * Real.exp ((γ ^ 2 + 4) * Real.log (normPlus w)))).toReal * f (w-z)) =
      (Real.exp (-γ * N) * g ·) := by
    funext w
    rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)), hg w]
    ring
  simp only [smul_eq_mul, heq, integral_const_mul]
  congr 1
  apply integral_restrict_eq_integral_of_zero_on_compl μ _ Metric.isOpen_ball.measurableSet
  intro w hw
  rw [hg w]
  have hfw := image_eq_zero_of_notMem_tsupport (fun h => hw (by
    simpa [Metric.mem_ball, dist_eq_norm, sub_zero] using hfU h))
  rw [hfw, zero_mul]

/-! Almost-sure measure identification of the translated unpinned chaos. -/

/-- Pin removal identifies the whole random measure on one common probability-one event.
Consequently the identity applies simultaneously to singular and random measurable integrands. -/
theorem unpinned_source_measure_identity
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (z : ℂ) (hz : 2 ≤ ‖z‖) (γ : ℝ)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (N : Ω → Measure ℂ)
    (hN : IsAdmissibleGMCVersion P (Metric.ball 0 1) (fun x => normPlus x ^ (-4 : ℝ))
      (fun ω ε x => Xc ω (z+x) (Real.log (1/ε)) - Xc ω z 0) γ N) :
    ∀ᵐ ω ∂P, N ω = transferredMeasure (M ω) z γ (Xc ω z 0) := by
  let U : Set ℂ := Metric.ball 0 1
  obtain ⟨K, hKcompact, hKU, _, _, hKcofinal, f, hf, hdense⟩ :=
    exists_countable_dense_admissible_tests U Metric.isOpen_ball
  have hEach : ∀ nm : ℕ × ℕ,
      (fun ω => ∫ x, f nm x ∂N ω) =ᵐ[P]
        fun ω => ∫ x, f nm x ∂transferredMeasure (M ω) z γ (Xc ω z 0) := by
    /- Every compact test in the unit chart has a genuine deterministic transferred GMC test. -/
    have unpinned_source_compact_test (f : BoundedContinuousFunction ℂ ℝ)
        (hfc : HasCompactSupport f) (hfU : tsupport f ⊆ Metric.ball 0 1) :
        ∃ g : BoundedContinuousFunction ℂ ℝ, HasCompactSupport g ∧
          (∀ w, g w = f (w-z) * Real.exp ((γ ^ 2 + 4) * Real.log (normPlus w))) ∧
          (fun ω => ∫ x, f x ∂N ω) =ᵐ[P]
            fun ω => Real.exp (-γ * Xc ω z 0) * ∫ w, g w ∂M ω := by
      obtain ⟨ρ, hρ, hf⟩ := compact_test_unit_margin f hfc hfU
      obtain ⟨g, hgc, hg⟩ := transferred_compact_test z γ f hfc
      exact ⟨g, hgc, hg, unpinned_source_test_identity P X Xc hX hc z hz γ M hM N hN
        ρ hρ f g hfc hfU hf hg⟩
    intro nm
    obtain ⟨g, _, hg, he⟩ := unpinned_source_compact_test (f nm) (hf _ _).1 (hf _ _).2.2
    filter_upwards [he] with ω hω
    exact hω.trans (transferred_measure_test_integral _ z γ _
      _ g (hf _ _).2.2 hg).symm
  filter_upwards [ae_all_iff.mpr hEach] with ω hω
  let : IsFiniteMeasure (M ω) := hM.1 ω
  /- Translating and removing the pin preserves finiteness of the source measure. -/
  let : IsFiniteMeasure (transferredMeasure (M ω) z γ (Xc ω z 0)) :=
    by
    let μ := M ω
    let N := Xc ω z 0
    let d : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal
      (Real.exp (-γ * N) * Real.exp ((γ ^ 2 + 4) * Real.log (normPlus w)))
    let C := ENNReal.ofReal
      (Real.exp (-γ * N) * Real.exp ((γ ^ 2 + 4) * Real.log (normPlus z + 1)))
    let := isFiniteMeasure_withDensity (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)) (by
        have h := lintegral_mono_ae (μ := μ.restrict (Metric.ball z 1)) (by
          filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with w hw
          exact ENNReal.ofReal_le_ofReal (transferred_measure_density_bound z γ N w hw))
        simpa only [lintegral_const, Measure.restrict_apply MeasurableSet.univ,
          univ_inter, d, C] using h))
    unfold transferredMeasure
    infer_instance
  exact admissible_countable_tests_determine_chart_measures U Metric.isOpen_ball (N ω)
    (transferredMeasure (M ω) z γ (Xc ω z 0))
    (hN.2.1 ω) (transferred_measure_carried _ z γ _)
    (hN.2.2.1 ω)
    (fun L _ _ => measure_lt_top _ _)
    K hKcompact hKU hKcofinal f
    (fun n m => ⟨(hf n m).1, (hf n m).2.1⟩)
    hdense (fun n m => hω _)

/-! Realizing the translated unpinned field as an equator GFF, and identifying its GMC
on the unit disk with the transported source measure. -/

/-- Translation followed by subtraction of the circle pin at the translated center. -/
def translatedField {Ω : Type*} (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (z : ℂ) : Ω → Distr :=
  repinField X (fun ω => Xc ω z 0) 1 z

theorem translated_field_isEquatorGFF
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (z : ℂ) : IsEquatorGFF P (translatedField X Xc z) := by
  simpa only [translatedField, norm_one, Real.log_one, neg_zero] using
    isEquatorGFF_repinField P X Xc 1 z hX hc one_ne_zero

theorem translated_field_circleAverage
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (z : ℂ) : IsCircleAverage P (translatedField X Xc z)
      (fun ω x r => Xc ω (z+x) r - Xc ω z 0) := by
  have hh := isCircleAverage_repinField P X Xc 1 z hX hc one_ne_zero
  conv at hh => arg 3; equals (fun ω x r => Xc ω (z+x) r - Xc ω z 0) =>
    funext ω x r
    simp only [repinCircle, norm_one, Real.log_one, neg_zero, one_mul, sub_zero, add_comm]
  simpa [translatedField, norm_one, Real.log_one, neg_zero] using hh

/-- Any GMC of the realized translated field has the literal transported source restriction.
This equality is on one event for all measurable integrands, including singular masses. -/
theorem translated_source_gmc_restriction
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (z : ℂ) (hz : 2 ≤ ‖z‖) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (N : Ω → Measure ℂ) (hN : IsGMCOf P (translatedField X Xc z) γ N) :
    ∀ᵐ ω ∂P, (N ω).restrict (Metric.ball 0 1) =
      transferredMeasure (M ω) z γ (Xc ω z 0) := by
  obtain ⟨K, hK, -, hNK⟩ := isGMCOf_restrict_admissible_version P
    _ (translated_field_isEquatorGFF P X Xc hX hc z)
    γ hγ hγ2 N hN _
    (translated_field_circleAverage P X Xc hX hc z)
    (Metric.ball 0 1) Metric.isOpen_ball
  filter_upwards [hNK, unpinned_source_measure_identity P X Xc hX hc z hz γ M hM K hK]
    with ω hω hKω
  exact hω.trans hKω

/-- A genuine translated equator GMC exists on the original probability space and agrees
with the transported source chaos throughout the unit disk. -/
theorem translated_source_gmc_exists
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (z : ℂ) (hz : 2 ≤ ‖z‖) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) :
    ∃ N : Ω → Measure ℂ, IsGMCOf P (translatedField X Xc z) γ N ∧
      ∀ᵐ ω ∂P, (N ω).restrict (Metric.ball 0 1) =
        transferredMeasure (M ω) z γ (Xc ω z 0) := by
  obtain ⟨-, N, -, hN⟩ := equatorGFF_circle_average_GMC_exists P
    _ (translated_field_isEquatorGFF P X Xc hX hc z)
    γ hγ hγ2
  exact ⟨N, hN, translated_source_gmc_restriction P X Xc hX hc z hz γ hγ hγ2 M hM N hN⟩

/-! The translated source projection uses the literal off-center radial Brownian motion. -/

theorem translated_circle_jointMeasurable
    {Ω : Type*} [MeasurableSpace Ω] (Xc : Ω → ℂ → ℝ → ℝ)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2)) (z : ℂ) :
    Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 (z+p.2.1) p.2.2 - Xc p.1 z 0) :=
  (hm.comp (measurable_fst.prodMk
    ((measurable_const.add measurable_snd.fst).prodMk measurable_snd.snd))).sub
      (hm.comp (measurable_fst.prodMk (measurable_const (a := (z,0)))))

theorem translated_circle_continuous
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2)) (z : ℂ) :
    ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω (z+p.1) p.2 - Xc ω z 0) := by
  filter_upwards [hcont] with ω hω
  fun_prop

/-- The literal off-center radial path and the projected translated chaos form a genuine
source projection. In particular the complete radial path is independent of the lateral chaos. -/
theorem translated_radial_sourceProjection
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (z : ℂ) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (N : Ω → Measure ℂ) (hN : IsGMCOf P (translatedField X Xc z) γ N) :
    let Uc := fun ω x r => Xc ω (z+x) r - Xc ω z 0
    IsSourceLateralProjection P (translatedField X Xc z) γ N
      (fun ω => lateralProjectedGMC γ (originRadialPath Uc ω) (N ω)) ∧
      (∀ᵐ ω ∂P, ∀ s : ℝ, originRadialPath Uc ω s = Xc ω z s - Xc ω z 0) := by
  let Uc := fun ω x r => Xc ω (z+x) r - Xc ω z 0
  have hU := translated_field_isEquatorGFF P X Xc hX hc z
  have hcU := translated_field_circleAverage P X Xc hX hc z
  have hcontU := translated_circle_continuous P Xc hcont z
  let A := originRadialPath Uc
  have hA := originRadialPath_aemeasurable P _ Uc hcU hcontU
  have hB := originRadialPath_isBrownian P _ Uc hU hcU hcontU
  constructor
  · refine ⟨hU, hN, A, ⟨Uc, hcU, ?_⟩, hA,
      originRadialPath_zero_ae P _ Uc hcU hcontU, hB.1, hB.2,
      originRadialPath_halves_indep P _ Uc hU hcU hcontU, lateralProjectedGMC_aemeasurable P γ A hA N
        (equatorGFF_GMC_aemeasurable P _ hU γ hγ hγ2 N hN) hN.1, lateralProjectedGMC_indep P _ Uc hU hcU (translated_circle_jointMeasurable Xc hm z) hcontU γ hγ hγ2 N hN,
      ae_of_all P (fun _ => rfl)⟩
    intro s
    exact (originRadialPath_eval_ae hcontU).mono (fun ω hω => hω s)
  · filter_upwards [originRadialPath_eval_ae (Xc := Uc) hcontU] with ω hω s
    simpa [Uc, add_zero] using hω s

/-! The complete lateral GMC carrier for the actual translated source projection. -/

/-- The translated projection has stationarity, reflection, intensity and a genuine source
witness, with the literal off-center radial circle process. -/
theorem translated_lateral_isLateralGMCOf
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (z : ℂ) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (N : Ω → Measure ℂ) (hN : IsGMCOf P (translatedField X Xc z) γ N) :
    IsLateralGMCOf P γ (fun ω => lateralProjectedGMC γ
      (originRadialPath (fun ω x r => Xc ω (z+x) r - Xc ω z 0) ω) (N ω)) := by
  let Uc := fun ω x r => Xc ω (z+x) r - Xc ω z 0
  let A := originRadialPath Uc
  have hU := translated_field_isEquatorGFF P X Xc hX hc z
  have hcU := translated_field_circleAverage P X Xc hX hc z
  have hmU := translated_circle_jointMeasurable Xc hm z
  have hcontU := translated_circle_continuous P Xc hcont z
  refine ⟨hγ, hγ2, hX.1, lateralProjectedGMC_aemeasurable P γ A (originRadialPath_aemeasurable P _ Uc hcU hcontU) N
    (equatorGFF_GMC_aemeasurable P _ hU γ hγ hγ2 N hN) hN.1, ae_lateralProjectedGMC_interval_ne_top P γ A N hN.1,
    ?_, ?_, ?_, ⟨translatedField X Xc z, N, (translated_radial_sourceProjection P X Xc hX hc hm hcont
      z γ hγ hγ2 N hN).1⟩⟩
  · exact lateralProjectedGMC_translation_law P _ Uc hU hcU hmU hcontU
      γ hγ hγ2 N hN
  · exact lateralProjectedGMC_reflection_law P _ Uc hU hcU hcontU γ hγ hγ2 N hN
  · exact fun a b _hab => lateralProjectedGMC_interval_intensity P _ Uc hU hcU hmU hcontU
      γ hγ hγ2 N hN a b

/-! The exact positive-time polar integral for the canonical translated equator chaos. -/

theorem origin_polar_measure_eq (γ : ℝ) (A : TwoSidedPath) (M : Measure ℂ) :
    translatedPolarMeasure γ 0 A M (fun _ => 1) 0 = lateralProjectedGMC γ A M := by
  unfold translatedPolarMeasure lateralProjectedGMC
  conv_lhs => rhs; rhs; equals (fun x : ℂ => ENNReal.ofReal (if ‖x‖ = 0 then 0 else
    Real.exp (-γ * A (-Real.log ‖x‖) + γ * Q γ * |Real.log ‖x‖|))) =>
    funext x
    by_cases hx : x = 0
    · subst x
      simp
    · simp only [translatedLogRadius, sub_zero, zero_add, abs_neg,
        ENNReal.ofReal_one, one_mul, ite_eq_right hx,
        ite_eq_right (norm_ne_zero_iff.mpr hx)]
  congr 1
  funext x
  simp [translatedLogRadius, sub_zero]

/-- Removing the radial Wick factor identifies the canonical singular mass with its inward
drifted Brownian exponential integral, without changing the insertion at the origin. -/
theorem origin_singular_mass_polar
    (γ α : ℝ) (A : TwoSidedPath) (M : Measure ℂ) (hM0 : M {0} = 0) :
    localSingularMass (fun _ => M) (fun _ => 1) 0 γ α () =
      ∫⁻ t, (if 0 < t then ENNReal.ofReal
        (Real.exp (γ * (A t - (Q γ - α) * t))) else 0)
          ∂lateralProjectedGMC γ A M := by
  rw [localSingularMass_translatedPolar γ α 0 A M _
    measurable_const 0 hM0, origin_polar_measure_eq]
  simp

/-- The positive-time polar identity applies almost surely to the actual translated source
GMC, since its deterministic insertion center has zero mass. -/
theorem translated_canonical_singular_mass_polar
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (z : ℂ) (γ α : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (N : Ω → Measure ℂ) (hN : IsGMCOf P (translatedField X Xc z) γ N)
    (A : Ω → TwoSidedPath) :
    ∀ᵐ ω ∂P, localSingularMass N (fun _ => 1) 0 γ α ω =
      ∫⁻ t, (if 0 < t then ENNReal.ofReal
        (Real.exp (γ * (A ω t - (Q γ - α) * t))) else 0)
          ∂lateralProjectedGMC γ (A ω) (N ω) := by
  filter_upwards [gmc_atomless_at_root_of_isGMCOf P (translatedField X Xc z)
    (translated_field_isEquatorGFF P X Xc hX hc z) γ hγ hγ2 N hN 0] with ω hω
  exact origin_singular_mass_polar γ α _ _ hω

/-! Equality in law of actual cutoff GMC tests after the pin copy. -/

/-- The deterministic test correction cancels the pin-dependent Wick correction. -/
theorem copied_wick_weight_factor
    (g γ v L r N Nbar U c : ℝ) :
    (g * Real.exp (γ^2 * (L-v))) * Real.exp
      (γ*(Nbar+U+c*(Nbar-N))-γ^2/2*(r+2*L)) =
      Real.exp (γ*Nbar-γ^2*v) * (g * Real.exp (γ*c*(Nbar-N))) *
        Real.exp (γ*U-γ^2/2*r) := by
  rw [mul_assoc, ← Real.exp_add, mul_comm (Real.exp (γ*Nbar-γ^2*v)), mul_assoc, mul_assoc,
    ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring_nf

/-- For every nonnegative compact test in the strict local chart, actual source cutoff
GMC tests have the copied scalar-times-random-weight cutoff law. -/
theorem copied_test_cutoff_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (z : ℂ) (hz : 2 ≤ ‖z‖) (γ r ρ : ℝ) (hρ : 0 ≤ ρ)
    (hr : ρ + Real.exp (-r) ≤ 1)
    (g G : BoundedContinuousFunction ℂ ℝ) (hg0 : ∀ x, 0 ≤ g x)
    (hgs : ∀ x, g x ≠ 0 → ‖x‖ ≤ ρ)
    (hG : ∀ y, G y = g (y-z) * Real.exp ((γ^2+4)*Real.log (normPlus y))) :
    P.map (fun ω => Real.exp (-γ^2*Real.log ‖z‖) * ∫ y, G y ∂regularizedGMC P Xc γ r ω) =
      (P.prod P).map (fun q => Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖) *
        ∫ x, g x * Real.exp (γ*localPinCoefficient z x*(Xc q.2 z 0-Xc q.1 z 0))
          ∂regularizedGMC P (fun ω x t => Xc ω (z+x) t-Xc ω z 0) γ r q.1) := by
  let w := exponentialParameterTest g (boundedPinCoefficient z)
    (γ^2*(2*Real.log ‖z‖))
  have hw (x : ℂ) : w x = g x * Real.exp (γ^2*(Real.log (normPlus (z+x))-Real.log ‖z‖)) := by
    by_cases hx : g x = 0
    · change g x * Real.exp _ = _
      simp [hx, zero_mul]
    · have hn : ‖x‖ ≤ 1 := by linarith [hgs x hx, Real.exp_pos (-r)]
      have hh := norm_sub_norm_le z (z+x)
      simp only [sub_add_cancel_left, norm_neg] at hh
      have hnorm : 1 ≤ ‖z+x‖ := by linarith
      change g x * Real.exp (boundedPinCoefficient z x * _) = _
      rw [bounded_pin_coefficient_eq z x hz hn,
        show normPlus (z+x) = ‖z+x‖ by exact max_eq_right hnorm]
      congr 2
      unfold localPinCoefficient
      have hl : Real.log ‖z‖ ≠ 0 := ne_of_gt (by
        bound)
      field_simp
  have hw0 (x : ℂ) : 0 ≤ w x := mul_nonneg (hg0 x) (Real.exp_nonneg _)
  have hws (x : ℂ) (hx : w x ≠ 0) : ‖x‖ ≤ ρ := by
    apply hgs x
    intro hzero
    exact hx (by grind)
  have hlocal (x : ℂ) (hx : g x ≠ 0) : ‖x‖ + Real.exp (-r) ≤ 1 := by linarith [hgs x hx]
  have hnorm (x : ℂ) (hx : g x ≠ 0) : normPlus (z+x) = ‖z+x‖ := by
    have hn : ‖x‖ ≤ 1 := by linarith [hgs x hx, Real.exp_pos (-r)]
    have hh := norm_sub_norm_le z (z+x)
    simp only [sub_add_cancel_left, norm_neg] at hh
    exact max_eq_right (by linarith)
  have hsrc (ω : Ω) : Real.exp (-γ^2*Real.log ‖z‖) * ∫ y, G y ∂regularizedGMC P Xc γ r ω =
      ∫ x, w x * Real.exp (γ*Xc ω (z+x) r-γ^2/2*(r+2*Real.log ‖z+x‖)) ∂volume := by
    rw [regularized_integral_volume P X Xc hX hc γ r ω G, ← integral_const_mul,
      ← integral_add_left_eq_self (μ := volume) _ z]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      simp only [hG (z+x), add_sub_cancel_left, hw]
      by_cases hx : g x = 0
      · simp [hx, zero_mul, mul_zero]
      · obtain ⟨hO, _⟩ := local_circle_second_moments P X Xc hX hc z hz ⟨(x,r), hlocal x hx⟩
        rw [hO, Real.rpow_def_of_pos (by unfold normPlus; positivity), hnorm x hx]
        simp_rw [mul_assoc]
        rw [mul_left_comm (Real.exp (-γ^2*Real.log ‖z‖)) (g x)]
        simp_rw [← Real.exp_add]
        congr 1
        ring_nf
  have htar (q : Ω × Ω) : Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖) *
      (∫ x, g x * Real.exp (γ*localPinCoefficient z x*(Xc q.2 z 0-Xc q.1 z 0))
        ∂regularizedGMC P (fun ω x t => Xc ω (z+x) t-Xc ω z 0) γ r q.1) =
      ∫ x, w x * Real.exp
        (γ*(Xc q.2 z 0+(Xc q.1 (z+x) r-Xc q.1 z 0)+
          localPinCoefficient z x*(Xc q.2 z 0-Xc q.1 z 0))-γ^2/2*(r+2*Real.log ‖z+x‖))
            ∂volume := by
    rw [regularized_integral_volume P _ _ (translated_field_isEquatorGFF P X Xc hX hc z) (translated_field_circleAverage P X Xc hX hc z) γ r _, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      simp only [hw]
      by_cases hx : g x = 0
      · simp [hx, zero_mul, mul_zero]
      · obtain ⟨_, hU⟩ := local_circle_second_moments P X Xc hX hc z hz ⟨(x,r), hlocal x hx⟩
        dsimp [Prod.snd] at hU
        rw [hU, hnorm x hx, show normPlus x = 1 by
          exact max_eq_left (by linarith [hgs x hx, Real.exp_pos (-r)])]
        simp only [Real.one_rpow, mul_one]
        simpa only [mul_assoc] using (copied_wick_weight_factor _ γ _
          _ r _ _
            _ _).symm
  simpa [← hsrc, ← htar] using copied_cutoff_volume_law P X Xc hX hc hm z hz γ r ρ hρ hr w hw0 hws

/-! Literal prefactored copied-mass comparisons with their total remainder. -/

theorem prefactored_copied_localization_comparison
    (μ : Measure ℂ) (z : ℂ) (hz : 0 < ‖z‖) (γ α n nb δ ρ : ℝ) (hδρ : δ ≤ ρ) (hρ1 : ρ ≤ 1)
    (F : ℂ → ℝ) (hFm : Measurable F) (hF : ∀ x, 0 ≤ F x)
    (χ : ℂ → ℝ) (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχzero : ∀ x ∉ Metric.ball 0 ρ, χ x = 0)
    (hχone : ∀ x ∈ Metric.ball 0 δ, χ x = 1) :
    let S := ENNReal.ofReal (Real.exp (γ*nb-γ^2*Real.log ‖z‖))
    let V := ENNReal.ofReal (F z*‖z‖^(-4 : ℝ)*Real.exp (γ*nb-γ^2*Real.log ‖z‖))
    let L := S*(∫⁻ x, ENNReal.ofReal (χ x*copiedMultiplier z γ n nb F x)*
      ENNReal.ofReal ‖x‖^(-γ*α) ∂μ)
    let B := V*(∫⁻ x in Metric.ball 0 1, ENNReal.ofReal ‖x‖^(-γ*α) ∂μ)
    let E := S*(∫⁻ x in Metric.ball 0 ρ, ENNReal.ofReal
      |copiedMultiplier z γ n nb F x-F z*Real.exp (-4*Real.log ‖z‖)| *
        ENNReal.ofReal ‖x‖^(-γ*α) ∂μ)+
      V*(∫⁻ x in Metric.ball 0 1 \ Metric.ball 0 δ,
        ENNReal.ofReal ‖x‖^(-γ*α) ∂μ)
    L ≤ B+E ∧ B ≤ L+E := by
  dsimp only
  have h := actual_copied_localization_comparison μ z γ α n nb δ ρ hδρ hρ1 F hFm hF
    χ hχ hχzero hχone
  let S := ENNReal.ofReal (Real.exp (γ*nb-γ^2*Real.log ‖z‖))
  let c := ENNReal.ofReal (F z*Real.exp (-4*Real.log ‖z‖))
  let I := ∫⁻ x in Metric.ball 0 1, ENNReal.ofReal ‖x‖^(-γ*α) ∂μ
  have h₁ := mul_le_mul' (le_refl S) h.1
  have h₂ := mul_le_mul' (le_refl S) h.2
  rw [mul_add,← mul_assoc S c I,actual_prefactor_product z hz (F z) γ nb] at h₁
  rw [mul_add,mul_add,← mul_assoc S c I,← mul_assoc S c (∫⁻ x in Metric.ball 0 1 \ Metric.ball 0 δ,
    ENNReal.ofReal ‖x‖^(-γ*α) ∂μ),
    actual_prefactor_product z hz (F z) γ nb] at h₂
  constructor
  · exact h₁.trans (add_le_add le_rfl le_self_add)
  · simpa only [add_assoc] using h₂

/-! The last-cut ordering required by the lower Williams tail estimate. -/

/-- Last-exit ordering implies ordering of the retained reflection masses. -/
theorem reflection_cut_mass_le_of_last_exit_le
    {Ω : Type*} (γ c d : ℝ) (B : Ω → BrownianPath × BrownianPath)
    (Z : Ω → Measure ℝ) (ω : Ω)
    (hcd : negativeLastExitTime (B ω).2 c ≤ negativeLastExitTime (B ω).2 d) :
    twoSidedReflectionCutMass γ c B Z ω ≤ twoSidedReflectionCutMass γ d B Z ω := by
  apply lintegral_mono
  intro s
  beta_reduce
  split_ifs with hc hd
  · exact le_rfl
  · linarith
  · exact zero_le
  · exact le_rfl

/-! Last-cut ordering when the cut level is the independent Williams maximum. -/

theorem williams_maximum_pos_ae (ν : ℝ) :
    ∀ᵐ m ∂brownianMaximumReferenceLaw ν, 0 < m := by
  simp [ae_iff, not_lt]
  erw [brownianMaximumReferenceLaw, withDensity_apply _ measurableSet_Iic]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem measurableSet_Iic] with m hm
  change ENNReal.ofReal (if 0 < m then 2*ν*Real.exp (-2*ν*m) else 0) = 0
  rw [ite_eq_right (not_lt.mpr hm), ENNReal.ofReal_zero]

/-- Fixed-level ordering passes through Fubini to the random maximum. This avoids
requiring a common probability-one event for an uncountable family of cut levels. -/
theorem williams_last_exit_mono_prod_ae (ν c : ℝ) (hν : 0 < ν)
    (P : Measure BrownianPath) (hP : IsNegativeConditionedBrownianLaw ν P) :
    ∀ᵐ q ∂(brownianMaximumReferenceLaw ν).prod P,
      c ≤ q.1 → negativeLastExitTime q.2 c ≤ negativeLastExitTime q.2 q.1 := by
  let : IsProbabilityMeasure (brownianMaximumReferenceLaw ν) :=
    isProbabilityMeasure_brownianMaximumReferenceLaw hν
  let : IsProbabilityMeasure P := hP.2.1
  apply (Measure.ae_prod_iff_ae_ae (by
    apply MeasurableSet.imp (measurableSet_le measurable_const measurable_fst)
    exact measurableSet_le (measurable_negativeLastExitTime_joint.comp
      (measurable_const.prodMk measurable_snd)) measurable_negativeLastExitTime_joint)).mpr
  filter_upwards [williams_maximum_pos_ae ν] with m hm
  by_cases hc : c ≤ m
  · have conditioned_last_exit_mono_ae : ∀ᵐ p ∂P, negativeLastExitTime p c ≤ negativeLastExitTime p m := by
      have hlaw := negativeConditioned_postLastExit_law ν m hν hm P hP
      have hclosed : IsClosed {p : BrownianPath | ∀ t : ℝ≥0, p t ≤ 0} := by
        simp only [ofPred_forall]
        apply isClosed_iInter
        intro t
        exact isClosed_le (by fun_prop) continuous_const
      have hp := ae_negativeConditionedPath_nonpos_all_times hP
      rw [← hlaw.2] at hp
      filter_upwards [((ae_map_iff hlaw.1 hclosed.measurableSet).mp hp)] with p hp
      /- A path that stays below `-d` after its last exit cannot subsequently hit a higher level. -/
      rcases lt_or_eq_of_le hc with hlt | heq
      · have hhit (u : ℝ≥0) (hu : p u = -c) : u ≤ negativeLastExitTime p m := by
          by_contra hnot
          have h := hp (u-negativeLastExitTime p m)
          change _+m ≤ 0 at h
          rw [add_tsub_cancel_of_le (lt_of_not_ge hnot).le, hu] at h
          linarith
        apply (negativeLastExitTime_le_iff_no_future_visit p c _
          ⟨negativeLastExitTime p m, hhit⟩).mpr
        grind
      · rw [heq]
    exact (conditioned_last_exit_mono_ae).mono
      (fun _ h => fun _ => h)
  · exact ae_of_all _ fun _ h => False.elim (hc h)

/-! Random-maximum last-cut ordering on an actual conditioned source process. -/

theorem source_last_exit_mono_prod_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν c : ℝ) (hν : 0 < ν) (D : Ω → BrownianPath)
    (hD : IsNegativeConditionedBrownianProcess P D ν) :
    ∀ᵐ q : ℝ × Ω ∂(brownianMaximumReferenceLaw ν).prod P,
      c ≤ q.1 → negativeLastExitTime (D q.2) c ≤ negativeLastExitTime (D q.2) q.1 := by
  let μ := brownianMaximumReferenceLaw ν
  let : IsProbabilityMeasure μ := isProbabilityMeasure_brownianMaximumReferenceLaw hν
  have hDL : HasLaw D (P.map D) P := ⟨hD.1,rfl⟩
  have hl := (indepFun_iff_hasLaw_prodMk_prod measurePreserving_fst.hasLaw (hDL.comp (measurePreserving_snd (μ := μ) (ν := P)).hasLaw)).mp
    (indepFun_prod₀ measurable_id.aemeasurable hD.1)
  have hp := williams_last_exit_mono_prod_ae ν c hν _ hD.2
  rw [← hl.map_eq] at hp
  exact ae_of_ae_map hl.aemeasurable hp

/-! Actual independent pin moments control the canonical annular remainder uniformly. -/

theorem prefactored_annular_remainder_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (z : ℂ) (f α ρ : ℝ)
    (N : Ω → Measure ℂ) (hN : IsGMCOf P (translatedField X Xc z) γ N) :
    AEMeasurable (fun q =>
      ENNReal.ofReal (f*‖z‖^(-4 : ℝ)*Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖))*
        ∫⁻ x in Metric.ball 0 1 \ Metric.ball 0 ρ,
          (ENNReal.ofReal ‖x‖)^(-γ*α) ∂N q.1) (P.prod P) := by
  let : IsProbabilityMeasure P := hX.1
  have hY := translated_field_isEquatorGFF P X Xc hX hc z
  have hk : Measurable (fun x : ℂ => ENNReal.ofReal ‖x‖^(-γ*α)) := by fun_prop
  have hd : MeasurableSet (Metric.ball (0 : ℂ) 1 \ Metric.ball 0 ρ) :=
    Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
  have hm := (Measure.measurable_lintegral (hk.indicator hd)).comp_aemeasurable
    (equatorGFF_GMC_aemeasurable P _ hY γ hγ hγ2 N hN)
  have hmass : AEMeasurable (fun ω => ∫⁻ x in Metric.ball 0 1 \ Metric.ball 0 ρ,
      (ENNReal.ofReal ‖x‖)^(-γ*α) ∂N ω) P := by
    measurability
  have hpin := (hc.1 0).comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : Ω => z)))
  exact (((((hpin.comp (measurable_snd : Measurable (Prod.snd : Ω × Ω → Ω))).const_mul γ).sub_const (γ^2*Real.log ‖z‖)).exp).const_mul
    (f*‖z‖^(-4 : ℝ))).ennreal_ofReal.aemeasurable.mul (hmass.comp_quasiMeasurePreserving
    (measurePreserving_fst (μ := P) (ν := P)).quasiMeasurePreserving)

theorem prefactored_annular_remainder_moment_uniform
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (K : Set ℂ) (hK : IsCompact K) (hz : ∀ z ∈ K, 2 ≤ ‖z‖)
    (ρ A b R : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hb : 0 ≤ b)
    (hR : 0 < R) (hRbulk : R < 4/γ^2) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ z ∈ K, ∀ f : ℝ, 0 ≤ f → f ≤ b →
      ∀ N : Ω → Measure ℂ, IsGMCOf P (translatedField X Xc z) γ N →
      ∀ α r : ℝ, 0 ≤ α → α ≤ A → 0 < r → r ≤ R →
      (∫⁻ q : Ω × Ω,
        (ENNReal.ofReal (f*‖z‖^(-4 : ℝ)*Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖))*
          ∫⁻ x in Metric.ball 0 1 \ Metric.ball 0 ρ,
            (ENNReal.ofReal ‖x‖)^(-γ*α) ∂N q.1)^r ∂P.prod P) ≤ C := by
  let : IsProbabilityMeasure P := hX.1
  obtain ⟨D,hD,hMass⟩ := annular_remainder_moment_uniform_models
    P X hX γ hγ hγ2 M hM {0} isCompact_singleton ρ A 1 R hρ hρ1 zero_le_one hR hRbulk
  obtain ⟨L,hL,hPin⟩ := actual_prefactor_moment_uniform
    P X Xc hX hc K hK hz γ b R hb hR
  refine ⟨D*L,ENNReal.mul_lt_top hD hL,?_⟩
  intro z hzk f hf hfb N hN α r hα hαA hr hrR
  let S : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal
    (f*‖z‖^(-4 : ℝ)*Real.exp (γ*Xc ω z 0-γ^2*Real.log ‖z‖))
  let mass : Ω → ℝ≥0∞ := fun ω => ∫⁻ x in Metric.ball 0 1 \ Metric.ball 0 ρ,
    (ENNReal.ofReal ‖x‖)^(-γ*α) ∂N ω
  have hY := translated_field_isEquatorGFF P X Xc hX hc z
  have hpin := (hc.1 0).comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : Ω => z)))
  have hS : Measurable S := ((((hpin.const_mul γ).sub_const _).exp).const_mul _).ennreal_ofReal
  have hk : Measurable (fun x : ℂ => ENNReal.ofReal ‖x‖^(-γ*α)) := by fun_prop
  have hd : MeasurableSet (Metric.ball (0 : ℂ) 1 \ Metric.ball 0 ρ) :=
    Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
  have hmass : AEMeasurable mass P := by
    simpa only [mass,lintegral_indicator hd,Function.comp_def] using (Measure.measurable_lintegral (hk.indicator hd)).comp_aemeasurable
      (equatorGFF_GMC_aemeasurable P _ hY γ hγ hγ2 N hN)
  have hm : (∫⁻ ω, mass ω^r ∂P) ≤ D := by
    simpa only [mass,sub_zero,ENNReal.ofReal_one,one_mul] using hMass P _ N hY hN 0 (mem_singleton 0) α r hα hαA hr hrR
      _ measurable_const (fun _ => ⟨zero_le_one,le_rfl⟩)
  change (∫⁻ q : Ω × Ω, (S q.2*mass q.1)^r ∂P.prod P) ≤ _
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le,mul_comm (S _^r)]
  rw [lintegral_prod_mul (hmass.pow_const r) (hS.aemeasurable.pow_const r)]
  bound

/-! The literal copied local pin weight in the actual translated GMC cutoff limit. -/

/-- Specialization to the actual translated and re-pinned source GMC, with its literal
circle averages `Xc(z+x,r)-Xc(z,0)`. -/
theorem translated_copied_pin_weight_test_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (z : ℂ) (hz : 2 ≤ ‖z‖)
    (N : Ω → Measure ℂ) (hN : IsGMCOf P (translatedField X Xc z) γ N)
    (f : BoundedContinuousFunction ℂ ℝ) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ Metric.closedBall 0 1) :
    TendstoInMeasure (P.prod P)
      (fun (n : ℕ) q => ∫ x, f x * Real.exp (γ * localPinCoefficient z x *
        (Xc q.2 z 0-Xc q.1 z 0)) ∂regularizedGMC P
          (fun ω x r => Xc ω (z+x) r-Xc ω z 0) γ n q.1)
      atTop (fun q => ∫ x, f x * Real.exp (γ * localPinCoefficient z x *
        (Xc q.2 z 0-Xc q.1 z 0)) ∂N q.1) :=
  by
  /- The compact-test cutoff limit retains the literal local regression coefficient. -/
  let cγ := γ • boundedPinCoefficient z
  have hfun (t : ℝ) (x : ℂ) : f x * Real.exp (cγ x*t) =
      f x * Real.exp (γ * localPinCoefficient z x * t) := by
    by_cases hx : f x = 0
    · simp [hx, zero_mul]
    · change f x * Real.exp ((γ * boundedPinCoefficient z x)*t) = _
      rw [bounded_pin_coefficient_eq z x hz (by
        simpa using hfs (subset_tsupport _ (Function.mem_support.mpr hx)))]
  simpa [hfun] using actual_copied_pin_test_limit P X Xc hX hc (translatedField X Xc z) (fun ω x r => Xc ω (z+x) r-Xc ω z 0) (translated_field_isEquatorGFF P X Xc hX hc z) (translated_field_circleAverage P X Xc hX hc z) γ hγ hγ2 N hN
    z hz f cγ hfc

/-! Equality in law of actual compact chaos masses after the pin copy. -/

/-- The copied Gaussian pin and the correlated spatial multiplier survive the actual GMC
limit. This is equality in law of compact chaos tests on the given source and product spaces. -/
theorem copied_compact_chaos_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (z : ℂ) (hz : 2 ≤ ‖z‖) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (N : Ω → Measure ℂ) (hN : IsGMCOf P (translatedField X Xc z) γ N)
    (g : BoundedContinuousFunction ℂ ℝ) (hgc : HasCompactSupport g)
    (hg0 : ∀ x, 0 ≤ g x) (hgs : tsupport g ⊆ Metric.ball 0 1) :
    ∃ G : BoundedContinuousFunction ℂ ℝ, HasCompactSupport (G : ℂ → ℝ) ∧
      (∀ y, G y = g (y-z) * Real.exp ((γ^2+4)*Real.log (normPlus y))) ∧
      P.map (fun ω => Real.exp (-γ^2*Real.log ‖z‖) * ∫ y, G y ∂M ω) =
        (P.prod P).map (fun q => Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖) *
          ∫ x, g x * Real.exp (γ*localPinCoefficient z x*(Xc q.2 z 0-Xc q.1 z 0)) ∂N q.1) := by
  let : IsProbabilityMeasure P := hX.1
  obtain ⟨G, hGc, hG⟩ := transferred_compact_test z γ g hgc
  refine ⟨G, hGc, hG, ?_⟩
  obtain ⟨ρ, hρ, hgρ⟩ := compact_test_unit_margin g hgc hgs
  let ρ' := max ρ 0
  have hρ' : ρ' < 1 := max_lt hρ (by norm_num)
  have hρ'0 : 0 ≤ ρ' := le_max_right _ _
  have hgρ' (x : ℂ) (hx : g x ≠ 0) : ‖x‖ ≤ ρ' := (hgρ x hx).trans (le_max_left _ _)
  have heps : Tendsto (fun n : ℕ => Real.exp (-n)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨L, hL⟩ := eventually_atTop.mp (heps.eventually
    (gt_mem_nhds (show 0 < 1-ρ' by linarith)))
  let t : ℕ → ℕ := (L+·)
  have ht : Tendsto t atTop atTop := by
    simpa [t, Nat.add_comm] using tendsto_add_atTop_nat L
  have hmargin (n : ℕ) : ρ' + Real.exp (-t n) ≤ 1 := by
    have h := hL _ (Nat.le_add_right L n)
    linarith
  let Uc := fun ω x r => Xc ω (z+x) r-Xc ω z 0
  let S := fun q : Ω × Ω => Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖)
  let A : ℕ → Ω → ℝ := fun n ω =>
    Real.exp (-γ^2*Real.log ‖z‖) * ∫ y, G y ∂regularizedGMC P Xc γ (t n) ω
  let B : ℕ → Ω × Ω → ℝ := fun n q => S q *
    ∫ x, g x * Real.exp (γ*localPinCoefficient z x*(Xc q.2 z 0-Xc q.1 z 0))
      ∂regularizedGMC P Uc γ (t n) q.1
  let Alim := (Real.exp (-γ^2*Real.log ‖z‖) * ∫ y, G y ∂M ·)
  let Blim := fun q => S q *
    ∫ x, g x * Real.exp (γ*localPinCoefficient z x*(Xc q.2 z 0-Xc q.1 z 0)) ∂N q.1
  have hS : Measurable S :=
    (((hc.1 0).comp (measurable_snd.prodMk measurable_const)).const_mul γ).sub_const _ |>.exp
  have hA (n : ℕ) : Measurable (A n) :=
    (DOZZ.Assembly.regularizedGMC_integral_measurable P X hX Xc hc γ (t n) G G.continuous.measurable).const_mul _
  have hY := translated_field_isEquatorGFF P X Xc hX hc z
  have hYc := translated_field_circleAverage P X Xc hX hc z
  have hB (n : ℕ) : Measurable (B n) := by
    have hV : Measurable (fun x => ∫ ω, Uc ω x (t n) ^ 2 ∂P) :=
      (((hYc.1 (t n)).comp measurable_swap).pow_const 2).stronglyMeasurable.integral_prod_right.measurable
    have hpin (i : Ω × Ω → Ω) (hi : Measurable i) : Measurable (fun q => Xc (i q) z 0) :=
      (hc.1 0).comp (hi.prodMk measurable_const)
    have hcoef : Measurable (localPinCoefficient z) := by
      unfold localPinCoefficient
      fun_prop
    have hker : Measurable (fun q : (Ω × Ω) × ℂ =>
      (g q.2 * Real.exp (γ*localPinCoefficient z q.2*(Xc q.1.2 z 0-Xc q.1.1 z 0))) *
        Real.exp (γ*Uc q.1.1 q.2 (t n)-γ^2/2*(∫ ω, Uc ω q.2 (t n)^2 ∂P)) *
          normPlus q.2 ^ (-4 : ℝ)) := by
      have h1 : Measurable (fun q : (Ω × Ω) × ℂ => Xc q.1.1 z 0) :=
        (hpin Prod.fst measurable_fst).comp measurable_fst
      have h2 : Measurable (fun q : (Ω × Ω) × ℂ => Xc q.1.2 z 0) :=
        (hpin Prod.snd measurable_snd).comp measurable_fst
      exact (((g.continuous.measurable.comp measurable_snd).mul
        (((hcoef.comp measurable_snd).const_mul γ).mul (h2.sub h1)).exp).mul
          ((((hYc.1 (t n)).comp (measurable_fst.fst.prodMk measurable_snd)).const_mul γ).sub ((hV.comp measurable_snd).const_mul _)).exp).mul (by
            unfold normPlus
            fun_prop)
    have heq (q : Ω × Ω) : B n q = S q * ∫ x,
        (g x * Real.exp (γ*localPinCoefficient z x*(Xc q.2 z 0-Xc q.1 z 0))) *
          Real.exp (γ*Uc q.1 x (t n)-γ^2/2*(∫ ω, Uc ω x (t n)^2 ∂P)) *
            normPlus x ^ (-4 : ℝ) ∂volume := by
      simp [B, regularized_integral_volume P _ Uc hY hYc]
    change Measurable (fun q => B n q)
    simp_rw [heq]
    exact hS.mul hker.stronglyMeasurable.integral_prod_right.measurable
  have hAc : TendstoInMeasure P A atTop Alim :=
    tendstoInMeasure_mul_same_space _ _ _ measurable_const
      ((DOZZ.Assembly.isGMCOf_tendstoInMeasure P X hX Xc hc γ M hM G).comp
        (tendsto_natCast_atTop_atTop.comp ht))
  have hgs' : tsupport g ⊆ Metric.closedBall 0 1 :=
    hgs.trans Metric.ball_subset_closedBall
  have hBc : TendstoInMeasure (P.prod P) B atTop Blim :=
    tendstoInMeasure_mul_same_space _ _ S hS
      ((translated_copied_pin_weight_test_limit P X Xc hX hc γ hγ hγ2 z hz N hN
        g hgc hgs').comp ht)
  have hmaps (n : ℕ) : P.map (A n) = (P.prod P).map (B n) :=
    copied_test_cutoff_law P X Xc hX hc hm z hz γ (t n) ρ' hρ'0 (hmargin n) g G hg0 hgρ' hG
  exact map_eq_of_seq_map_eq_of_tendstoInMeasure A B Alim Blim
    (fun n => (hA n).aemeasurable) (fun n => (hB n).aemeasurable)
      (hAc.aemeasurable (fun n => (hA n).aemeasurable))
      (hBc.aemeasurable (fun n => (hB n).aemeasurable)) hmaps hAc hBc

/-! The copied compact-chaos law in the extended-real integral representation. -/

theorem copied_compact_ennreal_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (z : ℂ) (hz : 2 ≤ ‖z‖) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (N : Ω → Measure ℂ) (hN : IsGMCOf P (translatedField X Xc z) γ N)
    (g : BoundedContinuousFunction ℂ ℝ) (hgc : HasCompactSupport g)
    (hg0 : ∀ x, 0 ≤ g x) (hgs : tsupport g ⊆ Metric.ball 0 1) :
    ∃ G : BoundedContinuousFunction ℂ ℝ, HasCompactSupport (G : ℂ → ℝ) ∧
      (∀ y, G y = g (y-z) * Real.exp ((γ^2+4)*Real.log (normPlus y))) ∧
      P.map (fun ω => ENNReal.ofReal (Real.exp (-γ^2*Real.log ‖z‖)) *
        ∫⁻ y, ENNReal.ofReal (G y) ∂M ω) =
      (P.prod P).map (fun q => ENNReal.ofReal (Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖)) *
        ∫⁻ x, ENNReal.ofReal (g x) * ENNReal.ofReal
          (Real.exp (γ*localPinCoefficient z x*(Xc q.2 z 0-Xc q.1 z 0))) ∂N q.1) := by
  let : IsProbabilityMeasure P := hX.1
  obtain ⟨G, hGc, hG, hlaw⟩ := copied_compact_chaos_law
    P X Xc hX hc hm z hz γ hγ hγ2 M hM N hN g hgc hg0 hgs
  refine ⟨G, hGc, hG, ?_⟩
  have hG0 (y : ℂ) : 0 ≤ G y := by
    rw [hG]
    exact mul_nonneg (hg0 _) (Real.exp_nonneg _)
  have hGi (ω : Ω) : Integrable G (M ω) := by
    let : IsFiniteMeasure (M ω) := hM.1 ω
    exact G.integrable (μ := M ω)
  have hAm := gmc_parameter_integral_aemeasurable P X hX γ hγ hγ2 M hM
    (fun _ => ()) aemeasurable_const (fun p : Unit × ℂ => G p.2)
    (G.continuous.measurable.comp measurable_snd) (fun _ y => hG0 y) hGi
  let θ : Ω × Ω → ℝ := fun q => Xc q.2 z 0-Xc q.1 z 0
  have hθ : Measurable θ :=
    ((hc.1 0).comp (measurable_snd.prodMk measurable_const)).sub
      ((hc.1 0).comp (measurable_fst.prodMk measurable_const))
  let F : ℝ × ℂ → ℝ := fun p =>
    g p.2 * Real.exp (γ*localPinCoefficient z p.2*p.1)
  have hcoef : Measurable (localPinCoefficient z) := by
    unfold localPinCoefficient
    fun_prop
  have hF := (g.continuous.measurable.comp measurable_snd).mul
    (((hcoef.comp measurable_snd).const_mul γ).mul measurable_fst).exp
  have hF0 (t : ℝ) (x : ℂ) : 0 ≤ F (t,x) := mul_nonneg (hg0 x) (Real.exp_nonneg _)
  have hFeq (t : ℝ) (x : ℂ) : F (t,x) =
      exponentialParameterTest g (γ • boundedPinCoefficient z) t x := by
    by_cases hx : g x = 0
    · change g x * _ = g x * _
      simp [hx, zero_mul]
    · change g x * _ = g x * Real.exp ((γ * boundedPinCoefficient z x)*t)
      rw [bounded_pin_coefficient_eq z x hz (show ‖x‖ < 1 from by simpa using hgs (subset_tsupport g (Function.mem_support.mpr hx))).le]
  have hFi (q : Ω × Ω) : Integrable (fun x => F (θ q,x)) (N q.1) := by
    let : IsFiniteMeasure (N q.1) := hN.1 q.1
    simpa only [hFeq] using
      (exponentialParameterTest g (γ • boundedPinCoefficient z) (θ q)).integrable (μ := N q.1)
  have hY := translated_field_isEquatorGFF P X Xc hX hc z
  have hfst := measurePreserving_fst (μ := P) (ν := P)
  have hBm := gmc_parameter_integral_aemeasurable (P.prod P) _ (isEquatorGFF_measurePreserving P (P.prod P) Prod.fst hfst _ hY)
    γ hγ hγ2 (N ∘ Prod.fst) (isGMCOf_measurePreserving P (P.prod P) Prod.fst hfst _ hY γ _ hN) θ hθ.aemeasurable F hF hF0 hFi
  have hS : Measurable (fun q : Ω × Ω =>
      Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖)) :=
    (((hc.1 0).comp (measurable_snd.prodMk measurable_const)).const_mul γ).sub_const _ |>.exp
  have hB := hS.aemeasurable.mul hBm
  simp only [Function.comp_def, F, θ] at hB
  change AEMeasurable (fun q =>
    Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖) *
      ∫ x, g x * Real.exp (γ*localPinCoefficient z x*(Xc q.2 z 0-Xc q.1 z 0)) ∂N q.1)
    (P.prod P) at hB
  have hl := congrArg (fun μ : Measure ℝ => μ.map ENNReal.ofReal) hlaw
  rw [AEMeasurable.map_map_of_aemeasurable ENNReal.measurable_ofReal.aemeasurable (hAm.const_mul _),
    AEMeasurable.map_map_of_aemeasurable ENNReal.measurable_ofReal.aemeasurable hB] at hl
  convert hl using 1
  · congr 1
    funext ω
    rw [Function.comp_apply, ENNReal.ofReal_mul (Real.exp_nonneg _),
      ofReal_integral_eq_lintegral_ofReal (hGi ω) (ae_of_all _ hG0)]
  · congr 1
    funext q
    rw [Function.comp_apply, ENNReal.ofReal_mul (Real.exp_nonneg _),
      ofReal_integral_eq_lintegral_ofReal (hFi q) (ae_of_all _ (hF0 (θ q)))]
    congr 1
    apply lintegral_congr
    intro x
    exact (ENNReal.ofReal_mul (hg0 x)).symm

/-! Increasing compact tests for the full extended-real insertion singularity. -/

/-- Regularize the inverse radial power while keeping the support of the compact test. -/
def singularCompactTest (f : BoundedContinuousFunction ℂ ℝ)
    (hfc : HasCompactSupport (f : ℂ → ℝ)) (β : ℝ) (n : ℕ) : BoundedContinuousFunction ℂ ℝ := by
  let F : ℂ → ℝ := fun x => f x * (max ‖x‖ (1 / ((n : ℝ)+1))) ^ (-β)
  have hcont : Continuous F := f.continuous.mul
    ((continuous_norm.max continuous_const).rpow_const (fun x => Or.inl (ne_of_gt
      (lt_of_lt_of_le (by positivity : 0 < 1 / ((n : ℝ)+1)) (le_max_right _ _)))))
  have hs : HasCompactSupport F := hfc.mul_right
  let hb := hcont.bounded_above_of_compact_support hs
  exact BoundedContinuousFunction.ofNormedAddCommGroup F hcont hb.choose hb.choose_spec

theorem singular_compact_test_support (f : BoundedContinuousFunction ℂ ℝ)
    (hfc : HasCompactSupport f) (β : ℝ) (n : ℕ) :
    tsupport (singularCompactTest f hfc β n) ⊆ tsupport f :=
  tsupport_mul_subset_left

theorem singular_compact_test_nonneg (f : BoundedContinuousFunction ℂ ℝ)
    (hfc : HasCompactSupport f) (hf : ∀ x, 0 ≤ f x) (β : ℝ) (n : ℕ) (x : ℂ) :
    0 ≤ singularCompactTest f hfc β n x :=
  mul_nonneg (hf x) (Real.rpow_nonneg (by positivity) _)

/-- The pointwise limit is the literal ENNReal inverse power, with no convention at zero
silently replacing its infinite value. -/
theorem singular_compact_test_tendsto (f : BoundedContinuousFunction ℂ ℝ)
    (hfc : HasCompactSupport f) (hf : ∀ x, 0 ≤ f x) (β : ℝ) (x : ℂ) :
    Tendsto (fun n => ENNReal.ofReal (singularCompactTest f hfc β n x)) atTop
      (𝓝 (ENNReal.ofReal (f x) * ENNReal.ofReal ‖x‖ ^ (-β))) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hδ : Tendsto (fun n : ℕ => 1 / ((n : ℝ)+1)) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp ht
  have hbase : Tendsto (fun n : ℕ => ENNReal.ofReal (max ‖x‖ (1 / (n+1)))) atTop
      (𝓝 (ENNReal.ofReal ‖x‖)) := by
    simpa only [max_eq_left (norm_nonneg x), Function.comp_def] using
      ENNReal.continuous_ofReal.tendsto _ |>.comp ((tendsto_const_nhds (x := ‖x‖)).max hδ)
  have hpow : Tendsto (fun n : ℕ =>
      ENNReal.ofReal (max ‖x‖ (1 / (n+1))) ^ (-β)) atTop
      (𝓝 (ENNReal.ofReal ‖x‖ ^ (-β))) :=
    ENNReal.continuous_rpow_const.tendsto (ENNReal.ofReal ‖x‖) |>.comp hbase
  convert ENNReal.Tendsto.const_mul hpow
    (Or.inr ENNReal.ofReal_ne_top) using 1
  funext n
  erw [ENNReal.ofReal_mul (hf x), ENNReal.ofReal_rpow_of_pos
    (lt_of_lt_of_le (by positivity : 0 < 1 / ((n : ℝ)+1)) (le_max_right _ _))]

/-! Increasing singular cutoffs with a finite spatial multiplier and translated center. -/

theorem singular_compact_weighted_lintegral_tendsto
    (f : BoundedContinuousFunction ℂ ℝ) (hfc : HasCompactSupport f)
    (hf : ∀ x, 0 ≤ f x) (β : ℝ) (hβ : 0 ≤ β) (z : ℂ)
    (w : ℂ → ℝ≥0∞) (hw : Measurable w) (hwf : ∀ x, w x ≠ ∞) (μ : Measure ℂ) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (singularCompactTest f hfc β n (x-z)) * w x ∂μ)
      atTop (𝓝 (∫⁻ x, ENNReal.ofReal (f (x-z)) *
        ENNReal.ofReal ‖x-z‖ ^ (-β) * w x ∂μ)) := by
  apply lintegral_tendsto_of_tendsto_of_monotone
    (fun n => ((ENNReal.measurable_ofReal.comp
      ((singularCompactTest f hfc β n).continuous.measurable.comp
        (measurable_id.sub_const z))).mul hw).aemeasurable)
    (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · have singular_compact_test_mono (x : ℂ) : Monotone (singularCompactTest f hfc β · x) := by
      intro n m hnm
      apply mul_le_mul_of_nonneg_left _ (hf x)
      apply Real.rpow_le_rpow_of_nonpos
        (lt_of_lt_of_le (by positivity) (le_max_right _ _)) _ (neg_nonpos.mpr hβ)
      gcongr
    intro n m hnm
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (singular_compact_test_mono (x-z) hnm)) le_rfl
  · exact ENNReal.Tendsto.mul_const
      (singular_compact_test_tendsto f hfc hf β _) (Or.inr (hwf x))

/-! Copying the Gaussian pin commutes with the full insertion singularity. -/

/-- The singular copied law holds as an equality of extended-real laws, without an
assumption that either singular mass is finite. The compact test localizes the insertion. -/
theorem copied_compact_singular_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (z : ℂ) (hz : 2 ≤ ‖z‖) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (N : Ω → Measure ℂ) (hN : IsGMCOf P (translatedField X Xc z) γ N)
    (g : BoundedContinuousFunction ℂ ℝ) (hgc : HasCompactSupport g)
    (hg0 : ∀ x, 0 ≤ g x) (hgs : tsupport g ⊆ Metric.ball 0 1)
    (β : ℝ) (hβ : 0 ≤ β) :
    P.map (fun ω => ENNReal.ofReal (Real.exp (-γ^2*Real.log ‖z‖)) *
      ∫⁻ y, ENNReal.ofReal (g (y-z)) * ENNReal.ofReal ‖y-z‖^(-β) *
        ENNReal.ofReal (Real.exp ((γ^2+4)*Real.log (normPlus y))) ∂M ω) =
    (P.prod P).map (fun q => ENNReal.ofReal (Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖)) *
      ∫⁻ x, ENNReal.ofReal (g x) * ENNReal.ofReal ‖x‖^(-β) * ENNReal.ofReal
        (Real.exp (γ*localPinCoefficient z x*(Xc q.2 z 0-Xc q.1 z 0))) ∂N q.1) := by
  let : IsProbabilityMeasure P := hX.1
  let : MetricSpace ℝ≥0∞ := TopologicalSpace.metrizableSpaceMetric ℝ≥0∞
  let gn := singularCompactTest g hgc β
  have hgn0 (n : ℕ) (x : ℂ) : 0 ≤ gn n x :=
    singular_compact_test_nonneg g hgc hg0 β n x
  have hgnc (n : ℕ) : HasCompactSupport (gn n) :=
    hgc.mul_right
  have hgns (n : ℕ) :=
    (singular_compact_test_support g hgc β n).trans hgs
  let w : ℂ → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (Real.exp ((γ^2+4)*Real.log (normPlus y)))
  have hw : Measurable w := by unfold w normPlus; fun_prop
  let θ : Ω × Ω → ℝ := fun q => Xc q.2 z 0-Xc q.1 z 0
  let v : ℝ × ℂ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (Real.exp (γ*localPinCoefficient z p.2*p.1))
  have hv : Measurable v := by unfold v localPinCoefficient; fun_prop
  let C := ENNReal.ofReal (Real.exp (-γ^2*Real.log ‖z‖))
  let S : Ω × Ω → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖))
  let A : ℕ → Ω → ℝ≥0∞ := fun n ω => C * ∫⁻ y, ENNReal.ofReal (gn n (y-z)) * w y ∂M ω
  let B : ℕ → Ω × Ω → ℝ≥0∞ := fun n q => S q * ∫⁻ x, ENNReal.ofReal (gn n x) * v (θ q,x) ∂N q.1
  let Alim := fun ω => C * ∫⁻ y,
    ENNReal.ofReal (g (y-z)) * ENNReal.ofReal ‖y-z‖^(-β) * w y ∂M ω
  let Blim := fun q => S q * ∫⁻ x,
    ENNReal.ofReal (g x) * ENNReal.ofReal ‖x‖^(-β) * v (θ q,x) ∂N q.1
  have hAm (n : ℕ) : AEMeasurable (A n) P := by
    exact ((Measure.measurable_lintegral ((ENNReal.measurable_ofReal.comp
      ((gn n).continuous.measurable.comp (measurable_id.sub_const z))).mul hw)).comp_aemeasurable
      (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ2 M hM)).const_mul C
  have hY := translated_field_isEquatorGFF P X Xc hX hc z
  have hfst := measurePreserving_fst (μ := P) (ν := P)
  have hBm (n : ℕ) : AEMeasurable (B n) (P.prod P) := (ENNReal.measurable_ofReal.comp
    ((((hc.1 0).comp (measurable_snd.prodMk measurable_const)).const_mul γ).sub_const _ |>.exp)).aemeasurable.mul (gmc_parameter_lintegral_aemeasurable
    (P.prod P) _ (isEquatorGFF_measurePreserving P (P.prod P) Prod.fst hfst _ hY) γ hγ hγ2 (N ∘ Prod.fst) (isGMCOf_measurePreserving P (P.prod P) Prod.fst hfst _ hY γ _ hN) θ (((hc.1 0).comp (measurable_snd.prodMk measurable_const)).sub
      ((hc.1 0).comp (measurable_fst.prodMk measurable_const))).aemeasurable _ ((ENNReal.measurable_ofReal.comp ((gn n).continuous.measurable.comp measurable_snd)).mul hv))
  have hAc := tendstoInMeasure_of_tendsto_ae (fun n => (hAm n).aestronglyMeasurable) (ae_of_all _ fun ω => ENNReal.Tendsto.const_mul
    (singular_compact_weighted_lintegral_tendsto g hgc hg0 β hβ z
      w hw (fun _ => ENNReal.ofReal_ne_top) (M ω)) (Or.inr ENNReal.ofReal_ne_top))
  have hBc : TendstoInMeasure (P.prod P) B atTop Blim := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hBm n).aestronglyMeasurable)
    apply ae_of_all
    intro q
    simpa only [sub_zero] using ENNReal.Tendsto.const_mul (a := S q)
      (singular_compact_weighted_lintegral_tendsto g hgc hg0 β hβ 0
        (fun x => v (θ q,x)) (hv.comp (measurable_const.prodMk measurable_id)) (fun _ => ENNReal.ofReal_ne_top) _)
      (Or.inr ENNReal.ofReal_ne_top)
  have hlaw (n : ℕ) : P.map (A n) = (P.prod P).map (B n) := by
    obtain ⟨G, _, hG, hl⟩ := copied_compact_ennreal_law
      P X Xc hX hc hm z hz γ hγ hγ2 M hM N hN _ (hgnc n) (hgn0 n) (hgns n)
    have heq (y : ℂ) : ENNReal.ofReal (G y) = ENNReal.ofReal (gn n (y-z)) * w y := by
      rw [hG, ENNReal.ofReal_mul (hgn0 n (y-z))]
    simpa only [heq] using hl
  exact map_eq_of_seq_map_eq_of_tendstoInMeasure A B Alim Blim hAm hBm
    (hAc.aemeasurable hAm) (hBc.aemeasurable hBm) hlaw hAc hBc

end DOZZ.Proofs
