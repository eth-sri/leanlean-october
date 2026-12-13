/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.SharpMoments.CutoffUIConvergence

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-- A compact chart partition, symmetric under complex inversion. -/
def continuityChartWeight (x : ℂ) : ℝ≥0 :=
  Real.toNNReal (max 0 (min 1 ((2 - ‖x‖) / (1 + ‖x‖))))

theorem continuityChartWeight_continuous : Continuous continuityChartWeight := by
  unfold continuityChartWeight
  fun_prop (disch := intro x; positivity)

theorem continuityChartWeight_le_one (x : ℂ) : continuityChartWeight x ≤ 1 := by
  rw [continuityChartWeight, Real.toNNReal_le_iff_le_coe]
  bound

theorem continuityChartWeight_zero {x : ℂ} (hx : 2 ≤ ‖x‖) :
    continuityChartWeight x = 0 := by
  rw [continuityChartWeight, max_eq_left (min_le_right _ _ |>.trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))]
  exact Real.toNNReal_zero

theorem continuityChartWeight_hasCompactSupport : HasCompactSupport continuityChartWeight := by
  apply HasCompactSupport.intro (K := Metric.closedBall 0 2)
    (isCompact_closedBall _ _)
  intro x hx
  apply continuityChartWeight_zero
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  exact (not_le.mp hx).le

def continuityChartWeightBCF : BoundedContinuousFunction ℂ ℝ≥0 :=
  BoundedContinuousFunction.mkOfBound ⟨continuityChartWeight, continuityChartWeight_continuous⟩ 1
    (fun x y => by
      change dist (continuityChartWeight x) (continuityChartWeight y) ≤ 1
      rw [NNReal.dist_eq]
      have hx : (continuityChartWeight x : ℝ) ≤ 1 := by exact_mod_cast continuityChartWeight_le_one x
      have hy : (continuityChartWeight y : ℝ) ≤ 1 := by exact_mod_cast continuityChartWeight_le_one y
      exact abs_le.mpr ⟨by linarith [hy,
        (continuityChartWeight x).coe_nonneg], by linarith [hx,
        (continuityChartWeight y).coe_nonneg]⟩)

theorem continuityChartWeight_sum_one {x : ℂ} (hx : x ≠ 0) :
    continuityChartWeight x + continuityChartWeight x⁻¹ = 1 := by
  have he : (2 - ‖x⁻¹‖) / (1 + ‖x⁻¹‖) = 1 - (2 - ‖x‖) / (1 + ‖x‖) := by
    rw [norm_inv]
    field_simp
    ring
  apply NNReal.coe_injective
  simp only [NNReal.coe_add, NNReal.coe_one, continuityChartWeight,
    Real.coe_toNNReal _ (le_max_left _ _), he]
  /- Clipping complementary real numbers to the unit interval preserves their sum. -/
  grind

/-- A concrete partition is needed only for the two-chart cutoff estimate
`DOZZ.equatorGFF_extendedSeiberg_cutoff_UI`. -/
def continuityChartPartition : GMCChartPartition where
  finiteWeight := continuityChartWeightBCF
  infinityWeight := continuityChartWeightBCF
  finite_hasCompactSupport := continuityChartWeight_hasCompactSupport
  infinity_hasCompactSupport := continuityChartWeight_hasCompactSupport
  sum_one := fun _ hx => continuityChartWeight_sum_one hx

/-- A GMC family specified on a compact parameter set extends to all subcritical
charges without changing any given version on that set. No charge measurability is assumed. -/
theorem extendGMCFamily_on_compact
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (M : ℝ → Ω → Measure ℂ) (K : Set (ℝ × (Fin N → ℝ)))
    (hM : ∀ q ∈ K, IsGMCOf P X q.1 (M q.1)) :
    ∃ Mfam : ℝ → Ω → Measure ℂ,
      (∀ γ ∈ Ioo (0 : ℝ) 2, IsGMCOf P X γ (Mfam γ)) ∧
      ∀ q ∈ K, Mfam q.1 = M q.1 := by
  classical
  let Γ := Prod.fst '' K
  have hex : ∀ γ : ℝ, ∃ Mg : Ω → Measure ℂ,
      γ ∈ Ioo (0 : ℝ) 2 → IsGMCOf P X γ Mg := by
    intro γ
    by_cases hγ : γ ∈ Ioo 0 2
    · obtain ⟨_, Mg, _, hg⟩ := equatorGFF_circle_average_GMC_exists P X hX γ hγ.1 hγ.2
      grind
    · exact ⟨fun _ => 0, fun h => (hγ h).elim⟩
  choose Mg hg using hex
  refine ⟨(fun γ => if γ ∈ Γ then M γ else Mg γ), ?_, ?_⟩
  · grind
  · intro q hq
    exact ite_eq_left (show q.1 ∈ Γ from ⟨q, hq, rfl⟩)

/-- Coupling, finite roots, finite charges and the charge at infinity. -/
abbrev ContinuityCoulombParameter (N : ℕ) := ℝ × ((Fin N → ℂ) × (Fin N → ℝ) × ℝ)

/-- The real finite-chart cutoff test, including its partition weight. -/
def continuityFiniteCutoffTest {N : ℕ} (partition : GMCChartPartition)
    (r : ℝ) (c : ContinuityCoulombParameter N) (x : ℂ) : ℝ :=
  (partition.finiteWeight x : ℝ) *
    (∏ k, (normPlus x / (‖x - c.2.1 k‖ + Real.exp (-r))) ^ (c.1 * c.2.2.1 k)) *
      normPlus x ^ (c.1 * c.2.2.2)

/-- The real inverted-chart cutoff test, including its partition weight. -/
def continuityInfinityCutoffTest {N : ℕ} (partition : GMCChartPartition)
    (r : ℝ) (c : ContinuityCoulombParameter N) (u : ℂ) : ℝ :=
  (partition.infinityWeight u : ℝ) *
    (∏ k, (normPlus u / (‖1 - c.2.1 k * u‖ + Real.exp (-r))) ^ (c.1 * c.2.2.1 k)) *
      (normPlus u / (‖u‖ + Real.exp (-r))) ^ (c.1 * c.2.2.2)

theorem continuityFiniteCutoffTest_nonneg {N : ℕ} (partition : GMCChartPartition)
    (r : ℝ) (c : ContinuityCoulombParameter N) (x : ℂ) :
    0 ≤ continuityFiniteCutoffTest partition r c x := by
  unfold continuityFiniteCutoffTest normPlus
  positivity

theorem continuityInfinityCutoffTest_nonneg {N : ℕ} (partition : GMCChartPartition)
    (r : ℝ) (c : ContinuityCoulombParameter N) (x : ℂ) :
    0 ≤ continuityInfinityCutoffTest partition r c x := by
  unfold continuityInfinityCutoffTest normPlus
  positivity

theorem continuityFiniteCutoffTest_continuous {N : ℕ} (partition : GMCChartPartition) (r : ℝ) :
    Continuous (fun p : ContinuityCoulombParameter N × ℂ =>
      continuityFiniteCutoffTest partition r p.1 p.2) := by
  have hn : Continuous (fun p : ContinuityCoulombParameter N × ℂ => normPlus p.2) := by
    unfold normPlus
    fun_prop
  unfold continuityFiniteCutoffTest
  refine ((NNReal.continuous_coe.comp (partition.finiteWeight.continuous.comp continuous_snd)).mul (continuous_finsetProd _ fun k _ => ?_)).mul ?_
  · exact (hn.div (by fun_prop) (fun p => (add_pos_of_nonneg_of_pos (norm_nonneg _)
      (Real.exp_pos _)).ne')).rpow (by fun_prop) (fun p => Or.inl
        (div_pos (lt_of_lt_of_le zero_lt_one (one_le_normPlus _))
          (add_pos_of_nonneg_of_pos (norm_nonneg _) (Real.exp_pos _))).ne')
  · exact hn.rpow (by fun_prop) (fun p => Or.inl
      (lt_of_lt_of_le zero_lt_one (one_le_normPlus _)).ne')

theorem continuityInfinityCutoffTest_continuous {N : ℕ} (partition : GMCChartPartition) (r : ℝ) :
    Continuous (fun p : ContinuityCoulombParameter N × ℂ =>
      continuityInfinityCutoffTest partition r p.1 p.2) := by
  have hn : Continuous (fun p : ContinuityCoulombParameter N × ℂ => normPlus p.2) := by
    unfold normPlus
    fun_prop
  unfold continuityInfinityCutoffTest
  refine ((NNReal.continuous_coe.comp (partition.infinityWeight.continuous.comp continuous_snd)).mul (continuous_finsetProd _ fun k _ => ?_)).mul ?_
  · refine (hn.div ?_ (fun p => (add_pos_of_nonneg_of_pos (norm_nonneg _)
      (Real.exp_pos _)).ne')).rpow (by fun_prop) (fun p => Or.inl
        (div_pos (lt_of_lt_of_le zero_lt_one (one_le_normPlus _))
          (add_pos_of_nonneg_of_pos (norm_nonneg _) (Real.exp_pos _))).ne')
    fun_prop
  · exact (hn.div (by fun_prop) (fun p => (add_pos_of_nonneg_of_pos (norm_nonneg _)
      (Real.exp_pos _)).ne')).rpow (by fun_prop) (fun p => Or.inl
        (div_pos (lt_of_lt_of_le zero_lt_one (one_le_normPlus _))
          (add_pos_of_nonneg_of_pos (norm_nonneg _) (Real.exp_pos _))).ne')

/-- Compact parameters and a common compact spatial support give one test bound. -/
theorem continuity_compact_support_bound
    {T : Type*} [TopologicalSpace T] (S : Set T) (hS : IsCompact S)
    (K : Set ℂ) (hK : IsCompact K) (F : T × ℂ → ℝ) (hF : Continuous F)
    (hz : ∀ c x, x ∉ K → F (c, x) = 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ c ∈ S, ∀ x, |F (c, x)| ≤ L := by
  obtain ⟨L, hL⟩ := (hS.prod hK).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max L 0, le_max_right _ _, fun c hc x => ?_⟩
  by_cases hx : x ∈ K
  · have hh := hL (c, x) ⟨hc, hx⟩
    bound
  · rw [hz c x hx, abs_zero]
    positivity

/-- Both softened chart tests are uniformly bounded on a compact parameter set,
including charges of either sign. -/
theorem continuityCutoffTests_uniform_bound {N : ℕ} (partition : GMCChartPartition) (r : ℝ)
    (S : Set (ContinuityCoulombParameter N)) (hS : IsCompact S) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ c ∈ S, ∀ x,
      |continuityFiniteCutoffTest partition r c x| ≤ L ∧
      |continuityInfinityCutoffTest partition r c x| ≤ L := by
  obtain ⟨Lf, hLf, hf⟩ := continuity_compact_support_bound S hS _
    partition.finite_hasCompactSupport.isCompact _
    (continuityFiniteCutoffTest_continuous partition r) (fun c x hx => by
      simp [continuityFiniteCutoffTest, image_eq_zero_of_notMem_tsupport hx, NNReal.coe_zero, zero_mul])
  obtain ⟨Li, hLi, hi⟩ := continuity_compact_support_bound S hS _
    partition.infinity_hasCompactSupport.isCompact _
    (continuityInfinityCutoffTest_continuous partition r) (fun c x hx => by
      simp [continuityInfinityCutoffTest, image_eq_zero_of_notMem_tsupport hx, NNReal.coe_zero, zero_mul])
  grind

/-- Passing from real chart tests to the extended weight `coulombCutoffWeight` is exact. -/
theorem coulombCutoffWeight_eq_ofReal_continuityCutoffTest {N : ℕ}
    (partition : GMCChartPartition) (r : ℝ) (c : ContinuityCoulombParameter N) (x : ℂ) :
    coulombCutoffWeight partition c.1 c.2.2.1 c.2.1 c.2.2.2 r x =
      ENNReal.ofReal (continuityFiniteCutoffTest partition r c x +
        continuityInfinityCutoffTest partition r c x⁻¹) := by
  have hnorm (x : ℂ) := lt_of_lt_of_le zero_lt_one (one_le_normPlus x)
  rw [coulombCutoffWeight]
  conv_lhs => lhs; rhs; equals ENNReal.ofReal ((∏ k, (normPlus x / (‖x - c.2.1 k‖ + Real.exp (-r))) ^
    (c.1 * c.2.2.1 k)) * normPlus x ^ (c.1 * c.2.2.2)) =>
    unfold coulombCutoffFiniteWeight
    simp_rw [coulombWeight_rpow_ofReal (div_pos (hnorm x)
      (add_pos_of_nonneg_of_pos (norm_nonneg _) (Real.exp_pos _))),
      coulombWeight_rpow_ofReal (hnorm x)]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => Real.rpow_nonneg (by unfold normPlus; positivity) _),
      ← ENNReal.ofReal_mul (by unfold normPlus; positivity)]
  conv_lhs => rhs; rhs; equals ENNReal.ofReal ((∏ k, (normPlus x⁻¹ / (‖1 - c.2.1 k * x⁻¹‖ + Real.exp (-r))) ^
    (c.1 * c.2.2.1 k)) * (normPlus x⁻¹ / (‖x⁻¹‖ + Real.exp (-r))) ^ (c.1 * c.2.2.2)) =>
    unfold coulombCutoffInfinityWeight
    simp_rw [coulombWeight_rpow_ofReal (div_pos (hnorm x⁻¹)
      (add_pos_of_nonneg_of_pos (norm_nonneg _) (Real.exp_pos _)))]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => Real.rpow_nonneg (by unfold normPlus; positivity) _),
      ← ENNReal.ofReal_mul (by unfold normPlus; positivity)]
  rw [ENNReal.ofReal_add
    (continuityFiniteCutoffTest_nonneg partition r c x)
    (continuityInfinityCutoffTest_nonneg partition r c x⁻¹)]
  congr 1
  · simp only [continuityFiniteCutoffTest, mul_assoc,
      ENNReal.ofReal_mul (partition.finiteWeight x).coe_nonneg, ENNReal.ofReal_coe_nnreal]
  · simp only [continuityInfinityCutoffTest, mul_assoc,
      ENNReal.ofReal_mul (partition.infinityWeight x⁻¹).coe_nonneg, ENNReal.ofReal_coe_nnreal]

end DOZZ.Proofs

namespace DOZZ.Proofs

open DOZZ.Assembly Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-- Fixed-cutoff Wick test integrals are continuous in the charge on any finite
reference measure. The spatial domination uses the mean-one normalization. -/
theorem admissibleCutoffIntegral_L1_continuous_finite_reference
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (hν : logRegularizationReference U dens Set.univ ≠ ⊤)
    (r : ℝ) (hr : Real.exp (-r) ≤ ε₀)
    (L : ℝ) (g : ℂ → ℝ) (hg : Measurable g) (hgL : ∀ x, |g x| ≤ L)
    (γ₀ : ℝ) :
    Tendsto (fun γ => ∫⁻ ω, ENNReal.ofReal |admissibleCutoffIntegral P U dens Y γ r g ω -
        admissibleCutoffIntegral P U dens Y γ₀ r g ω| ∂P) (𝓝 γ₀) (𝓝 0) := by
  set ε := Real.exp (-r) with hεdef
  have hε : 0 < ε := Real.exp_pos _
  let D : ℝ → ℂ → ℝ≥0∞ := fun γ x => ∫⁻ ω, ENNReal.ofReal
    |Real.exp (γ * Y ω ε x - γ ^ 2 / 2 * ∫ ω', Y ω' ε x ^ 2 ∂P) -
      Real.exp (γ₀ * Y ω ε x - γ₀ ^ 2 / 2 * ∫ ω', Y ω' ε x ^ 2 ∂P)| ∂P
  have hv : Measurable (fun x => ∫ ω', Y ω' ε x ^ 2 ∂P) := by
    have heq : (fun x => ∫ ω', Y ω' ε x ^ 2 ∂P) =
        fun x => gaussianVariance P (fun ω => Y ω ε x) := by
      funext x
      unfold gaussianVariance gaussianCovariance
      simp only [pow_two]
    exact heq ▸ admissibleLogRegularization_variance_measurable P U dens ε₀ Y hY ε
  have hfield := hY.measurableAtScale ε
  have hjoint (γ : ℝ) : Measurable (fun q : ℂ × Ω => ENNReal.ofReal
      |Real.exp (γ * Y q.2 ε q.1 - γ ^ 2 / 2 * ∫ ω', Y ω' ε q.1 ^ 2 ∂P) -
        Real.exp (γ₀ * Y q.2 ε q.1 - γ₀ ^ 2 / 2 * ∫ ω', Y ω' ε q.1 ^ 2 ∂P)|) := by
    have h2 : Measurable (fun q : ℂ × Ω => ∫ ω', Y ω' ε q.1 ^ 2 ∂P) := hv.comp measurable_fst
    fun_prop
  have hDmeas (γ : ℝ) : Measurable (D γ) := (hjoint γ).lintegral_prod_right'
  have hDle (γ : ℝ) (x : ℂ) : D γ x ≤ 2 := by
    refine le_of_le_of_eq (b := ∫⁻ ω, (ENNReal.ofReal (Real.exp (γ * Y ω ε x - γ ^ 2 / 2 *
      ∫ ω', Y ω' ε x ^ 2 ∂P)) + ENNReal.ofReal (Real.exp (γ₀ * Y ω ε x - γ₀ ^ 2 / 2 *
      ∫ ω', Y ω' ε x ^ 2 ∂P))) ∂P) ?_ ?_
    · apply lintegral_mono
      intro ω
      beta_reduce
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
      apply ENNReal.ofReal_le_ofReal
      rw [abs_le]
      constructor <;> linarith [Real.exp_pos (γ * Y ω ε x - γ ^ 2 / 2 *
        ∫ ω', Y ω' ε x ^ 2 ∂P), Real.exp_pos (γ₀ * Y ω ε x - γ₀ ^ 2 / 2 *
        ∫ ω', Y ω' ε x ^ 2 ∂P)]
    trans 1 + 1
    · simp only [ofReal_exp_eq_admissibleLogWickWeight]
      rw [lintegral_add_left (admissibleLogWickWeight_measurable_sample P U dens ε₀ Y hY γ
        ε x), lintegral_admissibleLogWickWeight P U dens ε₀ Y hY γ ε hε hr x,
        lintegral_admissibleLogWickWeight P U dens ε₀ Y hY γ₀ ε hε hr x]
    norm_num
  -- the expected difference is bounded by the integrated weight difference
  have hbound (γ : ℝ) : ∫⁻ ω, ENNReal.ofReal |admissibleCutoffIntegral P U dens Y γ r g ω -
      admissibleCutoffIntegral P U dens Y γ₀ r g ω| ∂P ≤
      ENNReal.ofReal L * ∫⁻ x, D γ x ∂logRegularizationReference U dens := by
    have hpt (ω : Ω) : ENNReal.ofReal |admissibleCutoffIntegral P U dens Y γ r g ω -
        admissibleCutoffIntegral P U dens Y γ₀ r g ω| ≤
        ENNReal.ofReal L * ∫⁻ x, ENNReal.ofReal
          |Real.exp (γ * Y ω ε x - γ ^ 2 / 2 * ∫ ω', Y ω' ε x ^ 2 ∂P) -
            Real.exp (γ₀ * Y ω ε x - γ₀ ^ 2 / 2 * ∫ ω', Y ω' ε x ^ 2 ∂P)|
          ∂logRegularizationReference U dens := by
      refine (ofReal_abs_integral_sub_le_lintegral _ _ _
        (admissibleCutoff_integrand_measurable P U dens ε₀ Y hY γ r g hg ω)
        (admissibleCutoff_integrand_measurable P U dens ε₀ Y hY γ₀ r g hg ω)).trans ?_
      have hFx : Measurable (fun x => ENNReal.ofReal
          |Real.exp (γ * Y ω ε x - γ ^ 2 / 2 * ∫ ω', Y ω' ε x ^ 2 ∂P) -
            Real.exp (γ₀ * Y ω ε x - γ₀ ^ 2 / 2 * ∫ ω', Y ω' ε x ^ 2 ∂P)|) :=
        (hjoint γ).comp (f := fun x => (x, ω)) (measurable_id.prodMk measurable_const)
      rw [← lintegral_const_mul _ hFx]
      apply lintegral_mono
      intro x
      beta_reduce
      rw [← mul_sub, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hgL x)) _
    have hint : ∫⁻ ω, ∫⁻ x, ENNReal.ofReal
          |Real.exp (γ * Y ω ε x - γ ^ 2 / 2 * ∫ ω', Y ω' ε x ^ 2 ∂P) -
            Real.exp (γ₀ * Y ω ε x - γ₀ ^ 2 / 2 * ∫ ω', Y ω' ε x ^ 2 ∂P)|
          ∂logRegularizationReference U dens ∂P =
        ∫⁻ x, D γ x ∂logRegularizationReference U dens := by
      apply lintegral_lintegral_swap
      exact ((hjoint γ).comp measurable_swap).aemeasurable
    refine le_of_le_of_eq (lintegral_mono hpt) ?_
    rw [← hint]
    have hΦ : Measurable (fun ω => ∫⁻ x, ENNReal.ofReal
        |Real.exp (γ * Y ω ε x - γ ^ 2 / 2 * ∫ ω', Y ω' ε x ^ 2 ∂P) -
          Real.exp (γ₀ * Y ω ε x - γ₀ ^ 2 / 2 * ∫ ω', Y ω' ε x ^ 2 ∂P)|
        ∂logRegularizationReference U dens) :=
      ((hjoint γ).comp measurable_swap).lintegral_prod_right'
    rw [lintegral_const_mul _ hΦ]
  have hDlim : Tendsto (fun γ => ∫⁻ x, D γ x ∂logRegularizationReference U dens)
      (𝓝 γ₀) (𝓝 0) := by
    have h := tendsto_lintegral_filter_of_dominated_convergence
      (μ := logRegularizationReference U dens) (f := fun _ => 0) (fun _ => 2)
      (Eventually.of_forall hDmeas) (Eventually.of_forall fun γ => ae_of_all _ (hDle γ))
      (by
        rw [lintegral_const]
        finiteness)
      (ae_of_all _ fun x => admissible_wick_weight_L1_continuous P U dens ε₀ Y hY ε hε hr x γ₀)
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
    have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal L) hDlim
      (Or.inr ENNReal.ofReal_ne_top)
    simpa using h) (fun _ => zero_le)
    hbound

/-- A bounded measurable spatial test family continuous pointwise in its parameter
can vary simultaneously with the charge in the circle cutoff integral. -/
theorem regularizedGMC_testFamily_L1_continuous
    {Ω T : Type*} [MeasurableSpace Ω] [PseudoMetricSpace T]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (r : ℝ) (hr : 0 ≤ r) (γ : T → ℝ) (hγ : Continuous γ)
    (f : T → ℂ → ℝ) (hf : ∀ q, Measurable (f q))
    (hfc : ∀ x, Continuous (fun q => f q x)) (L : ℝ)
    (hL : ∀ q x, |f q x| ≤ L) (q₀ : T) :
    Tendsto (fun q => ∫⁻ ω, ENNReal.ofReal
      |∫ x, f q x ∂regularizedGMC P Xc (γ q) r ω -
        ∫ x, f q₀ x ∂regularizedGMC P Xc (γ q₀) r ω| ∂P) (𝓝 q₀) (𝓝 0) := by
  let _ : IsProbabilityMeasure P := hX.1
  have hfixed' : Tendsto (fun q => ∫⁻ ω, ENNReal.ofReal
      |∫ x, f q₀ x ∂regularizedGMC P Xc (γ q) r ω -
        ∫ x, f q₀ x ∂regularizedGMC P Xc (γ q₀) r ω| ∂P) (𝓝 q₀) (𝓝 0) := by
    simpa only [Function.comp_def, integral_regularizedGMC_eq_admissibleCutoffIntegral P X hX Xc hXc]
      using (admissibleCutoffIntegral_L1_continuous_finite_reference P Set.univ
        circleDensity 1 (circleRegularization Xc) (circleRegularization_admissible P X hX Xc hXc)
        (by
          exact logRegularizationReference_univ_circleDensity ▸ gmcReferenceMeasure_univ_ne_top) r (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)) L (f q₀) (hf q₀) (hL q₀) (γ q₀)).comp (hγ.tendsto q₀)
  have htest : Tendsto (fun q => ∫⁻ x, ENNReal.ofReal |f q x - f q₀ x|
      ∂gmcReferenceMeasure) (𝓝 q₀) (𝓝 0) := by
    have h := tendsto_lintegral_filter_of_dominated_convergence
      (μ := gmcReferenceMeasure) (f := fun _ => 0) (fun _ => ENNReal.ofReal (2 * L))
      (Eventually.of_forall fun q => ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp ((hf q).sub (hf q₀))))
      (Eventually.of_forall fun q => ae_of_all _ fun x => ENNReal.ofReal_le_ofReal
        ((abs_sub _ _).trans (by grind)))
      (by
        rw [lintegral_const]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top gmcReferenceMeasure_univ_ne_top)
      (ae_of_all _ fun x => by
        simpa using ENNReal.tendsto_ofReal (((hfc x).tendsto q₀).sub_const (f q₀ x) |>.abs))
    simpa only [Function.comp_apply, Pi.sub_apply, lintegral_zero] using h
  have hvar (q : T) : ∫⁻ ω, ENNReal.ofReal
      |∫ x, f q x ∂regularizedGMC P Xc (γ q) r ω -
        ∫ x, f q₀ x ∂regularizedGMC P Xc (γ q) r ω| ∂P ≤
        ∫⁻ x, ENNReal.ofReal |f q x - f q₀ x| ∂gmcReferenceMeasure := by
    refine le_of_le_of_eq (lintegral_mono fun ω => ofReal_abs_integral_sub_le_lintegral _ _ _ (hf q) (hf q₀)) ?_
    exact regularizedGMC_lintegral_test_eq_reference P X hX Xc hXc _ r _
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ((hf q).sub (hf q₀))))
  have hsum := htest.add hfixed'
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) (fun q => ?_)
  exact (lintegral_ofReal_abs_sub_le_add P _
    (fun ω => ∫ x, f q₀ x ∂regularizedGMC P Xc (γ q) r ω) _
    (regularizedGMC_integral_measurable P X hX Xc hXc _ r _ (hf q)).aemeasurable
    (regularizedGMC_integral_measurable P X hX Xc hXc _ r _ (hf q₀)).aemeasurable).trans
      (add_le_add (hvar q) le_rfl)

/-- The bounded real test against the original circle cutoff measure. -/
def continuityCutoffTest {N : ℕ} (partition : GMCChartPartition)
    (r : ℝ) (c : ContinuityCoulombParameter N) (x : ℂ) : ℝ :=
  continuityFiniteCutoffTest partition r c x + continuityInfinityCutoffTest partition r c x⁻¹

theorem continuityCutoffTest_nonneg {N : ℕ} (partition : GMCChartPartition)
    (r : ℝ) (c : ContinuityCoulombParameter N) (x : ℂ) :
    0 ≤ continuityCutoffTest partition r c x :=
  add_nonneg (continuityFiniteCutoffTest_nonneg _ _ _ _)
    (continuityInfinityCutoffTest_nonneg _ _ _ _)

theorem continuityCutoffTest_measurable {N : ℕ} (partition : GMCChartPartition)
    (r : ℝ) (c : ContinuityCoulombParameter N) : Measurable (continuityCutoffTest partition r c) :=
  ((continuityFiniteCutoffTest_continuous partition r).comp
    (continuous_const.prodMk continuous_id)).measurable.add
    (((continuityInfinityCutoffTest_continuous partition r).comp
      (continuous_const.prodMk continuous_id)).measurable.comp measurable_inv)

/-- The real part of the cutoff mass `DOZZ.regularizedCoulombMass` is exactly the integral of its
bounded single-chart real test. This identity also respects the integral totalizations. -/
theorem regularizedCoulombMass_real_eq_integral_test
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (partition : GMCChartPartition) (r : ℝ) (c : ContinuityCoulombParameter N) (ω : Ω) :
    (regularizedCoulombMass P Xc c.1 partition c.2.2.1 c.2.1 c.2.2.2 r ω).toReal =
      ∫ x, continuityCutoffTest partition r c x ∂regularizedGMC P Xc c.1 r ω := by
  rw [regularizedCoulombMass_eq_lintegral P X hX Xc hXc]
  simp_rw [coulombCutoffWeight_eq_ofReal_continuityCutoffTest]
  change (∫⁻ x, ENNReal.ofReal (continuityCutoffTest partition r c x)
    ∂regularizedGMC P Xc c.1 r ω).toReal = _
  simpa [Function.comp_apply, ENNReal.toReal_ofReal (continuityCutoffTest_nonneg partition r c _)] using (integral_toReal
    (ENNReal.measurable_ofReal.comp (continuityCutoffTest_measurable partition r c)).aemeasurable
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).symm

/-- At a fixed cutoff, the actual chartwise Coulomb mass is continuous in all
couplings, roots and charges in `L¹(P)` on every compact parameter set. -/
theorem regularizedCoulombMass_L1_continuous_on_compact
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (partition : GMCChartPartition) (r : ℝ) (hr : 0 ≤ r)
    (S : Set (ContinuityCoulombParameter N)) (hS : IsCompact S) (c₀ : S) :
    Tendsto (fun c : S => ∫⁻ ω, ENNReal.ofReal
      |(regularizedCoulombMass P Xc c.val.1 partition c.val.2.2.1 c.val.2.1 c.val.2.2.2 r ω).toReal -
        (regularizedCoulombMass P Xc c₀.val.1 partition c₀.val.2.2.1 c₀.val.2.1 c₀.val.2.2.2 r ω).toReal|
        ∂P) (𝓝 c₀) (𝓝 0) := by
  obtain ⟨L, _hL0, hL⟩ := continuityCutoffTests_uniform_bound partition r S hS
  have h := regularizedGMC_testFamily_L1_continuous P X hX Xc hXc r hr
    (fun c : S => c.val.1) (continuous_fst.comp continuous_subtype_val)
    (continuityCutoffTest partition r ·.val)
    (continuityCutoffTest_measurable partition r ·.val) (by
      intro x
      exact ((continuityFiniteCutoffTest_continuous partition r).comp
        (continuous_subtype_val.prodMk continuous_const)).add
        ((continuityInfinityCutoffTest_continuous partition r).comp
          (continuous_subtype_val.prodMk continuous_const))) (2 * L) (by
      intro c x
      exact (abs_add_le _ _).trans (by grind)) c₀
  simpa [regularizedCoulombMass_real_eq_integral_test P X hX Xc hXc] using h

/-- The actual extended cutoff mass is measurable for every fixed parameter. -/
theorem continuity_regularizedCoulombMass_measurable
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (partition : GMCChartPartition) (r : ℝ) (c : ContinuityCoulombParameter N) :
    Measurable (fun ω => regularizedCoulombMass P Xc c.1 partition c.2.2.1 c.2.1 c.2.2.2 r ω) := by
  simpa [Function.comp_def, regularizedCoulombMass_eq_lintegral P X hX Xc hXc] using (Measure.measurable_lintegral
    (measurable_coulombCutoffWeight partition _ _ _ _ r)).comp
      (regularizedGMC_measurable P X hX Xc hXc _ r)

/-- The bounded chart tests make the actual cutoff mass finite almost surely. -/
theorem continuity_regularizedCoulombMass_finite_ae
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (partition : GMCChartPartition) (r : ℝ) (c : ContinuityCoulombParameter N) :
    ∀ᵐ ω ∂P, regularizedCoulombMass P Xc c.1 partition c.2.2.1 c.2.1 c.2.2.2 r ω ≠ ⊤ := by
  obtain ⟨L, _hL0, hL⟩ := continuityCutoffTests_uniform_bound partition r {c} isCompact_singleton
  have hb (x : ℂ) : continuityCutoffTest partition r c x ≤ 2 * L :=
    (le_abs_self _).trans ((abs_add_le _ _).trans (by
      grind))
  filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc c.1 r] with ω hω
  let _ : IsFiniteMeasure (regularizedGMC P Xc c.1 r ω) := hω
  rw [regularizedCoulombMass_eq_lintegral P X hX Xc hXc]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 2 * L))
    (measure_ne_top (regularizedGMC P Xc c.1 r ω) Set.univ)) ?_
  exact le_of_le_of_eq (lintegral_mono fun x => by
    rw [coulombCutoffWeight_eq_ofReal_continuityCutoffTest]
    bound) (lintegral_const _)

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-- Uniform approximation in probability by parameter-continuous random variables
preserves parameter continuity in probability. -/
theorem uniform_approximation_in_measure_continuous
    {Ω T : Type*} [MeasurableSpace Ω] [TopologicalSpace T]
    (P : Measure Ω) (F : ℝ → T → Ω → ℝ) (G : T → Ω → ℝ) (q₀ : T)
    (happrox : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun r => ⨆ q, P {ω | ε ≤ dist (F r q ω) (G q ω)}) atTop (𝓝 0))
    (hcont : ∀ r, 0 ≤ r → TendstoInMeasure P (F r) (𝓝 q₀) (F r q₀)) :
    TendstoInMeasure P G (𝓝 q₀) (G q₀) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ3 : 0 < δ / 3 := ENNReal.div_pos hδ.ne' (by norm_num)
  obtain ⟨r, hr, hr0⟩ := ((happrox (ε / 3) (by linarith)).eventually
    (Iio_mem_nhds hδ3) |>.and (eventually_ge_atTop 0)).exists
  filter_upwards [((tendstoInMeasure_iff_dist.mp (hcont r hr0)) (ε / 3) (by linarith)).eventually (Iio_mem_nhds hδ3)] with q hq
  have hset : {ω | ε ≤ dist (G q ω) (G q₀ ω)} ⊆
      ({ω | ε / 3 ≤ dist (F r q ω) (G q ω)} ∪
        {ω | ε / 3 ≤ dist (F r q ω) (F r q₀ ω)}) ∪
          {ω | ε / 3 ≤ dist (F r q₀ ω) (G q₀ ω)} := by
    intro ω hω
    have htri : dist (G q ω) (G q₀ ω) ≤ dist (F r q ω) (G q ω) +
        dist (F r q ω) (F r q₀ ω) + dist (F r q₀ ω) (G q₀ ω) := by
      trans dist (G q ω) (F r q ω) + dist (F r q ω) (G q₀ ω)
      · exact dist_triangle _ _ _
      rw [dist_comm, add_assoc]
      exact add_le_add le_rfl (dist_triangle _ _ _)
    rcases le_of_three_le_sum hω htri with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  refine le_trans (measure_mono hset) ?_
  refine le_trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) ?_
  exact le_of_le_of_eq (add_le_add
    (add_le_add ((le_iSup _ q).trans hr.le) hq.le) ((le_iSup _ q₀).trans hr.le)) (ENNReal.add_thirds δ)

/-- Subcritical root charges give a strictly positive finite actual Coulomb mass
on one probability-one event, independently of the chosen moment power. -/
theorem continuity_coulombMass_positive_finite_ae
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (z : Fin N → ℂ) (hz : Function.Injective z) (α : Fin N → ℝ) (αinf : ℝ)
    (hα : ∀ k, α k < Q γ) (hinf : αinf < Q γ) :
    ∀ᵐ ω ∂P, 0 < coulombMass γ (M ω) α z αinf ∧ coulombMass γ (M ω) α z αinf ≠ ⊤ := by
  let _ : IsProbabilityMeasure P := hX.1
  have e1 : ∀ᶠ t in 𝓝[>] 0, t ∈ Ioo 0 (4 / γ ^ 2) := Ioo_mem_nhdsGT (by positivity)
  have e2 : ∀ᶠ t in 𝓝[>] 0, t ∈ Ioo 0 (2 / γ * (Q γ - αinf)) :=
    Ioo_mem_nhdsGT (mul_pos (div_pos two_pos hγ) (sub_pos.mpr hinf))
  obtain ⟨t, ht⟩ := (e1.and (e2.and (eventually_all.mpr fun k => Ioo_mem_nhdsGT
    (mul_pos (div_pos two_pos hγ) (sub_pos.mpr (hα k)))))).exists
  have htfin := coulombMass_moment_lt_top_of_pos P X hX γ hγ hγ2 M hM z hz α αinf t
    ht.1.1 ht.1.2 (fun k => (ht.2.2 k).2) ht.2.1.2
  have hf : ∀ᵐ ω ∂P, coulombMass γ (M ω) α z αinf ≠ ⊤ := by
    filter_upwards [ae_lt_top' ((gmc_coulombMass_aemeasurable P X hX γ hγ hγ2 M hM α z αinf).pow_const t) htfin.ne] with ω hω htop
    rw [htop, ENNReal.top_rpow_of_pos ht.1.1] at hω
    exact lt_irrefl _ hω
  obtain ⟨hR, hzR⟩ := coulomb_exterior_radius_bounds z
  filter_upwards [hf, (gmc_ball_mass_pos_ae P X hX γ hγ hγ2 M hM
    (((1 + 2 * ∑ j, ‖z j‖ + 1 : ℝ)) : ℂ) (1 / 8) (by norm_num))] with ω hω hBω
  exact ⟨lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)).ne'
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by linarith) _)).ne').ne' hBω.ne')
    (coulombMass_ge_exterior_ball _ γ α z αinf hR hzR), hω⟩

/-- The exponent of the normalized insertion moment in the two sphere charts. -/
def continuityCoulombPower {N : ℕ} (c : ContinuityCoulombParameter N) : ℝ :=
  (2 * Q c.1 - (∑ k, c.2.2.1 k + c.2.2.2)) / c.1

/-- A uniform higher moment preserves expectations when both the nonnegative
random base and the real power vary, including through power zero. -/
theorem continuity_integral_varying_power
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : ℕ → Ω → ℝ≥0∞) (g : Ω → ℝ≥0∞) (p : ℕ → ℝ) (p₀ : ℝ)
    (hf : ∀ n, AEMeasurable (f n) P) (hg : AEMeasurable g P)
    (hfp : ∀ n, ∀ᵐ ω ∂P, f n ω ^ p n ≠ ⊤)
    (hgfin : ∀ᵐ ω ∂P, g ω ≠ ⊤) (hgpos : ∀ᵐ ω ∂P, g ω ≠ 0)
    (hconv : TendstoInMeasure P (fun n ω => (f n ω).toReal) atTop
      (fun ω => (g ω).toReal)) (hp : Tendsto p atTop (𝓝 p₀))
    (η : ℝ) (hη : 0 < η) (B : ℝ≥0∞) (hB : B < ⊤)
    (hbound : ∀ n, ∫⁻ ω, f n ω ^ ((1 + η) * p n) ∂P ≤ B) :
    Tendsto (fun n => (∫⁻ ω, f n ω ^ p n ∂P).toReal) atTop
      (𝓝 (∫⁻ ω, g ω ^ p₀ ∂P).toReal) := by
  /- Positive finite limits allow both the random base and the real exponent to
vary. In particular there is no restriction at exponent zero. -/
  have continuity_tendstoInMeasure_varying_rpow :
      TendstoInMeasure P (fun n ω => (f n ω ^ p n).toReal) atTop
        (fun ω => (g ω ^ p₀).toReal) := by
    rw [exists_seq_tendstoInMeasure_atTop_iff (fun n => ((hf n).pow_const (p n)).ennreal_toReal.aestronglyMeasurable)]
    intro ns hns
    obtain ⟨ns', hns', hae⟩ := (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hf n).ennreal_toReal.aestronglyMeasurable)).mp hconv ns hns
    refine ⟨ns', hns', ?_⟩
    filter_upwards [hae, hgfin, hgpos] with ω hω hfin hpos
    simpa [Function.comp_def, ← ENNReal.toReal_rpow] using (Real.continuousAt_rpow _
      (Or.inl (ENNReal.toReal_pos hpos hfin).ne')).tendsto.comp (hω.prodMk_nhds (hp.comp (hns.comp hns').tendsto_atTop))
  have hgp : ∀ᵐ ω ∂P, g ω ^ p₀ ≠ ⊤ := by
    filter_upwards [hgfin, hgpos] with ω hfin hpos
    exact ENNReal.rpow_ne_top_of_ne_zero hpos hfin
  obtain ⟨_hint, hlim⟩ := gmc_integral_limit_of_higher_moment P
    (fun n ω => (f n ω ^ p n).toReal) (fun ω => (g ω ^ p₀).toReal) (fun n => ((hf n).pow_const (p n)).ennreal_toReal.aestronglyMeasurable)
    (continuity_tendstoInMeasure_varying_rpow)
    (1 + η) (by linarith) B hB (by
      intro n
      refine (le_of_eq (lintegral_congr_ae ?_)).trans (hbound n)
      filter_upwards [hfp n] with ω hω
      rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω,
        ← ENNReal.rpow_mul, mul_comm (p n)])
  have hn (n : ℕ) :=
    (integral_toReal ((hf n).pow_const _)
      ((hfp n).mono fun _ h => h.lt_top)).symm
  simpa [hn, (integral_toReal (hg.pow_const p₀) (hgp.mono fun _ h => h.lt_top)).symm] using hlim

/-- Full joint continuity of the actual normalized Coulomb moment on compact
strict parameter sets, uniformly dominated by the cutoff estimate
`DOZZ.equatorGFF_extendedSeiberg_cutoff_UI`. -/
theorem continuity_coulomb_moment_on_compact
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (M : ℝ → Ω → Measure ℂ)
    (hM : ∀ γ ∈ Ioo (0 : ℝ) 2, IsGMCOf P X γ (M γ))
    (S : Set (ContinuityCoulombParameter N)) (hS : IsCompact S)
    (hadm : ∀ c ∈ S, 0 < c.1 ∧ c.1 < 2 ∧ Function.Injective c.2.1 ∧
      (∀ k, c.2.2.1 k < Q c.1) ∧ c.2.2.2 < Q c.1 ∧
      continuityCoulombPower c < 4 / c.1 ^ 2 ∧
      (∀ k, continuityCoulombPower c < 2 / c.1 * (Q c.1 - c.2.2.1 k)) ∧
      continuityCoulombPower c < 2 / c.1 * (Q c.1 - c.2.2.2)) :
    ContinuousOn (fun c => (∫⁻ ω,
      coulombMass c.1 (M c.1 ω) c.2.2.1 c.2.1 c.2.2.2 ^ continuityCoulombPower c ∂P).toReal) S := by
  /- The uniform higher cutoff moment passes to the actual singular masses.
Each parameter keeps its own Seiberg power; the bound is common over the compact set. -/
  have continuity_coulomb_higher_moment :
      ∃ η : ℝ, 0 < η ∧ ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ c ∈ S,
        ∫⁻ ω, coulombMass c.1 (M c.1 ω) c.2.2.1 c.2.1 c.2.2.2 ^
          ((1 + η) * continuityCoulombPower c) ∂P ≤ B := by
    let _ : IsProbabilityMeasure P := hX.1
    let partition := continuityChartPartition
    obtain ⟨hprob, η, hη, B, hB, hbound⟩ := equatorGFF_extendedSeiberg_cutoff_UI P X hX Xc hXc
      partition M hM S hS hadm
    refine ⟨η, hη, B, hB, fun c hc => ?_⟩
    obtain ⟨hγ, hγ2, hz, hα, hinf, _⟩ := hadm c hc
    have hconv : TendstoInMeasure P
        (fun r ω => (regularizedCoulombMass P Xc c.1 partition c.2.2.1 c.2.1 c.2.2.2 r ω).toReal)
        atTop (fun ω => (coulombMass c.1 (M c.1 ω) c.2.2.1 c.2.1 c.2.2.2).toReal) := by
      intro ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hprob ε hε)
        (fun _ => zero_le) (fun r => le_iSup_of_le c (le_iSup_of_le hc le_rfl))
    exact momentConv_lintegral_rpow_limit_le P
      (fun n : ℕ => regularizedCoulombMass P Xc c.1 partition c.2.2.1 c.2.1 c.2.2.2 n)
      (fun ω => coulombMass c.1 (M c.1 ω) c.2.2.1 c.2.1 c.2.2.2)
      (fun n => (continuity_regularizedCoulombMass_measurable P X hX Xc hXc partition n c).aemeasurable)
      (fun n => continuity_regularizedCoulombMass_finite_ae P X hX Xc hXc partition n c)
      ((continuity_coulombMass_positive_finite_ae P X hX c.1 hγ hγ2 (M c.1)
        (hM c.1 ⟨hγ, hγ2⟩) c.2.1 hz c.2.2.1 c.2.2.2 hα hinf).mono fun _ h => h.2) (hconv.comp tendsto_natCast_atTop_atTop)
      ((1 + η) * continuityCoulombPower c) B (fun n => hbound c hc n (Nat.cast_nonneg n))
  let _ : IsProbabilityMeasure P := hX.1
  obtain ⟨η, hη, B, hB, hb⟩ := continuity_coulomb_higher_moment
  let G : S → Ω → ℝ≥0∞ := fun c ω => coulombMass c.val.1 (M c.val.1 ω)
    c.val.2.2.1 c.val.2.1 c.val.2.2.2
  let p : S → ℝ := (continuityCoulombPower ·.val)
  have hm : ∀ c : S, AEMeasurable (G c) P := fun c =>
    gmc_coulombMass_aemeasurable P X hX c.val.1 (hadm c.val c.property).1
      (hadm c.val c.property).2.1 _ (hM _ ⟨(hadm c.val c.property).1,
        (hadm c.val c.property).2.1⟩) _ _ _
  have hf : ∀ c : S, ∀ᵐ ω ∂P, 0 < G c ω ∧ G c ω ≠ ⊤ := fun c =>
    continuity_coulombMass_positive_finite_ae P X hX _ (hadm c.val c.property).1
      (hadm c.val c.property).2.1 _ (hM _ ⟨(hadm c.val c.property).1,
        (hadm c.val c.property).2.1⟩) _ (hadm c.val c.property).2.2.1 _ _
      (hadm c.val c.property).2.2.2.1 (hadm c.val c.property).2.2.2.2.1
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro cs c₀ hcs
  apply continuity_integral_varying_power P (fun n => G (cs n)) (G c₀) (fun n => p (cs n)) (p c₀)
    (fun n => hm (cs n)) (hm c₀)
  · intro n
    filter_upwards [hf _] with ω hω
    exact ENNReal.rpow_ne_top_of_ne_zero hω.1.ne' hω.2
  · exact (hf c₀).mono fun _ h => h.2
  · exact (hf c₀).mono fun _ h => h.1.ne'
  · have coulombMass_continuous_in_measure_on_compact
        (hadm : ∀ c ∈ S, 0 < c.1 ∧ c.1 < 2 ∧ Function.Injective c.2.1 ∧
          (∀ k, c.2.2.1 k < Q c.1) ∧ c.2.2.2 < Q c.1) (c₀ : S) :
        TendstoInMeasure P (fun c => fun ω =>
          (coulombMass c.val.1 (M c.val.1 ω) c.val.2.2.1 c.val.2.1 c.val.2.2.2).toReal)
          (𝓝 c₀) (fun ω =>
            (coulombMass c₀.val.1 (M c₀.val.1 ω) c₀.val.2.2.1 c₀.val.2.1 c₀.val.2.2.2).toReal) := by
      let partition := continuityChartPartition
      let F : ℝ → S → Ω → ℝ := fun r c ω =>
        (regularizedCoulombMass P Xc c.val.1 partition c.val.2.2.1 c.val.2.1 c.val.2.2.2 r ω).toReal
      have hFm : ∀ r c, Measurable (F r c) := fun r c => by
        simp only [F, regularizedCoulombMass_real_eq_integral_test P X hX Xc hXc]
        exact DOZZ.Assembly.regularizedGMC_integral_measurable P X hX Xc hXc _ r _
          (continuityCutoffTest_measurable partition r c.val)
      apply uniform_approximation_in_measure_continuous P F _ c₀
      · intro ε hε
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (regularizedCoulombMass_tendstoInProbability_uniform P X hX Xc hXc
          partition M hM S hS hadm (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε))
          (fun _ => zero_le) (fun r => iSup_le fun (c : S) => ?_)
        refine le_iSup_of_le c.val (le_iSup_of_le c.property ?_)
        apply measure_mono
        intro ω hω
        change _ ≤ edist (F r c ω)
          (coulombMass c.val.1 (M c.val.1 ω) c.val.2.2.1 c.val.2.1 c.val.2.2.2).toReal
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal hω
      · intro r hr
        exact DOZZ.Assembly.tendstoInMeasure_of_tendsto_lintegral_ofReal_abs P (F r) (F r c₀)
          (fun c => (hFm r c).aestronglyMeasurable) (hFm r c₀).aestronglyMeasurable
          (regularizedCoulombMass_L1_continuous_on_compact P X hX Xc hXc partition r hr S hS c₀)
    exact (coulombMass_continuous_in_measure_on_compact
      (fun c hc => ⟨(hadm c hc).1, (hadm c hc).2.1, (hadm c hc).2.2.1,
        (hadm c hc).2.2.2.1, (hadm c hc).2.2.2.2.1⟩) c₀).comp hcs
  · refine (Continuous.tendsto ?_ c₀).comp hcs
    unfold p continuityCoulombPower Q
    fun_prop (disch := intro c; exact (hadm c.val c.property).1.ne')
  · exact hη
  · exact hB
  · exact fun n => hb _ (cs n).property

/-- The source frame has three finite roots and the fourth charge at infinity. -/
theorem fourPointMoment_jointly_continuous_parameters
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : ℝ → Ω → Measure ℂ) (z : ℂ) (hz : z ≠ 0 ∧ z ≠ 1)
    (K : Set (ℝ × (Fin 4 → ℝ))) (hK : IsCompact K)
    (hKdom : ∀ q ∈ K, 0 < q.1 ∧ q.1 < 2 ∧ ExtendedSeibergN q.1 q.2)
    (hX : IsEquatorGFF P X) (hM : ∀ q ∈ K, IsGMCOf P X q.1 (M q.1)) :
    ContinuousOn (fun q =>
      (∫⁻ ω, ENNReal.rpow
        (coulombMass q.1 (M q.1 ω) ![q.2 0, q.2 1, q.2 2] ![z, 0, 1] (q.2 3))
        (-nPointSExp q.1 q.2) ∂P).toReal) K := by
  classical
  obtain ⟨Mfam, hMf, hMeq⟩ := extendGMCFamily_on_compact P X hX M K hM
  obtain ⟨Xc, hXc⟩ := exists_equatorGFF_circle_average_witness X hX
  let J : (ℝ × (Fin 4 → ℝ)) → ContinuityCoulombParameter 3 :=
    fun q => (q.1, (![z, 0, 1], ![q.2 0, q.2 1, q.2 2], q.2 3))
  have hJ : Continuous J := by fun_prop
  have hp (q : ℝ × (Fin 4 → ℝ)) : continuityCoulombPower (J q) = -nPointSExp q.1 q.2 := by
    simp [continuityCoulombPower, J, nPointSExp, Fin.sum_univ_three, Fin.sum_univ_four]
    ring
  have hz' : Function.Injective (![z, 0, 1]) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hadm : ∀ c ∈ J '' K, 0 < c.1 ∧ c.1 < 2 ∧ Function.Injective c.2.1 ∧
      (∀ k, c.2.2.1 k < Q c.1) ∧ c.2.2.2 < Q c.1 ∧
      continuityCoulombPower c < 4 / c.1 ^ 2 ∧
      (∀ k, continuityCoulombPower c < 2 / c.1 * (Q c.1 - c.2.2.1 k)) ∧
      continuityCoulombPower c < 2 / c.1 * (Q c.1 - c.2.2.2) := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨hγ, hγ2, hα, hbulk, hroot⟩ := hKdom q hq
    refine ⟨hγ, hγ2, hz', ?_, hα 3, ?_, ?_, ?_⟩
    · intro k
      fin_cases k
      · exact hα 0
      · exact hα 1
      · exact hα 2
    · simpa [hp, J] using hbulk
    · intro k
      rw [hp]
      fin_cases k
      · exact hroot 0
      · exact hroot 1
      · exact hroot 2
    · simpa [hp, J] using hroot 3
  apply ((continuity_coulomb_moment_on_compact P X hX Xc hXc Mfam hMf
    _ (hK.image hJ) hadm).comp hJ.continuousOn (mapsTo_image J K)).congr
  intro q hq
  simp only [Function.comp_apply, J, hp, hMeq q hq]
  rfl

/-- The empty infinity insertion satisfies a weaker bound than the bulk bound. -/
theorem continuity_infinity_bound {γ p : ℝ} (hγ : 0 < γ)
    (hp : p < 4 / γ ^ 2) : p < 2 / γ * (Q γ - 0) := by
  have he : 2 / γ * (Q γ - 0) = 4 / γ ^ 2 + 1 := by
    unfold Q
    field_simp
    ring
  linarith

/-- Joint continuity of the normalized unit-volume moments on the literal domain of
`DOZZ.unitVolumeNPoint_jointly_continuous_parameters`. -/
theorem unitVolumeNPoint_jointly_continuous_parameters
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 3 ≤ N)
    (P : Measure Ω) (X : Ω → Distr) (M : ℝ → Ω → Measure ℂ)
    (z : Fin N → ℂ) (hz : ∀ i j, i ≠ j → z i ≠ z j)
    (K : Set (ℝ × (Fin N → ℝ))) (hK : IsCompact K)
    (hKdom : ∀ q ∈ K, 0 < q.1 ∧ q.1 < 2 ∧ ExtendedSeibergN q.1 q.2)
    (hX : IsEquatorGFF P X)
    (hM : ∀ q ∈ K, IsGMCOf P X q.1 (M q.1)) :
    ContinuousOn (fun q => unitVolumeNPointCorrelation P (M q.1) q.1 q.2 z) K := by
  classical
  /- The finite-position prefactor is continuous in all charges at distinct roots. -/
  have continuity_finite_prefactor : Continuous (nPointCoulombPrefactor · z) := by
    classical
    apply continuous_finsetProd
    intro i _
    apply continuous_finsetProd
    intro j _
    by_cases hij : i < j
    · simp only [ite_eq_left hij]
      apply (Real.continuous_const_rpow (norm_ne_zero_iff.mpr
        (sub_ne_zero.mpr (hz i j (ne_of_lt hij))))).comp
      fun_prop
    · simp only [ite_eq_right hij]
      exact continuous_const
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hN
  obtain ⟨Mfam, hMf, hMeq⟩ := extendGMCFamily_on_compact P X hX M K hM
  obtain ⟨Xc, hXc⟩ := exists_equatorGFF_circle_average_witness X hX
  let J : (ℝ × (Fin (3 + n) → ℝ)) → ContinuityCoulombParameter (3 + n) :=
    fun q => (q.1, (z, q.2, 0))
  have hJ : Continuous J := by fun_prop
  have hp (q : ℝ × (Fin (3 + n) → ℝ)) : continuityCoulombPower (J q) = -nPointSExp q.1 q.2 := by
    simp only [continuityCoulombPower, J, nPointSExp, add_zero]
    ring
  have hadm : ∀ c ∈ J '' K, 0 < c.1 ∧ c.1 < 2 ∧ Function.Injective c.2.1 ∧
      (∀ k, c.2.2.1 k < Q c.1) ∧ c.2.2.2 < Q c.1 ∧
      continuityCoulombPower c < 4 / c.1 ^ 2 ∧
      (∀ k, continuityCoulombPower c < 2 / c.1 * (Q c.1 - c.2.2.1 k)) ∧
      continuityCoulombPower c < 2 / c.1 * (Q c.1 - c.2.2.2) := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨hγ, hγ2, hα, hbulk, hroot⟩ := hKdom q hq
    refine ⟨hγ, hγ2, (by
      intro i j hij
      by_contra hne
      exact hz i j hne hij), hα, ?_, ?_, ?_, ?_⟩
    · unfold Q
      positivity
    · simpa [hp, J] using hbulk
    · simpa [hp, J] using hroot
    · simpa [hp, J] using continuity_infinity_bound hγ hbulk
  have hm' : ContinuousOn (fun q => (∫⁻ ω,
      coulombMass q.1 (M q.1 ω) q.2 z 0 ^ (-nPointSExp q.1 q.2) ∂P).toReal) K := by
    apply ((continuity_coulomb_moment_on_compact P X hX Xc hXc Mfam hMf
      _ (hK.image hJ) hadm).comp hJ.continuousOn (mapsTo_image J K)).congr
    intro q hq
    simp only [Function.comp_apply, J, hp, hMeq q hq]
  exact ((continuousOn_const.div continuous_fst.continuousOn (fun q hq => (hKdom q hq).1.ne')).mul ((continuity_finite_prefactor).comp continuous_snd).continuousOn).mul hm'

end DOZZ.Proofs
