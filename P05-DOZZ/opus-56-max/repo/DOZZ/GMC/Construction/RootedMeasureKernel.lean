module

public import DOZZ.GMC.Moments.InversionKernelLaw
public import DOZZ.GMC.Moments.InversionAnnularUniqueness
public import DOZZ.GMC.Assembly.CircleIntensity
public import DOZZ.GMC.Assembly.CutoffIntegral
public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.Construction.RootedContinuousCutoff
public import DOZZ.GMC.Moments.InversionCircleJointLaw
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.GMC.Moments.WeightedCutoffSubunit
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import DOZZ.GMC.EquatorGFFChaosTransport
public import DOZZ.GMC.Annulus.ReferenceIntensity
public import DOZZ.GMC.SharpMoments.ExteriorScale
import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.GMC.Moments.WeightedDyadic
public import DOZZ.GMC.Construction.GMCRootedIdentity
public import DOZZ.GMC.Annulus.PositiveBase
public import DOZZ.GMC.Annulus.CutoffScale
public import DOZZ.GMC.Moments.WeightedCutoffPositiveSubunit
public import DOZZ.Statements.Complex.RealUpperTail
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import DOZZ.GFFStructure.CircleCovariance
public import DOZZ.GFFStructure.CirclePotential
public import DOZZ.GMC.FieldGaussianCommonScalar

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Metric Topology
open scoped Distributions ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {k : ℕ} {P : Measure Ω}
  {P' : Measure Ω'} (n : ℕ) {X : Ω → Distr} (α : ℝ) {f : ℕ → Ω → ℝ≥0∞} [IsProbabilityMeasure P']
  {g : Ω → ℝ≥0∞} {Xc : Ω → ℂ → ℝ → ℝ} {dens : ℂ → ℝ} {U : Set ℂ} {ε₀ ε₁ : ℝ} (γ : ℝ)
  {Y : Ω → ℝ → ℂ → ℝ} {p : ℝ} {Z : Ω' → ℝ → ℂ → ℝ} {M : Ω → Measure ℂ} {R r t : ℝ}
  [IsFiniteMeasure (logRegularizationReference U dens)] {C : ℝ≥0∞} {p' : ℝ} {m : ℕ}

/-- Equal field laws at the cutoff imply equal finite vectors of admissible chaos test masses.
The normalization variances are equal by the same field-law hypothesis. -/
theorem admissibleLogChaos_cutoff_vector_law_of_fdd [IsProbabilityMeasure P] (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (hZ : IsAdmissibleLogRegularization P' U dens ε₁ Z) {f : Fin m → BoundedContinuousFunction ℂ ℝ} (hfc : ∀ j, HasCompactSupport (f j)) (hfU : ∀ j, tsupport (f j) ⊆ U) (hrY : Real.exp (-r) ≤ ε₀) (hrZ : Real.exp (-r) ≤ ε₁) (hfdd : ∀ n (xs : Fin n → ℂ),
      P.map (fun ω i => Y ω (Real.exp (-r)) (xs i)) =
      P'.map  fun ω i => Z ω (Real.exp (-r)) (xs i) ) :
    P.map (fun ω j => regularizedLogChaosTestMass P U dens Y γ r ω (f j)) =
      P'.map  fun ω j => regularizedLogChaosTestMass P' U dens Z γ r ω (f j)  := by
  let ε := Real.exp (-r)
  have hv x : (∫ ω, Y ω ε x ^ 2 ∂P) = ∫ ω, Z ω ε x ^ 2 ∂P' := by
    have hMY : Measurable (fun ω (i : Fin 1) => Y ω ε x) :=
      measurable_pi_iff.mpr (fun i => (hY.measurableAtScale ε).comp
        (measurable_id.prodMk measurable_const))
    have hMZ : Measurable (fun ω (i : Fin 1) => Z ω ε x) :=
      measurable_pi_iff.mpr (fun i => (hZ.measurableAtScale ε).comp
        (measurable_id.prodMk measurable_const))
    have ht := congrArg (fun μ  => ∫ v, (v 0) ^ 2 ∂μ)
      (hfdd 1 fun _ => x)
    rw [integral_map hMY.aemeasurable ((measurable_pi_apply 0).pow_const 2).aestronglyMeasurable,
      integral_map hMZ.aemeasurable ((measurable_pi_apply 0).pow_const 2).aestronglyMeasurable] at ht
    assumption
  let variance (x : ℂ) := ∫ ω, Y ω ε x ^ 2 ∂P
  have hvariance : Measurable variance := by
    simpa only [variance, gaussianVariance, gaussianCovariance, pow_two] using (admissibleLogRegularization_variance_measurable    (Y := Y) P hY ε)
  let ν : FiniteMeasure ℂ := ⟨logRegularizationReference U dens, inferInstance⟩
  let z : Fin m → ℂ → ℝ → ℝ := fun j x t => f j x *
    Real.exp (γ * t - γ ^ 2 / 2 * variance x)
  have hz j : Measurable (fun p : ℂ × ℝ => z j p.1 p.2) := by
    fun_prop
  have hiY j  := Assembly.admissibleCutoff_integrand_integrable_ae   (dens := dens) (ε₀ := ε₀) (Y := Y) hY _ (hfc j) γ (hfU j) r hrY _ (by fun_prop) ((f j).norm_coe_le_norm) fun x => image_eq_zero_of_notMem_tsupport
  have hiZ j : ∀ᵐ ω ∂P', Integrable (fun x => z j x (Z ω ε x)) ν := by
    simpa only [z, variance, hv, ν, FiniteMeasure.toMeasure_mk] using (Assembly.admissibleCutoff_integrand_integrable_ae  (U := U) (dens := dens) (ε₀ := ε₁) (Y := Z) hZ _ (hfc j) γ (hfU j) r hrZ _ (by fun_prop) ((f j).norm_coe_le_norm) fun x => image_eq_zero_of_notMem_tsupport)
  simpa only [z, variance, ν, ε, FiniteMeasure.toMeasure_mk, regularizedLogChaosTestMass, hv] using (spatialIntegral_vector_law_of_fdd_finite (ν := ν)  _ (hY.measurableAtScale ε) (hZ.measurableAtScale ε) hz hiY hiZ hfdd)

/-- Equal finite-dimensional laws of admissible fields pass to finite vectors of their
limiting chaos test integrals. -/
theorem admissibleLogChaos_limit_vector_law_of_fdd [IsProbabilityMeasure P] (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (hZ : IsAdmissibleLogRegularization P' U dens ε₁ Z) {N : Ω' → Measure ℂ} (hM : IsAdmissibleGMCVersion P U dens Y γ M) (hN : IsAdmissibleGMCVersion P' U dens Z γ N) (hfdd : ∀ ε, 0 < ε → ε ≤ min ε₀ ε₁ → ∀ n (xs : Fin n → ℂ),
      P.map (fun ω i => Y ω ε (xs i)) = P'.map  fun ω i => Z ω ε (xs i) ) {f : Fin m → BoundedContinuousFunction ℂ ℝ} (hfc : ∀ j, HasCompactSupport (f j)) (hfU : ∀ j, tsupport (f j) ⊆ U) :
    P.map (fun ω j => ∫ x, f j x ∂M ω) = P'.map  fun ω j => ∫ x, f j x ∂N ω  := by
  obtain ⟨L, hL⟩ := eventually_atTop.mp ((Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (lt_min hY.cutoffPositive hZ.cutoffPositive)))
  let t : ℕ → ℝ := fun n => (L + n : ℕ)
  have ht : Tendsto t atTop atTop := by
    simpa only [Nat.add_comm, Function.comp_def] using tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat L)
  have hb n  := (hL _ (Nat.le_add_right L n)).le
  have hmY r j : Measurable (fun ω => regularizedLogChaosTestMass P U dens Y γ r ω _) :=
    Assembly.admissibleCutoffIntegral_measurable r (f j).continuous.measurable hY γ
  have hmZ r j : Measurable (fun ω => regularizedLogChaosTestMass P' U dens Z γ r ω _) :=
    Assembly.admissibleCutoffIntegral_measurable r (f j).continuous.measurable hZ γ
  apply gmc_limit_test_vector_law (fun n ω j => regularizedLogChaosTestMass P U dens Y γ (t n) ω (f j)) fun n ω j => regularizedLogChaosTestMass P' U dens Z γ (t n) ω (f j)
  · fun_prop
  · fun_prop
  · apply AEMeasurable.of_eval
    intro j
    exact ((hM.2.2.2 _ (hfc j) (hfU j)).aestronglyMeasurable
      fun r => (hmY ..).aestronglyMeasurable).aemeasurable
  · apply AEMeasurable.of_eval
    intro j
    exact ((hN.2.2.2 _ (hfc j) (hfU j)).aestronglyMeasurable
      fun r => (hmZ ..).aestronglyMeasurable).aemeasurable
  · intro n
    exact admissibleLogChaos_cutoff_vector_law_of_fdd γ hY hZ hfc hfU ((hb n).trans (by simp)) ((hb n).trans (by simp)) (hfdd _ (Real.exp_pos _) (hb n))
  · intro j
    exact (hM.2.2.2 _ (hfc j) (hfU j)).comp ht
  · intro j
    exact (hN.2.2.2 _ (hfc j) (hfU j)).comp ht

/-- Every finite vector of compact annular test integrals of an arbitrary GMC has the same
law after inversion. No preferred version of the chaos is used. -/
theorem gmc_inversion_annular_test_vector_law (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (hM : IsGMCOf P X γ M) (hUopen : IsOpen U) {m : ℝ} (hm : 0 < m) (hR : 0 ≤ R) (hU : ∀ x ∈ U, 2 * m ≤ ‖x‖ ∧ ‖x‖ ≤ R) (f : Fin k → BoundedContinuousFunction ℂ ℝ) (hfc : ∀ j, HasCompactSupport (f j : ℂ → ℝ)) (hfU : ∀ j, tsupport (f j : ℂ → ℝ) ⊆ U) :
    P.map (fun ω j => ∫ x, f j x ∂(M ω).map (fun z : ℂ => z⁻¹)) =
      P.map (fun ω j => ∫ x, f j x ∂M ω) := by
  let  := hX.1
  obtain ⟨Xc, hXc, _hconv⟩ := hM.2
  obtain ⟨g, hg, Z, N, hgap, hmem, hlim, hZ, hN, hNae⟩ :=
    isGMCOf_inversion_annular_version hX hXc γ hm hR hγ hγ2 hM hUopen hU
  obtain ⟨A, hA, _hAfin, hAae⟩ :=
    isGMCOf_restrict_admissible_version hX hXc hγ hγ2 hM hUopen
  let : IsFiniteMeasure gmcReferenceMeasure := ⟨lt_top_iff_ne_top.mpr gmcReferenceMeasure_univ_ne_top⟩
  let : IsFiniteMeasure (logRegularizationReference U fun x => normPlus x ^ (-4 : ℝ)) := by
    rw [show logRegularizationReference U _ =
      gmcReferenceMeasure.restrict U by
        rw [logRegularizationReference_restrict_of_subset _ hUopen.measurableSet (subset_univ _)]
        simp only [logRegularizationReference, Measure.restrict_univ, gmcReferenceMeasure]]
    infer_instance
  have hfdd ε (_hε : 0 < ε) (_hεb : ε ≤ min (min (m / 2) 1) 1) n (xs : Fin n → ℂ) :
      P.map _ =
      P.map (fun ω i => Xc ω (xs i) (Real.log _)) := inversionCircle_fdd_law hX (fun i ω => Z ω (xs i) (Real.log (1 / ε))) (fun i => hmem _ _) (fun i => g (xs i, Real.log (1 / ε))) (fun i => hg _) (fun i => hlim _) hX hXc _ (fun i => hgap _)
  have heq μ j  :=
    integral_restrict_eq_integral_of_zero_on_compl μ hUopen.measurableSet (boundedContinuousFunction_eq_zero_off_tsupport_subset (hfU j))
  exact (Measure.map_congr (by
      filter_upwards [hNae] with ω hω
      grind)).symm.trans ((admissibleLogChaos_limit_vector_law_of_fdd γ hZ (isCircleAverage_admissible hX hXc hUopen) hN hA hfdd hfc hfU).trans (Measure.map_congr (by
      filter_upwards [hAae] with ω hω
      grind)))

/-- A compact cutoff vanishing near zero and tending to one at every nonzero point. -/
def gmcInversionCutoff (n : ℕ) : BoundedContinuousFunction ℂ ℝ := by
  let b : ContDiffBump (0 : ℂ) := ⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩
  let c : ContDiffBump (0 : ℂ) := ⟨1 / ((n : ℝ) + 2), 2 / ((n : ℝ) + 2), by positivity,
    by apply div_lt_div_of_pos_right (by norm_num) (by positivity)⟩
  exact BoundedContinuousFunction.ofNormedAddCommGroup (fun x => b x * (1 - c x))
    (b.continuous.mul (continuous_const.sub c.continuous)) 1 (by
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg b.nonneg (sub_nonneg.mpr c.le_one))]
      exact (mul_le_of_le_one_right b.nonneg (sub_le_self _ c.nonneg)).trans b.le_one)

/-- The exhaustion cutoffs are nonnegative and bounded by one. -/
theorem gmcInversionCutoff_bounds (x : ℂ) :
    0 ≤ gmcInversionCutoff n x ∧ gmcInversionCutoff n x ≤ 1 := by
  let b : ContDiffBump (0 : ℂ) := ⟨n + 1, n + 2, by positivity, by linarith⟩
  let c : ContDiffBump (0 : ℂ) := ⟨1 / (n + 2), 2 / (n + 2), by positivity,
    by bound⟩
  exact ⟨mul_nonneg b.nonneg (sub_nonneg.mpr c.le_one),
    (mul_le_of_le_one_right b.nonneg (sub_le_self _ c.nonneg)).trans b.le_one⟩

/-- The support stays inside a closed bounded annulus. -/
theorem gmcInversionCutoff_support_bounds :
    ∀ x ∈ tsupport (gmcInversionCutoff n),
      1 / (n + 2) ≤ ‖x‖ ∧ ‖x‖ ≤ n + 2 := by
  let b : ContDiffBump (0 : ℂ) := ⟨n + 1, n + 2, by positivity, by linarith⟩
  let c : ContDiffBump (0 : ℂ) := ⟨1 / (n + 2), 2 / (n + 2), by positivity,
    by bound⟩
  intro x hx
  have hlo := (show tsupport _ ⊆
      (ball (0 : ℂ) (1 / (n + 2)))ᶜ by
      apply closure_minimal _ isOpen_ball.isClosed_compl
      intro x hx hxball
      exact hx (by dsimp only; rw [c.one_of_mem_closedBall (ball_subset_closedBall hxball)]; simp)) (tsupport_mul_subset_right hx)
  have hhi := tsupport_mul_subset_left hx
  rw [b.tsupport_eq] at hhi
  exact ⟨by simp_all,
    by simpa using hhi⟩

/-- Annular truncation converges in integral for every bounded continuous test. -/
theorem inversion_cutoff_integral_tendsto {μ : Measure ℂ} [IsFiniteMeasure μ] (hzero : μ {0} = 0) {f : BoundedContinuousFunction ℂ ℝ} :
    Tendsto (fun n => ∫ x, f x * gmcInversionCutoff n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hne : ∀ᵐ x ∂μ, x ≠ 0 := by
    rw [ae_iff]
    simp_all
  apply tendsto_integral_of_dominated_convergence (bound := fun _ : ℂ => ‖f‖)
  · fun_prop
  · fun_prop
  · intro n
    exact Filter.Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs (gmcInversionCutoff n x), abs_of_nonneg (gmcInversionCutoff_bounds ..).1]
      exact (mul_le_of_le_one_right (norm_nonneg _) (gmcInversionCutoff_bounds ..).2).trans (BoundedContinuousFunction.norm_coe_le_norm ..)
  · filter_upwards [hne] with x hx
    simpa using tendsto_const_nhds.mul (show Tendsto (fun n => gmcInversionCutoff n x) atTop (𝓝 1) by
        let b : ℕ → ContDiffBump (0 : ℂ) := fun n =>
          ⟨n + 1, n + 2, by positivity, by linarith⟩
        let c : ℕ → ContDiffBump (0 : ℂ) := fun n =>
          ⟨1 / (n + 2), 2 / (n + 2), by positivity,
            by bound⟩
        have hb : ∀ᶠ n : ℕ in atTop, ‖x‖ ≤ n + 1 := by
          filter_upwards [tendsto_natCast_atTop_atTop.eventually
              (eventually_ge_atTop ‖x‖)] with n hn
          linarith
        apply Tendsto.congr' _ tendsto_const_nhds
        filter_upwards [hb, (show Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 2)) atTop _ by
            convert (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp
              (tendsto_add_atTop_nat 2) using 1
            grind).eventually (gt_mem_nhds (norm_pos_iff.mpr hx))] with n hn hm
        have hb1  := (b n).one_of_mem_closedBall (by
          simpa using hn)
        have hc0  := image_eq_zero_of_notMem_tsupport (by
          rw [(c n).tsupport_eq]
          simpa using hm)
        change 1 = b n x * (1 - c n x)
        grind)

/-- Multiplying a bounded test by the cutoff puts it in an open bounded annulus. -/
theorem gmcInversionCutoff_test_annular (f : BoundedContinuousFunction ℂ ℝ) :
    HasCompactSupport (f * gmcInversionCutoff n : ℂ → ℝ) ∧
    tsupport (f * gmcInversionCutoff n : ℂ → ℝ) ⊆
      {x  | 1 / (2 * (n + 2)) < ‖x‖ ∧ ‖x‖ < n + 3} := by
  refine ⟨(show HasCompactSupport _ by
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) _)
      intro x hx
      simpa using (gmcInversionCutoff_support_bounds n x (subset_tsupport _ hx)).2).mul_left, ?_⟩
  intro x hx
  have h := gmcInversionCutoff_support_bounds n x (tsupport_mul_subset_right hx)
  constructor
  · apply lt_of_lt_of_le _ h.1
    apply one_div_lt_one_div_of_lt
    · positivity
    linarith
  linarith

/-- Bounded continuous integrals are measurable for measurable finite random measures. -/
theorem finiteMeasure_bcf_integral_measurable (hM : Measurable M) (hfin : ∀ ω, IsFiniteMeasure (M ω)) (f : BoundedContinuousFunction ℂ ℝ) :
    Measurable  fun ω => ∫ x, f x ∂M ω  := by
  let  := hfin
  have h : Measurable  fun ω =>
      (∫⁻ x,  f.nnrealPart x  ∂M ω).toReal -
      (∫⁻ x,  (-f).nnrealPart x  ∂M ω).toReal  := by
    fun_prop
  simpa only [BoundedContinuousFunction.integral_eq_integral_nnrealPart_sub, BoundedContinuousFunction.toReal_lintegral_coe_eq_integral] using h

variable (hX : IsEquatorGFF P X) (hXc : IsCircleAverage P X Xc) (hγ : 0 < γ)
  (hgfin : ∀ᵐ ω ∂P, g ω ≠ ⊤) (hγ2 : γ < 2) (hM : IsGMCOf P X γ M) (ht : 0 < t) (hp : 0 < p)
  (hR : 0 < R) (hmeas : Measurable M) (hC : C ≠ ⊤)

include hX hγ hγ2 hM hmeas

/-- Inversion preserves every bounded continuous test vector of a measurable GMC version. -/
theorem gmc_inversion_test_vector_law {f : Fin k → BoundedContinuousFunction ℂ ℝ} :
    P.map (fun ω j => ∫ x, f j x ∂(M ω).map  fun z  => z⁻¹ ) =
      P.map  fun ω j => ∫ x, f j x ∂M ω  := by
  let  := hX.1
  let N ω := (M ω).map fun z  => z⁻¹
  have hNmeas  := (Measure.measurable_map _ measurable_inv).comp hmeas
  have hNfin ω : IsFiniteMeasure (N ω) := by
    let := hM.1 ω
    infer_instance
  let q n j := f j * gmcInversionCutoff n
  have hqm n j := finiteMeasure_bcf_integral_measurable  hmeas hM.1 (q n j)
  have hqn n j := finiteMeasure_bcf_integral_measurable  hNmeas hNfin (q n j)
  have hzero := gmc_atomless_at_zero_of_isGMCOf     hγ hX hγ2 hM
  have hNzero : ∀ᵐ ω ∂P, N ω {0} = 0 := by
    filter_upwards [hzero] with ω hω
    rw [Measure.map_apply measurable_inv (measurableSet_singleton 0)]
    simp_all
  apply gmc_limit_test_vector_law  (fun n ω j => ∫ x, q n j x ∂N ω) fun n ω j => ∫ x, q n j x ∂M ω
  · intro n; exact (measurable_pi_iff.mpr (hqn n)).aemeasurable
  · intro n; exact (measurable_pi_iff.mpr (hqm n)).aemeasurable
  · exact (measurable_pi_iff.mpr fun j =>
     finiteMeasure_bcf_integral_measurable  hNmeas hNfin (f j)).aemeasurable
  · exact (measurable_pi_iff.mpr fun j =>
     finiteMeasure_bcf_integral_measurable  hmeas hM.1 (f j)).aemeasurable
  · intro n
    apply gmc_inversion_annular_test_vector_law    (U := ({x  | 1 / (2 * (n + 2)) < ‖x‖ ∧ ‖x‖ < n + 3})) (m := 1 / (4 * ((n : ℝ) + 2))) (R := (n : ℝ) + 3) γ hX hγ hγ2 hM (isOpen_lt continuous_const continuous_norm |>.inter
        (isOpen_lt continuous_norm continuous_const)) (by positivity) (by positivity)
    · intro x hx
      constructor
      · have he : 2 * (1 / (4 * ((n : ℝ) + 2))) = 1 / (2 * ((n : ℝ) + 2)) := by
          grind
        grind
      grind
    · exact fun j => (gmcInversionCutoff_test_annular n (f j)).1
    · exact fun j => (gmcInversionCutoff_test_annular n (f j)).2
  · intro j
    apply tendstoInMeasure_of_tendsto_ae fun n => (hqn ..).aestronglyMeasurable
    filter_upwards [hNzero] with ω hω
    let := hNfin ω
    exact inversion_cutoff_integral_tendsto hω
  · intro j
    apply tendstoInMeasure_of_tendsto_ae fun n => (hqm ..).aestronglyMeasurable
    filter_upwards [hzero] with ω hω
    let := hM.1 ω
    exact inversion_cutoff_integral_tendsto hω

/-- Inversion preserves finite vectors of open-set masses of a measurable GMC. -/
theorem gmc_inversion_open_mass_fintype_law {ι : Type*} [Fintype ι] {U : ι → Set ℂ} (hU : ∀ j, IsOpen (U j)) :
    P.map (fun ω j => (M ω).map (fun z  => z⁻¹) (U j)) =
      P.map  fun ω j => M ω (U j)  := by
  classical
  let  := hX.1
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let N ω := (M ω).map fun z  => z⁻¹
  have hNmeas  := (Measure.measurable_map _ measurable_inv).comp hmeas
  have hNfin ω : IsFiniteMeasure (N ω) := by
    let := hM.1 ω
    infer_instance
  let q n j := gmcOpenApprox (U (e j)) (hU (e j)) n
  let A ω j := (N ω (U (e j))).toReal
  let B ω j := (M ω (U (e j))).toReal
  have hA : Measurable A := measurable_pi_iff.mpr fun j =>
    ((Measure.measurable_coe (hU _).measurableSet).comp hNmeas).ennreal_toReal
  have hB : Measurable B := measurable_pi_iff.mpr fun j =>
    ((Measure.measurable_coe (hU _).measurableSet).comp hmeas).ennreal_toReal
  have hqn n j := finiteMeasure_bcf_integral_measurable  hNmeas hNfin (q n j)
  have hqm n j := finiteMeasure_bcf_integral_measurable  hmeas hM.1 (q n j)
  have hlaw : P.map A = P.map B := by
    apply gmc_limit_test_vector_law   (fun n ω j => ∫ x, q n j x ∂N ω) fun n ω j => ∫ x, q n j x ∂M ω
    · intro n; exact (measurable_pi_iff.mpr (hqn n)).aemeasurable
    · intro n; exact (measurable_pi_iff.mpr (hqm n)).aemeasurable
    · fun_prop
    · fun_prop
    · intro n
      apply gmc_inversion_test_vector_law <;> assumption
    · intro j
      apply tendstoInMeasure_of_tendsto_ae fun n => (hqn ..).aestronglyMeasurable
      grind [Filter.Eventually.of_forall, gmcOpenApprox_integral_tendsto]
    · intro j
      apply tendstoInMeasure_of_tendsto_ae fun n => (hqm ..).aestronglyMeasurable
      exact Filter.Eventually.of_forall fun ω => by
        let := hM.1 ω
        exact gmcOpenApprox_integral_tendsto (hU _)
  let post := fun v : Fin (Fintype.card ι) → ℝ =>
    fun j : ι => ENNReal.ofReal (v (e.symm j))
  have hp : Measurable post := by fun_prop
  have heA : post ∘ A = fun ω j => N ω (U j) := by
    funext ω j
    simp [post, A]
  have heB : post ∘ B = fun ω j => M ω (U j) := by
    funext ω j
    simp only [post, B, Function.comp_apply, Equiv.apply_symm_apply]
    let := hM.1 ω
    simp
  exact Eq.trans (by grind [Measure.map_map]) ((congrArg (Measure.map post) hlaw).trans (by grind [Measure.map_map]))

omit hX hγ hγ2 hM hmeas

include hC in
/-- A finite bound on a negative-order moment makes every negative-order power almost surely
finite, i.e. makes the variable almost surely nonzero. -/
theorem momentConv_ae_rpow_ne_top_of_neg {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) {s : ℝ} (hr : r < 0) (hs : s < 0) (hbound : ∫⁻ ω, f ω ^ s ∂P ≤ C) : ∀ᵐ ω ∂P, f ω ^ r ≠ ⊤ := by
  filter_upwards [ ae_lt_top' (hf.pow_const s) (ne_top_of_le_ne_top hC hbound) ] with ω hω
  intro hx
  rcases ENNReal.rpow_eq_top_iff.mp hx with ⟨h0, -⟩ | ⟨-, hpos⟩
  · simp_all
  grind

include hgfin in
/-- Fatou for extended powers: a uniform bound on `∫⁻ (f n) ^ r` passes to a limit in measure of the
real parts, for every real order `r`. -/
theorem momentConv_lintegral_rpow_limit_le (hf : ∀ n, AEMeasurable (f n) P) (hfin : ∀ n, ∀ᵐ ω ∂P, f n ω ≠ ⊤) (hconv : TendstoInMeasure P (fun n ω => (f n ω).toReal) atTop  fun ω => (g ω).toReal ) (hbound : ∀ n, ∫⁻ ω, f n ω ^ r ∂P ≤ C) :
    ∫⁻ ω, g ω ^ r ∂P ≤ C := by
  have hae n : (fun ω => ENNReal.rpow (ENNReal.ofReal (max (f n ω).toReal 0)) r) =ᵐ[P]
      fun ω => f n ω ^ r := by
    filter_upwards [hfin n] with ω hω
    simp_all
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (lintegral_ennreal_rpow_le_of_tendstoInMeasure  C hconv (fun n => ((hf n).pow_const r).congr (hae n).symm) (by simp) fun n => (lintegral_congr_ae (hae n)).trans_le (hbound n))
  filter_upwards [hgfin] with ω hω
  simp_all

/-- Pointwise, `x ≤ 1 + x ^ q` for every exponent `q ≥ 1`. -/
theorem momentConv_le_one_add_rpow {x : ℝ≥0∞} {q : ℝ} (hq : 1 ≤ q) : x ≤ 1 + x ^ q := by
  rcases le_total x 1 with hx | hx
  · exact hx.trans le_self_add
  · exact ((ENNReal.rpow_one x).symm.trans_le (ENNReal.rpow_le_rpow_of_exponent_le hx hq)).trans le_add_self

/-- The extended moment of a variable with almost surely finite power is the lift of the Bochner
integral of the real part of that power, whenever the latter is integrable. -/
theorem momentConv_lintegral_eq_ofReal_integral {f : Ω → ℝ≥0∞} (hfr : ∀ᵐ ω ∂P, f ω ^ r ≠ ⊤) (hint : Integrable (fun ω => (f ω ^ r).toReal) P) :
    ∫⁻ ω, f ω ^ r ∂P = ENNReal.ofReal (∫ ω, (f ω ^ r).toReal ∂P) := by
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
  exact lintegral_congr_ae (hfr.mono fun ω h => (ENNReal.ofReal_toReal h).symm)

include hC hgfin

/-- Moment convergence once the powers of order `p` are known to be almost surely finite. -/
theorem momentConv_tendsto_of_rpow_ne_top [IsProbabilityMeasure P] (hf : ∀ n, AEMeasurable (f n) P) (hconv : TendstoInMeasure P (fun n ω => (f n ω).toReal) atTop  fun ω => (g ω).toReal ) (hp : p ≠ 0) (hq : 1 < p' / p) (hbound : ∀ n, ∫⁻ ω, f n ω ^ p' ∂P ≤ C) (hfp : ∀ n, ∀ᵐ ω ∂P, f n ω ^ p ≠ ⊤) (hgp : ∀ᵐ ω ∂P, g ω ^ p ≠ ⊤) :
    Tendsto (fun n => ∫⁻ ω, f n ω ^ p ∂P) atTop (𝓝 (∫⁻ ω, g ω ^ p ∂P)) := by
  have hFm n : AEMeasurable (fun ω => (f n ω ^ p).toReal) P := ENNReal.measurable_toReal.comp_aemeasurable (by fun_prop)
  have hFq n : ∫⁻ ω, ‖(f n ω ^ p).toReal‖ₑ ^ (p' / p) ∂P ≤ C := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hbound n)
    filter_upwards [hfp n] with ω hω
    simp_all [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp]
  obtain ⟨hGint, hlim⟩ := gmc_integral_limit_of_higher_moment (fun n => (hFm n).aestronglyMeasurable) (show TendstoInMeasure P _ atTop  fun ω => (g ω ^ p).toReal  by
      have hpow n : AEStronglyMeasurable (fun ω => (f n ω ^ p).toReal) P := (ENNReal.measurable_toReal.comp_aemeasurable (by fun_prop)).aestronglyMeasurable
      rw [exists_seq_tendstoInMeasure_atTop_iff hpow]
      intro ns hns
      obtain ⟨ns', hns', hae⟩ := (exists_seq_tendstoInMeasure_atTop_iff fun n =>
    (ENNReal.measurable_toReal.comp_aemeasurable (hf n)).aestronglyMeasurable).mp hconv ns hns
      refine ⟨ns', hns', ?_⟩
      filter_upwards [hae, hgfin, hgp] with ω hω hω1 hω2
      have h : Tendsto (fun i =>  (f ..).toReal  ^ p) atTop _ :=
        (show ContinuousAt (fun t : ℝ => t ^ p) _ by
          refine Real.continuousAt_rpow_const _ _ ?_
          rcases le_or_gt 0 p with hr | hr
          · grind
          · refine Or.inl fun h0 => hω2 ?_
            have hx0 :  g ω  = 0 := by
              rcases (ENNReal.toReal_eq_zero_iff (g ω)).mp h0 with h | h
              · assumption
              grind
            simp_all).tendsto.comp hω
      grind [ENNReal.toReal_rpow]) _ hq hC.lt_top hFq
  rw [funext fun n => momentConv_lintegral_eq_ofReal_integral (hfp n) ((fun n =>
                      show Integrable (fun ω => (f n ω ^ p).toReal) P by
      refine ⟨(hFm n).aestronglyMeasurable, ?_⟩
      show ∫⁻ ω, ‖(fun ω => (f n ω ^ p).toReal) ω‖ₑ ∂P < ⊤
      exact ((lintegral_mono fun ω => momentConv_le_one_add_rpow hq.le).trans_eq (by simp)).trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, lt_of_le_of_lt (hFq n) hC.lt_top⟩) ) n), momentConv_lintegral_eq_ofReal_integral hgp hGint]
  exact (ENNReal.continuous_ofReal.tendsto _).comp hlim

/-- Moments of order `p` converge along a sequence converging in measure, provided a moment of an
order `p'` beyond `p` (larger if `p > 0`, smaller if `p < 0`) is uniformly bounded. -/
theorem lintegral_rpow_tendsto_of_uniform_moment [IsProbabilityMeasure P] (hf : ∀ n, AEMeasurable (f n) P) (hg : AEMeasurable g P) (hfin : ∀ n, ∀ᵐ ω ∂P, f n ω ≠ ⊤) (hconv : TendstoInMeasure P (fun n ω => (f n ω).toReal) atTop  fun ω => (g ω).toReal ) (hp :  0 < p ∧ p < p'  ∨  p' < p ∧ p < 0 ) (hbound : ∀ n, ∫⁻ ω, f n ω ^ p' ∂P ≤ C) :
    Tendsto (fun n => ∫⁻ ω, f n ω ^ p ∂P) atTop (𝓝 (∫⁻ ω, g ω ^ p ∂P)) := by
  rcases hp with ⟨hp0, hpp'⟩ | ⟨hp'p, hp0⟩
  · refine momentConv_tendsto_of_rpow_ne_top hgfin hC hf hconv hp0.ne' ((one_lt_div hp0).mpr hpp') hbound (fun n => ?_) ?_
    · filter_upwards [hfin n] with ω hω
      exact ENNReal.rpow_ne_top_of_nonneg hp0.le hω
    · filter_upwards [hgfin] with ω hω
      exact ENNReal.rpow_ne_top_of_nonneg hp0.le hω
  · have hp'0  := hp'p.trans hp0
    exact momentConv_tendsto_of_rpow_ne_top hgfin hC hf hconv hp0.ne ((one_lt_div_of_neg hp0).mpr hp'p) hbound (fun n => momentConv_ae_rpow_ne_top_of_neg hC (hf n) hp0 hp'0 (hbound n)) (momentConv_ae_rpow_ne_top_of_neg hC hg hp0 hp'0 (momentConv_lintegral_rpow_limit_le hgfin hf hfin hconv hbound))

omit hC hgfin

include ht in
/-- A quantitative moment bound for a series with geometrically decaying moments. -/
theorem lintegral_tsum_rpow_le_of_geometric (hf : ∀ n, AEMeasurable (f n) P) {K q : ℝ≥0∞} (hbound : ∀ n, ∫⁻ ω, f n ω ^ t ∂P ≤ K * q ^ n) :
    ∫⁻ ω, (∑' n, f n ω) ^ t ∂P ≤ K * ((1 - q ^ (1 / max 1 t)) ^ (max 1 t))⁻¹ := by
  rcases le_or_gt t 1 with ht1 | ht1
  · rw [max_eq_left ht1, div_one, ENNReal.rpow_one, ENNReal.rpow_one]
    exact ((lintegral_mono fun ω => ennreal_rpow_tsum_le_tsum_rpow _ ht ht1).trans_eq (lintegral_tsum fun n => (hf n).pow_const t)).trans ((ENNReal.tsum_le_tsum hbound).trans_eq (by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]))
  · rw [max_eq_right ht1.le]
    have hinv  := one_div_pos.2 ht
    have hroot n  :=
      (ENNReal.rpow_le_rpow (hbound n) hinv.le).trans_eq ((ENNReal.mul_rpow_of_nonneg _ _ hinv.le).trans (by rw [weightedDyadicSum_pow_rpow_comm]))
    calc _ ≤ _ := (DOZZ.Proofs.lintegral_tsum_rpow_le_root_moments_power f t ht1.le hf).trans ((ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum hroot) ht.le).trans_eq (by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]))
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ ht.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel ht.ne', ENNReal.rpow_one, ENNReal.inv_rpow]

/-- The dyadic exterior annuli `2ⁿ R₀ ≤ |x| < 2ⁿ⁺¹ R₀`. -/
def exteriorAnnulus (R0 : ℝ) (n : ℕ) : Set ℂ :=
  {x : ℂ | 2 ^ n * R0 ≤ ‖x‖ ∧ ‖x‖ < 2 ^ (n + 1) * R0}

theorem measurableSet_exteriorAnnulus (R0 : ℝ) (n : ℕ) :
    MeasurableSet (exteriorAnnulus R0 n) :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)

include hX ht hXc in
/-- Exterior cutoff moments of a power weight, uniformly in the cutoff. -/
theorem cutoff_exterior_power_moment_le {R0 : ℝ} (hR0 : 2 ≤ R0) {β : ℝ} (hβ : 0 ≤ β) {K0 : ℝ≥0∞} (hK0 : ∀ r' , 0 ≤ r' →
      ∫⁻ ω, regularizedGMC P Xc γ r' ω (exteriorAnnulus R0 0) ^ t ∂P ≤ K0) (hr : 0 ≤ r) :
    ∫⁻ ω, (∫⁻ x in {x  | R0 ≤ ‖x‖}, ENNReal.ofReal (‖x‖ ^ β)
        ∂regularizedGMC P Xc γ r ω) ^ t ∂P ≤
      ENNReal.ofReal ((2 * R0) ^ (β * t)) * K0 *
        ((1 - ENNReal.ofReal ((1 / 2) ^ (2 * t + γ ^ 2 * t / 2 - γ ^ 2 * t ^ 2 / 2 - β * t)) ^
          (1 / max 1 t)) ^  max 1 t )⁻¹ := by
  have hR0pos : 0 < R0 := by linarith
  set ζ : ℝ := 2 * t + γ ^ 2 * t / 2 - γ ^ 2 * t ^ 2 / 2 - β * t with hζ
  set A : ℕ → Set ℂ := exteriorAnnulus R0 with hA
  set f : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal ((2 ^ (n + 1) * R0) ^ β) * regularizedGMC P Xc γ r ω (A n) with hf
  have hAm : ∀ n, MeasurableSet (A n) := measurableSet_exteriorAnnulus R0
  exact (lintegral_mono fun ω => ENNReal.rpow_le_rpow ((show ∀ ω, (∫⁻ x in {x  | R0 ≤ ‖x‖}, ENNReal.ofReal (‖x‖ ^ β)
      ∂regularizedGMC P Xc γ r ω) ≤ ∑' n, f n ω by
      intro ω
      rw [← show (⋃ n, exteriorAnnulus R0 n) = {x  | R0 ≤ ‖x‖} by
          ext x
          simp
          constructor
          · rintro ⟨n, hn1, _⟩
            exact le_trans (le_mul_of_one_le_left hR0pos.le (one_le_pow₀ (by norm_num))) hn1
          · intro hx
            obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near ((one_le_div hR0pos).mpr hx)
              (by norm_num : (1 : ℝ) < 2)
            refine ⟨n, ?_, ?_⟩
            · rwa [le_div_iff₀ hR0pos] at hn1
            · rwa [div_lt_iff₀ hR0pos] at hn2, lintegral_iUnion hAm (by
          intro m n hmn
          rw [Function.onFun, Set.disjoint_left]
          intro x hxm hxn
          rcases lt_or_gt_of_ne hmn with h | h
          · have hle : (2 : ℝ) ^ (m + 1) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) h
            have := hxm.2
            have := hxn.1
            nlinarith
          · have hle : (2 : ℝ) ^ (n + 1) ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) h
            have := hxn.2
            have := hxm.1
            nlinarith)]
      refine ENNReal.tsum_le_tsum fun n => ?_
      exact LE.le.trans_eq (by
              refine setLIntegral_mono' (hAm n) fun x hx => ENNReal.ofReal_le_ofReal ?_
              exact Real.rpow_le_rpow (norm_nonneg _) hx.2.le hβ) (setLIntegral_const ..)) ω) ht.le).trans (lintegral_tsum_rpow_le_of_geometric (f := f) ht (fun n =>
                                                                                                              aemeasurable_const.mul (((Measure.measurable_coe (hAm n)).comp
                                                                                                                (regularizedGMC_measurable γ r hX hXc)).aemeasurable)) (by
      intro n
      have hc : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have hscale := cutoff_exterior_scale_moment_eq γ hX hXc hr (hAm 0) measurable_const t hc (fun x hx => le_trans hR0 (by simpa using hx.1)) ⟨1, fun _ => le_rfl⟩
      have hone (μ : Measure ℂ) (S : _) : (∫⁻ y in S, ((fun _ : ℂ => (1 : ℝ≥0)) y : _) ∂μ) = μ S := by simp
      simp only [hone] at hscale
      rw [← show exteriorAnnulus R0 n = {y  | ((((2 : ℝ) ^ n : ℝ)) : ℂ)⁻¹ * y ∈ exteriorAnnulus R0 0} by
          ext y
          change  2 ^ n * R0 ≤ _ ∧ _ < 2 ^ _ * R0  ↔
             2 ^ 0 * R0 ≤ _ ∧
              _ < 2 ^ _ * R0 
          rw [show ‖( ((2 : ℝ) ^ n : ℝ)  : ℂ)⁻¹ * y‖ = ‖y‖ / 2 ^ n by simp [inv_mul_eq_div], pow_zero, one_mul, zero_add, pow_one, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
          have hpow : (2 : ℝ) ^ (n + 1) * R0 = 2 * R0 * 2 ^ n := by ring
          grind] at hscale
      calc _
          = ENNReal.ofReal ((2 ^ (n + 1) * R0) ^ β) ^ t *
              ∫⁻ ω, regularizedGMC P Xc γ r ω (A n) ^ t ∂P := by
            have hMm : AEMeasurable (fun ω => regularizedGMC P Xc γ r ω _ ^ t) P :=
              ((Measure.measurable_coe (hAm n)).comp
                (regularizedGMC_measurable γ r hX hXc)).aemeasurable.pow_const t
            rw [lintegral_congr fun ω => ENNReal.mul_rpow_of_nonneg _ _ ht.le,
              lintegral_const_mul'' _ hMm]
        _ = ENNReal.ofReal ((2 ^ (n + 1) * R0) ^ β) ^ t *
              (ENNReal.ofReal ((2 ^ n) ^ (-2 * t) * Real.exp (γ ^ 2 * Real.log (2 ^ n) / 2 *
                (t ^ 2 - t))) *
                ∫⁻ ω, regularizedGMC P Xc γ (r + Real.log (2 ^ n)) ω (A 0) ^ t ∂P) := by
            grind
        _ ≤ ENNReal.ofReal ((2 ^ (n + 1) * R0) ^ β) ^ t *
              (ENNReal.ofReal ((2 ^ n) ^ (-2 * t) * Real.exp (γ ^ 2 * Real.log (2 ^ n) / 2 *
                (t ^ 2 - t))) * K0) := by
            bound
        _ = _ := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) ht.le, ← mul_assoc,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
              show ((2 ^ (n + 1) * R0) ^ β) ^ t * ((2 ^ n : ℝ) ^ (-2 * t) * Real.exp _) = (2 * R0) ^ (β * t) * ((1 / 2 : ℝ) ^ (2 * t + γ ^ 2 * t / 2 - γ ^ 2 * t ^ 2 / 2 - β * t)) ^ n by
                have h2n : (0 : ℝ) < 2 ^ n := by positivity
                rw [show (2 : ℝ) ^ (n + 1) * R0 = 2 * R0 * 2 ^ n by ring, ← Real.rpow_mul (by positivity), Real.mul_rpow (by positivity) h2n.le, show Real.exp _ =
                    (2 ^ n) ^ (γ ^ 2 * (t ^ 2 - t) / 2) by
                    rw [Real.rpow_def_of_pos h2n]
                    ring_nf, show ((1 / 2 : ℝ) ^ (2 * t + γ ^ 2 * t / 2 - γ ^ 2 * t ^ 2 / 2 - β * t)) ^ n =
                    (2 ^ n : ℝ) ^ (-(2 * t + γ ^ 2 * t / 2 - γ ^ 2 * t ^ 2 / 2 - β * t)) by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div,
                      Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast _ n,
                      ← Real.rpow_mul (by norm_num)]
                    ring_nf, mul_assoc, ← Real.rpow_add h2n, ← Real.rpow_add h2n]
                ring_nf, ENNReal.ofReal_mul (by positivity)]
            ring))

include hp

theorem ennreal_lintegral_rpow_const_mul_root_eq {c : ℝ≥0∞} (hc : c < ⊤) {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) (hfmom :  ∫⁻ ω, ENNReal.rpow (f ω) p ∂P  < ⊤) :
    (∫⁻ ω, ENNReal.rpow (c * f ω) p ∂P) ^ (1 / p) =
      c * (∫⁻ ω, ENNReal.rpow (f ω) p ∂P) ^ (1 / p) := by
  have hfactor :
       ∫⁻ ω, ENNReal.rpow .. ∂P  =
        c ^ p * ∫⁻ ω, ENNReal.rpow .. ∂P := Eq.trans (by
                                                   apply lintegral_congr
                                                   intro ω
                                                   exact ENNReal.mul_rpow_of_nonneg c _ hp.le) (lintegral_const_mul'' _ (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hf))
  rw [hfactor, ENNReal.mul_rpow_of_ne_top (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg hp.le hc.ne)).ne hfmom.ne, show (c ^ p) ^ (1 / p) = c by
      rw [← ENNReal.rpow_mul, show p * (1 / p) = 1 by field_simp]
      simp]

/-- Extracting a positive real scale from an `ENNReal` moment root. -/
theorem ennreal_root_mul_ofReal_rpow_eq (hC : C < ⊤) {a : ℝ} (xi : ℝ) (ha : 0 < a) :
    (C * ENNReal.ofReal (a ^ xi)) ^ (1 / p) =
      C ^ (1 / p) * ENNReal.ofReal (a ^ (xi / p)) := by
  calc
    _ = C ^ (1 / p) * ENNReal.rpow (ENNReal.ofReal (a ^ xi)) (1 / p) :=
      ENNReal.mul_rpow_of_ne_top hC.ne ENNReal.ofReal_ne_top _
    _ = C ^ (1 / p) * ENNReal.ofReal ((a ^ xi) ^ (1 / p)) := by
      grind [ennreal_ofReal_rpow_of_pos, Real.rpow_pos_of_pos]
    _ = _ := by
      grind [Real.rpow_mul]

include hγ

theorem weighted_cutoff_rpow_exponent_relation :
    -γ * α + (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p =
      weightedCutoffMomentScaleExponent γ α p / p := by
  dsimp [weightedCutoffMomentScaleExponent, Q]
  grind

include hR

theorem weighted_cutoff_shell_rpow_identity :
     cutoffDyadicBallRadius R (n + 1)  ^ (-γ * α) *
      (cutoffDyadicBallRadius R n / (1 / 8)) ^
        ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p) =
      (2 / (1 / 8)) ^
          ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p) *
        R ^ (weightedCutoffMomentScaleExponent γ α p / p) *
          ((1 / 2) ^ (weightedCutoffMomentScaleExponent γ α p / p)) ^ (n + 1) := by
  let ρ  := cutoffDyadicBallRadius R (n + 1)
  have hρ : 0 < ρ := by dsimp [ρ, cutoffDyadicBallRadius]; positivity
  have hstep : cutoffDyadicBallRadius R n = 2 * ρ := by
    grind [cutoffDyadicBallRadius]
  have hrel := weighted_cutoff_rpow_exponent_relation α γ hγ hp
  calc
    _ = ρ ^ (-γ * α) *
        ((2 / (1 / 8)) ^
          ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p) *
          ρ ^ ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p)) := by
      grind [Real.mul_rpow]
    _ = (2 / (1 / 8)) ^
          ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p) *
        ρ ^ (weightedCutoffMomentScaleExponent γ α p / p) := by
      grind [Real.rpow_add]
    _ = (2 / (1 / 8)) ^
          ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p) *
        (R ^ (weightedCutoffMomentScaleExponent γ α p / p) *
          ((1 / 2) ^ (weightedCutoffMomentScaleExponent γ α p / p)) ^ (n + 1)) := by
      rw [show ρ = R * (1 / 2 : ℝ) ^ (n + 1) by
          grind [cutoffDyadicBallRadius, inv_pow], Real.mul_rpow hR.le (by positivity), ← Real.rpow_natCast_mul (by norm_num) _
          _, show ((n + 1 : ℕ) : ℝ) *
          (weightedCutoffMomentScaleExponent γ α p / p) =
           weightedCutoffMomentScaleExponent γ α p / p  * (n + 1 : ℕ) by ring,
        Real.rpow_mul_natCast (by norm_num)]
    _ = _ := by ring

omit hp

include hX hXc in
/-- For `p ≥ 1`, the positive-charge cutoff moment is bounded by the finite sum of the `Lᵖ`
sizes of its core and dyadic shell masses. This is the form used with the first induction-step
ball bound to sum the shells uniformly in the cutoff. -/
theorem cutoffWeightedGmcBallMoment_positive_lp_shell_bound (hα : 0 < α) (z : ℂ) {δ : ℝ} {N : ℕ} (hδ : 0 < δ) (hNlo : cutoffDyadicBallRadius R (N + 1) ≤ δ) (hp : 1 ≤ p) :
    (∫⁻ ω, ENNReal.rpow (cutoffWeightedGmcBallMass P Xc γ α z R δ ω) p ∂P) ^
        (1 / p) ≤
      (∫⁻ ω, (ENNReal.ofReal (δ ^ (-γ * α)) *
        regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z δ)) ^ p ∂P) ^
          (1 / p) +
      ∑ n ∈ Finset.range (N + 1),
        (∫⁻ ω, (cutoffDyadicBallWeight γ α R N n *
          regularizedGMC P Xc γ (Real.log (1 / δ)) ω
            (Metric.ball z (cutoffDyadicBallRadius R n))) ^ p ∂P) ^ (1 / p) := by
  classical
  let core (ω : Ω) := ENNReal.ofReal (δ ^ (-γ * α)) *
regularizedGMC P Xc γ (Real.log (1 / δ)) ω (Metric.ball z δ)
  let shell : ℕ → Ω → ℝ≥0∞ := fun n ω => cutoffDyadicBallWeight γ α R N n *
    regularizedGMC P Xc γ (Real.log (1 / δ)) ω
      (Metric.ball z (cutoffDyadicBallRadius R n))
  let term (i : Option ℕ) (ω : Ω) := match i with
                                     | none => core ω
                                     | some n => shell n ω
  let indices  :=
    insert none ((Finset.range (N + 1)).image some)
  have hcoreMeas : AEMeasurable core P := aemeasurable_const.mul (regularizedGMC_mass_aemeasurable γ _ hX hXc Metric.isOpen_ball.measurableSet)
  have hshellMeas n : AEMeasurable (shell n) P := aemeasurable_const.mul (regularizedGMC_mass_aemeasurable γ _ hX hXc Metric.isOpen_ball.measurableSet)
  have htsum ω :
      (∑' n , if n ≤ N then
        ENNReal.ofReal ( cutoffDyadicBallRadius R (n + 1)  ^ (-γ * α)) *
          regularizedGMC P Xc γ (Real.log (1 / δ)) ω
            (Metric.ball z (cutoffDyadicBallRadius R n)) else 0) =
        ∑ n ∈ Finset.range (N + 1), shell n ω := by
    rw [tsum_eq_sum ]
    · apply Finset.sum_congr rfl
      simp [shell, cutoffDyadicBallWeight]
    grind
  have hdecomp ω :
      cutoffWeightedGmcBallMass P Xc γ α z R δ ω ≤
        core ω + ∑ n ∈ Finset.range (N + 1), shell n ω := by
    have h := cutoffWeightedGmcBallMass_le_positive_dyadic_cover z hγ hα hR (regularizedGMC P Xc γ (Real.log (1 / δ)) ω) hδ hNlo
    rw [htsum ω] at h
    assumption
  have hpoint ω :
      ENNReal.rpow (cutoffWeightedGmcBallMass P Xc γ α z R δ ω) p ≤
        ENNReal.rpow (∑ i ∈ indices, term i ω) p := by
    rw [show ∀ ω, ∑ i ∈ indices, term i ω =
      core ω + ∑ n ∈ Finset.range (N + 1), shell n ω by
        simp [indices, term]]
    apply ENNReal.rpow_le_rpow <;> grind
  exact LE.le.trans (by
          apply ENNReal.rpow_le_rpow
          · exact lintegral_mono hpoint
          positivity) ((ennreal_lintegral_rpow_finset_sum_root_le indices term hp (by
      intro i hi
      cases i with
      | none => assumption
      | some n => fun_prop)).trans_eq (by simp [indices, term, core, shell]))

omit hγ hR

/-- The scale-free dyadic shell coefficient for a positive insertion, with a chosen uniform
annular exponent margin. -/
def cutoffWeightedPositiveScaleRootBoundConstant
    (A : ℝ≥0∞) (γ p ε : ℝ) : ℝ≥0∞ :=
  A * (ENNReal.ofReal (((1 / 8 : ℝ)⁻¹) ^
      ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p)) +
    ENNReal.ofReal ((2 / (1 / 8 : ℝ)) ^
      ((2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) / p)) *
      ENNReal.ofReal ((1 / 2 : ℝ) ^ ε) *
      (1 - ENNReal.ofReal ((1 / 2 : ℝ) ^ ε))⁻¹)

include hX hXc in
/-- Moving the center to the origin costs a single finite factor on compact families.
No moment admissibility is required for this comparison. -/
theorem cutoffWeightedGmcBallMoment_translate_compact {Γ : Set ℝ} (hΓ : IsCompact Γ) {T : Set (ℝ × ℝ)} (hT : IsCompact T) {K : Set ℂ} (hK : IsCompact K) :
    ∃ C , 0 < C ∧ ∀ γ ∈ Γ, ∀ t ∈ T, ∀ z ∈ K, ∀ ρ δ ,
      0 < ρ → ρ ≤ 1 / 2 → 0 < δ → δ ≤ ρ →
       ∫⁻ ω, cutoffWeightedGmcBallMass P Xc γ t.1 z ρ δ ω ^ t.2 ∂P  ≤
        ENNReal.ofReal C *
          ∫⁻ ω, cutoffWeightedGmcBallMass P Xc γ t.1 0 ρ δ ω ^ t.2 ∂P := by
  classical
  rcases Set.eq_empty_or_nonempty K with hKe | hKn
  · refine ⟨1, by norm_num, ?_⟩
    grind
  rcases Set.eq_empty_or_nonempty (Γ ×ˢ T) with hUe | hUn
  · refine ⟨1, by norm_num, ?_⟩
    intro γ hγ t ht
    have : (γ, t) ∈ Γ ×ˢ T := ⟨hγ, ht⟩
    grind
  obtain ⟨zmax, hzmax, hzbound⟩ := hK.exists_isMaxOn hKn continuous_norm.continuousOn
  let B  := ‖zmax‖ + 1
  have hB : 0 ≤ B := by positivity
  have hB1 : 0 < 1 + B := by linarith
  let f (u : ℝ ×  ℝ × ℝ) := Real.exp (u.1 ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + B))) / 2 *
                              |u.2.2 ^ 2 - u.2.2|) * ((1 + B) ^ 4) ^ |u.2.2|
  have hbase  := ne_of_gt (pow_pos hB1 4)
  obtain ⟨umax, humax, hmax⟩ := (hΓ.prod hT).exists_isMaxOn hUn (show Continuous f by fun_prop).continuousOn
  refine ⟨f umax, by positivity, ?_⟩
  intro γ hγ t ht z hz ρ δ hρ hρhalf hδ hδρ
  have hcmp :  ∫⁻ ω, cutoffWeightedGmcBallMass P Xc γ t.1 z ρ δ ω ^ t.2 ∂P  ≤ ENNReal.ofReal (Real.exp (γ ^ 2 * (2 * (Real.log 3 + 2 * Real.log (1 + B))) / 2 * |t.2 ^ 2 - t.2|)) * ENNReal.ofReal ((1 + B) ^ 4) ^ |t.2| * ∫⁻ ω, cutoffWeightedGmcBallMass P Xc γ t.1 (0 : ℂ) ρ δ ω ^ t.2 ∂P := by
      let f (s : ℝ) := ((s + δ) ^ (-γ * t.1)).toNNReal
      have hf : ContinuousOn f (Set.Icc 0 ρ) := by
        apply continuous_real_toNNReal.comp_continuousOn
        apply ContinuousOn.rpow_const
        · fun_prop
        grind
      obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn
        (Set.nonempty_Icc.mpr hρ.le) hf
      let w (y : ℂ) := f (min ‖y‖ ρ)
      have hw : Measurable w := by
        fun_prop
      have hwb y : w y ≤ f s := by
        apply hmax <;> grind
      have heq a ω :
           ∫⁻ x in Metric.ball a ρ,  w (x - a) 
            ∂regularizedGMC P Xc γ (Real.log (1 / δ)) ω  =
          cutoffWeightedGmcBallMass P Xc γ t.1 a ρ δ ω := by
        apply setLIntegral_congr_fun Metric.isOpen_ball.measurableSet
        intro x hx
        have hx' : ‖x - a‖ < ρ := by grind [Metric.mem_ball, dist_eq_norm]
        simp [w, f, min_eq_left hx'.le, ENNReal.ofReal]
      have hr : 0 ≤ Real.log (1 / δ) :=
        Real.log_nonneg (by rw [one_div]; exact one_le_inv₀ hδ |>.mpr (by linarith))
      simpa only [heq] using cutoff_translate_moment_le γ hX hXc hr _ z hB ρ hw t.2 (by bound) (by bound) _ hwb
  rw [show ENNReal.ofReal _ * ENNReal.ofReal _ ^ |t.2| =
      ENNReal.ofReal (f (γ, t)) by
      grind [ENNReal.ofReal_rpow_of_pos, pow_pos, ENNReal.ofReal_mul, Real.exp_nonneg]] at hcmp
  apply hcmp.trans
  apply mul_le_mul_left
  exact ENNReal.ofReal_le_ofReal (hmax ⟨hγ, ht⟩)

/-- Integrating a jointly measurable function against a measurable family of finite measures
is measurable; the masses of the family need not have a common bound. -/
theorem measurable_lintegral_finite_family {U E : Type*} [MeasurableSpace U] [MeasurableSpace E] {μ : U → Measure E} (hμ : Measurable μ) (hfinite : ∀ u, IsFiniteMeasure (μ u)) {f : U × E → ℝ≥0∞} (hf : Measurable f) :
    Measurable  fun u => ∫⁻ x, f (u, x) ∂μ u  := by
  let κ : Kernel .. := ⟨μ, hμ⟩
  let F  := SimpleFunc.eapprox f
  have heq u x : ⨆ n, F n _  = _ := SimpleFunc.iSup_eapprox_apply hf (u, x)
  simp_rw [← heq]
  have hi u :  ∫⁻ x, ⨆ n, F n (u, x) ∂μ u  =
      ⨆ n, ∫⁻ x, F n (u, x) ∂μ u := by
    rw [lintegral_iSup]
    · fun_prop
    · exact fun i j hij x => SimpleFunc.monotone_eapprox f hij (u, x)
  simp_rw [hi]
  refine Measurable.iSup fun n => ?_
  refine SimpleFunc.induction
     ?_ ?_ (F n)
  · intro c t ht
    simp
    rw [← Function.const_def, show (fun u => ∫⁻ x, t.indicator _ _ ∂μ u) =
        fun u => c * μ u _ by
        funext u
        exact lintegral_indicator_const_comp  measurable_prodMk_left ht c]
    exact Measurable.const_mul
      (Kernel.measurable_kernel_prodMk_left_of_finite (κ := κ) ht hfinite) c
  · intro g₁ g₂ _ hm₁ hm₂
    simp
    rw [show (fun u => ∫⁻ x, g₁ _ + g₂ _ ∂μ u) =
        (fun u => ∫⁻ x, g₁ _ ∂μ u) + fun u => ∫⁻ x, g₂ _ ∂μ u by
        funext u
        rw [Pi.add_apply]
        exact lintegral_add_left (g₁.measurable.comp measurable_prodMk_left) _]
    fun_prop

/-- A jointly measurable density preserves measurability of a finite random-measure family,
even when the inserted measures themselves have infinite mass. -/
theorem measurable_withDensity_finite_family {U E : Type*} [MeasurableSpace U] [MeasurableSpace E] {μ : U → Measure E} (hμ : Measurable μ) (hfinite : ∀ u, IsFiniteMeasure (μ u)) {w : U × E → ℝ≥0∞} (hw : Measurable w) :
    Measurable  fun u => (μ u).withDensity  fun x => w (u, x)   := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp_rw [withDensity_apply _ hA, ← lintegral_indicator hA]
  exact measurable_lintegral_finite_family hμ hfinite (hw.indicator (hA.preimage measurable_snd))

/-- The circle average of a measurable real function is measurable in its center. -/
theorem measurable_circleAverage_center {f : ℂ → ℝ} (hf : Measurable f) :
    Measurable  fun u  => Real.circleAverage f u R  := by
  have hint : Measurable  fun u  =>
      ∫ θ, f (circleMap u R θ) ∂volume.restrict (Set.Ioc 0 (2 * Real.pi))  :=
    (show Measurable _ by
      fun_prop [circleMap]).stronglyMeasurable.integral_prod_right.measurable
  simp only [Real.circleAverage_def, intervalIntegral.integral_of_le
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi), smul_eq_mul]
  fun_prop

/-- The point potential is jointly measurable, including its prescribed value on the diagonal. -/
theorem measurable_pointRootPotential :
    Measurable  fun q : ℂ × ℂ => gffKernel q.1 q.2  := ((Real.measurable_log.comp (by fun_prop)).neg.add
                                                   (continuous_log_normPlus.measurable.comp measurable_fst)).add
                                                     (continuous_log_normPlus.measurable.comp measurable_snd)

/-- The singular inserted measure is jointly measurable in root and sample. -/
theorem measurable_gmcRootedMeasure_family (hM : Measurable M) (hfinite : ∀ ω, IsFiniteMeasure (M ω)) : Measurable  fun q : ℂ × Ω => gmcRootedMeasure γ q.1 (M q.2)  := by
  apply measurable_withDensity_finite_family (w := fun q : (ℂ × Ω) × ℂ => ENNReal.ofReal (Real.exp (γ ^ 2 * gffKernel q.1.1 q.2))) (hM.comp measurable_snd) fun q => hfinite q.2
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_const.mul (measurable_pointRootPotential.comp
      
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))

/-- A circle-root covariance with a test is measurable in the root. -/
theorem measurable_circleCross_center (f : TestFn) :
    Measurable  fun u  => circleCross u r f  := by
  let k (u : ℂ) := gffRootCovariance u f
  have hk  := (gffRootCovariance_continuous f).measurable
  rw [show (fun u  => circleCross u r f) =
      fun u => Real.circleAverage k u _ by
      funext u
      rw [circleCross_eq_integral_testKernel]
      exact CirclePotential.integral_circleMeasure_eq_circleAverage u r hk]
  exact measurable_circleAverage_center hk

end DOZZ.Proofs
