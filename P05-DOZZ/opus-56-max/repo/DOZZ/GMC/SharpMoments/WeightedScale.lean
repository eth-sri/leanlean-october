module

public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.GMC.SharpMoments.ExteriorScale
import DOZZ.GMC.EquatorGFFChaosTransport
public import DOZZ.GMC.Moments.ExactScaleBallMoment
public import DOZZ.GMC.Moments.ExactScaleLimit
public import DOZZ.ShiftEquations.Strip.SmallPower
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Distributions ENNReal NNReal

namespace DOZZ.Proofs

/-- The mass of a strict upper level set of a monotone supremum is the supremum of the masses of
the level sets of the terms. -/
theorem weightedScale_measure_iSup {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {c : ℕ → Z → ℝ≥0∞} (hc : ∀ z, Monotone fun n => c n z) (t : ℝ≥0∞) :
    μ ((fun z => ⨆ n, c n z) ⁻¹' Ioi t) = ⨆ n, μ (c n ⁻¹' Ioi t) := by
  rw [show ∀ (c : ℕ → Z → ℝ≥0∞) (t : ℝ≥0∞), (fun z => ⨆ n, c n z) ⁻¹' Ioi t = ⋃ n, c n ⁻¹' Ioi t by
      intro c t
      ext z
      simp [lt_iSup_iff], (show Monotone fun n => c n ⁻¹' Ioi t from fun _ _ hmn _ hz => lt_of_lt_of_le hz (hc _ hmn)).measure_iUnion]

variable {Ω : Type*} (β : ℝ) {Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ}
  {X : Ω → Distr} (γ : ℝ) [MeasurableSpace Ω'] (hX : IsEquatorGFF P X) {μ : Measure ℂ}
  (hc : 0 < c) (R : ℝ) [IsFiniteMeasure μ] {M : Ω → Measure ℂ} (α : ℝ) {G : Measure ℝ}
  (hM : IsGMCOf P X γ M) [IsProbabilityMeasure G] {m : ℕ} {r : ℝ} {n : ℕ} (x : ℂ) {t : ℝ}
  (h : m ≤ n) {p : ℝ}

/-- If two monotone sequences of extended random variables have equal laws for every index, then
their suprema have equal laws. -/
theorem weightedScale_map_iSup_eq {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {a : ℕ → Ω → ℝ≥0∞} {b : ℕ → Ω' → ℝ≥0∞} (ha : ∀ n, AEMeasurable (a n) P) (hb : ∀ n, AEMeasurable (b n) Q) (hamono : ∀ ω, Monotone fun n => a n ω) (hbmono : ∀ q, Monotone fun n => b n q) (hlaw : ∀ n, Measure.map (a n) P = Measure.map (b n) Q) :
    Measure.map (fun ω => ⨆ n, a n ω) P = Measure.map (fun q => ⨆ n, b n q) Q := by
  have hIoi t : Measure.map (fun ω => ⨆ n, a n ω) P (Ioi t) =
      Measure.map (fun q => ⨆ n, b n q) Q (Ioi t) := by
    rw [Measure.map_apply_of_aemeasurable (AEMeasurable.iSup ha) measurableSet_Ioi,
      Measure.map_apply_of_aemeasurable (AEMeasurable.iSup hb) measurableSet_Ioi,
      weightedScale_measure_iSup hamono, weightedScale_measure_iSup hbmono]
    refine iSup_congr fun n => ?_
    rw [← Measure.map_apply_of_aemeasurable (ha n) measurableSet_Ioi,
      ← Measure.map_apply_of_aemeasurable (hb n) measurableSet_Ioi, hlaw n]
  refine Measure.ext_of_Iic _ _ fun t => ?_
  simp [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, hIoi t]

/-- The singular radial weight `|x| ^ β` as an extended nonnegative real; at the center it takes
the value `0 ^ β`, which is infinite for negative `β`. -/
def weightedScale_weight (β : ℝ) (x : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ‖x‖ ^ β

/-- The radial profile of the weight truncated at height `n`, as a real function. -/
def weightedScale_profile (β : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (min (n : ℝ≥0∞) (ENNReal.ofReal t ^ β)).toReal

/-- The truncated profile is nonnegative. -/
theorem weightedScale_profile_nonneg :
    0 ≤ weightedScale_profile β n t :=
  ENNReal.toReal_nonneg

/-- The extended value of the truncated profile is the truncation of the extended weight. -/
theorem weightedScale_ofReal_profile :
    ENNReal.ofReal (weightedScale_profile β n t) = min (n : ℝ≥0∞) (ENNReal.ofReal t ^ β) :=
  ENNReal.ofReal_toReal (by simp)

/-- The truncated radial weight times the cutoff of the ball `B(0,R)`. -/
def weightedScale_fun (β R : ℝ) (n : ℕ) (x : ℂ) : ℝ :=
  weightedScale_profile β n ‖x‖ * openSetApproxFun (Metric.ball 0 R) n x

/-- The truncated weight tests are continuous. -/
theorem weightedScale_fun_continuous :
    Continuous (weightedScale_fun β R n) :=
  ((ENNReal.continuousOn_toReal.comp_continuous
      (continuous_const.min (ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal))
      (by simp)).comp continuous_norm).mul
    (openSetApproxFun_continuous n)

/-- The truncated weight tests are nonnegative. -/
theorem weightedScale_fun_nonneg (β R : ℝ) (n : ℕ) (x : ℂ) : 0 ≤ weightedScale_fun β R n x :=
  mul_nonneg (weightedScale_profile_nonneg  β) (openSetApproxFun_bounds _ n x).1

/-- The truncated weight test at height `n` is bounded by `n`. -/
theorem weightedScale_fun_le : weightedScale_fun β R n x ≤ n := (mul_le_mul ((ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (by simp)).trans_eq (ENNReal.toReal_natCast n)) (openSetApproxFun_bounds _ n x).2
                                                                                            (openSetApproxFun_bounds _ n x).1 (Nat.cast_nonneg n)).trans_eq (mul_one _)

/-- The truncated weight tests vanish off the ball. -/
theorem weightedScale_fun_eq_zero_of_notMem (hx : x ∉ Metric.ball 0 R) : weightedScale_fun β R n x = 0 := by
  grind [weightedScale_fun, openSetApproxFun_eq_zero_of_notMem]

include h in
/-- The truncated weight tests increase with the index. -/
theorem weightedScale_fun_mono :
    weightedScale_fun β R m x ≤ weightedScale_fun β R n x :=
  mul_le_mul (ENNReal.toReal_mono (by simp)
                (min_le_min_right _ (Nat.cast_le.2 h))) (min_le_min_left 1 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) Metric.infDist_nonneg))
    (openSetApproxFun_bounds _ m x).1 (weightedScale_profile_nonneg  β)

/-- The truncated weight tests as bounded continuous functions. -/
def weightedScale_test (β R : ℝ) (n : ℕ) : BoundedContinuousFunction ℂ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (weightedScale_fun β R n)
    (weightedScale_fun_continuous (n := n) β R) n (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (weightedScale_fun_nonneg β R n x)]
      exact weightedScale_fun_le β R x)

/-- The bounded continuous test evaluates as the underlying function. -/
theorem weightedScale_test_apply :
    weightedScale_test β R n x = weightedScale_fun β R n x := rfl

/-- The cutoff tests increase pointwise to the indicator of the ball times the weight. -/
theorem weightedScale_fun_tendsto (β R : ℝ) (x : ℂ) :
    Tendsto (fun n  => ENNReal.ofReal (weightedScale_fun β R n x)) atTop
      (𝓝 ((Metric.ball 0 R).indicator (weightedScale_weight β) x)) := by
  by_cases hx : x ∈ Metric.ball (0 : ℂ) R
  · rw [Set.indicator_of_mem hx]
    refine (show Tendsto (fun n  => ENNReal.ofReal (weightedScale_profile β n (‖x‖))) atTop (𝓝 (ENNReal.ofReal (‖x‖) ^ β)) by
        simp_rw [weightedScale_ofReal_profile]
        simpa using ENNReal.tendsto_nat_nhds_top.min  tendsto_const_nhds).congr' ?_
    filter_upwards [ (show ∀ᶠ n  in atTop, openSetApproxFun (Metric.ball 0 R) n x = 1 by
        have hpos : 0 < Metric.infDist x (Metric.ball 0 R)ᶜ :=
          (Metric.isOpen_ball.isClosed_compl.notMem_iff_infDist_pos (openSetScale_compl_nonempty Metric.ball_subset_closedBall)).1 (by grind)
        have hev  :=
          (tendsto_natCast_atTop_atTop.atTop_mul_const hpos).eventually_ge_atTop 1
        grind [openSetApproxFun]) ] with n hn
    simp [weightedScale_fun, hn]
  simp [Set.indicator_of_notMem hx, weightedScale_fun_eq_zero_of_notMem _ _ _ hx]

/-- Monotone bounded continuous nonnegative tests whose extended values converge pointwise have
integrals increasing to the extended integral of the pointwise limit. -/
theorem weightedScale_iSup_integral {h : ℕ → BoundedContinuousFunction ℂ ℝ} (hnn : ∀ n x, 0 ≤ h n x) (hmono : ∀ x, Monotone fun n => h n x) {F : ℂ → ℝ≥0∞} (hlim : ∀ x, Tendsto (fun n => ENNReal.ofReal (h n x)) atTop (𝓝 (F x))) :
    ⨆ n, ENNReal.ofReal (∫ x, h n x ∂μ) = ∫⁻ x, F x ∂μ := by
  have hint n  :=
    ofReal_integral_eq_lintegral_ofReal ((h n).integrable μ) (ae_of_all _ (hnn n))
  have hmeas n : AEMeasurable (fun x => ENNReal.ofReal (h n x)) μ :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable
  simp_rw [hint]
  exact tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ hmn => lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hmono x hmn)) (lintegral_tendsto_of_tendsto_of_monotone hmeas
                                                           (ae_of_all _ fun x _ _ hmn => ENNReal.ofReal_le_ofReal (hmono x hmn))
                                                           (ae_of_all _ hlim))

omit [IsFiniteMeasure μ] in
/-- The weighted ball mass is the extended integral of the indicator of the ball times the
weight. -/
theorem weightedScale_mass_eq_lintegral :
    weightedGmcBallMass γ μ α 0 r =
      ∫⁻ x, (Metric.ball 0 r).indicator (weightedScale_weight (-γ * α)) x ∂μ := by
  simp [lintegral_indicator Metric.isOpen_ball.measurableSet, weightedGmcBallMass, weightedScale_weight]

/-- The integrals of the cutoff tests increase to the weighted ball mass of a finite measure. -/
theorem weightedScale_iSup_test_integral :
    ⨆ n, ENNReal.ofReal (∫ x, weightedScale_test (-γ * α) r n x ∂μ) =
      weightedGmcBallMass γ μ α 0 r := by
  rw [weightedScale_mass_eq_lintegral]
  exact weightedScale_iSup_integral (weightedScale_fun_nonneg _ r) (fun x _ _ => weightedScale_fun_mono _ r x) (weightedScale_fun_tendsto _ r)

include hc in
/-- A dilated point lies in the ball of radius `R` exactly when the original point lies in the ball
of radius `c * R`. -/
theorem weightedScale_smul_mem_ball_iff :
    c⁻¹ • x ∈ Metric.ball 0 R ↔ x ∈ Metric.ball 0 (c * R) := by
  grind [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg, inv_nonneg, inv_mul_lt_iff₀]

/-- The target tests `x ↦ c ^ β * g_n (c⁻¹ • x)`. -/
def weightedScale_scaled (β c R : ℝ) (n : ℕ) : BoundedContinuousFunction ℂ ℝ :=
  (c ^ β) • (weightedScale_test β R n).compContinuous ⟨fun x : ℂ => c⁻¹ • x, by fun_prop⟩

/-- The dilated test evaluates as the scaled composition. -/
theorem weightedScale_scaled_apply :
    weightedScale_scaled β c R n x = c ^ β * weightedScale_fun β R n (c⁻¹ • x) := rfl

/-- The dilated tests are nonnegative. -/
theorem weightedScale_scaled_nonneg {c : ℝ} (hc : 0 < c) (β R : ℝ) (n : ℕ) (x : ℂ) :
    0 ≤ weightedScale_scaled β c R n x :=
  mul_nonneg (by positivity) (weightedScale_fun_nonneg β R n _)

include h hc

/-- The dilated tests increase with the index. -/
theorem weightedScale_scaled_mono :
    weightedScale_scaled β c R m x ≤ weightedScale_scaled β c R n x :=
  mul_le_mul_of_nonneg_left (weightedScale_fun_mono β R _ h) (by positivity)

omit h

/-- The dilated tests are supported in the dilated closed ball. -/
theorem weightedScale_scaled_tsupport_subset :
    tsupport (weightedScale_scaled β c R n) ⊆ Metric.closedBall 0 (c * R) := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  by_contra hxc
  apply hx
  grind [weightedScale_scaled_apply, weightedScale_fun_eq_zero_of_notMem, Metric.ball_subset_closedBall, weightedScale_smul_mem_ball_iff]

omit hc

include hX hM in
/-- The weighted mass of a ball inside the unit disk is a.e. measurable, as a supremum of
a.e. measurable test integrals. -/
theorem weightedScale_mass_aemeasurable (hr : r ≤ 1) :
    AEMeasurable (fun ω => weightedGmcBallMass γ (M ω) α 0 r) P := by
  rw [show (fun ω => weightedGmcBallMass γ (M ω) α 0 r) = fun ω =>
      ⨆ n, ENNReal.ofReal (∫ x, weightedScale_test (-γ * α) r n x ∂M ω) by
      funext ω
      have := hM.1 ω
      exact (weightedScale_iSup_test_integral (r := r) (μ := M ω) γ α).symm]
  exact AEMeasurable.iSup fun n => ENNReal.measurable_ofReal.comp_aemeasurable
    (DOZZ.Proofs.gmc_test_integral_aemeasurable_of_IsGMCOf γ hX hM _)

/-- Equal laws of one-coordinate real vectors give equal laws of the corresponding extended values
`ENNReal.ofReal`. -/
theorem weightedScale_map_ofReal_eq {Q : Measure Ω'} {x : Ω → ℝ} {y : Ω' → ℝ} (hx : AEMeasurable x P) (hy : AEMeasurable y Q) (h : Measure.map (fun ω (_ : Fin 1) => x ω) P = Measure.map (fun q (_ : Fin 1) => y q) Q) :
    Measure.map (fun ω => ENNReal.ofReal (x ω)) P =
      Measure.map (fun q => ENNReal.ofReal (y q)) Q := by
  have hΦ : Measurable (fun v : Fin 1 → ℝ => ENNReal.ofReal _) :=
    ENNReal.measurable_ofReal.comp (measurable_pi_apply 0)
  calc _ = Measure.map (fun v : Fin 1 → ℝ => ENNReal.ofReal (v 0))
          (Measure.map (fun q (_ : Fin 1) => y q) Q) := (AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable (aemeasurable_pi_iff.2 fun _ => hx)).symm.trans (by grind)
    _ = Measure.map (fun q => ENNReal.ofReal (y q)) Q :=
        AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable (by fun_prop)

/-- The integral of a nonnegative bounded continuous test against a finite measure is monotone in
the test. -/
theorem weightedScale_ofReal_integral_mono {h h' : BoundedContinuousFunction ℂ ℝ} (hle : ∀ x, h x ≤ h' x) :
    ENNReal.ofReal (∫ x, h x ∂μ) ≤ ENNReal.ofReal (∫ x, h' x ∂μ) :=
  ENNReal.ofReal_le_ofReal (integral_mono (h.integrable μ) (h'.integrable μ) hle)

include hc hX hM in
/-- Passing the exact test laws to the monotone limit gives the law of the weighted mass. -/
theorem weightedScale_mass_law_of_test_law (hR1 : R ≤ 1) (hcR1 : c * R ≤ 1) {s : ℝ → ℝ} (hs : Measurable s) (hs0 : ∀ w, 0 ≤ s w) (hvec : ∀ n : ℕ, Measure.map (fun ω (_ : Fin 1) =>
        ∫ x, weightedScale_scaled (-γ * α) c R n x ∂M ω) P =
      Measure.map (fun q : Ω × ℝ => fun _ : Fin 1 =>
        s q.2 * ∫ x, weightedScale_scaled (-γ * α) c R n (0 + c • x) ∂M q.1) (P.prod G)) :
    Measure.map (fun ω => weightedGmcBallMass γ (M ω) α 0 (c * R)) P =
      Measure.map (fun q : Ω × ℝ => ENNReal.ofReal (s q.2) *
        (ENNReal.ofReal (c ^ (-γ * α)) * weightedGmcBallMass γ (M q.1) α 0 R)) (P.prod G) := by
  have : IsProbabilityMeasure P := hX.1
  have hκ : 0 ≤ c ^ (-γ * α) := Real.rpow_nonneg hc.le _
  have hfint n : AEMeasurable (fun ω => ∫ x, weightedScale_scaled (-γ * α) c R n x ∂M ω) P :=
    DOZZ.Proofs.gmc_test_integral_aemeasurable_of_IsGMCOf γ hX hM _
  have hgint n : AEMeasurable (fun ω => ∫ x, weightedScale_test (-γ * α) R n x ∂M ω) P :=
    DOZZ.Proofs.gmc_test_integral_aemeasurable_of_IsGMCOf γ hX hM _
  have hgintQ n : AEMeasurable
      (fun q : Ω × ℝ => ∫ x, weightedScale_test (-γ * α) R n x ∂M q.1) (P.prod G) :=
    (hgint n).comp_fst
  have hlaw n : Measure.map (fun ω => ENNReal.ofReal
        (∫ x, weightedScale_scaled (-γ * α) c R n x ∂M ω)) P =
      Measure.map (fun q : Ω × ℝ => ENNReal.ofReal (s q.2) * (ENNReal.ofReal (c ^ (-γ * α)) *
        ENNReal.ofReal (∫ x, weightedScale_test (-γ * α) R n x ∂M q.1))) (P.prod G) := by
    have hy : AEMeasurable (fun q : Ω × ℝ => s q.2 * (c ^ (-γ * α) *
        ∫ x, weightedScale_test (-γ * α) R n x ∂M q.1)) (P.prod G) :=
      (hs.comp measurable_snd).aemeasurable.mul (aemeasurable_const.mul (hgintQ n))
    have h := weightedScale_map_ofReal_eq (hfint n) hy (by
      rw [hvec n]
      refine congrArg (fun F => Measure.map F (P.prod G)) ?_
      funext q j
      rw [show ∀ (β R : ℝ) (n : ℕ) (μ : Measure ℂ), ∫ x, weightedScale_scaled β c R n (0 + c • x) ∂μ = c ^ β * ∫ x, weightedScale_test β R n x ∂μ by
          intro β R n μ
          simp_rw [show ∀ (β R : ℝ) (n : ℕ) (y : ℂ), weightedScale_scaled β c R n (0 + c • y) = c ^ β * weightedScale_test β R n y by
              intro β R n y
              simp [weightedScale_scaled_apply, hc.ne', weightedScale_test_apply]]
          exact integral_const_mul _ _])
    simp_all
  have key := weightedScale_map_iSup_eq (fun n => ENNReal.measurable_ofReal.comp_aemeasurable (hfint n)) (fun n => (ENNReal.measurable_ofReal.comp (hs.comp measurable_snd)).aemeasurable.mul
      (aemeasurable_const.mul (ENNReal.measurable_ofReal.comp_aemeasurable (hgintQ n)))) (fun ω m n hmn => by
      have := hM.1 ω
      exact weightedScale_ofReal_integral_mono fun x => weightedScale_scaled_mono _ hc R x hmn) (fun q m n hmn => by
      have := hM.1 q.1
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (weightedScale_ofReal_integral_mono
        fun x => weightedScale_fun_mono _ R x hmn))) hlaw
  have hA : (fun ω => ⨆ n, ENNReal.ofReal
      (∫ x, weightedScale_scaled (-γ * α) c R n x ∂M ω)) =
      fun ω => weightedGmcBallMass γ (M ω) α 0 (c * R) := by
    funext ω
    have := hM.1 ω
    rw [weightedScale_mass_eq_lintegral]
    exact weightedScale_iSup_integral (fun n => weightedScale_scaled_nonneg hc _ R n) (fun x _ _ => weightedScale_scaled_mono _ hc R x) (by
        intro x
        rw [show (fun n : ℕ => ENNReal.ofReal (weightedScale_scaled ((-γ * α) : ℝ) c R n x)) =
            fun n => ENNReal.ofReal (c ^ ((-γ * α) : ℝ)) * ENNReal.ofReal (weightedScale_fun ((-γ * α) : ℝ) R n (c⁻¹ • x)) by
            funext n
            rw [weightedScale_scaled_apply, ENNReal.ofReal_mul (Real.rpow_nonneg hc.le ((-γ * α) : ℝ))]]
        convert  ENNReal.Tendsto.const_mul (weightedScale_fun_tendsto ((-γ * α) : ℝ) R (c⁻¹ • x))
         (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal (c ^ ((-γ * α) : ℝ)))  using 2
        by_cases hx : x ∈ Metric.ball (0 : ℂ) (c * R)
        · rw [Set.indicator_of_mem hx,
            Set.indicator_of_mem ((weightedScale_smul_mem_ball_iff hc R x).2 hx),
            show ∀ (β : ℝ) (x : ℂ), ENNReal.ofReal (c ^ β) * weightedScale_weight β (c⁻¹ • x) = weightedScale_weight β x by
              intro β x
              have hc'  := inv_nonneg.2 hc.le
              unfold weightedScale_weight
              rw [norm_smul, Real.norm_of_nonneg hc', ENNReal.ofReal_mul hc',
                ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
                ENNReal.ofReal_rpow_of_pos (inv_pos.2 hc), ← mul_assoc,
                ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le β), ← Real.mul_rpow hc.le hc',
                mul_inv_cancel₀ hc.ne', Real.one_rpow, ENNReal.ofReal_one, one_mul]]
        · rw [Set.indicator_of_notMem hx,
            Set.indicator_of_notMem (mt (weightedScale_smul_mem_ball_iff hc R x).1 hx), mul_zero])
  have hB : (fun q : Ω × ℝ => ⨆ n, ENNReal.ofReal (s q.2) * (ENNReal.ofReal (c ^ (-γ * α)) *
      ENNReal.ofReal (∫ x, weightedScale_test (-γ * α) R n x ∂M q.1))) =
      fun q => ENNReal.ofReal (s q.2) * (ENNReal.ofReal (c ^ (-γ * α)) *
        weightedGmcBallMass γ (M q.1) α 0 R) := by
    funext q
    have := hM.1 q.1
    rw [← weightedScale_iSup_test_integral (r := R) (μ := M q.1) γ α, ENNReal.mul_iSup, ENNReal.mul_iSup]
  rw [← hA, ← hB]
  exact key

/-- Transfer of `p`th moments through a law identity of extended masses with an independent
positive finite scale factor. -/
theorem weightedScale_moment_transfer [IsProbabilityMeasure P] {A : ℝ → ℝ≥0∞} (hA : Measurable A) (hA0 : ∀ w, A w ≠ 0) (hAt : ∀ w, A w ≠ ⊤) {K : ℝ≥0∞} (hK0 : K ≠ 0) (hKt : K ≠ ⊤) {Wt WR : Ω → ℝ≥0∞} (hWt : AEMeasurable Wt P) (hWR : AEMeasurable WR P) (hlaw : Measure.map Wt P =
      Measure.map (fun q  => A q.2 * (K * WR q.1)) (P.prod G)) :
    ∫⁻ ω, Wt ω ^ p ∂P = (K ^ p * ∫⁻ ω, WR ω ^ p ∂P) * ∫⁻ w, A w ^ p ∂G := by
  have hpow : AEMeasurable (fun ω => _ ^ p) P := ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hWR
  calc ∫⁻ ω, Wt ω ^ p ∂P = ∫⁻ q, (A q.2 * (K * WR q.1)) ^ p ∂P.prod G := (lintegral_map' ENNReal.continuous_rpow_const.measurable.aemeasurable hWt).symm.trans (Eq.trans (by grind) (lintegral_map' ENNReal.continuous_rpow_const.measurable.aemeasurable (by fun_prop)))
    _ = (K ^ p * ∫⁻ ω, WR ω ^ p ∂P) * ∫⁻ w, A w ^ p ∂G := Eq.trans (by
          refine lintegral_congr fun q => ?_
          grind [inversionMoment_mul_rpow, mul_comm]) ((lintegral_prod_mul (f := fun ω => K ^ p * WR ω ^ p) (g := fun w => A w ^ p)
(aemeasurable_const.mul hpow)  (by fun_prop) ).trans (by rw [lintegral_const_mul'' _ hpow]))

include hc hX hM

/-- Exact scaling of the `p`th moment of the singular weighted mass about the center `0` of the
logarithmic chart, for every `IsGMCOf` version and every real order. The weighted mass may be
infinite, and the extended-power conventions are retained. -/
theorem gmc_weighted_ball_moment_scale (hc1 : c ≤ 1) (hR : 0 < R) (hRsmall : R < 1) :
    weightedGmcBallMoment P M γ α 0 (c * R) p =
      ENNReal.ofReal (c ^ ((2 - γ * α) * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2)) *
        weightedGmcBallMoment P M γ α 0 R p := by
  have : IsProbabilityMeasure P := hX.1
  have : IsProbabilityMeasure (gaussianReal 0 ⟨-_,
      neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩) :=
    instIsProbabilityMeasureGaussianReal ..
  have hgauss := gaussianScaleFactor_rpow_integral γ hc p hc1
  unfold weightedGmcBallMoment
  simp only [ENNReal.rpow_eq_pow] at hgauss ⊢
  rw [weightedScale_moment_transfer (p := p) (A := fun w => ENNReal.ofReal (c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 *  -Real.log c ))) (by fun_prop) (fun w => (ENNReal.ofReal_pos.2 (by positivity)).ne') (fun w => ENNReal.ofReal_ne_top) (by positivity) ENNReal.ofReal_ne_top (weightedScale_mass_aemeasurable γ hX α hM ((mul_le_of_le_one_left hR.le hc1).trans hRsmall.le)) (weightedScale_mass_aemeasurable γ hX α hM hRsmall.le) (show Measure.map _ P = Measure.map (fun q : Ω × ℝ => ENNReal.ofReal (c ^ 2 * Real.exp (γ * q.2 - γ ^ 2 / 2 * (-Real.log c))) * (ENNReal.ofReal (c ^ (-γ * α)) * weightedGmcBallMass γ (M q.1) α 0 R)) (P.prod (gaussianReal 0 ⟨-Real.log c, neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩)) by
      have : IsProbabilityMeasure (gaussianReal 0 ⟨-Real.log c,
          neg_nonneg.mpr (Real.log_nonpos hc.le hc1)⟩) :=
        instIsProbabilityMeasureGaussianReal ..
      have hcR : c * R ≤ R := mul_le_of_le_one_left hR.le hc1
      have hTsmall : ‖(0 : ℂ)‖ + c * R < 1 := by
        grind [norm_zero]
      refine weightedScale_mass_law_of_test_law (s := fun w => c ^ 2 * Real.exp (γ * w - γ ^ 2 / 2 * (-Real.log c))) γ hX hc _ α hM hRsmall.le (hcR.trans hRsmall.le) (by fun_prop) (fun w => by positivity) fun n => ?_
      exact gmc_affine_test_vector_law hX hM hc hc1 hR hRsmall hTsmall _ (fun _ => weightedScale_scaled_nonneg hc _ R n) fun _ => weightedScale_scaled_tsupport_subset (n := n) _ hc R), hgauss, mul_right_comm, show ∀ (β p ξ : ℝ), ENNReal.ofReal (c ^ β) ^ p * ENNReal.ofReal (c ^ ξ) = ENNReal.ofReal (c ^ (β * p + ξ)) by
      grind [ENNReal.ofReal_rpow_of_pos, Real.rpow_pos_of_pos, Real.rpow_mul, ENNReal.ofReal_mul, Real.rpow_add], show -γ * α * p + (2 * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2) =
      (2 - γ * α) * p + γ ^ 2 * p / 2 - γ ^ 2 * p ^ 2 / 2 by ring]

end DOZZ.Proofs
