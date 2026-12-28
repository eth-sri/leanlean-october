module

public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DOZZ.GMC.Construction.RootedIdentity
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.GMC.SharpMoments.SeibergWeight
import Mathlib.MeasureTheory.Measure.GiryMonad
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.GMC.Construction.GMCRootedIdentity
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.FourPoint.Reflected.GlobalCompactComparison
public import DOZZ.FourPoint.Reflected.IndependentRegroup
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.FourPoint.Reflected.SpatialCutoffs
import DOZZ.Brownian.LateralTranslation
public import DOZZ.Brownian.ReflectionRLimit
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import DOZZ.Correlations.Tails.WilliamsPolarMassLaw
public import DOZZ.FourPoint.Reflected.MaximumParetoLaw
public import DOZZ.Brownian.Barrier.FirstPassage
public import DOZZ.Brownian.ConditionedFDDUniqueness
import Mathlib.Tactic
public import DOZZ.Brownian.TwoSided.TwoSidedReflectionMassMomentRange
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

public section

open MeasureTheory Filter Topology ProbabilityTheory TopologicalSpace Set
open scoped ENNReal NNReal Distributions

namespace DOZZ.Proofs

variable {Ω F : Type*} {T : ℂ → ℝ} [NormedAddCommGroup F] [MeasurableSpace Ω] [NormedSpace ℝ F]
  (γ : ℝ) {P : Measure Ω} (a : TwoSidedPath) {f : ℂ → F} (α₁ : ℝ) {α : ℝ} {A : Ω → TwoSidedPath}
  {z : ℂ} {U : Set ℂ} {h : ℂ} (hA : AEMeasurable A P) {B : Ω → BrownianPath × BrownianPath}
  (hU : IsOpen U) {r : ℝ} (hγ : 0 < γ) {Z : Ω → Measure ℝ} (q : ℝ) (hγ₂ : γ < 2) {t : ℝ}
  (hα : α < Q γ) (hh : ‖h‖ < r) (hData : IsReflectionData P γ α B Z) (ht : t ∈ Set.uIcc (0 : ℝ) 1)

include hh ht

/-- The point `z + t h` of a segment lies in the ball of radius `r` about `z` for `t ∈ [0, 1]`
when `‖h‖ < r`. -/
theorem bpz_segment_mem_ball :
    z + t • h ∈ Metric.ball z r := by
  rw [Set.uIcc_of_le zero_le_one] at ht
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ht.1]
  exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg h)).trans_lt (by linarith)

/-- The derivative of `t ↦ f (z + t h)` along a segment inside a ball of differentiability. -/
theorem bpz_hasDerivAt_segment {f' : ℂ → ℂ →L[ℝ] F} (hf : ∀ w ∈ Metric.ball z r, HasFDerivAt f (f' w) w) :
    HasDerivAt (fun s  => f (z + s • h)) (f' (z + t • h) h) t := (hf _ (bpz_segment_mem_ball hh ht)).comp_hasDerivAt t (by simpa using ((hasDerivAt_id t).smul_const h).const_add z)

omit ht

/-- Along a segment the derivative of a differentiable function is a.e. strongly measurable. -/
theorem bpz_aestronglyMeasurable_segment [CompleteSpace F] {f' : ℂ → ℂ →L[ℝ] F} (hf : ∀ w ∈ Metric.ball z r, HasFDerivAt f (f' w) w) :
    AEStronglyMeasurable (fun t : ℝ => f' (z + t • h) h)
      (volume.restrict (Set.uIoc 0 1)) := by
  refine ((stronglyMeasurable_deriv fun s  => f (z + s • h)).aestronglyMeasurable).congr ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  exact Eventually.of_forall fun t ht => (bpz_hasDerivAt_segment hh (Set.uIoc_subset_uIcc ht) hf).deriv

omit hh

include hU in
/-- A pointwise limit of differentiable functions whose derivatives converge pointwise, with
local uniform bounds, to a continuous limit, is differentiable with the limit derivative. -/
theorem bpz_hasFDerivAt_of_tendsto_deriv [CompleteSpace F] {f : ℕ → ℂ → F} {f' : ℕ → ℂ → (ℂ →L[ℝ] F)} {g : ℂ → F} {g' : ℂ → (ℂ →L[ℝ] F)} (hf : ∀ n, ∀ z ∈ U, HasFDerivAt (f n) (f' n z) z) (hlim : ∀ z ∈ U, Tendsto (fun n => f n z) atTop (𝓝 (g z))) (hlim' : ∀ z ∈ U, Tendsto (fun n => f' n z) atTop (𝓝 (g' z))) (hbd : ∀ z ∈ U, ∃ r > 0, ∃ C , ∀ n, ∀ w ∈ Metric.ball z r, ‖f' n w‖ ≤ C) (hcont : ContinuousOn g' U) :
    ∀ z ∈ U, HasFDerivAt g (g' z) z := by
  intro z hz
  obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.isOpen_iff.mp hU z hz
  obtain ⟨r₁, hr₁, C, hC⟩ := hbd z hz
  set r : ℝ := min r₀ r₁ with hr
  have hrU : Metric.ball z r ⊆ U :=
    (Metric.ball_subset_ball (min_le_left ..)).trans hr₀U
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ρ hρ
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (hU.mem_nhds hz)) ρ hρ
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min hδ (lt_min hr₀ hr₁))] with h hh
  rw [mem_ball_zero_iff, lt_min_iff] at hh
  obtain ⟨hhδ, hhr⟩ := hh
  have hcts : ContinuousOn (fun t  => g' _ h) _ := (ContinuousLinearMap.apply ℝ F h).continuous.comp_continuousOn
                                                                            (hcont.comp (by fun_prop) fun t ht =>
                                                                     hrU (bpz_segment_mem_ball hhr ht))
  rw [show g _ - g z - g' z h =
      ∫ t in (0 : ℝ)..1, (g' _ h - g' z h) by
      rw [intervalIntegral.integral_sub (hcts.intervalIntegrable) intervalIntegrable_const,
        intervalIntegral.integral_const, ← show g _ - g z = ∫ t in (0 : ℝ)..1, g' _ h by
          have hfb n : ∀ w ∈ Metric.ball z r, HasFDerivAt .. := fun w hw => hf n w (hrU hw)
          have hL2 : Tendsto (fun n => ∫ t in (0 : ℝ)..1, f' n (z + t • h) h) atTop
              (𝓝 (g (z + h) - g z)) := by
            refine ((hlim _ (by
                refine hrU ?_
                simp_all)).sub (hlim _ (hrU (Metric.mem_ball_self (by positivity))))).congr fun n => ?_
            have hf := (hfb n)
            simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt
                (fun t => (fun ht => bpz_hasDerivAt_segment hhr ht hf)) (by
                rw [intervalIntegrable_iff]
                refine Integrable.mono' (g := fun _ => C * ‖h‖) (integrableOn_const (by simp)) (bpz_aestronglyMeasurable_segment hhr hf) ?_
                · rw [ae_restrict_iff' measurableSet_uIoc]
                  refine Eventually.of_forall fun t ht => ?_
                  exact (((f' n) _).le_opNorm h).trans (mul_le_mul_of_nonneg_right (((fun n w hw => hC n w (Metric.ball_subset_ball (by simp) hw)) n) _ (bpz_segment_mem_ball (z := z) hhr (Set.uIoc_subset_uIcc ht))) (norm_nonneg h)))).symm
          exact tendsto_nhds_unique hL2 (by
              refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
                (fun _ => C * ‖h‖) (Eventually.of_forall fun n => (bpz_aestronglyMeasurable_segment hhr (hfb n))) (Eventually.of_forall fun n => ?_)
                intervalIntegrable_const (Eventually.of_forall fun t ht => ?_)
              · refine Eventually.of_forall fun t ht => ?_
                have hmem := bpz_segment_mem_ball (z := z) hhr (Set.uIoc_subset_uIcc ht)
                exact ((f' n _).le_opNorm h).trans (mul_le_mul_of_nonneg_right ((fun n w hw => hC n w (Metric.ball_subset_ball (by simp) hw)) n _ hmem) (norm_nonneg h))
              · have hmem := bpz_segment_mem_ball (z := z) hhr (Set.uIoc_subset_uIcc ht)
                exact ((ContinuousLinearMap.apply ℝ F h).continuous.tendsto _).comp (hlim' _ (hrU hmem)))]
      simp]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖g' (z + t • h) h - g' z h‖ ≤ ρ * ‖h‖ := by
    intro t ht
    have ht'  := Set.uIoc_subset_uIcc ht
    have hg := hδg (bpz_segment_mem_ball   hhδ ht')
    rw [dist_eq_norm] at hg
    exact Eq.trans_le (by rfl) (((g' _ - g' z).le_opNorm h).trans (mul_le_mul_of_nonneg_right hg.le (norm_nonneg h)))
  simpa using (intervalIntegral.norm_integral_le_of_norm_le_const hbound)

/-- The Wirtinger derivative of a real differentiable function. -/
theorem bpz_wirtingerZ_ofReal {DT : ℂ →L[ℝ] ℝ} (h : HasFDerivAt T DT z) :
    wirtingerZ (fun w =>  T w ) z = ( DT 1  - Complex.I *  DT Complex.I ) / 2 := by
  have h' : HasFDerivAt (fun w => (T w : ℂ)) (Complex.ofRealCLM.comp DT) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z h
  simp [wirtingerZ, h'.fderiv]

include hU in
/-- The second Wirtinger derivative of a real twice differentiable function. -/
theorem bpz_wirtingerZ_wirtingerZ_ofReal {DT : ℂ → ℂ →L[ℝ] ℝ} {D2T : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (hz : z ∈ U) (h1 : ∀ w ∈ U, HasFDerivAt T (DT w) w) (h2 : HasFDerivAt DT D2T z) :
    wirtingerZ (wirtingerZ  fun w =>  T w  ) z =
      ( D2T 1 1  - Complex.I *  D2T 1 Complex.I  - Complex.I *  D2T Complex.I 1  -
         D2T Complex.I Complex.I ) / 4 := by
  have hA : ∀ v : ℂ, HasFDerivAt (fun w => ((DT w v : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ v).comp D2T)) z := fun v =>
    Complex.ofRealCLM.hasFDerivAt.comp z ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z h2)
  rw [wirtingerZ, (show wirtingerZ _ =ᶠ[𝓝 z]
      fun w => ( DT w 1  - Complex.I * (DT w Complex.I : ℂ)) / 2 by
      filter_upwards [hU.mem_nhds hz] with w hw
      apply bpz_wirtingerZ_ofReal <;> grind).fderiv_eq, (show HasFDerivAt _
      ((2⁻¹ : ℂ) • (Complex.ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).comp D2T) -
        Complex.I • Complex.ofRealCLM.comp
          ((ContinuousLinearMap.apply ℝ ℝ Complex.I).comp D2T))) z by
      convert  ((hA 1).sub ((hA Complex.I).const_mul Complex.I)).const_mul _  using 2 with w
      simp [div_eq_inv_mul]).fderiv]
  simp
  grind [Complex.I_sq]

/-- A fixed Coulomb mass is a measurable functional of its measure. -/
theorem fusion_measurable_coulombMass {N : ℕ} {α : Fin N → ℝ} {z : Fin N → ℂ} (αinf : ℝ) :
    Measurable  fun μ  => coulombMass γ μ α z αinf  :=
  Measure.measurable_lintegral (measurable_coulombWeight α γ z αinf)

/-- A deterministic positive-base Coulomb weight combines its two finite roots. -/
theorem three_weight_eq {n a b c d e : ℝ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) :
    (n / a) ^ c * (n / b) ^ d * n ^ e = n ^ (c + d + e) / (a ^ c * b ^ d) := by
  grind [Real.div_rpow, Real.rpow_add]

/-- The literal Coulomb mass at coincident zero insertions equals rho for an atomless measure. -/
theorem coulombMass_at_zero_eq_rho (χ α₂ α₃ : ℝ) {M : Measure ℂ} (h0 : M {0} = 0) (h1 : M {1} = 0) :
    coulombMass γ M ![-χ, α₁, α₂] ![0, 0, 1] α₃ = rho γ M (α₁ - χ) α₂ α₃ := by
  have hn0 : ∀ᵐ x ∂M, x ≠ 0 := by apply ae_iff.mpr; simpa using h0
  have hn1 : ∀ᵐ x ∂M, x ≠ 1 := by apply ae_iff.mpr; simpa using h1
  apply lintegral_congr_ae
  filter_upwards [hn0, hn1] with x hx0 hx1
  have hn : 0 < normPlus x := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have ha  := norm_pos_iff.mpr hx0
  have hb  := norm_pos_iff.mpr (sub_ne_zero.mpr hx1)
  have hbase : 0 < _ / ‖x‖ := div_pos hn ha
  simp only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.prod_univ_zero, mul_one, sub_zero]
  change   _  ^ (γ * _) *
      ( _  ^ (γ * α₁) *
       _  ^ (γ * α₂))  *
       ENNReal.ofReal _  ^ (γ * α₃) = _
  rw [← mul_assoc, ENNReal.ofReal_rpow_of_pos hbase, ENNReal.ofReal_rpow_of_pos hbase,
    ENNReal.ofReal_rpow_of_pos (div_pos hn hb), ENNReal.ofReal_rpow_of_pos hn,
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_add hbase, show γ * -χ + γ * α₁ = γ * (α₁ - χ) by ring]
  grind [three_weight_eq]

include hγ hγ₂ in
/-- Fusing the degenerate insertion at zero changes the first three-point charge by `-χ`
([KRV, (Fundrelation1)]). -/
theorem fourPointT_zero_eq_structureConstant {X : Ω → Distr} {M : Ω → Measure ℂ} {μ χ α₂ α₃ : ℝ} (hμ : 0 < μ) (hα₁ : α₁ - χ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hs : 2 * Q γ < α₁ + α₂ + α₃ - χ) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    fourPointT P M γ μ (-χ) α₁ α₂ α₃ 0 =
      structureConstant P M γ μ (α₁ - χ) α₂ α₃ := by
  have hsExp : fourPointSExp γ (-χ) α₁ α₂ α₃ = sExp γ (α₁ - χ) α₂ α₃ := by
    unfold fourPointSExp sExp
    ring
  have hmass : ∀ᵐ ω ∂P,
      coulombMass γ (M ω) ![-χ, α₁, α₂] ![0, 0, 1] α₃ =
        rho γ (M ω) (α₁ - χ) α₂ α₃ := by
    filter_upwards [gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ₂ M hM 0,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ₂ M hM 1] with ω h0 h1
    apply coulombMass_at_zero_eq_rho <;> assumption
  unfold fourPointT structureConstant
  rw [hsExp]
  congr 2
  apply lintegral_congr_ae
  filter_upwards [hmass] with ω hω
  simp_all

include hA in
/-- Full weighted mass expectations on the independent source copies are the iterated
expectations over the actual radial-path law and the same global lateral carrier. -/
theorem reflected_global_mass_iterated [IsProbabilityMeasure P] {N : Ω → Measure ℂ} (hN : Measurable N) (hfin : ∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
     ∫⁻ ω , (∫⁻ x in ({0})ᶜ,
      f x*ENNReal.ofReal (reflected_global_reinsertionWeight γ (A ω.1) x) ∂N ω.2)^q ∂P.prod P  =
    ∫⁻ a, ∫⁻ ω, (∫⁻ x in ({0})ᶜ,
      f x*ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂N ω)^q ∂P ∂P.map A := by
  let F (p : TwoSidedPath × Ω) := (∫⁻ x in ({0})ᶜ,
                                    f x*ENNReal.ofReal (reflected_global_reinsertionWeight γ p.1 x) ∂N p.2)^q
  have hF : Measurable F :=
    (reflected_chart_parameter_mass_measurable (by simp) hN hfin ((hf.comp measurable_snd).mul
        (reflected_global_reinsertionWeight_measurable γ).ennreal_ofReal)).pow_const q
  have hp : AEMeasurable (fun ω : _ => (A ω.1, ω.2)) (P.prod P) :=
    (hA.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving).prodMk
      measurable_snd.aemeasurable
  have he := lintegral_prod _ (hF.comp_aemeasurable hp)
  have hm := lintegral_map' (hF.lintegral_prod_right' (ν := P)).aemeasurable hA
  grind

theorem reflected_global_reinsertionWeight_nonneg (x : ℂ) :
    0 ≤ reflected_global_reinsertionWeight γ a x := by
  unfold reflected_global_reinsertionWeight
  positivity

/-- A nonnegative compact real radial test is exactly the extended-real lateral mass. -/
theorem reflected_global_compact_test_ofReal {μ : Measure ℂ} {K : Set ℂ} (hK : IsCompact K) (hK0 : K ⊆ ({0})ᶜ) (hμ : μ K < ⊤) {f : BoundedContinuousFunction ℂ ℝ} (hf : ∀ x, 0 ≤ f x) (hfK : tsupport f ⊆ K) :
    ENNReal.ofReal (∫ x, f x*reflected_global_reinsertionWeight γ a x ∂μ) =
      ∫⁻ x in K, ENNReal.ofReal (f x)*
        ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂μ := by
  obtain ⟨g, hg, hgs⟩ := reflected_compact_weighted_test (w := reflected_global_reinsertionWeight γ a) (by simp) (by
      intro x hx
      have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (by assumption)
      have hl : ContinuousAt (fun x : ℂ => Real.log ‖x‖) x :=
        continuous_norm.continuousAt.log hx0
      have hc : ContinuousAt (fun x : ℂ => Real.exp
          (γ*a (-_)-γ*Q γ*|_|)) x :=
        ((continuousAt_const.mul (a.continuous.continuousAt.comp hl.neg)).sub
          (continuousAt_const.mul hl.abs)).rexp
      apply hc.continuousWithinAt.congr
      · intro y hy
        simp only [reflected_global_reinsertionWeight, ite_eq_right (norm_ne_zero_iff.mpr (by assumption) : ‖y‖ ≠ 0)]
      · simp only [reflected_global_reinsertionWeight, ite_eq_right hx0]) (hK.of_isClosed_subset (isClosed_tsupport _) hfK) (hfK.trans hK0)
  have he : ENNReal.ofReal (∫ x, g x ∂μ) = ∫⁻ x in K, ENNReal.ofReal (g x) ∂μ := by
      let _ : IsFiniteMeasure (μ.restrict K) :=
        ⟨by simp_all⟩
      rw [← show (∫ x, g x ∂μ.restrict K) = ∫ x, g x ∂μ by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          grind [image_eq_zero_of_notMem_tsupport]]
      exact ofReal_integral_eq_lintegral_ofReal (g.integrable (μ := μ.restrict K)) (ae_of_all _ (fun x => by
                                                                        grind [mul_nonneg, reflected_global_reinsertionWeight_nonneg] : ∀ x, 0 ≤ g x))
  simp_all

include hA

/-- Restarting an actual continuous inward Brownian half preserves its full path law. -/
theorem reflected_restarted_radial_path_law (hB : IsBrownianReal (fun t ω => A ω t) P) (T : ℝ≥0) :
    P.map (fun ω => brownianShiftPath T (radialPositiveHalf (A ω))) =
      P.map (fun ω => radialPositiveHalf (A ω)) := by
  have he := (AEMeasurable.map_map_of_aemeasurable (continuous_brownianShiftPath.measurable.comp (measurable_const.prodMk measurable_id)).aemeasurable (continuous_radialPositiveHalf.measurable.comp_aemeasurable hA)).symm.trans
    (brownianPath_deterministic_shift_map (radialPositiveHalf_map_isBrownian hA hB) T)
  assumption

/-- The restarted inward path is independent of both the complete exterior half and the
stopped inward half, together with any actual lateral input independent of the full path. -/
theorem reflected_radial_future_indep_full_past_lateral {ζ : Type*} [MeasurableSpace ζ] (hB : IsBrownianReal (fun t ω => A ω t) P) (hhalves : IndepFun (fun ω => fun t : ℝ≥0 => A ω t)
      (fun ω => fun t : ℝ≥0 => A ω (-t)) P) {N : Ω → ζ} (hN : AEMeasurable N P) (hi : IndepFun A N P) (T : ℝ≥0) :
    IndepFun (fun ω => brownianShiftPath T (radialPositiveHalf (A ω)))
      (fun ω => ((stopBrownianPath (radialPositiveHalf (A ω)) T,
        radialNegativeHalf (A ω)), N ω)) P := by
  let _  := (hB.hasLaw_eval 0).isProbabilityMeasure
  let F (a : TwoSidedPath) := brownianShiftPath T (radialPositiveHalf a)
  let H (a : TwoSidedPath) := stopBrownianPath (radialPositiveHalf a) T
  have hF : Measurable F := continuous_brownianShiftPath.measurable.comp
    (measurable_const.prodMk continuous_radialPositiveHalf.measurable)
  have hH : Measurable H := continuous_stopBrownianPath.measurable.comp
    (measurable_const.prodMk continuous_radialPositiveHalf.measurable)
  have hminus := continuous_radialNegativeHalf.measurable.comp_aemeasurable hA
  exact reflected_independence_regroup (hF.comp_aemeasurable hA) ((hH.comp_aemeasurable hA).prodMk hminus) hN (reflected_independence_regroup (hF.comp_aemeasurable hA) (hH.comp_aemeasurable hA) hminus (by
      let _  := (hB.hasLaw_eval 0).isProbabilityMeasure
      let D ω := radialPositiveHalf (A ω)
      have hD : AEMeasurable D P := continuous_radialPositiveHalf.measurable.comp_aemeasurable hA
      have hs : Measurable (brownianShiftPath T) :=
        continuous_brownianShiftPath.measurable.comp (measurable_const.prodMk measurable_id)
      have hp : Measurable  fun p => stopBrownianPath p T  :=
        continuous_stopBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)
      have hi := (indepFun_iff_map_prod_eq_prod_map_map hs.aemeasurable hp.aemeasurable).mp
        (by
          obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense  ℝ≥0 
          let _ := hSc.to_subtype
          let E : BrownianPath →  S → ℝ  := fun p t => p t.1
          have hmE : Measurable E := Measurable.of_eval fun t => ContinuousMap.measurable_eval t.1
          have hEmb  := hmE.measurableEmbedding (by
            intro p q hpq
            apply ContinuousMap.ext
            exact congrFun (hSd.denseRange_val.equalizer p.continuous q.continuous hpq))
          let r (p : Iic T → ℝ) (t : S) := p ⟨min t.1 T, by simp⟩
          have hr : Measurable r := Measurable.of_eval fun t => measurable_pi_apply _
          let e (p : ℝ≥0 → ℝ) (t : S) := p t.1
          have he : Measurable e := Measurable.of_eval fun t => measurable_pi_apply t.1
          have hi := ((radialPositiveHalf_map_isBrownian hA hB).indepFun_shift T).comp he hr
          change IndepFun (E ∘ brownianShiftPath T) (E ∘  fun p => stopBrownianPath .. ) (P.map D) at hi
          rw [IndepFun_iff_Indep, ← MeasurableSpace.comap_comp,
            ← MeasurableSpace.comap_comp, hEmb.comap_eq] at hi
          assumption)
      rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hD, AEMeasurable.map_map_of_aemeasurable hs.aemeasurable hD, AEMeasurable.map_map_of_aemeasurable hp.aemeasurable hD] at hi
      exact (indepFun_iff_map_prod_eq_prod_map_map
        (hs.comp_aemeasurable hD) (hp.comp_aemeasurable hD)).mpr hi) ((radialHalves_indepFun hhalves).comp₀ (continuous_radialPositiveHalf.measurable.comp_aemeasurable hA) hminus ((continuous_brownianShiftPath.measurable.comp
                                                                                                                                                                                                                     (measurable_const.prodMk measurable_id)).prodMk
                                                                                                                                                                                                                   (continuous_stopBrownianPath.measurable.comp (measurable_const.prodMk measurable_id))).aemeasurable
                                                                                                                                                       measurable_id.aemeasurable)) (hi.comp₀ hA hN (hF.prodMk (hH.prodMk continuous_radialNegativeHalf.measurable)).aemeasurable
                                                          measurable_id.aemeasurable)

omit hA

include hα hData

/-- Every strict subcritical order of the actual supplied reflection mass is finite. -/
theorem reflected_reflection_mass_moment_lt_top (hq : q < 4 / γ ^ 2) :
     ∫⁻ ω, twoSidedReflectionMass γ B Z ω ^ q ∂P  < ⊤ := by
  obtain ⟨C, hC, hb⟩ := twoSidedReflectionMass_moment_range (Kq := {q}) P isCompact_singleton isCompact_singleton isCompact_singleton (fun _ => B) (fun _ => Z) (by
      intro g hg ν hν
      have heg  := mem_singleton_iff.mp hg
      have heν  := mem_singleton_iff.mp hν
      subst g
      subst ν
      assumption) (by grind) (by grind)
  exact (hb γ (mem_singleton _) _ (mem_singleton _) q (mem_singleton _)).trans_lt hC

include hγ hγ₂ in
/-- The actual reflection mass is positive and finite on one full-measure event. -/
theorem reflected_reflection_mass_positive_finite_ae :
    ∀ᵐ ω ∂P, 0 < twoSidedReflectionMass γ B Z ω ∧ twoSidedReflectionMass γ B Z ω < ⊤ := by
  have hB := conditionedPair_aemeasurable hData.1
  have hpos :  ∫⁻ ω, twoSidedReflectionMass γ B Z ω ∂P  < ⊤ := by
      simpa using reflected_reflection_mass_moment_lt_top γ 1 hα hData (by
                    rw [lt_div_iff₀ (sq_pos_of_pos hγ)]
                    nlinarith only [hγ, hγ₂])
  have hp : ∀ᵐ ω ∂P, 0 < twoSidedReflectionMass γ B Z ω := by
      filter_upwards [ ae_lt_top' (twoSidedReflectionMass_rpow_aemeasurable_of_lateral γ (-1) hB hData.2.1) (reflected_reflection_mass_moment_lt_top γ (-1) hα hData (lt_trans (Mathlib.Meta.NormNum.isInt_lt_true (Mathlib.Meta.NormNum.isInt_neg (Eq.refl Neg.neg) (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_one)) (Eq.refl _)) (Mathlib.Meta.NormNum.IsNat.to_isInt (Mathlib.Meta.NormNum.isNat_ofNat ℝ Nat.cast_zero)) (Eq.refl true)) (by positivity))).ne ] with ω hω
      apply pos_iff_ne_zero.mpr
      intro hz
      simp_all
  have hf := twoSidedReflectionMass_finite_ae_of_positive_moment γ 1 hB hData.2.1 zero_lt_one (by simp_all)
  simp_all

/-- Every required real reflection moment is integrable and is exactly the extended-real
moment converted to real. -/
theorem reflected_reflection_real_moment (hq : q < 4/γ^2) :
    Integrable (fun ω => (twoSidedReflectionMass γ B Z ω).toReal ^q) P ∧
     ∫ ω, (twoSidedReflectionMass γ B Z ω).toReal ^q ∂P  =
      (∫⁻ ω, twoSidedReflectionMass γ B Z ω ^q ∂P).toReal := by
  have hm := twoSidedReflectionMass_aemeasurable_of_lateral γ (conditionedPair_aemeasurable hData.1) hData.2.1
  have hf := reflected_reflection_mass_moment_lt_top γ q hα hData hq
  constructor
  · simpa only [ENNReal.toReal_rpow] using
      integrable_toReal_of_lintegral_ne_top (hm.pow_const q) hf.ne
  · simpa only [ENNReal.toReal_rpow] using
      integral_toReal (hm.pow_const q) (ae_lt_top' (hm.pow_const q) hf.ne)

omit hα hData

/-- A common lower limit and fixed-cut upper limits tending to it determine the spatial
limit, even when each fixed-cut error has a cutoff-dependent constant. -/
theorem reflected_ordered_cut_squeeze {ι : Type*} {l : Filter ι} {f g : ι → ℝ} (k error : ℝ → ι → ℝ) {L : ℝ} {Lcut : ℝ → ℝ} (hg : Tendsto g l (𝓝 L)) (hk : ∀ H, 0 < H → Tendsto (k H) l (𝓝 (Lcut H))) (he : ∀ H, 0 < H → Tendsto (error H) l (𝓝 0)) (hL : Tendsto Lcut atTop (𝓝 L)) (hlow : ∀ᶠ i in l, g i ≤ f i) (hupp : ∀ H, 0 < H → ∀ᶠ i in l, f i ≤ k H i+error H i) :
    Tendsto f l (𝓝 L) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [hg.eventually (lt_mem_nhds ha),hlow] with i hi hl
    linarith
  · intro b hb
    obtain ⟨H,hHb,hH⟩ := ((hL.eventually (gt_mem_nhds hb)).and (eventually_gt_atTop (0 : ℝ))).exists
    filter_upwards [(show Tendsto _ l _ by simpa using (hk H hH).add (he H hH)).eventually (gt_mem_nhds hHb),hupp H hH] with i hi hu
    linarith

end DOZZ.Proofs
