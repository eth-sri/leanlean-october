module

public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.GMC.Construction.GMCVertexTiltInputs
public import DOZZ.GMC.Construction.GMCGeneralTiltLimit
import DOZZ.GMC.SharpMoments.SeibergWeight
import DOZZ.GMC.Moments.InversionMixedCovariance
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.GMC.Construction.GMCRootedIdentity
public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import DOZZ.GMC.Construction.RootedMeasureKernel
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import DOZZ.GFFStructure.CircleCovariance
import DOZZ.GMC.FieldGaussianCommonScalar
public import DOZZ.GMC.Construction.GMCIntensityAdapter
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Probability.Kernel.MeasurableLIntegral
public import DOZZ.GFFStructure.AnnularCircleEnergy
public import DOZZ.GFFStructure.CirclePotential
public import DOZZ.GMC.Construction.GMCGeneralTiltBasisProxy
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.GMC.Construction.RootedMarkedL1Limit
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import DOZZ.GMC.Construction.GMCMeasurableVersion
public import DOZZ.GMC.Construction.RootedAllRootFinite

public section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set
open scoped Distributions ENNReal NNReal BoundedContinuousFunction

namespace DOZZ.Proofs

variable {Ω U : Type*} [MeasurableSpace Ω] {V : Type*} {P : Measure Ω} {X : Ω → Distr}
  (hX : IsEquatorGFF P X) [MeasurableSpace U] [MeasurableSpace V] (γ : ℝ) (hγ : 0 < γ)
  (hγ2 : γ < 2) {Xc : Ω → ℂ → ℝ → ℝ} {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M)
  (hXc : IsCircleAverage P X Xc) (hMmeas : Measurable M) {q : Ω → V} (r : ℝ) (hq : Measurable q)
  {H : ℂ → (TestFn → ℝ) → Measure ℂ → ℝ≥0∞} (s : Finset gmcTiltCoordinateIndex)

include hX hXc

include hγ hγ2 hM in
/-- The finite-circle vertex tilt is the specialization of the general chaos tilt to a finite
linear combination of circle averages. -/
theorem equatorGFF_GMC_vertex_tilt {N : ℕ} (α : Fin N → ℝ) (z : Fin N → ℂ) {H : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞} (hH : Measurable (fun q : (TestFn → ℝ) × Measure ℂ => H q.1 q.2)) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp ((∑ k, α k * Xc ω (z k) r) -
        gaussianVariance P (fun ω' => ∑ k, α k * Xc ω' (z k) r) / 2)) *
        H (fun f => X ω f) (M ω) ∂P) =
      ∫⁻ ω, H (fun f => X ω f + ∑ k, α k * circleCross (z k) r f)
        ((M ω).withDensity (fun x => ENNReal.ofReal (Real.exp
          (γ * ∑ k, α k * ∫ v, gffKernel x v ∂circleMeasure (z k) r)))) ∂P := by
  apply (show ∀ (hTilt : (_hγ : 0 < γ) → (_hγ2 : γ < 2) → (_hM : IsGMCOf P X γ M) → (_hH : Measurable fun q : (TestFn → ℝ) × Measure ℂ => H q.1 q.2) → ∀ (L : Ω → ℝ) (_hL : IsGaussianL2Limit P X L) (c : BoundedContinuousFunction ℂ ℝ) (_hc : TendstoUniformly (fun (s : ℝ) (x : ℂ) => gaussianCovariance P (fun ω => Xc ω x s) L) c atTop), (∫⁻ ω, ENNReal.ofReal (Real.exp (L ω - gaussianVariance P L / 2)) * H (X ω) (M ω) ∂P) = ∫⁻ ω, H (fun f => X ω f + gaussianCovariance P (fun ω => X ω f) L) ((M ω).withDensity fun x => ENNReal.ofReal (Real.exp (γ * c x))) ∂P), (∫⁻ ω, ENNReal.ofReal (Real.exp ((∑ k, α k * Xc ω (z k) r) - gaussianVariance P (fun ω' => ∑ k, α k * Xc ω' (z k) r) / 2)) * H (X ω) (M ω) ∂P) = ∫⁻ ω, H (fun f => X ω f + ∑ k, α k * circleCross (z k) r f) ((M ω).withDensity fun x => ENNReal.ofReal (Real.exp (γ * ∑ k, α k * ∫ v, gffKernel x v ∂circleMeasure (z k) r))) ∂P by
      intro hTilt
      classical
      let L (ω : Ω) := ∑ k, α k * Xc ω (z k) r
      obtain ⟨c, hpotential, hcov⟩ :=
        circleAverage_sum_covariance_uniform α z r hX hXc
      have hshift f :
          gaussianCovariance P (fun ω => X ω f) L =
            ∑ k, α k * circleCross (z k) r f := by
        classical
        let _  := hX.1
        have hmean := (circleAverage_isGaussianProcess P X Xc hX hXc).2
        have hmeanY  := equatorGFF_test_integral X hX f
        have htermMem k  :=
          (hXc.2.1 (z k) r).const_mul (α k)
        exact (((gaussianCovariance_eq_covariance_of_mean_zero _ hmeanY (by
                            rw [integral_finsetSum]
                            · simp [integral_const_mul, hmean]
                            · intro k hk
                              exact (htermMem k).integrable (by norm_num))).trans (ProbabilityTheory.covariance_fun_sum_right
                                                  (htermMem) (equatorGFF_test_memLp X hX f))).trans (by
           apply Finset.sum_congr rfl
           intro k hk
           rw [ProbabilityTheory.covariance_const_mul_right, ← gaussianCovariance_eq_covariance_of_mean_zero _ hmeanY (hmean ..)])).trans (by simp [isCircleAverage_cross_covariance hX f hXc _ r])
      exact Eq.trans (by rfl) ((hTilt hγ hγ2 hM hH L (by
          apply circleAverage_sum_isGaussianL2Limit <;> assumption) c hcov).trans (by simp_all)))
  intro hγ' hγ2' hM' hH' L hL c hc
  apply equatorGFF_GMC_tilt <;> assumption

/-- Spatial integration of the Wick root density is integration against the cutoff chaos. -/
theorem regularizedGMC_root_sample_lintegral {Ψ : ℂ × Ω → ℝ≥0∞} (hΨ : Measurable Ψ) :
     ∫⁻ ω, ∫⁻ u, Ψ (u, ω) ∂regularizedGMC P Xc γ r ω ∂P  =
      ∫⁻ u, ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * Xc ω u r - γ ^ 2 / 2 *
        ∫ ω', Xc ω' u r ^ 2 ∂P)) * Ψ (u, ω) ∂P ∂gmcReferenceMeasure := by
  let _ := hX.1
  let V (u : ℂ) := ∫ ω, Xc ω u r ^ 2 ∂P
  let b (u : ℂ) := ENNReal.ofReal (normPlus u ^ (-4 : ℝ))
  let w : ℂ × Ω → ℝ≥0∞ := fun q => ENNReal.ofReal
    (Real.exp (γ * Xc q.2 q.1 r - γ ^ 2 / 2 * V q.1))
  have hV : Measurable V := (((hXc.1 r).comp measurable_swap).pow_const 2).stronglyMeasurable.integral_prod_right.measurable
  have hn : Measurable  fun u : ℂ => normPlus u  :=
    measurable_const.max measurable_norm
  have hb : Measurable b := by
    fun_prop
  have hw : Measurable w := by
    have hx : Measurable  fun q : ℂ × Ω => Xc q.2 q.1 r  :=
      (hXc.1 r).comp measurable_swap
    dsimp [w]
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul hx).sub (by fun_prop)))
  have hprod : Measurable  fun q : Ω × ℂ => b q.2 * w (q.2, q.1) * Ψ (q.2, q.1)  :=
    ((hb.comp measurable_snd).mul (hw.comp measurable_swap)).mul
      (hΨ.comp measurable_swap)
  calc
    _ = ∫⁻ ω, ∫⁻ u, b u * w (u, ω) * Ψ (u, ω) ∂volume ∂P := by
      apply lintegral_congr
      intro ω
      have hd : Measurable  fun u => ENNReal.ofReal
          (Real.exp (γ * Xc ω u r - γ ^ 2 / 2 * V u) * normPlus u ^ (-4 : ℝ))  := by
        have hx : Measurable  fun u : ℂ => Xc ω u r  :=
          (hXc.1 r).comp (measurable_const.prodMk measurable_id)
        fun_prop
      have hs : Measurable  fun u : ℂ => Ψ (u, ω)  :=
        hΨ.comp (measurable_id.prodMk measurable_const)
      rw [regularizedGMC, lintegral_withDensity_eq_lintegral_mul volume hd hs]
      apply lintegral_congr
      intro u
      dsimp [b, w, V]
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
      ac_rfl
    _ = _ := Eq.trans (by rw [← lintegral_prod _ hprod.aemeasurable, lintegral_prod_symm _ hprod.aemeasurable]) (Eq.trans (by
     apply lintegral_congr
     intro u
     simp only [mul_assoc]
     exact lintegral_const_mul _
       (by fun_prop)) (Eq.trans (by
rw [gmcReferenceMeasure]
exact (lintegral_withDensity_eq_lintegral_mul volume hb (by fun_prop)).symm) rfl))

omit hXc

include hMmeas

include hγ hγ2 hM in
/-- The circle-rooted marked expectation converges after integration against any finite root
measure for which the point insertion is almost surely finite. -/
theorem circleRooted_bounded_coordinate_lintegral_tendsto {ν : Measure ℂ} [IsFiniteMeasure ν] (hRoot : ∀ᵐ u ∂ν, ∀ᵐ ω ∂P, IsFiniteMeasure (gmcRootedMeasure γ u (M ω))) (φ : BoundedContinuousFunction (∀ _i , ℝ) ℝ) :
    Tendsto (fun n : ℕ => ∫⁻ u, ∫⁻ ω, ENNReal.ofReal (φ (gmcTiltFiniteCoordinatePath s
      (fun f => X ω f + γ * circleCross u n f)
      ((M ω).withDensity (fun x => ENNReal.ofReal
        (Real.exp (γ ^ 2 * ∫ v, gffKernel x v ∂circleMeasure u n)))))) ∂P ∂ν)
      atTop (𝓝 (∫⁻ u, ∫⁻ ω, ENNReal.ofReal (φ (gmcTiltFiniteCoordinatePath s
        (fun f => X ω f + γ * gffRootCovariance u f)
        (gmcRootedMeasure γ u (M ω)))) ∂P ∂ν)) := by
  let _ := hX.1
  let F (n : ℕ) (q : ℂ × Ω) := ENNReal.ofReal (φ (gmcTiltFiniteCoordinatePath s
(fun f => X q.2 f + γ * circleCross q.1 n f)
((M q.2).withDensity fun x => ENNReal.ofReal
(Real.exp (γ ^ 2 * ∫ v, gffKernel x v ∂circleMeasure q.1 (n : ℝ))))))
  have hF n : Measurable (F n) := ENNReal.measurable_ofReal.comp (φ.continuous.measurable.comp ((measurable_gmcTiltFiniteCoordinatePath s).comp
                              ((show Measurable _ by
                                rw [measurable_pi_iff]
                                intro f
                                exact ((hX.2 f).1.comp measurable_snd).add
                                  (measurable_const.mul ((measurable_circleCross_center f).comp measurable_fst))).prodMk (by
      apply measurable_withDensity_finite_family (w := fun q : (ℂ × Ω) × ℂ => ENNReal.ofReal
         (Real.exp (γ ^ 2 * ∫ v, gffKernel q.2 v ∂circleMeasure q.1.1 n))) (hMmeas.comp measurable_snd) fun q => hM.1 q.2
      exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul ((show Measurable (fun q : ℂ × ℂ => ∫ v, gffKernel q.2 v ∂circleMeasure q.1 n) by
          simp_rw [integral_gffKernel_circleMeasure]
          exact ((Real.measurable_log.comp (by fun_prop)).neg.add (continuous_log_normPlus.measurable.comp measurable_snd)).add
            ((show Measurable  fun u  =>
              ∫ v, Real.log (normPlus v) ∂circleMeasure u n  by
              simpa only [(fun x r => CirclePotential.integral_circleMeasure_eq_circleAverage x r continuous_log_normPlus.measurable)] using  measurable_circleAverage_center continuous_log_normPlus.measurable ).comp measurable_fst)).comp
      
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))))))
  have hbound n q : F n q ≤ ENNReal.ofReal ‖φ‖ := by
    apply ENNReal.ofReal_le_ofReal
    exact (le_abs_self _).trans (φ.norm_coe_le_norm _)
  have hlim : ∀ᵐ u ∂ν, Tendsto (fun n => ∫⁻ ω, F n (u, ω) ∂P) atTop
      (𝓝 (∫⁻ ω, (fun q => ENNReal.ofReal (φ (gmcTiltFiniteCoordinatePath s
(fun f => X q.2 f + γ * gffRootCovariance q.1 f)
(gmcRootedMeasure γ q.1 (M q.2))))) (u, ω) ∂P)) := by
    filter_upwards [hRoot] with u hu
    apply tendsto_lintegral_of_dominated_convergence fun _ => ENNReal.ofReal ‖φ‖
    · fun_prop
    · intro n
      exact ae_of_all _ fun ω => hbound n _
    · simp
    · filter_upwards [(show ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => gmcTiltCoordinatePath (fun f => X ω f + γ * circleCross u (n : ℝ) f) ((M ω).withDensity fun x => ENNReal.ofReal (Real.exp (γ ^ 2 * ∫ v, gffKernel x v ∂circleMeasure u (n : ℝ))))) atTop (𝓝 (gmcTiltCoordinatePath (fun f => X ω f + γ * gffRootCovariance u f) (gmcRootedMeasure γ u (M ω)))) by
          filter_upwards [hu, gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM u]
            with ω hfinite hAtom
          let _ := hfinite
          apply tendsto_pi_nhds.mpr
          intro i
          cases i with
          | inl f =>
            change Tendsto (fun n : ℕ => X ω f + γ * circleCross u (n : ℝ) f) atTop
              (𝓝 (X ω f + γ * gffRootCovariance u f))
            exact tendsto_const_nhds.add
              (((show Tendsto (fun r : ℝ => circleCross u r f) atTop (𝓝 (gffRootCovariance u f)) by
                let k (z : ℂ) := gffRootCovariance z f
                have hk : Continuous k := gffRootCovariance_continuous f
                have hcross r : circleCross u r f =
                    ∫ z, k z ∂circleMeasure u r := by
                  rw [circleCross_eq_integral_testKernel]
                  apply integral_congr_ae
                  filter_upwards with z
                  rfl
                have haverage r : (∫ z, k z ∂circleMeasure u r) =
                    Real.circleAverage k u (Real.exp (-r)) := by
                  exact CirclePotential.integral_circleMeasure_eq_circleAverage u r hk.measurable
                have havg : Tendsto (fun r : ℝ => Real.circleAverage k u (Real.exp (-r))) atTop
                    (𝓝 (Real.circleAverage k u 0)) := (Real.Continuous.circleAverage hk).continuousAt.tendsto.comp (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero)
                simpa [k, hcross, haverage, show Real.circleAverage k u 0 = k u by simp [k]] using havg).comp
                (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).const_mul γ)
          | inr j =>
            have hA : MeasurableSet (gmcTiltCoordinateSet j) := by
              cases j with
              | none => exact MeasurableSet.univ
              | some j => exact gmcLowerBox_measurableSet j
            exact (ENNReal.continuousAt_toReal
              (by simp)).tendsto.comp
                (by
                let w (x : ℂ) := ENNReal.ofReal (Real.exp (γ ^ 2 * gffKernel u x))
                let C  := ENNReal.ofReal (Real.exp (γ ^ 2 * Real.log 2))
                let F (n : ℕ) (x : ℂ) := ((gmcTiltCoordinateSet j) : Set ℂ).indicator (fun x => ENNReal.ofReal
        (Real.exp (γ ^ 2 * ∫ v, gffKernel x v ∂circleMeasure u (n : ℝ)))) x
                have hw : Measurable w := ENNReal.measurable_ofReal.comp
                  (Real.measurable_exp.comp (measurable_const.mul (CirclePotential.measurable_gffKernel u)))
                have hF n : Measurable (F n) := (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
                                                  (measurable_const.mul (continuous_circleKernelPotential u _).measurable))).indicator hA
                have hne : ∀ᵐ x ∂(M ω), x ≠ u := by
                  apply ae_iff.mpr
                  simpa using hAtom
                have hbound n : F n ≤ᵐ[(M ω)] fun x => C * w x := by
                  filter_upwards [hne] with x hxu
                  have hpot : (∫ v, gffKernel x v ∂circleMeasure u n) ≤ gffKernel u x + Real.log 2 := by
                      let _ := circleMeasure_isProbability u n
                      have hrad : Real.exp (-n) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
                      have hpin :  ∫ v, Real.log (normPlus v) ∂circleMeasure u n  ≤
                          Real.log 2 + Real.log (normPlus u) := by
                        simpa using  integral_mono_ae (integrable_log_normPlus_circleMeasure u n)
                             (integrable_const _) (by
                               filter_upwards [ae_mem_sphere_circleMeasure u n] with v hv
                               have hdist : ‖v - u‖ = Real.exp (-n) := by
                                 simp_all
                               have hnorm : ‖v‖ ≤ Real.exp (-n) + ‖u‖ := by
                                 calc
                                   _ = ‖ v - u  + u‖ := by simp
                                   _ ≤ _ := (norm_add_le _ _).trans_eq (by grind)
                               exact (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (by
                                   unfold normPlus
                                   grind)).trans_eq
                                 (Real.log_mul (by norm_num) (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))))) 
                      have hlog : Real.log ‖u - x‖ ≤ Real.log (max (Real.exp (-n)) _) :=
                        Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hxu.symm)) (le_max_right _ _)
                      grind [gffKernel, integral_gffKernel_circleMeasure]
                  by_cases hx : x ∈ ((gmcTiltCoordinateSet j) : Set ℂ)
                  · simpa [F, hx] using (by
                        have h := ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpot (sq_nonneg γ))).trans_eq (by rw [mul_add, Real.exp_add, mul_comm]))
                        grind [ENNReal.ofReal_mul, Real.exp_nonneg])
                  simp [F, hx]
                have hlim : ∀ᵐ x ∂(M ω), Tendsto (fun n => F n x) atTop (𝓝 (((gmcTiltCoordinateSet j) : Set ℂ).indicator w x)) := by
                  filter_upwards [hne] with x hxu
                  have h : Tendsto (fun n : ℕ => ENNReal.ofReal
                      (Real.exp (_ * ∫ v, _ ∂circleMeasure u (n : ℝ)))) atTop
                      (𝓝 (w x)) := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
                    (Real.continuous_exp.continuousAt.tendsto.comp (((show Tendsto (fun r : ℝ => ∫ v, gffKernel x v ∂circleMeasure u r) atTop (𝓝 (gffKernel u x)) by
                      rw [gffKernel_comm u x]
                      let k (z : ℂ) := Real.log (normPlus z)
                      have hk : Continuous k := continuous_log_normPlus
                      have haverage r  :=
                        CirclePotential.integral_circleMeasure_eq_circleAverage u r hk.measurable
                      have hexp  :=
                        Real.tendsto_exp_neg_atTop_nhds_zero
                      have havg : Tendsto (fun r : ℝ => ∫ v, k v ∂circleMeasure u r) atTop
                          (𝓝 (k u)) := by
                        have h : Tendsto (fun r : ℝ => Real.circleAverage k u _) atTop
                            (𝓝 _) :=
                          (Real.Continuous.circleAverage hk).continuousAt.tendsto.comp hexp
                        simp_all
                      simpa only [gffKernel, norm_sub_rev u] using (((tendsto_const_nhds : Tendsto
                                                             _ atTop
                                                               (𝓝 (-Real.log ‖u - x‖ + Real.log (normPlus x)))).add havg).congr' (show (fun r  => ∫ v, gffKernel x v ∂circleMeasure u r) =ᶠ[atTop]
                          fun r => -Real.log _ + Real.log _ +
                            ∫ v, k v ∂circleMeasure u r by
                          filter_upwards [((hexp.eventually (Iio_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr hxu.symm)))).mono fun _ h => h.le)] with r hr
                          grind [integral_gffKernel_circleMeasure]).symm)).comp
                                                          tendsto_natCast_atTop_atTop).const_mul _))
                  by_cases hx : x ∈ ((gmcTiltCoordinateSet j) : Set ℂ)
                  · grind [Set.indicator_of_mem]
                  simp [F, Set.indicator_of_notMem hx]
                simpa only [gmcRootedMeasure, withDensity_apply _ hA, ← lintegral_indicator hA] using (tendsto_lintegral_of_dominated_convergence _ hF hbound (by
                                               let _ := hfinite
                                               rw [lintegral_const_mul C hw]
                                               exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
                                                   simpa only [gmcRootedMeasure, withDensity_apply _ MeasurableSet.univ,
                                                     Measure.restrict_univ, w] using (measure_ne_top (gmcRootedMeasure γ u (M ω)) Set.univ))) hlim)))]
        with ω hω
      apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      apply φ.continuous.continuousAt.tendsto.comp
      apply tendsto_pi_nhds.mpr
      intro i
      exact (tendsto_pi_nhds.mp hω) i.1
  apply tendsto_lintegral_of_dominated_convergence fun _ => ENNReal.ofReal ‖φ‖
  · intro n
    exact (hF n).lintegral_prod_right'
  · intro n
    exact ae_of_all _ fun u => (lintegral_mono fun ω => hbound n (u, ω)).trans_eq (by simp)
  · simp only [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
  assumption

/-- The point-rooted field and chaos coordinate path is jointly measurable. -/
theorem measurable_pointRootedCoordinatePath (hfinite : ∀ ω, IsFiniteMeasure (M ω)) :
    Measurable (fun q : ℂ × Ω => gmcTiltCoordinatePath
      (fun f => X q.2 f + γ * gffRootCovariance q.1 f)
      (gmcRootedMeasure γ q.1 (M q.2))) := measurable_gmcTiltCoordinatePath.comp
                                       ((show Measurable _ by
                                         rw [measurable_pi_iff]
                                         intro f
                                         exact ((hX.2 f).1.comp measurable_snd).add
                                           (measurable_const.mul ((gffRootCovariance_continuous f).measurable.comp measurable_fst))).prodMk (measurable_gmcRootedMeasure_family γ hMmeas hfinite))

include hγ hγ2 hM hXc in
/-- The finite-dimensional rooted marked law on a bounded root set. -/
theorem rooted_finite_coordinate_law {A : Set ℂ} (hA : MeasurableSet A) {R : ℝ} (hAR : A ⊆ Metric.closedBall 0 R) (hRoot : ∀ᵐ u ∂gmcReferenceMeasure.restrict A,
      ∀ᵐ ω ∂P, IsFiniteMeasure (gmcRootedMeasure γ u (M ω))) :
    Measure.map (fun ω => gmcTiltFiniteCoordinatePath s (fun f => X ω f) (M ω))
      (P.withDensity (fun ω => M ω A)) =
    Measure.map (fun q  => gmcTiltFiniteCoordinatePath s
      (fun f => X q.2 f + γ * gffRootCovariance q.1 f)
      (gmcRootedMeasure γ q.1 (M q.2))) ((gmcReferenceMeasure.restrict A).prod P) := by
  let _ := hX.1
  let _ : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
  have hmass : Measurable (fun ω => M ω A) := (Measure.measurable_coe hA).comp hMmeas
  let _ := isFiniteMeasure_withDensity (by
      rw [equatorGFF_GMC_intensity   (γ := γ) (M := M) (A := A) hX hγ hγ2 hA hM]
      simp)
  have hl : Measurable (fun ω => gmcTiltFiniteCoordinatePath s (X ω) (M ω)) :=
    (measurable_gmcTiltFiniteCoordinatePath s).comp
      ((measurable_pi_iff.mpr fun f => (hX.2 f).1).prodMk hMmeas)
  have hr : Measurable (fun q : ℂ × Ω => gmcTiltFiniteCoordinatePath s
      (fun f => X q.2 f + γ * gffRootCovariance q.1 f)
      (gmcRootedMeasure γ q.1 (M q.2))) := by
    rw [measurable_pi_iff]
    exact fun i => (measurable_pi_apply i.1).comp
      (measurable_pointRootedCoordinatePath (P := P) (X := X) (M := M) hX γ hMmeas hM.1)
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro φ
  rw [lintegral_map (by fun_prop) hl, lintegral_map (by fun_prop) hr, lintegral_withDensity_eq_lintegral_mul _ hmass (by fun_prop)]
  have hj : AEMeasurable (fun q : _ => (φ _ : ℝ≥0∞))
      ((gmcReferenceMeasure.restrict A).prod P) := (measurable_coe_nnreal_ennreal.comp (φ.continuous.measurable.comp hr)).aemeasurable
  rw [lintegral_prod _ hj]
  let ψ := φ.comp ((↑) : ℝ≥0 → ℝ) NNReal.isometry_coe.lipschitzWith
  simpa only [ψ, BoundedContinuousFunction.comp_apply, ENNReal.ofReal_coe_nnreal,
    Pi.mul_apply, mul_comm] using (show (∫⁻ ω, ENNReal.ofReal (ψ (gmcTiltFiniteCoordinatePath s (fun f => X ω f) (M ω))) * M ω A ∂P) = ∫⁻ u in A, ∫⁻ ω, ENNReal.ofReal (ψ (gmcTiltFiniteCoordinatePath s (fun f => X ω f + γ * gffRootCovariance u f) (gmcRootedMeasure γ u (M ω)))) ∂P ∂gmcReferenceMeasure by
      let _ : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
      let mark (ω : Ω) := ψ (gmcTiltFiniteCoordinatePath s (X ω) (M ω))
      let H (u : ℂ) (q : TestFn → ℝ) (μ : Measure ℂ) := A.indicator (fun _ => ENNReal.ofReal (ψ (gmcTiltFiniteCoordinatePath s q μ))) u
      have heq n :
          (∫⁻ ω, ENNReal.ofReal (mark ω) * regularizedGMC P Xc γ n ω A ∂P) =
          ∫⁻ u in A, ∫⁻ ω, ENNReal.ofReal (ψ (gmcTiltFiniteCoordinatePath s
            (fun f => X ω f + γ * circleCross u n f)
            ((M ω).withDensity fun x => ENNReal.ofReal
             (Real.exp (γ ^ 2 * ∫ v, gffKernel x v ∂circleMeasure u n))))) ∂P
            ∂gmcReferenceMeasure := by
        have ht : (∫⁻ ω, ∫⁻ u, H u (fun f => X ω f) (M ω) ∂regularizedGMC P Xc γ n ω ∂P) = ∫⁻ u, ∫⁻ ω, H u (fun f => X ω f + γ * circleCross u n f) ((M ω).withDensity fun x => ENNReal.ofReal (Real.exp (γ ^ 2 * ∫ v, gffKernel x v ∂circleMeasure u n))) ∂P ∂gmcReferenceMeasure := by
            have hH : Measurable (fun q : ℂ × (_ × _) => H q.1 q.2.1 q.2.2) := ((ENNReal.measurable_ofReal.comp (ψ.continuous.measurable.comp ((measurable_gmcTiltFiniteCoordinatePath s).comp measurable_snd))).indicator (hA.preimage measurable_fst))
            have hfield : Measurable  fun ω f => X ω f  := by
              rw [measurable_pi_iff]
              exact fun f => (hX.2 f).1
            have hobs : Measurable  fun q : ℂ × Ω => H q.1 (X q.2) (M q.2)  :=
              hH.comp (measurable_fst.prodMk
                ((hfield.comp measurable_snd).prodMk (hMmeas.comp measurable_snd)))
            rw [regularizedGMC_root_sample_lintegral (P := P) (X := X) (Xc := Xc) hX γ hXc n hobs]
            apply lintegral_congr
            intro u
            have hvar : gaussianVariance P (fun ω => γ * Xc ω u n) =
                γ ^ 2 * ∫ ω, Xc ω u n ^ 2 ∂P := by
              grind [gaussianVariance, gaussianCovariance, integral_const_mul]
            have ht := equatorGFF_GMC_vertex_tilt (P := P) (X := X) (M := M) (Xc := Xc) (H := H u) hX γ hγ hγ2 hM hXc n (fun _ : Fin 1 => γ) (fun _ => u) (by fun_prop)
            simp at ht
            rw [hvar] at ht
            have hleft (ω : Ω) : γ * Xc ω u n -
                (γ ^ 2 * ∫ ω', Xc ω' u n ^ 2 ∂P) / 2 =
                γ * Xc ω u n - γ ^ 2 / 2 * ∫ ω', Xc ω' u n ^ 2 ∂P := by ring
            have hright (x : ℂ) : γ * (γ * ∫ v, gffKernel x v ∂circleMeasure u n) =
                γ ^ 2 * ∫ v, gffKernel x v ∂circleMeasure u n := by ring
            simpa only [hleft, hright] using ht
        have hl : (∫⁻ ω, ∫⁻ u, H u (X ω) (M ω)
            ∂regularizedGMC P Xc γ n ω ∂P) =
            ∫⁻ ω, ENNReal.ofReal (mark ω) * regularizedGMC P Xc γ n ω A ∂P := by
          grind [lintegral_indicator_const]
        have hr : (∫⁻ u, ∫⁻ ω, H u (fun f => X ω f + γ * circleCross u n f)
            ((M ω).withDensity fun x => ENNReal.ofReal
             (Real.exp (γ ^ 2 * ∫ v, gffKernel x v ∂circleMeasure u n))) ∂P
            ∂gmcReferenceMeasure) =
            ∫⁻ u in A, ∫⁻ ω, ENNReal.ofReal (ψ (gmcTiltFiniteCoordinatePath s
              (fun f => X ω f + γ * circleCross u n f)
              ((M ω).withDensity fun x => ENNReal.ofReal
               (Real.exp (γ ^ 2 * ∫ v, gffKernel x v ∂circleMeasure u n))))) ∂P
              ∂gmcReferenceMeasure := by
          rw [← lintegral_indicator hA]
          apply lintegral_congr
          intro u
          by_cases hu : u ∈ A
          · simp [H, Set.indicator_of_mem hu]
          simp [H, Set.indicator_of_notMem hu]
        grind
      have hr := circleRooted_bounded_coordinate_lintegral_tendsto    hX γ hγ hγ2 hM hMmeas s hRoot ψ
      exact tendsto_nhds_unique (regularizedGMC_bounded_mass_mark_lintegral_tendsto (P := P) (X := X) (M := M) (Xc := Xc) (A := A) (R := R) (φ := mark) hX γ hγ hγ2 hM hXc hA (ψ.continuous.measurable.comp
                                                                 (by fun_prop)).aestronglyMeasurable (norm_nonneg _) hAR (fun ω => (fun q => (φ q).coe_nonneg) _) fun ω => ψ.norm_coe_le_norm _) (by simp_all))

omit hX hMmeas

/-- Finite measures on a product sigma algebra are determined by all finite-coordinate maps. -/
theorem measure_eq_of_finite_coordinate_map_eq
    {ι : Type*} (μ ν : Measure (ι → ℝ)) [IsFiniteMeasure μ]
    (h : ∀ s : Finset ι, Measure.map (fun q  => fun i : {i // i ∈ s} => q i.1) μ =
      Measure.map (fun q  => fun i  => q i.1) ν) : μ = ν := by
  let C := measurableCylinders fun _ : ι => ℝ
  have hC : ∀ A ∈ C, μ A = ν A := by
    intro A hA
    obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders A).mp hA
    have hm : Measurable (fun q : ι → ℝ => fun i : {i // i ∈ s} => _) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply i.1
    have heq := congrArg (fun m  => m S) (h s)
    rw [Measure.map_apply hm hS, Measure.map_apply hm hS] at heq
    assumption
  exact ext_of_generate_finite C
    (generateFrom_measurableCylinders ).symm
    isPiSystem_measurableCylinders hC
    (hC Set.univ (univ_mem_measurableCylinders _))

include hq

/-- Attaching a measurable sample mark to a finite random measure gives a measurable measure
family on the product. No uniform bound on its masses is required. -/
theorem measurable_markedMeasure_family {M : Ω → Measure U} (hM : Measurable M) (hfinite : ∀ ω, IsFiniteMeasure (M ω)) :
    Measurable  fun ω => Measure.map (fun u => (u, q ω)) (M ω)  := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have hmap ω : Measurable  fun u : U => (u, q ω)  :=
    measurable_id.prodMk measurable_const
  rw [show (fun ω => Measure.map _ _ S) =
      fun ω => ∫⁻ u, S.indicator (fun _ => (1 : ℝ≥0∞)) (u, q ω) ∂M ω by
      funext ω
      rw [Measure.map_apply (hmap ω) hS]
      have hi := lintegral_indicator_const_comp (μ := M ω) (f := fun u : U => (u, q ω)) (hmap ω) hS 1
      grind]
  apply measurable_lintegral_finite_family (μ := M) (f := fun p  => S.indicator _ (p.2, q p.1)) hM hfinite
  fun_prop

/-- The expected marked measure is finite whenever the expected total mass is finite. -/
theorem isFiniteMeasure_bind_markedMeasure {M : Ω → Measure U} (hM : Measurable M) (hfinite : ∀ ω, IsFiniteMeasure (M ω)) (hmean :  ∫⁻ ω, M ω Set.univ ∂P  < ⊤) :
    IsFiniteMeasure (P.bind  fun ω => Measure.map (fun u => (u, q ω)) (M ω) ) := by
  constructor
  rw [Measure.bind_apply MeasurableSet.univ
    (measurable_markedMeasure_family hq hM hfinite).aemeasurable]
  have heq ω : Measure.map (fun u => (u, q ω)) (M ω) Set.univ = M ω Set.univ := by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,
      Set.preimage_univ]
  grind

/-- Rectangle masses of the expected marked measure are the marked-law masses weighted by the
random mass of the root set. -/
theorem bind_markedMeasure_apply_prod {M : Ω → Measure U} (hM : Measurable M) (hfinite : ∀ ω, IsFiniteMeasure (M ω)) {A : Set U} (hA : MeasurableSet A) {D : Set V} (hD : MeasurableSet D) :
    P.bind (fun ω => Measure.map (fun u => (u, q ω)) (M ω)) (A ×ˢ D) =
      Measure.map q (P.withDensity  fun ω => M ω A ) D := by
  rw [Measure.bind_apply (hA.prod hD)
    (measurable_markedMeasure_family hq hM hfinite).aemeasurable,
    Measure.map_apply hq hD, withDensity_apply _ (hD.preimage hq),
    ← lintegral_indicator (hD.preimage hq)]
  apply lintegral_congr
  intro ω
  rw [Measure.map_apply (by fun_prop) (hA.prod hD)]
  by_cases hω : q ω ∈ D
  · simp_all
  simp_all

omit hq

include hX hγ hγ2 hM hMmeas

/-- For a measurable GMC version, point-insertion finiteness for reference-almost every root
is the only remaining input to the full rooted identity. -/
theorem rooted_GMC_identity_of_ae_root_finite_measurable (hRoot : ∀ᵐ u ∂gmcReferenceMeasure,
      ∀ᵐ ω ∂P, IsFiniteMeasure (gmcRootedMeasure γ u (M ω))) (hH : Measurable (fun q : ℂ × ((TestFn → ℝ) × Measure ℂ) => H q.1 q.2.1 q.2.2)) :
    (∫⁻ ω, ∫⁻ u, H u (fun f => X ω f) (M ω) ∂M ω ∂P) =
      ∫⁻ u, ∫⁻ ω, H u (fun f => X ω f + γ * gffRootCovariance u f)
        (gmcRootedMeasure γ u (M ω)) ∂P ∂gmcReferenceMeasure := by
  obtain ⟨Xc, hXc, _⟩ := hM.2
  let B (n : ℕ) := Metric.closedBall (0 : ℂ) n
  have hB (n : ℕ) : MeasurableSet (B n) := measurableSet_closedBall
  have hmono : Monotone B := fun i j hij => Metric.closedBall_subset_closedBall (by gcongr)
  have hcover : ⋃ n, B n = Set.univ := Metric.iUnion_closedBall_nat _
  have hmeas (n : ℕ) : Measurable (fun ω => ∫⁻ u in B n, H u (X ω) (M ω) ∂M ω) := by
    rw [show (fun ω => ∫⁻ u in B n, H .. ∂M ω) =
        fun ω => ∫⁻ u, (B n).indicator (fun u => H u (X ω) (M ω)) u ∂M ω by simp_all]
    exact measurable_lintegral_finite_family (μ := M) hMmeas hM.1 ((hH.comp (measurable_snd.prodMk
          (((measurable_pi_iff.mpr fun f => (hX.2 f).1).comp measurable_fst).prodMk (hMmeas.comp measurable_fst)))).indicator ((hB n).preimage measurable_snd))
  have hleft ω : (∫⁻ u, H u (X ω) (M ω) ∂M ω) =
      ⨆ n, ∫⁻ u in B n, H u (X ω) (M ω) ∂M ω := by
    simpa only [hcover, Measure.restrict_univ] using
      (setLIntegral_iUnion_of_directed 
        _ hmono.directed_le)
  simp_rw [hleft]
  rw [lintegral_iSup hmeas, show (∫⁻ u, ∫⁻ ω, H u _
      _ ∂P ∂gmcReferenceMeasure) =
      ⨆ n, ∫⁻ u in B n, ∫⁻ ω, H u _
        _ ∂P ∂gmcReferenceMeasure by
      simpa only [hcover, Measure.restrict_univ] using
        (setLIntegral_iUnion_of_directed 
          _ hmono.directed_le)]
  · apply congrArg
    funext n
    have hB : MeasurableSet _ := (hB n)
    have hRoot : ∀ᵐ u ∂gmcReferenceMeasure.restrict (B n), ∀ᵐ ω ∂P, IsFiniteMeasure _ := (ae_restrict_of_ae hRoot)
    let _ := hX.1
    obtain ⟨K, hK, hfactor⟩ := (show ∃ K , Measurable K ∧ ∀ (u : ℂ) (q : TestFn → ℝ) (μ : Measure ℂ), IsFiniteMeasure μ → H u q μ = K (u, gmcTiltCoordinatePath q μ) by
        let Q := TestFn → ℝ
        let E := Option (ℚ × ℚ) → ℝ≥0∞
        let lift : ℂ ×  Q × FiniteMeasure ℂ  → ℂ ×  Q × E  :=
          Prod.map id gmcJointFiniteEval
        have hPull : Measurable  fun p : ℂ ×  Q × FiniteMeasure ℂ  =>
            H p.1 p.2.1 (p.2.2 : _)  := hH.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd |>.prodMk
                                            (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd))))
        obtain ⟨G, hG, hGfactor⟩ := (show @Measurable _ _
            (MeasurableSpace.comap lift inferInstance) inferInstance
            _ by
            rw [show MeasurableSpace.comap .. =
              (inferInstance : MeasurableSpace _) by
                change MeasurableSpace.comap _
                  ((inferInstance : MeasurableSpace ℂ).prod inferInstance) = _
                rw [MeasurableSpace.comap_prodMap, MeasurableSpace.comap_id, show MeasurableSpace.comap .. =
              (inferInstance : MeasurableSpace _) by
                    change MeasurableSpace.comap _
                      ((inferInstance : MeasurableSpace Q).prod (inferInstance : MeasurableSpace E)) =
                      (inferInstance : MeasurableSpace Q).prod (inferInstance : MeasurableSpace (FiniteMeasure ℂ))
                    rw [MeasurableSpace.comap_prodMk, MeasurableSpace.prod, gmcFiniteMeasure_sigma_eq, MeasurableSpace.comap_comp]
                    rfl]
                rfl]
            assumption).exists_eq_measurable_comp
        let decode (v : gmcTiltCoordinateIndex → ℝ) := (fun f => v (.inl f), fun j => ENNReal.ofReal (v (.inr j)))
        refine ⟨fun p => G (p.1, decode p.2),
          by fun_prop, ?_⟩
        intro u q μ hμ
        have heq : decode (gmcTiltCoordinatePath q μ) =
            gmcJointFiniteEval (q, ⟨μ, hμ⟩) := by
          apply Prod.ext
          · rfl
          · funext j
            change ENNReal.ofReal (μ _).toReal =
              gmcFiniteMeasureEval ⟨μ, hμ⟩ j
            rw [ENNReal.ofReal_toReal (by simp)]
            rfl
        have hf := congrFun hGfactor (u, (q, ⟨μ, hμ⟩))
        change H u q μ = G _ at hf
        grind)
    let leftPath : Ω → gmcTiltCoordinateIndex → ℝ := fun ω =>
      gmcTiltCoordinatePath (X ω) (M ω)
    let rightPath : ℂ × Ω → gmcTiltCoordinateIndex → ℝ := fun q =>
      gmcTiltCoordinatePath (fun f => X q.2 f + γ * gffRootCovariance q.1 f)
        (gmcRootedMeasure γ q.1 (M q.2))
    have hr  := measurable_pointRootedCoordinatePath    hX γ hMmeas hM.1
    have hfin ω : IsFiniteMeasure ((M ω).restrict (B n)) := by
      let _ := hM.1 ω
      infer_instance
    have hjoint : P.bind (fun ω => Measure.map (fun u => (u, gmcTiltCoordinatePath (X ω) (M ω))) ((M ω).restrict (B n))) = Measure.map (fun q  => (q.1, gmcTiltCoordinatePath (fun f => X q.2 f + γ * gffRootCovariance q.1 f) (gmcRootedMeasure γ q.1 (M q.2)))) ((gmcReferenceMeasure.restrict (B n)).prod P) := by
        let _ := hX.1
        let _ : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
        let leftPath : Ω → gmcTiltCoordinateIndex → ℝ := fun ω =>
          gmcTiltCoordinatePath (X ω) (M ω)
        have hl  := measurable_gmcTiltCoordinatePath.comp
          ((measurable_pi_iff.mpr fun f => (hX.2 f).1).prodMk hMmeas)
        have hr  := measurable_pointRootedCoordinatePath    hX γ hMmeas hM.1
        have hres : Measurable (fun ω => (M ω).restrict (B n)) := by
          apply Measure.measurable_of_measurable_coe
          intro A hA
          simp_rw [Measure.restrict_apply hA]
          exact (Measure.measurable_coe (hA.inter hB)).comp hMmeas
        have hfin ω : IsFiniteMeasure ((M ω).restrict (B n)) := by
          infer_instance
        let _ := isFiniteMeasure_bind_markedMeasure  (q := leftPath) hl hres hfin (by
            simp
            rw [equatorGFF_GMC_intensity (P := P) (X := X) (γ := γ) (M := M) (A := ((B n) : Set ℂ)) hX hγ hγ2 hB hM]
            simp)
        apply Measure.ext_prod
        intro A D hA hD
        rw [bind_markedMeasure_apply_prod (P := P) (q := leftPath) (A := A) (D := D) hl hres hfin hA hD, show (fun ω => (M ω).restrict _ A) = fun ω => M ω _ by
            funext ω
            exact Measure.restrict_apply hA, congrArg (fun μ  => μ D) (show Measure.map .. = Measure.map (fun q : ℂ × Ω => gmcTiltCoordinatePath (fun f => X q.2 f + γ * gffRootCovariance q.1 f) (gmcRootedMeasure γ q.1 ..)) _ by
            have hA := (hA.inter hB)
            let _ : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
            let _ := isFiniteMeasure_withDensity (by
                rw [equatorGFF_GMC_intensity (P := P) (X := X) (γ := γ) (M := M) (A := ((A ∩ ((B n) : Set ℂ)) : Set ℂ)) hX hγ hγ2 hA hM]
                simp)
            have hl : Measurable  fun ω => gmcTiltCoordinatePath (X ω) (M ω)  :=
              measurable_gmcTiltCoordinatePath.comp
                ((measurable_pi_iff.mpr fun f => (hX.2 f).1).prodMk hMmeas)
            apply measure_eq_of_finite_coordinate_map_eq
            intro s
            have hm : Measurable  fun q : gmcTiltCoordinateIndex → ℝ =>
                fun i : {i // i ∈ s} => _  :=
              measurable_pi_iff.mpr fun i => measurable_pi_apply i.1
            rw [Measure.map_map hm hl, Measure.map_map hm (by fun_prop)]
            exact rooted_finite_coordinate_law (P := P) (X := X) (M := M) (Xc := Xc) (A := ((A ∩ ((B n) : Set ℂ)) : Set ℂ)) (R := n) hX γ hγ hγ2 hM hXc hMmeas s hA (Set.inter_subset_right.trans Set.Subset.rfl) (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right hRoot)), Measure.map_apply hr hD,
          Measure.map_apply (measurable_fst.prodMk hr) (hA.prod hD), ← Measure.restrict_restrict hA, Measure.restrict_prod_eq_prod_univ,
          Measure.restrict_apply (hr hD)]
        congr 1
        grind
    calc
      _ = ∫⁻ ω, ∫⁻ u in (B n), K (u, leftPath ω) ∂M ω ∂P := by
        apply lintegral_congr
        intro ω
        apply lintegral_congr
        intro u
        exact hfactor u _ _ (hM.1 ω)
      _ = ∫⁻ p, K p ∂P.bind (fun ω => Measure.map (fun u => (u, leftPath ω)) ((M ω).restrict (B n))) := by
        rw [Measure.lintegral_bind (measurable_markedMeasure_family (q := leftPath) (measurable_gmcTiltCoordinatePath.comp
                                                                                ((measurable_pi_iff.mpr fun f => (hX.2 f).1).prodMk hMmeas)) (by
                       apply Measure.measurable_of_measurable_coe
                       intro A hA
                       simp_rw [Measure.restrict_apply hA]
                       exact (Measure.measurable_coe (hA.inter hB)).comp hMmeas) hfin).aemeasurable hK.aemeasurable]
        apply lintegral_congr
        intro ω
        exact (lintegral_map hK (by fun_prop)).symm
      _ = ∫⁻ p, K p ∂Measure.map (fun q  => (q.1, rightPath q))
          ((gmcReferenceMeasure.restrict (B n)).prod P) := by grind
      _ = ∫⁻ u in (B n), ∫⁻ ω, K (u, rightPath (u, ω)) ∂P ∂gmcReferenceMeasure := by
        rw [lintegral_map hK (measurable_fst.prodMk hr)]
        apply lintegral_prod <;> fun_prop
      _ = _ := by
        apply lintegral_congr_ae
        filter_upwards [hRoot] with u hu
        apply lintegral_congr_ae
        filter_upwards [hu] with ω hω
        grind
  · intro i j hij ω
    exact lintegral_mono' (Measure.restrict_mono (hmono hij) le_rfl) le_rfl

omit hMmeas

/-- The exact rooted identity, using almost sure finiteness at every deterministic root. -/
theorem equatorGFF_rooted_GMC_identity (hH : Measurable (fun q : ℂ × ((TestFn → ℝ) × Measure ℂ) =>
      H q.1 q.2.1 q.2.2)) :
    (∫⁻ ω, ∫⁻ u, H u (fun f => X ω f) (M ω) ∂M ω ∂P) =
      ∫⁻ u, ∫⁻ ω, H u (fun f => X ω f + γ * gffRootCovariance u f)
        (gmcRootedMeasure γ u (M ω)) ∂P ∂gmcReferenceMeasure := by
  obtain ⟨N, hNmeas, hNfinite, hMN⟩ := equatorGFF_GMC_measurable_version hX hγ hγ2 hM
  exact Eq.trans (by
          apply lintegral_congr_ae
          filter_upwards [hMN] with ω hω
          grind) ((rooted_GMC_identity_of_ae_root_finite_measurable hX γ hγ hγ2 (by
      obtain ⟨Xc, hXc, hconv⟩ := hM.2
      refine ⟨hNfinite, Xc, hXc, fun f => ?_⟩
      apply TendstoInMeasure.congr_right _ (hconv f)
      filter_upwards [hMN] with ω hω
      grind) hNmeas (by
      filter_upwards [ ae_of_all gmcReferenceMeasure fun u => equatorGFF_rooted_measure_finite hX hγ hγ2 u hM ] with u hu
      filter_upwards [hu, hMN] with ω hω heq
      rwa [← heq]) hH).trans (by
     apply lintegral_congr
     intro u
     apply lintegral_congr_ae
     filter_upwards [hMN] with ω hω
     grind))

end DOZZ.Proofs
