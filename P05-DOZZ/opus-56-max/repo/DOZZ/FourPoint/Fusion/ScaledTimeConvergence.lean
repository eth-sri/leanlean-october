module

public import DOZZ.FourPoint.Reflected.SourceLateralWitness
public import DOZZ.FourPoint.TaylorTimeIntegration
import DOZZ.FourPoint.Reflected.ReflectionCutRealMoments
import DOZZ.FourPoint.Reflected.OuterMassLimit
import DOZZ.FourPoint.Fusion.MovingMassConvergence
import DOZZ.FourPoint.Fusion.RootOnlyMass
import DOZZ.FourPoint.Fusion.ScaledFactor
import DOZZ.GMC.Construction.RootedMeasureKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Sequences
public import DOZZ.FourPoint.Fusion.MovingMass
public import DOZZ.FourPoint.Fusion.MovingRootFiniteness
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The spatial domination is uniform in time, leaving the integrable weight `t^e`. -/
theorem fusionScaledTimeIntegral_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {α₁ α₂ α₃ : ℝ} (hα : γ / 2 ≤ α₁) (hα₁ : α₁ < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (s : ℝ) (hs : s < 0) {K : ℂ → ℂ} (hKm : Measurable K) (hK : Integrable K volume) (e : ℝ) (he : -1 < e) :
    Tendsto (fun z  => ∫ t in Icc 0 1, ((1 - t) * t ^ e : ℝ) *
      (∫ y , K y * (fusionScaledFactor P M γ α₁ α₂ α₃ s y (t * z))))
      (nhds 0) (nhds ((1 / ((e + 1) * (e + 2)) : ℝ) *
        ((∫ y , K y) *
          (∫⁻ ω, fusionMovingMass γ α₁ α₂ α₃ 1 0 (M ω) ^ s ∂P).toReal))) := by
  obtain ⟨B, hB, hb⟩ := fusionScaledFactor_uniform_bound hX hγ hγ2 hM α₁ α₂ α₃ hs.le
  let D := (∫ y , ‖K y‖) * B
  have hspacebound (w : ℂ) : ‖w‖ ≤ 1 →
‖∫ y , K y * (fusionScaledFactor P M γ α₁ α₂ α₃ s y w)‖ ≤ D := fun hw => (norm_integral_le_of_norm_le (hK.norm.mul_const B)
                        (ae_of_all _ fun y => by
                        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                        bound)).trans_eq (integral_mul_const _ _)
  have hdom : ∀ᶠ z  in nhds 0, ∀ᵐ t  ∂volume.restrict (Icc 0 1),
      ‖((1 - t) * t ^ e : ℝ) *
        (∫ y : ℂ, K y * (fusionScaledFactor P M γ α₁ α₂ α₃ s y (t * z) : ℂ))‖ ≤ t ^ e * D := by
    have hz : ∀ᶠ z : ℂ in nhds 0, ‖z‖ ≤ 1 :=
      ((continuous_norm.tendsto _).eventually_lt_const (by simp)).mono fun _ h => h.le
    filter_upwards [hz] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have htz : ‖t * z‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans (by linarith)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (Real.rpow_nonneg ht.1 _))]
    grind [mul_le_mul, mul_le_of_le_one_left, Real.rpow_nonneg]
  have hlim : ∀ᵐ t  ∂volume.restrict (Icc 0 1), Tendsto
      (fun z  => ((1 - t) * t ^ e : ℝ) *
         ∫ y , K y * (fusionScaledFactor P M γ α₁ α₂ α₃ s y (t * z) : ℂ) )
      (nhds 0) (nhds (((1 - t) * t ^ e : ℝ) *
        ((∫ y , K y) *
          (∫⁻ ω, fusionMovingMass γ α₁ α₂ α₃ 1 0 (M ω) ^ s ∂P).toReal))) := by
    apply ae_of_all
    intro t
    exact tendsto_const_nhds.mul ((show Tendsto (fun z : ℂ => ∫ y : ℂ, K y * (fusionScaledFactor P M γ α₁ α₂ α₃ s y z : ℂ)) (nhds 0) (nhds ((∫ y : ℂ, K y) * ((∫⁻ ω, fusionMovingMass γ α₁ α₂ α₃ 1 0 (M ω) ^ s ∂P).toReal : ℂ))) by
        obtain ⟨B, hB, hbound⟩ := fusionScaledFactor_uniform_bound hX hγ hγ2 hM α₁ α₂ α₃ hs.le
        have hmeas := fusionScaledFactor_measurable hX hγ hγ2 hM α₁ α₂ α₃ s
        have hF : ∀ᶠ z : ℂ in nhds 0, AEStronglyMeasurable
            (fun y => K y * (fusionScaledFactor P M γ α₁ α₂ α₃ s y z)) volume := by
          apply Eventually.of_forall
          measurability
        have h := tendsto_integral_filter_of_dominated_convergence _
          hF (by
            have hz : ∀ᶠ z : ℂ in nhds 0, ‖z‖ ≤ 1 := ((continuous_norm.tendsto (0 : ℂ)).eventually_lt_const (by simp)).mono fun z h => h.le
            filter_upwards [hz] with z hz
            exact ae_of_all _ fun y => by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              bound) (hK.norm.mul_const B) (by
            filter_upwards [Measure.ae_ne volume (0 : ℂ)] with y hy
            have hf : Tendsto (fusionScaledFactor P M γ α₁ α₂ α₃ s y) (nhds 0) (nhds ((∫⁻ ω, fusionMovingMass γ α₁ α₂ α₃ y 0 (M ω) ^ s ∂P).toReal)) := by
                have h := (show Tendsto (fun z  => ‖y * z - 1‖ ^ (-γ * α₂)) _ _ by
                    simpa only [Function.comp_def, Real.one_rpow] using
                      (Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)).tendsto.comp (by
                        have hc : Continuous  fun z : ℂ => y * z - (1 : ℂ)  :=
                          (continuous_const.mul continuous_id).sub continuous_const
                        simpa using hc.norm.tendsto (0 : ℂ))).mul ((ENNReal.continuousAt_toReal (fusionMovingMass_inverse_expectation_finite γ hX α₁ hγ hγ2 α₂ hM α₃ y hs.le).ne).tendsto.comp (show Tendsto (fun z => ∫⁻ ω, fusionMovingMass γ α₁ α₂ α₃ y z (M ω) ^ s ∂P) (nhds 0) (nhds (∫⁻ ω, fusionMovingMass γ α₁ α₂ α₃ y 0 (M ω) ^ s ∂P)) by
                    obtain ⟨p, hp, hp1, hpRange⟩ := fusion_small_moment_order γ α₁ hγ hα₁
                    apply tendsto_iff_seq_tendsto.mpr
                    intro z hz
                    let _  := hX.1
                    obtain ⟨C, hC, hbound⟩ := fusionMovingMass_inverse_moment_uniform γ hX α₁ hγ α₂ hγ2 α₃ hM (2 * s) (by linarith)
                    obtain ⟨N, hN⟩ := eventually_atTop.mp (by
                        have h : Tendsto (fun n => ‖z n‖) atTop (nhds 0) := by
                          simpa only [Function.comp_def, norm_zero] using continuous_norm.continuousAt.tendsto.comp hz
                        exact (h.eventually_lt_const zero_lt_one).mono fun _ h => h.le)
                    let f (n : ℕ) (ω : Ω) := fusionMovingMass γ α₁ α₂ α₃ y (z (n + N)) (M ω)
                    let g (ω : Ω) := fusionMovingMass γ α₁ α₂ α₃ y 0 (M ω)
                    have hf n : AEMeasurable (f n) P := fusionMovingMass_aemeasurable hX hγ hγ2 hM α₁ α₂ α₃ y _
                    have hfb n : ∫⁻ ω, f n ω ^ (2 * s) ∂P ≤ C := hbound y _ (hN _ (by linarith))
                    exact (tendsto_add_atTop_iff_nat N).mp (momentConv_tendsto_of_rpow_ne_top (by
                                                   simpa only [g, fusionMovingMass, fusionMovingKernel, mul_zero] using
                                                     (fusion_limitingRootedKernel_finite_ae hX hγ hγ2 hM hα₁ hα₂ hα₃).mono
                                                       fun _ h => h.ne) hC.ne hf (fusionMovingMass_tendstoInMeasure_seq hX hγ hγ2 hM hα hα₁ hα₂ hα₃ hp hp1 hpRange hy (hz.comp (tendsto_add_atTop_nat N))) hs.ne (by grind) hfb (fun n =>
                                                                                                   momentConv_ae_rpow_ne_top_of_neg hC.ne (hf n) hs (by linarith) (hfb n)) (momentConv_ae_rpow_ne_top_of_neg hC.ne (fusionMovingMass_aemeasurable hX hγ hγ2 hM α₁ α₂ α₃ y 0) hs (by linarith) (hbound y 0 (by simp))))))
                simp only [one_mul, Function.comp_def] at h
                apply h.congr'
                filter_upwards [((show Tendsto (fun z  => ‖y * z‖) _ _ by exact (continuous_const.mul continuous_id).norm.tendsto (0 : ℂ)).eventually_lt_const (by norm_num) : ∀ᶠ z  in nhds 0, ‖y * z‖ < 1 / 2)] with z hz
                simp only [fusionScaledFactor, ite_eq_left hz]
            rw [show (∫⁻ ω, fusionMovingMass γ α₁ α₂ α₃ y 0 (M ω) ^ s ∂P) =
                ∫⁻ ω, fusionMovingMass γ α₁ α₂ α₃ 1 0 (M ω) ^ s ∂P by simp [fusionMovingMass, fusionMovingKernel]] at hf
            exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hf))
        grind [integral_mul_const]).comp (by
        have hc : Continuous  fun z : ℂ => (t : ℂ) * z  := continuous_const.mul continuous_id
        simpa using hc.tendsto (0 : ℂ)))
  have h := tendsto_integral_filter_of_dominated_convergence _
    (by
      apply Eventually.of_forall
      intro z
      exact ((Complex.measurable_ofReal.comp (by fun_prop)).mul
        ((((hKm.comp measurable_fst).mul (Complex.measurable_ofReal.comp (fusionScaledFactor_measurable hX hγ hγ2 hM α₁ α₂ α₃ s))).stronglyMeasurable.integral_prod_left'.measurable).comp (Complex.measurable_ofReal.mul_const z))).aestronglyMeasurable) hdom ((time_rpow_integral e he).1.mul_const D) hlim
  simpa only [integral_mul_const, integral_complex_ofReal, (show IntegrableOn (fun t : ℝ => (1 - t) * t ^ e) (Icc 0 1) volume ∧ (∫ t in Icc (0 : ℝ) 1, (1 - t) * t ^ e) = 1 / ((e + 1) * (e + 2)) by
      obtain ⟨h1, hv1⟩ := time_rpow_integral e he
      obtain ⟨h2, hv2⟩ := time_rpow_integral (e + 1) (by linarith)
      have heq : (fun t : ℝ => t ^ e - t ^ (e + 1)) =ᵐ[volume.restrict (Icc 0 1)]
           fun t => (1 - t) * t ^ e  := by
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with t ht ht0
        rw [Real.rpow_add (lt_of_le_of_ne ht.1 (Ne.symm ht0)), Real.rpow_one]
        ring
      refine ⟨(h1.sub h2).congr heq, ?_⟩
      rw [← integral_congr_ae heq, integral_sub h1 h2, hv1, hv2]
      grind).2] using h

end DOZZ.Proofs
