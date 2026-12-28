module

public import DOZZ.FourPoint.Reflected.MassFiniteness
public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import DOZZ.FourPoint.Fusion.MovingMass
import DOZZ.FourPoint.Fusion.MovingRootExterior
import DOZZ.FourPoint.Fusion.MovingRootFiniteness
import DOZZ.FourPoint.Fusion.MovingRootSmallBall
import DOZZ.GMC.Construction.RootedMeasureKernel
import DOZZ.GMC.SharpMoments.SeibergPieces
import DOZZ.GMC.SharpMoments.SeibergWeight
import DOZZ.Statements.FourPoint.GammaHalfMoment
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
public import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- Moving rooted masses converge in probability along every sequence approaching zero. -/
theorem fusionMovingMass_tendstoInMeasure_seq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {α₁ α₂ α₃ p : ℝ} (hα : γ / 2 ≤ α₁) (hα₁ : α₁ < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hp : 0 < p) (hp1 : p ≤ 1) (hpRange : p < min (4 / γ ^ 2) (2 / γ * (Q γ - (α₁ + γ / 2)))) {y : ℂ} (hy : y ≠ 0) {z : ℕ → ℂ} (hz : Tendsto z atTop (nhds 0)) :
    TendstoInMeasure P (fun n ω => (fusionMovingMass γ α₁ α₂ α₃ y (z n) (M ω)).toReal)
      atTop  fun ω => (fusionMovingMass γ α₁ α₂ α₃ y 0 (M ω)).toReal  := by
  let _ : IsProbabilityMeasure P := hX.1
  let ξ := γ * (Q γ - (α₁ + γ / 2)) * p - γ ^ 2 * p ^ 2 / 2
  obtain ⟨hξ, Cy, hCy, hmy⟩ := fusion_rootedKernel_smallBall_moment hX hγ hγ2 hM α₂ α₃ hα hp hp1 hpRange y hy
  obtain ⟨_, C0, hC0, hm0⟩ := fusion_rootedKernel_smallBall_moment hX hγ hγ2 hM α₂ α₃ hα hp hp1 hpRange 1 (by norm_num)
  have hf0 : ∀ᵐ ω ∂P, fusionMovingMass γ α₁ α₂ α₃ y 0 (M ω) < ⊤ := by
    simpa only [fusionMovingMass, fusionMovingKernel, mul_zero] using
      fusion_limitingRootedKernel_finite_ae hX hγ hγ2 hM hα₁ hα₂ hα₃
  apply tendstoInMeasure_of_ne_top
  intro ε hε hεtop
  let e := ε.toReal
  have he : 0 < e := ENNReal.toReal_pos hε.ne' hεtop
  have hεe : ENNReal.ofReal e ≤ ε := by rw [ENNReal.ofReal_toReal hεtop]
  let a := ENNReal.ofReal (e / 3)
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
  apply ENNReal.tendsto_atTop_zero.mpr
  intro η hη
  by_cases hηtop : η = ⊤
  · simp_all
  let u := η.toReal
  have hu : 0 < u := ENNReal.toReal_pos hη.ne' hηtop
  obtain ⟨δ, hδsmall, hδpos, hδ16⟩ := (((show Tendsto (fun δ : ℝ => (Cy + C0) * ENNReal.ofReal (δ ^ ξ) / a ^ p)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) by
      have hr : Tendsto (fun δ : ℝ => δ ^ ξ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h : Tendsto (fun δ : ℝ => _) (nhdsWithin 0 (Set.Ioi 0)) _ :=
          (Real.continuousAt_rpow_const 0 ξ (Or.inr hξ.le)).tendsto.mono_left nhdsWithin_le_nhds
        grind [Real.zero_rpow]
      have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr
      simpa only [ENNReal.ofReal_zero, mul_zero, zero_mul, div_eq_mul_inv, Function.comp_def] using (ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.add_ne_top.mpr ⟨hCy.ne, hC0.ne⟩))) (Or.inr (ENNReal.inv_ne_top.mpr (by positivity))))).eventually_lt_const (ENNReal.ofReal_pos.mpr (half_pos hu))).and
                        (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 16 by norm_num))).exists
  let B : ℂ → Ω → ℝ≥0∞ := fun w ω => fusionMovingBadMass γ α₁ α₂ α₃ y w δ (M ω)
  let G : ℂ → Ω → ℝ≥0∞ := fun w ω => fusionMovingGoodMass γ α₁ α₂ α₃ y w δ (M ω)
  have hB0 : ∫⁻ ω, B 0 ω ^ p ∂P ≤ C0 * ENNReal.ofReal (δ ^ ξ) := by
    simpa only [B, fusionMovingBadMass, fusionMovingKernel, mul_zero] using
      hm0 δ hδpos hδ16.le 0 (by simp; positivity)
  have hG0fin : ∀ᵐ ω ∂P, G 0 ω ≠ ⊤ := by
    filter_upwards [hf0] with ω hω
    exact (lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hω).ne
  have hgm : ∀ n, AEStronglyMeasurable (fun ω => (G (z n) ω).toReal) P := fun n =>
    (ENNReal.measurable_toReal.comp_aemeasurable (gmc_setLIntegral_aemeasurable hX hγ hγ2 hM (fusionMovingKernel_measurable _ _ _ _ _) (measurableSet_le measurable_const measurable_norm))).aestronglyMeasurable
  have hyn : Tendsto (fun n => ‖y * z n‖) atTop (nhds 0) := by
    simpa only [mul_zero, norm_zero, Function.comp_def] using ((show Continuous (fun w : ℂ => ‖y * w‖) by fun_prop).continuousAt (x := 0)).tendsto.comp hz
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((show ∀ᶠ n in atTop,
      P {ω | a ≤ ENNReal.ofReal |(G (z n) ω).toReal - (G 0 ω).toReal|} ≤ ENNReal.ofReal (u / 2) by
      simpa only [edist_dist, Real.dist_eq] using
        ((tendstoInMeasure_of_tendsto_ae hgm (by
          filter_upwards [(show ∀ᵐ ω ∂P, Tendsto (fun z : ℂ => (∫⁻ x in {x : ℂ | δ ≤ ‖x‖}, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x * Real.exp (γ ^ 2 * gffKernel (y * z) x)) ∂M ω).toReal) (nhds 0) (nhds (∫⁻ x in {x : ℂ | δ ≤ ‖x‖}, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x * Real.exp (γ ^ 2 * gffKernel 0 x)) ∂M ω).toReal) by
              filter_upwards [fusion_limitingRootedKernel_finite_ae hX hγ hγ2 hM hα₁ hα₂ hα₃] with ω hω
              exact (ENNReal.tendsto_toReal (lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hω).ne).comp
                (by
                  let F : ℂ → ℂ → ℝ≥0∞ := fun z x => ENNReal.ofReal
                    (gammaHalfKernel γ α₁ α₂ α₃ z x * Real.exp (γ ^ 2 * gffKernel (y * z) x))
                  let C  := ENNReal.ofReal ((2 : ℝ) ^ (3 * (γ ^ 2 / 2)))
                  have hm z : Measurable (F z) := by
                    apply ENNReal.measurable_ofReal.comp
                    exact Measurable.mul ((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp (f := fun x : ℂ => (z, x))
                         (measurable_const.prodMk measurable_id)) (measurable_const.mul (measurable_pointRootPotential.comp
                        (measurable_const.prodMk measurable_id))).exp
                  have hulim : Tendsto (fun z  => ‖y * z‖) (nhds 0) (nhds 0) := by
                    simpa using ((show Continuous  fun z  => ‖y * z‖  by fun_prop).continuousAt (x := (0 : ℂ))).tendsto
                  apply tendsto_lintegral_filter_of_dominated_convergence fun x => C * F 0 x
                  · exact Eventually.of_forall hm
                  · filter_upwards [ ((show Tendsto (fun z : ℂ => ‖z‖) _ _ by simpa using (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto).eventually_lt_const hδpos).and
                                       ((hulim.eventually_lt_const (half_pos hδpos)).and (hulim.eventually_lt_const zero_lt_one)) ] with z hz
                    filter_upwards [ae_restrict_mem (measurableSet_le measurable_const measurable_norm)] with x hx
                    have h := ENNReal.ofReal_le_ofReal (fusion_rootedKernel_exterior_bound γ α₁ α₂ α₃ z (norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hδpos hx))) (hz.1.le.trans hx) (by linarith) hz.2.2.le)
                    grind [ENNReal.ofReal_mul, Real.rpow_nonneg]
                  · rw [lintegral_const_mul _ (hm 0)]
                    dsimp only [C, F]
                    simp only [mul_zero]
                    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
                      (lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hω)).ne
                  · filter_upwards [ae_restrict_mem (measurableSet_le measurable_const measurable_norm)] with x hx
                    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
                      (by
                        have hx := (norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hδpos hx)))
                        have hg : ContinuousAt (fun z : ℂ => gffKernel (y * z) x) 0 := by
                          unfold gffKernel normPlus
                          apply ContinuousAt.add
                          · apply ContinuousAt.add
                            · apply ContinuousAt.neg
                              apply ContinuousAt.log
                              · fun_prop
                              simp_all
                            · apply ContinuousAt.log
                              · fun_prop
                              positivity
                          fun_prop
                        have hc : ContinuousAt (fun z : ℂ => Real.exp (_ * _)) 0 :=
                          Real.continuous_exp.continuousAt.comp
                            ((continuousAt_const : ContinuousAt (fun _ : ℂ => γ ^ 2) 0).mul hg)
                        simpa using (show ContinuousAt (fun z : ℂ => gammaHalfKernel γ α₁ α₂ α₃ z x) 0 by
                      unfold gammaHalfKernel
                      apply ContinuousAt.div_const
                      apply ContinuousAt.mul_const
                      apply ContinuousAt.rpow_const
                      · fun_prop
                      simp_all).tendsto.mul hc.tendsto)))] with ω hω
          simpa only [G, fusionMovingGoodMass, fusionMovingKernel, mul_zero, Function.comp_def] using hω.comp hz) a (ENNReal.ofReal_pos.mpr (by positivity))).eventually_lt_const (ENNReal.ofReal_pos.mpr (half_pos hu))).mono fun _ h => h.le).and (((show Tendsto (fun n => ‖z n‖) atTop _ by simpa only [norm_zero, Function.comp_def] using continuous_norm.continuousAt.tendsto.comp hz).eventually_lt_const hδpos).and
                                      ((hyn.eventually_lt_const (half_pos hδpos)).and (hyn.eventually_lt_const zero_lt_one))))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hgoodprob, hznδ, hynδ, hyn1⟩ := hN n hn
  have hBn : ∫⁻ ω, B _ ω ^ p ∂P ≤ Cy * ENNReal.ofReal (δ ^ ξ) :=
    hmy δ hδpos hδ16.le _ (by linarith)
  calc
    _ ≤ ENNReal.ofReal (u / 2) + ENNReal.ofReal (u / 2) := ((fusion_probability_split_bound (Eventually.of_forall fun ω => fusionMovingMass_split) (Eventually.of_forall fun ω => fusionMovingMass_split) (fusion_mass_finite_of_moment (fusionMovingBadMass_aemeasurable γ hX hγ hM y (z n) hγ2 α₁ α₂ α₃ δ) hp (lt_of_le_of_lt hBn (ENNReal.mul_lt_top hCy ENNReal.ofReal_lt_top))) (fusion_mass_finite_of_moment (fusionMovingBadMass_aemeasurable γ hX hγ hM y 0 hγ2 α₁ α₂ α₃ δ) hp (lt_of_le_of_lt hB0 (ENNReal.mul_lt_top hC0 ENNReal.ofReal_lt_top))) (by
                                                  filter_upwards [hG0fin] with ω hω
                                                  exact (lt_of_le_of_lt (fusionMovingGoodMass_le γ y _ _ α₁ α₂ α₃ hδpos hznδ.le hynδ.le hyn1.le) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω.lt_top)).ne) hG0fin he hεe).trans (add_le_add (add_le_add ((meas_ge_le_lintegral_rpow_div hp (fusionMovingBadMass_aemeasurable γ hX hγ hM y (z n) hγ2 α₁ α₂ α₃ δ) ha0 hat).trans
                                                                                        (ENNReal.div_le_div_right hBn _)) ((meas_ge_le_lintegral_rpow_div hp (fusionMovingBadMass_aemeasurable γ hX hγ hM y 0 hγ2 α₁ α₂ α₃ δ) ha0 hat).trans
                                                                                                                 (ENNReal.div_le_div_right hB0 _))) hgoodprob)).trans (Eq.trans_le (by
simp only [div_eq_mul_inv]
ring) (add_le_add hδsmall.le le_rfl))
    _ = η := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, ENNReal.ofReal_toReal hηtop]

end DOZZ.Proofs
