module

public import DOZZ.FourPoint.Reflected.ReflectionCutRealMoments
public import DOZZ.FourPoint.Fusion.MovingMass
import Mathlib.MeasureTheory.Integral.Prod
import DOZZ.GMC.Moments.WeightedCutoffSubunit
import DOZZ.GMC.SharpMoments.SeibergPieces
import DOZZ.FourPoint.TaylorKernelMass
public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
public import DOZZ.GMC.Construction.GMCMeasurableVersion
public import DOZZ.GMC.Construction.RootedMeasureKernel
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.FourPoint.Reflected.MassFiniteness
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import DOZZ.FourPoint.Fusion.MovingRootExterior
import DOZZ.FourPoint.Fusion.MovingRootFiniteness
import DOZZ.FourPoint.Fusion.RootOnlyMass
import DOZZ.FourPoint.Fusion.RootOnlySmallBall
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
public import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {B : Set ℂ}
  (hB : MeasurableSet B)

include hX hγ hγ2 hM in
/-- The literal signed spatial expectation is measurable in the moving point. The singular
values at the deterministic insertions disappear using the atomlessness theorem
`gmc_singleton_mass_eq_zero_ae`. -/
theorem fusion_gammaHalf_spatial_expectation_measurable (α₁ α₂ α₃ : ℝ) {s : ℝ} {H : ℂ × ℂ → ℂ} (hH : Measurable H) :
    Measurable (fun z : ℂ => ∫ ω,
      ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ s).toReal : ℂ) *
        (∫ x, H (z, x) ∂M ω) ∂P) := by
  let _  := hX.1
  obtain ⟨N, hN, hfN, he⟩ := equatorGFF_GMC_measurable_version hX hγ hγ2 hM
  let I := fun q : ℂ × Ω => ∫⁻ x, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ q.1 x) ∂N q.2
  have hFn : Measurable (fun z : ℂ => ∫ ω, ((I _ ^ s).toReal : ℂ) *
      (∫ x, H (z, x) ∂N ω) ∂P) :=
    (((Complex.measurable_ofReal.comp ((show Measurable I by
      refine measurable_lintegral_finite_family (f := fun q : (ℂ × Ω) × ℂ => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ q.1.1 q.2)) (hN.comp measurable_snd) (fun q => hfN q.2) ?_
      simpa only [Function.comp_def] using ENNReal.measurable_ofReal.comp
        ((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).pow_const s).ennreal_toReal).mul (by
      refine fusion_measurable_integral_finite_family (f := fun q : (ℂ × Ω) × ℂ => H (q.1.1, q.2)) (hN.comp measurable_snd) (fun q => hfN q.2) ?_
      fun_prop)).stronglyMeasurable.integral_prod_right').measurable
  rw [show (fun z  => ∫ ω,
      (coulombMass γ _ _ _ α₃ ^ s).toReal *
        (∫ x, H _ ∂M ω) ∂P) =
      (fun z  => ∫ ω, (I (z, ω) ^ s).toReal *
        (∫ x, H _ ∂N ω) ∂P) by
      funext z
      apply integral_congr_ae
      filter_upwards [he, gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM z,
        gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
        gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω hω hωz hω0 hω1
      rw [Eq.symm (DOZZ.Proofs.gammaHalfMass_eq_coulombMass γ α₁ α₂ α₃ z hωz hω0 hω1), hω]]
  assumption

def fusionPureSpatial {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p : ℝ) (B : Set ℂ) (z : ℂ) : ℂ :=
  ∫ ω, ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ (-p - 1)).toReal : ℂ) *
    (∫ x in B, (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (x - z) ^ 2 ∂M ω) ∂P

def fusionMixedSpatial {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p : ℝ) (B : Set ℂ) (z : ℂ) : ℂ :=
  ∫ ω, ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ (-p - 1)).toReal : ℂ) *
    (∫ x in B, (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (‖x - z‖ ^ 2 : ℝ) ∂M ω) ∂P

include hX hγ hγ2 hM hB

/-- Restricting the spatial kernel to a fixed measurable region preserves parameter measurability. -/
theorem fusionPureSpatial_measurable (α₁ α₂ α₃ p : ℝ) :
    Measurable (fusionPureSpatial P M γ α₁ α₂ α₃ p B) := by
  let H := fun q : ℂ × ℂ => B.indicator
    (fun x : ℂ => (gammaHalfKernel γ α₁ α₂ α₃ q.1 x : ℂ) / (x - q.1) ^ 2) q.2
  unfold fusionPureSpatial
  simpa only [H, integral_indicator hB] using  fusion_gammaHalf_spatial_expectation_measurable (P := P) (X := X) (γ := γ) (M := M) (H := H) hX hγ hγ2 hM α₁ α₂ α₃ (((Complex.measurable_ofReal.comp (fusion_measurable_gammaHalfKernel ..)).div
                                                        (by fun_prop)).indicator (hB.preimage measurable_snd))

/-- Restricting the spatial kernel to a fixed measurable region preserves parameter measurability. -/
theorem fusionMixedSpatial_measurable (α₁ α₂ α₃ p : ℝ) :
    Measurable (fusionMixedSpatial P M γ α₁ α₂ α₃ p B) := by
  let H := fun q : ℂ × ℂ => B.indicator
    (fun x : ℂ => (gammaHalfKernel γ α₁ α₂ α₃ q.1 x : ℂ) / (‖x - q.1‖ ^ 2 : ℝ)) q.2
  unfold fusionMixedSpatial
  simpa only [H, integral_indicator hB] using  fusion_gammaHalf_spatial_expectation_measurable (P := P) (X := X) (γ := γ) (M := M) (H := H) hX hγ hγ2 hM α₁ α₂ α₃ (((Complex.measurable_ofReal.comp (fusion_measurable_gammaHalfKernel ..)).div
                                                        (by fun_prop)).indicator (hB.preimage measurable_snd))

omit hB

/-- Moving rooted masses converge in probability along every sequence approaching zero. -/
theorem fusionRootOnlyMass_tendstoInMeasure_seq {α₁ α₂ α₃ p : ℝ} (hα : γ / 2 ≤ α₁) (hα₁ : α₁ < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hp : 0 < p) (hp1 : p ≤ 1) (hpRange : p < min (4 / γ ^ 2) (2 / γ * (Q γ - (α₁ + γ / 2)))) {y : ℂ} (hy : y ≠ 0) {z : ℕ → ℂ} (hz : Tendsto z atTop (nhds 0)) :
    TendstoInMeasure P (fun n ω => (fusionRootOnlyMass γ α₁ α₂ α₃ y (z n) (M ω)).toReal)
      atTop  fun ω => (fusionRootOnlyMass γ α₁ α₂ α₃ y 0 (M ω)).toReal  := by
  let _ : IsProbabilityMeasure P := hX.1
  let ξ := γ * (Q γ - (α₁ + γ / 2)) * p - γ ^ 2 * p ^ 2 / 2
  obtain ⟨hξ, Cy, hCy, hmy⟩ := fusion_rootOnlyKernel_smallBall_moment hγ hα y hy hX hγ2 hM α₂ α₃ hp hp1 hpRange
  obtain ⟨_, C0, hC0, hm0⟩ := fusion_rootOnlyKernel_smallBall_moment hγ hα 1 (by norm_num) hX hγ2 hM α₂ α₃ hp hp1 hpRange
  have hf0 : ∀ᵐ ω ∂P, fusionRootOnlyMass γ α₁ α₂ α₃ y 0 (M ω) < ⊤ := by
    simpa only [fusionRootOnlyMass, fusionRootOnlyKernel, mul_zero] using
      fusion_limitingRootedKernel_finite_ae hX hγ hγ2 hM hα₁ hα₂ hα₃
  apply tendstoInMeasure_of_ne_top
  intro ε hε hεtop
  have he  := ENNReal.toReal_pos hε.ne' hεtop
  have hεe : ENNReal.ofReal ε.toReal ≤ ε := by rw [ENNReal.ofReal_toReal hεtop]
  let a := ENNReal.ofReal (ε.toReal / 3)
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  apply ENNReal.tendsto_atTop_zero.mpr
  intro η hη
  by_cases hηtop : η = ⊤
  · simp_all
  have hu  := ENNReal.toReal_pos hη.ne' hηtop
  obtain ⟨δ, hδsmall, hδpos, hδ16⟩ := (((show Tendsto (fun δ : ℝ => (Cy + C0) * ENNReal.ofReal (δ ^ ξ) / a ^ p)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) by
      have hr : Tendsto (fun δ : ℝ => δ ^ ξ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h : Tendsto (fun δ : ℝ => _) (nhdsWithin 0 (Set.Ioi 0)) _ :=
          (Real.continuousAt_rpow_const 0 ξ (Or.inr hξ.le)).tendsto.mono_left nhdsWithin_le_nhds
        grind [Real.zero_rpow]
      have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr
      simpa only [ENNReal.ofReal_zero, mul_zero, zero_mul, div_eq_mul_inv, Function.comp_def] using (ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.add_ne_top.mpr ⟨hCy.ne, hC0.ne⟩))) (Or.inr (ENNReal.inv_ne_top.mpr (by positivity))))).eventually_lt_const (ENNReal.ofReal_pos.mpr (half_pos hu))).and
                        (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 16 by norm_num))).exists
  let B (w : ℂ) (ω : Ω) := fusionRootOnlyBadMass γ α₁ α₂ α₃ y w δ (M ω)
  let G (w : ℂ) (ω : Ω) := fusionRootOnlyGoodMass γ α₁ α₂ α₃ y w δ (M ω)
  have hB0 : ∫⁻ ω, B 0 ω ^ p ∂P ≤ C0 * ENNReal.ofReal (δ ^ ξ) := by
    simpa only [B, fusionRootOnlyBadMass, fusionRootOnlyKernel, mul_zero] using
      hm0 δ hδpos hδ16.le 0 (by simp; positivity)
  have hG0fin : ∀ᵐ ω ∂P, G 0 ω ≠ ⊤ := by
    filter_upwards [hf0] with ω hω
    exact (lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hω).ne
  have hgm n : AEStronglyMeasurable (fun ω => (G (z n) ω).toReal) P := (ENNReal.measurable_toReal.comp_aemeasurable (gmc_setLIntegral_aemeasurable hX hγ hγ2 hM (fusionRootOnlyKernel_measurable _ _ _ _ _) (measurableSet_le measurable_const measurable_norm))).aestronglyMeasurable
  have hyn : Tendsto (fun n => ‖y * z n‖) atTop (nhds 0) := by
    simpa only [mul_zero, norm_zero, Function.comp_def] using ((show Continuous (fun w : ℂ => ‖y * w‖) by fun_prop).continuousAt (x := 0)).tendsto.comp hz
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((show ∀ᶠ n in atTop,
      P {ω | a ≤ ENNReal.ofReal |(G (z n) ω).toReal - (G 0 ω).toReal|} ≤ ENNReal.ofReal (η.toReal / 2) by
      simpa only [edist_dist, Real.dist_eq] using
        ((tendstoInMeasure_of_tendsto_ae hgm (by
          filter_upwards [(show ∀ᵐ ω ∂P, Tendsto (fun z : ℂ => (∫⁻ x in {x : ℂ | δ ≤ ‖x‖}, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x * Real.exp (γ ^ 2 * gffKernel (y * z) x)) ∂M ω).toReal) (nhds 0) (nhds (∫⁻ x in {x : ℂ | δ ≤ ‖x‖}, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x * Real.exp (γ ^ 2 * gffKernel 0 x)) ∂M ω).toReal) by
              filter_upwards [fusion_limitingRootedKernel_finite_ae hX hγ hγ2 hM hα₁ hα₂ hα₃] with ω hω
              exact (ENNReal.tendsto_toReal (lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hω).ne).comp
                (by
                  let F : ℂ → ℂ → ℝ≥0∞ := fun z x => ENNReal.ofReal
                    (gammaHalfKernel γ α₁ α₂ α₃ 0 x * Real.exp (γ ^ 2 * gffKernel (y * z) x))
                  let C : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (3 * (γ ^ 2 / 2)))
                  have hm z : Measurable (F z) := by
                    apply ENNReal.measurable_ofReal.comp
                    exact Measurable.mul ((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp
                         (f := fun x : ℂ => ((0 : ℂ), x)) (measurable_const.prodMk measurable_id)) (measurable_const.mul (measurable_pointRootPotential.comp
                        (measurable_const.prodMk measurable_id))).exp
                  have hulim : Tendsto (fun z  => ‖y * z‖) (nhds 0) (nhds 0) := by
                    simpa using ((show Continuous (fun z  => ‖y * z‖) by fun_prop).continuousAt (x := (0 : ℂ))).tendsto
                  apply tendsto_lintegral_filter_of_dominated_convergence (fun x => C * F 0 x)
                  · exact Eventually.of_forall hm
                  · filter_upwards [(((show Tendsto (fun z : ℂ => ‖z‖) _ _ by simpa using (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto).eventually_lt_const hδpos).and
                                       ((hulim.eventually_lt_const (half_pos hδpos)).and (hulim.eventually_lt_const zero_lt_one)))] with z hz
                    filter_upwards [ae_restrict_mem (measurableSet_le measurable_const measurable_norm)] with x hx
                    have h := ENNReal.ofReal_le_ofReal (fusion_rootedKernel_exterior_bound γ α₁ α₂ α₃ 0 (norm_ne_zero_iff.mp (ne_of_gt (by linarith))) (by simp) (by linarith) hz.2.2.le)
                    grind [ENNReal.ofReal_mul, Real.rpow_nonneg]
                  · rw [lintegral_const_mul _ (hm 0)]
                    dsimp only [C, F]
                    simp only [mul_zero]
                    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
                      (lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hω)).ne
                  · filter_upwards [ae_restrict_mem (measurableSet_le measurable_const measurable_norm)] with x hx
                    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hδpos hx))
                    have hc : Tendsto (fun z  => gammaHalfKernel γ α₁ α₂ α₃ 0 x *
                        Real.exp _) _
                        _ :=
                      tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
                        (by exact (show ContinuousAt (fun z  => γ ^ 2 * gffKernel (y * z) x) 0 from
                                    continuousAt_const.mul (by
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
                                        fun_prop)).tendsto))
                    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
                      (by grind)))] with ω hω
          simpa only [G, fusionRootOnlyGoodMass, fusionRootOnlyKernel, mul_zero, Function.comp_def] using hω.comp hz) a (ENNReal.ofReal_pos.mpr (by positivity))).eventually_lt_const (ENNReal.ofReal_pos.mpr (half_pos hu))).mono fun _ h => h.le).and (((show Tendsto (fun n => ‖z n‖) atTop _ by simpa only [norm_zero, Function.comp_def] using continuous_norm.continuousAt.tendsto.comp hz).eventually_lt_const hδpos).and
                                      ((hyn.eventually_lt_const (half_pos hδpos)).and (hyn.eventually_lt_const zero_lt_one))))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hgoodprob, hznδ, hynδ, hyn1⟩ := hN n hn
  have hBn : ∫⁻ ω, B _ ω ^ p ∂P ≤ Cy * ENNReal.ofReal (δ ^ ξ) :=
    hmy δ hδpos hδ16.le _ (by linarith)
  calc
    _ ≤ ENNReal.ofReal (η.toReal / 2) + ENNReal.ofReal (η.toReal / 2) := ((fusion_probability_split_bound (Eventually.of_forall fun ω => fusionRootOnlyMass_split _ _ _ _ _) (Eventually.of_forall fun ω => fusionRootOnlyMass_split _ _ _ _ _) (fusion_mass_finite_of_moment (fusionRootOnlyBadMass_aemeasurable γ hX α₁ hγ hγ2 α₂ hM α₃ (z n) y δ) hp (lt_of_le_of_lt hBn (ENNReal.mul_lt_top hCy ENNReal.ofReal_lt_top))) (fusion_mass_finite_of_moment (fusionRootOnlyBadMass_aemeasurable γ hX α₁ hγ hγ2 α₂ hM α₃ 0 y δ) hp (lt_of_le_of_lt hB0 (ENNReal.mul_lt_top hC0 ENNReal.ofReal_lt_top))) (by
                                                  filter_upwards [hG0fin] with ω hω
                                                  exact (lt_of_le_of_lt (fusionRootOnlyGoodMass_le γ α₁ α₂ α₃ _ y δ hδpos hznδ.le hynδ.le hyn1.le _) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω.lt_top)).ne) hG0fin he hεe).trans (add_le_add (add_le_add ((meas_ge_le_lintegral_rpow_div hp (fusionRootOnlyBadMass_aemeasurable γ hX α₁ hγ hγ2 α₂ hM α₃ (z n) y δ) ha0 ENNReal.ofReal_ne_top).trans
                                                                                        (ENNReal.div_le_div_right hBn _)) ((meas_ge_le_lintegral_rpow_div hp (fusionRootOnlyBadMass_aemeasurable γ hX α₁ hγ hγ2 α₂ hM α₃ 0 y δ) ha0 ENNReal.ofReal_ne_top).trans
                                                                                                                 (ENNReal.div_le_div_right hB0 _))) hgoodprob)).trans (Eq.trans_le (by
simp only [div_eq_mul_inv]
ring) (add_le_add hδsmall.le le_rfl))
    _ = η := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, ENNReal.ofReal_toReal hηtop]

end DOZZ.Proofs
