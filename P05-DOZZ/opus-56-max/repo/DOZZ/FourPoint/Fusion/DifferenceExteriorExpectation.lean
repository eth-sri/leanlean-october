module

public import DOZZ.FourPoint.Reflected.OuterMassLimit
import Mathlib.Analysis.Calculus.MeanValue
public import DOZZ.FourPoint.Fusion.DifferenceKernel
public import DOZZ.FourPoint.Reflected.ParetoIncrement
public import DOZZ.FourPoint.Reflected.SourceOuterMoments
import DOZZ.FourPoint.Reflected.OrderedCutSqueeze
import DOZZ.FourPoint.Reflected.ReflectionCutRealMoments
import DOZZ.FourPoint.Reflected.IndependentRegroup
import DOZZ.GMC.SharpMoments.CutoffConvergence
import DOZZ.FourPoint.TaylorKernelMass
public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
public import DOZZ.GMC.Construction.GMCMeasurableVersion
public import DOZZ.GMC.SharpMoments.SeibergMoment
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.Complex.RealUpperTail

@[expose] public noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- Away from zero, the numerator difference is bounded by the zero-insertion numerator
 times a first-order displacement. -/
theorem fusion_difference_exterior_numerator {k : ℝ} {z : ℂ} (x : ℂ) (hz : ‖z‖ ≤ 1 / 4) (hx : 1 / 2 ≤ ‖x‖) :
    |‖x - z‖ ^ k - ‖x‖ ^ k| ≤
       2 * (|k| * max ((1 / 2) ^ (k - 1)) ((3 / 2) ^ (k - 1)))  *
        ‖z‖ * ‖x‖ ^ k := by
  have hx0 : 0 < ‖x‖ := by linarith
  let r := ‖x - z‖ / ‖x‖
  have hr : r ∈ Icc (1 / 2) (3 / 2) := by
    constructor
    · apply (le_div_iff₀ hx0).mpr
      grind [norm_sub_norm_le]
    · apply (div_le_iff₀ hx0).mpr
      grind [norm_sub_le]
  have hd : |r - 1| ≤ ‖z‖ / ‖x‖ := by
    rw [show r - 1 = (‖x - z‖ - ‖x‖) / ‖x‖ by grind,
      abs_div, abs_of_pos hx0]
    apply div_le_div_of_nonneg_right _ hx0.le
    have h := abs_norm_sub_norm_le (x - z) x
    simp_all
  rw [show ‖x - z‖ ^ k - ‖x‖ ^ k = (r ^ k - 1) * ‖x‖ ^ k by
      rw [sub_mul, one_mul, ← Real.mul_rpow (by positivity) hx0.le]
      grind, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
  have hC : 0 ≤ |k| * max ((1 / 2) ^ (k - 1)) ((3 / 2) ^ (k - 1)) := by positivity
  have hdiv : ‖z‖ / ‖x‖ ≤ 2 * ‖z‖ := by
    apply (div_le_iff₀ hx0).mpr
    nlinarith [norm_nonneg z]
  exact (mul_le_mul_of_nonneg_right ((show |r ^ k - 1| ≤  |k| * max _ _  * |r - 1| by
      have hd (u : ℝ) (hu : u ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
          DifferentiableAt ℝ (fun x : ℝ => x ^ k) u :=
        (Real.hasDerivAt_rpow_const (Or.inl (by grind : u ≠ 0))).differentiableAt
      have hb (u : ℝ) (hu : u ∈ Icc (1 / 2) (3 / 2)) :
          ‖deriv (fun x  => x ^ k) u‖ ≤  |k| * max ((1 / 2 : ℝ) ^ (k - 1)) ((3 / 2 : ℝ) ^ (k - 1))  := by
        rw [Real.deriv_rpow_const, norm_mul, Real.norm_eq_abs,
          Real.norm_of_nonneg (Real.rpow_nonneg (by grind) _)]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        by_cases he : 0 ≤ k - 1
        · exact (Real.rpow_le_rpow (by grind) hu.2 he).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hu.1 (le_of_not_ge he)).trans (le_max_left _ _)
      simpa using  Convex.norm_image_sub_le_of_norm_deriv_le hd hb (convex_Icc ..)
           (show (1 : ℝ) ∈ Icc _ _ by norm_num) hr).trans
          (mul_le_mul_of_nonneg_left (hd.trans hdiv) hC)) (Real.rpow_nonneg hx0.le _)).trans_eq (by ring)

/-- A common endpoint majorant is also a majorant for every positive segment. -/
theorem fusion_convex_mass_majorant {J a b C : ℝ≥0∞} {t : ℝ} (ht : t ∈ Icc 0 1) (ha : J ≤ C * a) (hb : J ≤ C * b) :
    J ≤ C * (ENNReal.ofReal t * a + ENNReal.ofReal (1 - t) * b) := by
  calc
    J = ENNReal.ofReal t * J + ENNReal.ofReal (1 - t) * J := by simp [← add_mul, show ENNReal.ofReal t + ENNReal.ofReal (1 - t) = 1 by rw [← ENNReal.ofReal_add ht.1 (sub_nonneg.mpr ht.2)]; simp]
    _ ≤ _ := (add_le_add (mul_le_mul' le_rfl ha) (mul_le_mul' le_rfl hb)).trans_eq (by ring)

variable {p : ℝ} (hp : 0 ≤ p)

include hp in
/-- A linear numerator bounded by the full mass consumes one inverse order, including zero
and infinite extended-mass values. -/
theorem fusion_linear_inverse_mass_bound {A I C : ℝ≥0∞} (hA : A ≤ C * I) : A * I ^ (-p - 1) ≤ C * I ^ (-p) := by
  by_cases hI0 : I = 0
  · simp_all
  by_cases hIt : I = ⊤
  · simp only [hIt, ENNReal.top_rpow_of_neg (by linarith : -p - 1 < 0), mul_zero]
    positivity
  exact (mul_le_mul' hA le_rfl).trans_eq (by rw [mul_assoc, show I * I ^ (-p - 1) = I ^ (-p) by
                                                 nth_rw 1 [← ENNReal.rpow_one I]
                                                 rw [← ENNReal.rpow_add 1 _ hI0 hIt]
                                                 simp])

def fusionExteriorDifferenceConstant (γ : ℝ) : ℝ :=
  (2 * (|γ ^ 2 / 2| * max ((1 / 2 : ℝ) ^ (γ ^ 2 / 2 - 1))
    ((3 / 2 : ℝ) ^ (γ ^ 2 / 2 - 1)))) * (2 : ℝ) ^ (γ ^ 2 / 2)

include hp

/-- The signed exterior expectation is integrable and uniformly of order the root displacement. -/
theorem fusion_difference_exterior_expectation_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {α₁ α₂ α₃ : ℝ} (hα₁ : α₁ < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 / 4 →
      Integrable (fun ω => (fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω) ^ (-p - 1)).toReal *
        (∫ x in (Metric.ball (0 : ℂ) (1 / 2))ᶜ, fusionDifferenceKernel γ α₁ α₂ α₃ z x ∂M ω)) P ∧
      ‖∫ ω, (fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω) ^ (-p - 1)).toReal *
        (∫ x in (Metric.ball (0 : ℂ) (1 / 2))ᶜ, fusionDifferenceKernel γ α₁ α₂ α₃ z x ∂M ω) ∂P‖ ≤ C * ‖z‖ := by
  obtain ⟨C, hC, hb⟩ := (show ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ ≤ 1 → (∫⁻ ω, fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω) ^ (-p) ∂P) ≤ ENNReal.ofReal C by
      obtain ⟨C, hC, hb⟩ := coulomb_inverse_moment_uniform_roots γ α₃ hX hγ hγ2 hM ![-γ / 2, α₁, α₂] hp
      refine ⟨C + C, by linarith, ?_⟩
      intro t ht z hz
      exact ((lintegral_mono fun ω => fusion_convexMass_inverse_bound ht (by linarith)).trans_eq (lintegral_add_left' ((gmc_coulombMass_aemeasurable hX hγ hγ2 hM _ _ _).pow_const _) _)).trans ((add_le_add (hb _ (by
          intro j; fin_cases j
          · assumption
          · simp
          simp)) (hb _ (by intro j; fin_cases j <;> simp))).trans_eq (ENNReal.ofReal_add hC.le hC.le).symm))
  let D := fusionExteriorDifferenceConstant γ
  have hD : 0 ≤ D := by dsimp [D, fusionExteriorDifferenceConstant]; positivity
  refine ⟨D * C, mul_nonneg hD hC.le, ?_⟩
  intro t ht z hz hz4
  let I := fun ω => fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω)
  let B := (Metric.ball (0 : ℂ) (1 / 2))ᶜ
  let f := fusionDifferenceKernel γ α₁ α₂ α₃ z
  have hIm : AEMeasurable (fun ω => I ω ^ (-p)) P :=
    ((gmc_coulombMass_aemeasurable hX hγ hγ2 hM _ _ _).const_mul _ |>.add
      ((gmc_coulombMass_aemeasurable hX hγ hγ2 hM _ _ _).const_mul _)).pow_const _
  have hib :  ∫⁻ ω, I ω ^ (-p) ∂P  ≤ _ := hb t ht z (by linarith)
  have hit := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hib
  have hmaj : Integrable (fun ω =>  D * ‖z‖  * _) P :=
    (integrable_toReal_of_lintegral_ne_top hIm hit).const_mul _
  have hm : AEStronglyMeasurable (fun ω => (fusionUnrootedSegment γ α₁ α₂ α₃ t z (M ω) ^ (-p - 1)).toReal * ∫ x, (B.indicator f) x ∂M ω) P := by
      have hf : Measurable (B.indicator f) := ((show Measurable f by simpa only [Function.comp_def] using (fusionDifferenceKernel_measurable γ α₁ α₂ α₃).comp (measurable_const.prodMk measurable_id : Measurable fun x : ℂ => (z, x))).indicator Metric.isOpen_ball.measurableSet.compl)
      obtain ⟨N, hN, hfN, he⟩ := equatorGFF_GMC_measurable_version hX hγ hγ2 hM
      exact (((fusionUnrootedSegment_measurable (γ := γ) (-p - 1) α₁ α₂ α₃ z t).comp hN).ennreal_toReal.mul (fusion_measurable_real_integral_finite_family hN hfN (hf.comp measurable_snd))).aestronglyMeasurable.congr (he.mono fun ω h => by
        simp_all)
  simp only [integral_indicator (show MeasurableSet B from Metric.isOpen_ball.measurableSet.compl)] at hm
  have hd : ∀ᵐ ω ∂P, ‖(I ω ^ (-p - 1)).toReal * (∫ x in B, f x ∂M ω)‖ ≤
       D * ‖z‖  * (I ω ^ (-p)).toReal := by
    filter_upwards [fusion_gammaHalfMass_pos_finite_ae γ hX α₁ hγ α₂ hγ2 α₃ hM hα₁ hα₂ hα₃ hz hz4,
      fusion_zeroMass_pos_finite_ae hX hγ hγ2 α₁ hM α₂ α₃ hα₂ hα₃ hα₁,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM z,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω hzI h0I hωz hω0 hω1
    have hIf := fusion_convexMass_pos_finite ht hzI.1 hzI.2 h0I.1 h0I.2
    have hbound := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_ne_zero hIf.1 hIf.2)) (show (∫⁻ x in (Metric.ball (0 : ℂ) (1 / 2))ᶜ, ENNReal.ofReal |fusionDifferenceKernel γ α₁ α₂ α₃ z x| ∂((M ω) : Measure ℂ)) * fusionUnrootedSegment γ α₁ α₂ α₃ t z ((M ω) : Measure ℂ) ^ (-p - 1) ≤ ENNReal.ofReal (fusionExteriorDifferenceConstant γ * ‖z‖) * fusionUnrootedSegment γ α₁ α₂ α₃ t z ((M ω) : Measure ℂ) ^ (-p) by
        let B := (Metric.ball (0 : ℂ) (1 / 2))ᶜ
        let J := ∫⁻ x in B, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x) ∂((M ω) : Measure ℂ)
        let C := (2 : ℝ) ^ (γ ^ 2 / 2)
        let D := 2 * (|γ ^ 2 / 2| * max ((1 / 2) ^ (γ ^ 2 / 2 - 1))
          ((3 / 2) ^ (γ ^ 2 / 2 - 1)))
        have hD : 0 ≤ D := by positivity
        have hC : 0 ≤ C := by positivity
        apply fusion_linear_inverse_mass_bound hp
        exact (show  ∫⁻ x in B, ENNReal.ofReal _ ∂((M ω) : Measure ℂ)  ≤
            ENNReal.ofReal _ * J by
            calc
              _ ≤ ∫⁻ x in B, ENNReal.ofReal (D * ‖z‖ * gammaHalfKernel γ α₁ α₂ α₃ 0 x) ∂((M ω) : Measure ℂ) := by
                apply lintegral_mono_ae
                filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with x hx
                exact ENNReal.ofReal_le_ofReal (by
                    let F := normPlus x ^ (γ * (α₁ + α₂ + α₃ - γ / 2)) /
                      (‖x‖ ^ (γ * α₁) * ‖x - 1‖ ^ (γ * α₂))
                    have hF : 0 ≤ F := by dsimp only [F]; unfold normPlus; positivity
                    rw [show fusionDifferenceKernel γ α₁ α₂ α₃ z x =
                        (‖x - z‖ ^ (γ ^ 2 / 2) - ‖x‖ ^ (γ ^ 2 / 2)) * F by
                        unfold fusionDifferenceKernel gammaHalfKernel
                        simp
                        ring, abs_mul, abs_of_nonneg hF, show gammaHalfKernel γ α₁ α₂ α₃ 0 x = ‖x‖ ^ (γ ^ 2 / 2) * F by
                        unfold gammaHalfKernel
                        simp
                        ring]
                    exact (mul_le_mul_of_nonneg_right (fusion_difference_exterior_numerator x hz4 (by simpa only [B, mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hx)) hF).trans_eq (by ring))
              _ = _ := by
                simp only [ENNReal.ofReal_mul (mul_nonneg hD (norm_nonneg _))]
                exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans ((mul_le_mul' le_rfl (fusion_convex_mass_majorant ht (by
                                               calc
                                                 _ ≤ ∫⁻ x in B, ENNReal.ofReal (C * gammaHalfKernel γ α₁ α₂ α₃ z x) ∂((M ω) : Measure ℂ) := by
                                                   apply lintegral_mono_ae
                                                   filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with x hx
                                                   have hx' : 1 / 2 ≤ ‖x‖ := by simpa only [B, mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hx
                                                   exact ENNReal.ofReal_le_ofReal (by
                                                       have hn : ‖x‖ ≤ 2 * ‖x - z‖ := by
                                                         have h := norm_sub_norm_le x z
                                                         linarith
                                                       have hp : ‖x‖ ^ (γ ^ 2 / 2) ≤ (2 : ℝ) ^ (γ ^ 2 / 2) * ‖x - z‖ ^ (γ ^ 2 / 2) := by
                                                         rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _)]
                                                         gcongr
                                                       have hF : 0 ≤ normPlus x ^ (γ * (α₁ + α₂ + α₃ - γ / 2)) /
                                                           (‖x‖ ^ (γ * α₁) * ‖x - 1‖ ^ (γ * α₂)) := by unfold normPlus; positivity
                                                       have h := mul_le_mul_of_nonneg_right hp hF
                                                       unfold gammaHalfKernel
                                                       simp only [sub_zero]
                                                       grind)
                                                 _ ≤ _ := Eq.trans_le (by
                                                       simp only [ENNReal.ofReal_mul hC]
                                                       exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top) (mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _))
                                                 _ = _ := by rw [← Eq.symm (DOZZ.Proofs.gammaHalfMass_eq_coulombMass γ α₁ α₂ α₃ z hωz hω0 hω1)]) ((show J ≤ coulombMass γ ((M ω) : Measure ℂ) _ _ α₃ by
                                               rw [Eq.symm (DOZZ.Proofs.gammaHalfMass_eq_coulombMass γ α₁ α₂ α₃ 0 hω0 hω0 hω1)]
                                               exact setLIntegral_le_lintegral _ _).trans (le_mul_of_one_le_left' (by
                                               apply (ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by positivity))).trans'
                                               norm_num))))).trans_eq (by
           rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hD (norm_nonneg _))]
           congr 2
           dsimp only [fusionExteriorDifferenceConstant, D, C]
           ring)))
    change ((∫⁻ x in B, ENNReal.ofReal |f x| ∂_) * I ω ^ _).toReal ≤
      (ENNReal.ofReal (D * _) * I ω ^ _).toReal at hbound
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg hD (norm_nonneg z))] at hbound
    calc
      _ = (I ω ^ (-p - 1)).toReal * ‖∫ x in B, f x ∂M ω‖ := by
        simp
      _ ≤ _ := (mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using norm_integral_le_lintegral_norm (μ := (M ω).restrict B) f) ENNReal.toReal_nonneg).trans (by linarith)
  refine ⟨hmaj.mono' hm hd, ?_⟩
  calc
    _ ≤ _ := (norm_integral_le_of_norm_le hmaj hd).trans (Eq.trans_le (by rw [integral_const_mul, integral_toReal hIm (ae_lt_top' hIm hit)]) (mul_le_mul_of_nonneg_left
((ENNReal.toReal_mono ENNReal.ofReal_ne_top hib).trans_eq (ENNReal.toReal_ofReal hC.le))
(mul_nonneg hD (norm_nonneg _))))
    _ = _ := by ring

end DOZZ.Proofs
