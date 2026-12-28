module

public import DOZZ.FourPoint.Reflected.OuterMassLimit
public import DOZZ.FourPoint.Reflected.ReflectionCutRealMoments
public import DOZZ.FourPoint.Reflected.IndependentRegroup
import DOZZ.FourPoint.TaylorKernelMass
public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
public import DOZZ.FourPoint.Fusion.RootOnlyMass
public import DOZZ.GMC.Construction.GMCMeasurableVersion
public import DOZZ.GMC.SharpMoments.SeibergMoment
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.Complex.RealUpperTail

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The exterior rooted Taylor expectation is uniformly bounded by the preceding inverse moment. -/
theorem fusion_exteriorR2_expectation_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {α₁ α₂ α₃ : ℝ} (hα₁ : α₁ < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {p : ℝ} (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 / 4 →
      Integrable (fun ω => ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ (-p - 1)).toReal : ℂ) *
        (∫ x in (Metric.ball (0 : ℂ) (1 / 2))ᶜ,
          (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (‖x - z‖ ^ 2 : ℝ) ∂M ω)) P ∧
      ‖∫ ω, ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ (-p - 1)).toReal : ℂ) *
        (∫ x in (Metric.ball (0 : ℂ) (1 / 2))ᶜ,
          (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (‖x - z‖ ^ 2 : ℝ) ∂M ω) ∂P‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := coulomb_inverse_moment_uniform_roots γ α₃ hX hγ hγ2 hM ![-γ / 2, α₁, α₂] hp
  refine ⟨16 * C, by positivity, ?_⟩
  intro z hz hz4
  let I := fun ω => coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃
  have hIm : AEMeasurable I P := gmc_coulombMass_aemeasurable hX hγ hγ2 hM _ _ _
  have hib :  ∫⁻ ω, I ω ^ (-p) ∂P  ≤ _ := hbound _ (by
      intro j
      fin_cases j
      · change ‖z‖ ≤ 1; linarith
      · simp
      simp)
  have hit :  ∫⁻ ω, _ ∂P  ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hib
  have hmaj : Integrable (fun ω => 16 * (I ω ^ (-p)).toReal) P :=
    (integrable_toReal_of_lintegral_ne_top (hIm.pow_const _) hit).const_mul 16
  let B := (Metric.ball (0 : ℂ) (1 / 2))ᶜ
  let f := fun x : ℂ => (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (‖x - z‖ ^ 2 : ℝ)
  have hdom : ∀ᵐ ω ∂P, ‖(I ω ^ (-p - 1)).toReal * (∫ x in B, f x ∂M ω)‖ ≤
      16 * (I ω ^ (-p)).toReal := by
    filter_upwards [fusion_gammaHalfMass_pos_finite_ae γ hX α₁ hγ α₂ hγ2 α₃ hM hα₁ hα₂ hα₃ hz hz4,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM z,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω hω hωz hω0 hω1
    simpa only [show -p - 1 + 1 = -p by ring] using
      (show ‖((coulombMass γ ((M ω) : Measure ℂ) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ (-p - 1)).toReal : ℂ) * (∫ x in (Metric.ball (0 : ℂ) (1 / 2))ᶜ, (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (‖x - z‖ ^ 2 : ℝ) ∂((M ω) : Measure ℂ))‖ ≤ 16 * (coulombMass γ ((M ω) : Measure ℂ) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ ((-p - 1) + 1)).toReal by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact (mul_le_mul_of_nonneg_left (show ‖∫ x in (Metric.ball (0 : ℂ) (1 / 2))ᶜ, (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (‖x - z‖ ^ 2 : ℝ) ∂((M ω) : Measure ℂ)‖ ≤ 16 * (coulombMass γ ((M ω) : Measure ℂ) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃).toReal by
            let f := fun x  => (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (‖x - z‖ ^ 2 : ℝ)
            have hbound :  ∫⁻ x in (Metric.ball (0 : ℂ) (1 / 2))ᶜ, ENNReal.ofReal ‖f x‖ ∂((M ω) : Measure ℂ)  ≤
                ENNReal.ofReal 16 * coulombMass γ ((M ω) : Measure ℂ) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ := by
              calc
                _ ≤ ∫⁻ x in (Metric.ball (0 : ℂ) (1 / 2))ᶜ,
                    ENNReal.ofReal (16 * gammaHalfKernel γ α₁ α₂ α₃ z x) ∂((M ω) : Measure ℂ) := by
                  apply lintegral_mono_ae
                  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with x hx
                  have hx' : 1 / 2 ≤ ‖x‖ := by
                    simp_all
                  apply ENNReal.ofReal_le_ofReal
                  have h := fusion_exteriorSecondKernel_bound γ α₁ α₂ α₃ hz4 x hx'
                  rw [fusion_secondKernel_norm] at h
                  dsimp only [f]
                  rw [norm_div, Complex.norm_real, Complex.norm_real,
                    Real.norm_of_nonneg (by unfold gammaHalfKernel normPlus; positivity),
                    Real.norm_of_nonneg (sq_nonneg _)]
                  assumption
                _ ≤ _ := Eq.trans_le (by
                      simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16)]
                      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top) (mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _))
                _ = _ := by rw [← Eq.symm (DOZZ.Proofs.gammaHalfMass_eq_coulombMass γ α₁ α₂ α₃ z hωz hω0 hω1)]
            exact (norm_integral_le_lintegral_norm _).trans ((ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hω.2.lt_top.ne) hbound).trans_eq (by simp)))
                ENNReal.toReal_nonneg).trans_eq (by
                rw [ENNReal.rpow_add (-p - 1) 1 hω.1 hω.2.lt_top.ne, ENNReal.rpow_one, ENNReal.toReal_mul]
                ring))
  exact ⟨hmaj.mono' ((Complex.measurable_ofReal.comp_aemeasurable (hIm.pow_const _).ennreal_toReal).mul (by
      obtain ⟨N, hN, hfN, he⟩ := equatorGFF_GMC_measurable_version hX hγ hγ2 hM
      have he' : (fun ω => ∫ x, B.indicator f x ∂N ω) =ᵐ[P]
           fun ω => ∫ x in B, f x ∂M ω  := by
        filter_upwards [he] with ω hω
        rw [hω, integral_indicator  Metric.isOpen_ball.measurableSet.compl ]
      exact (fusion_measurable_integral_finite_family hN hfN ((((Complex.measurable_ofReal.comp
((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp
(measurable_const.prodMk measurable_id))).div (Complex.measurable_ofReal.comp ((measurable_id.sub_const z).norm.pow_const 2))).indicator Metric.isOpen_ball.measurableSet.compl).comp measurable_snd)).aemeasurable.congr he')).aestronglyMeasurable hdom, ((norm_integral_le_of_norm_le hmaj hdom).trans_eq (by rw [integral_const_mul, integral_toReal (hIm.pow_const _) (ae_lt_top' (hIm.pow_const _) hit)])).trans (by
                                                                                                                                               apply mul_le_mul_of_nonneg_left _ (by norm_num)
                                                                                                                                               exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hib).trans_eq (ENNReal.toReal_ofReal hC.le))⟩

end DOZZ.Proofs
