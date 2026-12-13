/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.TaylorSingular
public import DOZZ.FourPoint.Fusion.FullTimeSplit
public import DOZZ.FourPoint.TaylorOneRootIdentity
public import DOZZ.FourPoint.TaylorRegionCover
public import DOZZ.FourPoint.TwoRootedDomination

/-! # The one- and two-rooted Taylor terms as a Taylor remainder -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal ComplexConjugate

namespace DOZZ.Proofs

/-- The one-rooted and two-rooted Taylor terms at a real point `t ∈ (0, 1/4]` add up to the
Taylor remainder `∫ u in 0..t, (t - u) * g2 u` of any function `g2` that on `(0, t]` equals the
six-term expression built from the four rooted expectations and their conjugates. -/
theorem bpz_rootedTerms_eq_integral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (α₁ α₂ α₃ : ℝ) (hlo : γ / 2 < α₁)
    (hsq : 2 < γ ^ 2) (hα₁ : α₁ < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {p : ℝ}
    (hp : 0 ≤ p) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 4) {g2 : ℝ → ℝ}
    (hpt : ∀ u : ℝ, 0 < u → u ≤ t →
      (g2 u : ℂ) =
        ((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ) *
            fusionPureSpatial P M γ α₁ α₂ α₃ p Set.univ (u : ℂ) +
          ((-2 * p * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) *
            fusionMixedSpatial P M γ α₁ α₂ α₃ p Set.univ (u : ℂ) +
          star (((-p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1) : ℝ) : ℂ) *
            fusionPureSpatial P M γ α₁ α₂ α₃ p Set.univ (u : ℂ)) +
          ((p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) *
            (∫ ω, ((ENNReal.rpow (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![(u : ℂ), 0, 1] α₃)
              (-p - 2)).toReal : ℂ) * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω (u : ℂ) ^ 2 ∂P) +
          ((2 * p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) *
            (∫ ω, ((ENNReal.rpow (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![(u : ℂ), 0, 1] α₃)
              (-p - 2)).toReal : ℂ) * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω (u : ℂ) *
                gammaHalfRootKernelBar M γ α₁ α₂ α₃ ω (u : ℂ) ∂P) +
          star (((p * (p + 1) * (γ ^ 2 / 4) ^ 2 : ℝ) : ℂ) *
            (∫ ω, ((ENNReal.rpow (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![(u : ℂ), 0, 1] α₃)
              (-p - 2)).toReal : ℂ) * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω (u : ℂ) ^ 2 ∂P))) :
    gammaHalfOneRootedTerm P M γ α₁ α₂ α₃ p (t : ℂ) +
        gammaHalfTwoRootedTerm P M γ α₁ α₂ α₃ p (t : ℂ) =
      ((∫ u in (0 : ℝ)..t, (t - u) * g2 u : ℝ) : ℂ) := by
  let _ : IsProbabilityMeasure P := hX.1
  have hz0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have hz4 : ‖(t : ℂ)‖ ≤ 1 / 4 := by rwa [Complex.norm_real, Real.norm_of_nonneg ht0.le]
  obtain ⟨-, hβ, -, hβe, -, -⟩ := fusion_taylor_parameters γ α₁ hγ hlo hsq hα₁
  have he : -1 < γ ^ 2 / 2 - γ * α₁ := by linarith only [hβe]
  -- Measurability of pair expectations
  obtain ⟨N, hN, hfN, hMN⟩ := equatorGFF_GMC_measurable_version P X hX γ hγ hγ2 M hM
  have hpair_meas : ∀ H₁ H₂ : ℂ × ℂ → ℂ, Measurable H₁ → Measurable H₂ →
      Measurable (fun z : ℂ => ∫ ω,
        ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ (-p - 2)).toReal : ℂ) *
          (∫ x, H₁ (z, x) ∂M ω) * (∫ x, H₂ (z, x) ∂M ω) ∂P) := fun H₁ H₂ hH₁ hH₂ => by
    have hp' : Measurable (fun q : (ℂ × Ω) × ℂ => (q.1.1, q.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have hIm : Measurable (fun q : ℂ × Ω =>
        ∫⁻ x, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ q.1 x) ∂N q.2) :=
      measurable_lintegral_finite_family (fun q : ℂ × Ω => N q.2) (hN.comp measurable_snd)
        (fun q => hfN q.2) _ (ENNReal.measurable_ofReal.comp
          ((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp hp'))
    have hHm : ∀ H : ℂ × ℂ → ℂ, Measurable H →
        Measurable (fun q : ℂ × Ω => ∫ x, H (q.1, x) ∂N q.2) := fun H hH =>
      fusion_measurable_integral_finite_family (fun q : ℂ × Ω => N q.2) (hN.comp measurable_snd)
        (fun q => hfN q.2) _ (hH.comp hp')
    have hFn := ((((Complex.measurable_ofReal.comp (hIm.pow_const (-p - 2)).ennreal_toReal).mul
      (hHm H₁ hH₁)).mul (hHm H₂ hH₂)).stronglyMeasurable.integral_prod_right').measurable
    convert hFn using 1
    funext z; refine integral_congr_ae ?_
    filter_upwards [hMN, gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM z,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω hω hωz hω0 hω1
    rw [fusion_gammaHalfMass_kernel γ α₁ α₂ α₃ z (M ω) hωz hω0 hω1, hω]
  -- Power bound for the two-rooted majorant on the punctured quarter disk
  have hmaj : ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ 1 / 4 →
      gammaHalfTwoRootedMajorant P M γ α₁ α₂ α₃ p w ≤
        ENNReal.ofReal (C * ‖w‖ ^ (γ ^ 2 / 2 - γ * α₁)) := by
    have hk : 0 < γ ^ 2 / 2 := by positivity
    have hβ' : γ ^ 2 / 2 < γ * α₁ := by linarith only [mul_lt_mul_of_pos_left hlo hγ]
    have hβ2 : γ * α₁ < 2 := by linarith only [(lt_div_iff₀ hγ).mp hα₁]
    obtain ⟨Cr, hCr⟩ : ∃ Cr : ℝ, ∀ w : ℂ, w ≠ 0 →
        ∫ u : ℂ, planarMixedKernel (γ ^ 2 / 2) (γ * α₁) w u = Cr * ‖w‖ ^ (γ ^ 2 / 2 - γ * α₁) :=
      ⟨_, fun w hw => (integral_congr_ae <| by
        filter_upwards [Measure.ae_ne volume (0 : ℂ)] with u _
        change ‖u - w‖ ^ (γ ^ 2 / 2 - 2) / ‖u‖ ^ (γ * α₁) = _
        rw [div_eq_mul_inv, Real.rpow_neg (norm_nonneg u)]; ring).trans
        (positive_riesz_convolution_integral _ _ hk hβ' hβ2 w hw)⟩
    have hball : ∀ w : ℂ, w ≠ 0 →
        ∫⁻ x in Metric.ball (0 : ℂ) (1 / 2),
          ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ w x / ‖x - w‖ ^ 2) ≤
          ENNReal.ofReal ((2 ^ |γ * α₂| * |Cr| + 1) * ‖w‖ ^ (γ ^ 2 / 2 - γ * α₁)) := fun w hw => by
      have hc0 : (0 : ℝ) ≤ 2 ^ |γ * α₂| := by positivity
      calc _ ≤ ∫⁻ x in Metric.ball (0 : ℂ) (1 / 2),
              ENNReal.ofReal (2 ^ |γ * α₂| * planarMixedKernel (γ ^ 2 / 2) (γ * α₁) w x) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_ball,
              ae_restrict_of_ae (Measure.ae_ne volume (0 : ℂ)),
              ae_restrict_of_ae (Measure.ae_ne volume w)] with x hx hx0 hxw
            exact ENNReal.ofReal_le_ofReal (fusion_localSecondKernel_bound γ α₁ α₂ α₃ w x
              (by simpa only [Metric.mem_ball, dist_zero_right] using hx) hx0 hxw)
        _ ≤ ∫⁻ x, ENNReal.ofReal (2 ^ |γ * α₂| * planarMixedKernel (γ ^ 2 / 2) (γ * α₁) w x) :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (2 ^ |γ * α₂| * (Cr * ‖w‖ ^ (γ ^ 2 / 2 - γ * α₁))) := by
            rw [← ofReal_integral_eq_lintegral_ofReal
              ((planar_mixed_integral _ _ hk hβ' hβ2 w hw).1.const_mul _)
              (ae_of_all _ fun x => mul_nonneg hc0 (by unfold planarMixedKernel; positivity)),
              integral_const_mul, hCr w hw]
        _ ≤ _ := ENNReal.ofReal_le_ofReal <| by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (by linarith [mul_le_mul_of_nonneg_left (le_abs_self Cr) hc0]) (by positivity)
    obtain ⟨Ce, hCe, hext⟩ := twoRooted_exterior_bound P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p hp
    obtain ⟨C₀, hC₀, hsp⟩ := twoRooted_annular_spatial_bound P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p hp
    set C₁ := 2 ^ |γ * α₂| * |Cr| + 1
    have hC₁ : 0 < C₁ := by positivity
    refine ⟨64 * (Ce + C₀ * C₁), by positivity, fun w hw hw4 => ?_⟩
    set Y := (Ce + C₀ * C₁) * ‖w‖ ^ (γ ^ 2 / 2 - γ * α₁)
    have hpow : 1 ≤ ‖w‖ ^ (γ ^ 2 / 2 - γ * α₁) := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge
        (norm_pos_iff.mpr hw) (hw4.trans (by norm_num)) (by linarith only [hβ'])
    have h0 : gammaHalfTwoRootedMajorantOn P M γ α₁ α₂ α₃ p w (Metric.ball 0 (1 / 2))ᶜ ≤
        ENNReal.ofReal Y := (hext w hw4).trans <| ENNReal.ofReal_le_ofReal <|
      (le_mul_of_one_le_right hCe.le hpow).trans
        (mul_le_mul_of_nonneg_right (by linarith [mul_pos hC₀ hC₁]) (by positivity))
    have h1 : gammaHalfTwoRootedMajorantOn P M γ α₁ α₂ α₃ p w (Metric.ball 0 (1 / 2)) ≤
        ENNReal.ofReal Y :=
      (hsp w hw4 _ measurableSet_ball fun x hx =>
        (show ‖x‖ < 1 / 2 by simpa only [Metric.mem_ball, dist_zero_right] using hx).le).trans <|
      (mul_le_mul' le_rfl (hball w hw)).trans <| by
        rw [← ENNReal.ofReal_mul hC₀.le, ← mul_assoc]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    let B : Fin 4 → Set ℂ := fun i => if i = 0 then (Metric.ball 0 (1 / 2))ᶜ else Metric.ball 0 (1 / 2)
    have hcov : ⋃ i, B i = Set.univ := Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr <|
      if hx : x ∈ Metric.ball (0 : ℂ) (1 / 2) then ⟨1, by simp [B, hx]⟩ else ⟨0, by simp [B, hx]⟩
    calc _ ≤ 16 * ∑ i : Fin 4, gammaHalfTwoRootedMajorantOn P M γ α₁ α₂ α₃ p w (B i) :=
          twoRooted_region_cover P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p w B
            (fun i => by dsimp [B]; split_ifs <;> [exact measurableSet_ball.compl; exact measurableSet_ball])
            hcov
      _ ≤ 16 * ∑ _i : Fin 4, ENNReal.ofReal Y :=
          mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => by dsimp [B]; split_ifs <;> [exact h0; exact h1])
      _ = ENNReal.ofReal (64 * (Ce + C₀ * C₁) * ‖w‖ ^ (γ ^ 2 / 2 - γ * α₁)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, show (16 : ℝ≥0∞) * 4 = ENNReal.ofReal 64 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 64), mul_assoc]
  -- Helper for the two one-rooted weighted time integrabilities
  have h1int : ∀ (S : Set ℂ → ℂ → ℂ),
      (∀ A, MeasurableSet A → Measurable (S A)) →
      (∃ CL, ∀ w, w ≠ 0 → ‖w‖ ≤ 1 / 4 → ‖S (Metric.ball 0 (1 / 2)) w‖ ≤ CL * ‖w‖ ^ (γ ^ 2 / 2 - γ * α₁)) →
      (∃ CE, ∀ w, w ≠ 0 → ‖w‖ ≤ 1 / 4 → ‖S (Metric.ball 0 (1 / 2))ᶜ w‖ ≤ CE) →
      (∀ w, w ≠ 0 → ‖w‖ ≤ 1 / 4 → S univ w = S (Metric.ball 0 (1 / 2)) w + S (Metric.ball 0 (1 / 2))ᶜ w) →
      IntegrableOn (fun s : ℝ => ((1 - s : ℝ) : ℂ) * S univ ((s : ℂ) * (t : ℂ))) (Icc 0 1) volume := by
    intro S hSm ⟨CL, hbL⟩ ⟨CE, hbE⟩ hsp
    have hL := fusion_time_integrable_of_power_bound _ (hSm _ measurableSet_ball) CL
      (γ ^ 2 / 2 - γ * α₁) (1 / 4) he hbL (t : ℂ) hz0 hz4
    have hE := fusion_time_integrable_of_power_bound _ (hSm _ measurableSet_ball.compl) CE
      0 (1 / 4) (by norm_num) (fun w hw hw4 => by simpa using hbE w hw hw4) (t : ℂ) hz0 hz4
    refine (hL.add hE).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with s hs hs0
    have hst0 : (s : ℂ) * (t : ℂ) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hs0) hz0
    have hst4 : ‖(s : ℂ) * (t : ℂ)‖ ≤ 1 / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hz4
    show ((1 - s : ℝ) : ℂ) * S _ _ + ((1 - s : ℝ) : ℂ) * S _ _ = ((1 - s : ℝ) : ℂ) * S _ _
    rw [hsp _ hst0 hst4, mul_add]
  have i1 : IntegrableOn (fun s : ℝ => ((1 - s : ℝ) : ℂ) *
      fusionPureSpatial P M γ α₁ α₂ α₃ p univ ((s : ℂ) * (t : ℂ))) (Icc 0 1) volume :=
    h1int (fusionPureSpatial P M γ α₁ α₂ α₃ p)
      (fun A hA => fusionPureSpatial_measurable P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p A hA)
      (let ⟨CL, _, h⟩ := fusion_localR1_expectation_bound P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hlo hα₁ hα₂ hα₃ p hp
       ⟨CL, h⟩)
      (let ⟨CE, _, h⟩ := fusion_exteriorR1_expectation_bound P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hα₁ hα₂ hα₃ p hp
       ⟨CE, fun w hw hw4 => (h w hw hw4).2⟩)
      (fun w hw hw4 => by
        simpa only [fusionPureSpatial, Measure.restrict_univ] using
          fusion_pureSpatial_expectation_split P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hβ hα₁ hα₂ hα₃ p hp w hw hw4)
  have i2 : IntegrableOn (fun s : ℝ => ((1 - s : ℝ) : ℂ) *
      fusionMixedSpatial P M γ α₁ α₂ α₃ p univ ((s : ℂ) * (t : ℂ))) (Icc 0 1) volume :=
    h1int (fusionMixedSpatial P M γ α₁ α₂ α₃ p)
      (fun A hA => fusionMixedSpatial_measurable P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p A hA)
      (let ⟨CL, _, h⟩ := fusion_localR2_expectation_bound P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hlo hα₁ hα₂ hα₃ p hp
       ⟨CL, h⟩)
      (let ⟨CE, _, h⟩ := fusion_exteriorR2_expectation_bound P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hα₁ hα₂ hα₃ p hp
       ⟨CE, fun w hw hw4 => (h w hw hw4).2⟩)
      (fun w hw hw4 => by
        simpa only [fusionMixedSpatial, Measure.restrict_univ] using
          fusion_mixedSpatial_expectation_split P X hX γ hγ hγ2 M hM α₁ α₂ α₃ hβ hα₁ hα₂ hα₃ p hp w hw hw4)
  -- Two-rooted weighted time integrabilities
  obtain ⟨C, hC, hI⟩ := hmaj
  have h2int : ∀ (F : ℂ → ℂ), Measurable F →
      (∀ w, ‖F w‖ₑ ≤ gammaHalfTwoRootedMajorant P M γ α₁ α₂ α₃ p w) →
      IntegrableOn (fun s : ℝ => ((1 - s : ℝ) : ℂ) * F ((s : ℂ) * (t : ℂ))) (Icc 0 1) volume :=
    fun F hFm hFb => fusion_time_integrable_of_power_bound F hFm C (γ ^ 2 / 2 - γ * α₁) (1 / 4) he
      (fun w hw hwr => (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (by positivity))).mp <| by
        rw [ofReal_norm]; exact (hFb w).trans (hI w hw hwr)) (t : ℂ) hz0 hz4
  have hK := Complex.measurable_ofReal.comp (fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃)
  have hH₁ : Measurable (fun q : ℂ × ℂ => (gammaHalfKernel γ α₁ α₂ α₃ q.1 q.2 : ℂ) / (q.2 - q.1)) :=
    hK.div (measurable_snd.sub measurable_fst)
  have hH₂ : Measurable (fun q : ℂ × ℂ => (gammaHalfKernel γ α₁ α₂ α₃ q.1 q.2 : ℂ) / star (q.2 - q.1)) :=
    hK.div (continuous_star.measurable.comp (measurable_snd.sub measurable_fst))
  let F3 : ℂ → ℂ := fun w => ∫ ω, ((ENNReal.rpow
    (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![w, 0, 1] α₃) (-p - 2)).toReal : ℂ) *
      gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω w ^ 2 ∂P
  let F4 : ℂ → ℂ := fun w => ∫ ω, ((ENNReal.rpow
    (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![w, 0, 1] α₃) (-p - 2)).toReal : ℂ) *
      gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω w * gammaHalfRootKernelBar M γ α₁ α₂ α₃ ω w ∂P
  have i3 : IntegrableOn (fun s : ℝ => ((1 - s : ℝ) : ℂ) * F3 ((s : ℂ) * (t : ℂ))) (Icc 0 1) volume :=
    h2int F3 (by simpa only [F3, gammaHalfRootKernelZ, pow_two, mul_assoc, ENNReal.rpow_eq_pow] using
      hpair_meas _ _ hH₁ hH₁) (twoRooted_square_expectation_enorm_le P M γ α₁ α₂ α₃ p)
  have i4 : IntegrableOn (fun s : ℝ => ((1 - s : ℝ) : ℂ) * F4 ((s : ℂ) * (t : ℂ))) (Icc 0 1) volume :=
    h2int F4 (by simpa only [F4, gammaHalfRootKernelZ, gammaHalfRootKernelBar, ENNReal.rpow_eq_pow] using
      hpair_meas _ _ hH₁ hH₂) (twoRooted_mixed_expectation_enorm_le P M γ α₁ α₂ α₃ p)
  -- Assemble the Taylor remainder
  set c₁ : ℝ := -p * (γ ^ 2 / 4) * (γ ^ 2 / 4 - 1)
  set c₂ : ℝ := -2 * p * (γ ^ 2 / 4) ^ 2
  set d₁ : ℝ := p * (p + 1) * (γ ^ 2 / 4) ^ 2
  set d₂ : ℝ := 2 * p * (p + 1) * (γ ^ 2 / 4) ^ 2
  have hrem : ((∫ u in (0 : ℝ)..t, (t - u) * g2 u : ℝ) : ℂ) =
      ((t ^ 2 : ℝ) : ℂ) * ∫ s in Icc (0 : ℝ) 1, ((1 - s : ℝ) : ℂ) * (g2 (s * t) : ℂ) := by
    rw [← bpz_taylor_remainder_subst_complex (f := fun u => (g2 u : ℂ)) ht0,
      ← intervalIntegral.integral_ofReal]
    simp only [Complex.ofReal_mul]
  let a : ℝ → ℂ := fun s => ((1 - s : ℝ) : ℂ) * fusionPureSpatial P M γ α₁ α₂ α₃ p univ ((s : ℂ) * (t : ℂ))
  let b : ℝ → ℂ := fun s => ((1 - s : ℝ) : ℂ) * fusionMixedSpatial P M γ α₁ α₂ α₃ p univ ((s : ℂ) * (t : ℂ))
  let c : ℝ → ℂ := fun s => ((1 - s : ℝ) : ℂ) * F3 ((s : ℂ) * (t : ℂ))
  let d : ℝ → ℂ := fun s => ((1 - s : ℝ) : ℂ) * F4 ((s : ℂ) * (t : ℂ))
  have hae : (∫ s in Icc (0 : ℝ) 1, ((1 - s : ℝ) : ℂ) * (g2 (s * t) : ℂ)) =
      ∫ s in Icc (0 : ℝ) 1, ((c₁ : ℂ) * a s + (c₂ : ℂ) * b s + star ((c₁ : ℂ) * a s) +
        (d₁ : ℂ) * c s + (d₂ : ℂ) * d s + star ((d₁ : ℂ) * c s)) := by
    refine setIntegral_congr_ae measurableSet_Icc ?_
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with s hs0 hs
    have h := hpt (s * t) (mul_pos (lt_of_le_of_ne hs.1 hs0.symm) ht0)
      (mul_le_of_le_one_left ht0.le hs.2)
    rw [Complex.ofReal_mul] at h
    rw [h]
    simp only [a, b, c, d, F3, F4, c₁, c₂, d₁, d₂, star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  have hstar_int : ∀ {f : ℝ → ℂ}, IntegrableOn f (Icc 0 1) volume →
      IntegrableOn (fun s => star (f s)) (Icc 0 1) volume := fun hf =>
    hf.norm.mono' (continuous_star.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (ae_of_all _ fun s => by simp only [norm_star, le_refl])
  have hA := i1.const_mul (c₁ : ℂ); have hB := i2.const_mul (c₂ : ℂ)
  have hC' := i3.const_mul (d₁ : ℂ); have hD := i4.const_mul (d₂ : ℂ)
  have hAs := hstar_int hA; have hCs := hstar_int hC'
  have hsix : (∫ s in Icc (0 : ℝ) 1, ((c₁ : ℂ) * a s + (c₂ : ℂ) * b s + star ((c₁ : ℂ) * a s) +
        (d₁ : ℂ) * c s + (d₂ : ℂ) * d s + star ((d₁ : ℂ) * c s))) =
      (c₁ : ℂ) * (∫ s in Icc (0 : ℝ) 1, a s) + (c₂ : ℂ) * (∫ s in Icc (0 : ℝ) 1, b s) +
      star ((c₁ : ℂ) * ∫ s in Icc (0 : ℝ) 1, a s) + (d₁ : ℂ) * (∫ s in Icc (0 : ℝ) 1, c s) +
      (d₂ : ℂ) * (∫ s in Icc (0 : ℝ) 1, d s) + star ((d₁ : ℂ) * ∫ s in Icc (0 : ℝ) 1, c s) := by
    rw [integral_add ((((hA.add hB).add hAs).add hC').add hD) hCs,
      integral_add (((hA.add hB).add hAs).add hC') hD,
      integral_add ((hA.add hB).add hAs) hC',
      integral_add (hA.add hB) hAs, integral_add hA hB,
      integral_conj, integral_conj,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hrem, hae, hsix]
  simp only [gammaHalfOneRootedTerm, gammaHalfTwoRootedTerm, gammaHalfRootedR3,
    gammaHalfTwoRootedP3, gammaHalfRootedR1, gammaHalfRootedR2, gammaHalfTwoRootedP1,
    gammaHalfTwoRootedP2, a, b, c, d, F3, F4, fusionPureSpatial, fusionMixedSpatial,
    Measure.restrict_univ, ENNReal.rpow_eq_pow, Complex.ofReal_pow, c₁, c₂, d₁, d₂,
    star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

end DOZZ.Proofs
