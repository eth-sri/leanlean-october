module

public import DOZZ.GMC.SharpMoments.InverseGamma
public import DOZZ.GMC.SharpMoments.BallScaling
public import DOZZ.Brownian.LateralUnitBlock.LateralInverse
public import DOZZ.GMC.Annulus.HigherScales
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.GMC.FieldChaosConvexPower
public import DOZZ.GMC.Construction.GMCFiniteCoordinateTilt
public import DOZZ.GMC.Construction.RootedMarkedL1Limit
public import DOZZ.GMC.SharpMoments.InverseKahane
public import DOZZ.GMC.SharpMoments.LaplaceTail
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Brownian.ReflectionRLimit
public import DOZZ.GMC.SharpMoments.ExteriorScale
public import DOZZ.Statements.Brownian.IsSourceLateralProjection
public import DOZZ.Brownian.Reflection.Moments
public import DOZZ.Brownian.TwoSided.InverseMoments
import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import DOZZ.Brownian.Barrier.FirstPassage
public import DOZZ.Brownian.Reflection.Entrance
public import DOZZ.Brownian.Reflection.MassBlocks
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal Distributions

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p : ℝ}

/-- One fixed equator witness at the maximal charge bounds every source witness and every
smaller charge, at any single convex subcritical order. -/
theorem twosided_reference_convex_moments_uniform {Y : Ω → Distr} (hY : IsEquatorGFF P Y) {Yc : Ω → ℂ → ℝ → ℝ} (hYc : IsCircleAverage P Y Yc) {g : ℝ} (hg : 0 < g) (hg2 : g < 2) (hp : p < 0 ∨ 1 ≤ p) (hcrit : p < 4 / g ^ 2) :
    ∃ C , C < ⊤ ∧ ∀ γ , 0 < γ → γ ≤ g →
      ∀ X , ∀ M ,
        IsEquatorGFF P X → IsGMCOf P X γ M →
          gmcMassMoment P M (Metric.ball 0 (1 / 8)) p ≤ C := by
  have hfixed : ∃ C , C < ⊤ ∧ ∀ r : ℝ, 0 ≤ r →
      gmcMassMoment P (regularizedGMC P Yc g r) (Metric.ball 0 (1 / 8)) p ≤ C := by
    rcases hp with hp | hp
    · obtain ⟨K, hK⟩ := regularizedGMC_reference_inverse_moment_uniform Yc (-p) g hY hYc hg hg2 (neg_pos.mpr hp)
      refine ⟨ENNReal.ofReal K, ENNReal.ofReal_lt_top, ?_⟩
      intro r hr
      change  ∫⁻ ω,  _  ^ p ∂P  ≤ _
      grind
    · exact regularizedGMC_reference_moment_uniform_nonnegative hY hYc hg (by positivity) hcrit (by norm_num) le_rfl
  obtain ⟨C, hC, hbound⟩ := hfixed
  refine ⟨C, hC, ?_⟩
  intro γ hγ hγg X M hX hM
  obtain ⟨Xc, hXc, -⟩ := hM.2
  apply (show ∀ (hbound : ∀ r : ℝ, 1 ≤ r → gmcMassMoment .. ≤ C), gmcMassMoment .. ≤ C by
      intro hbound
      let f : ℕ → Ω → ℝ := fun n ω => (regularizedGMC P Xc γ (n + 1 : ℕ) ω (Metric.ball 0 (1 / 8))).toReal
      have hfmeas n : Measurable (f n) :=
        measurable_regularizedGMC_apply_toReal hX hXc Metric.isOpen_ball.measurableSet γ _
      have hpow n : AEMeasurable
          (fun ω => ENNReal.rpow (ENNReal.ofReal (max _ 0)) p) P :=
        (ENNReal.continuous_rpow_const.measurable.comp
          (ENNReal.measurable_ofReal.comp ((hfmeas n).max measurable_const))).aemeasurable
      have hfbound n : (∫⁻ ω, ENNReal.rpow (ENNReal.ofReal (max (f n ω) 0)) p ∂P) ≤ C := by
        refine le_trans (le_of_eq ?_) (hbound (n + 1 : ℕ) (by simp))
        unfold gmcMassMoment
        apply lintegral_congr_ae
        filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ (n + 1 : ℕ)] with ω hω
        let _ := hω
        rw [max_eq_left ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      refine le_trans (le_of_eq ?_) (lintegral_ennreal_rpow_le_of_tendstoInMeasure C ((regularizedGMC_mass_toReal_tendstoInMeasure hX hγ (by linarith) hM hXc Metric.isOpen_ball.measurableSet Metric.ball_subset_closedBall).comp (tendsto_add_atTop_nat 1)) hpow (by simp) hfbound)
      unfold gmcMassMoment
      apply lintegral_congr
      intro ω
      let _ := hM.1 ω
      exact congrArg (fun x : ℝ≥0∞ => x ^ p) (by simp))
  intro r hr
  exact (show gmcMassMoment .. ≤ gmcMassMoment .. by
      have hg  := lt_of_lt_of_le hγ hγg
      let c : ℝ := γ / g
      have hc0  := div_nonneg hγ.le hg.le
      have hc1  := (div_le_one hg).mpr hγg
      have hc2 : c ^ 2 ≤ 1 := by nlinarith
      let A : Set ℂ := Metric.ball 0 (1 / 8)
      let ν : Measure ℂ := gmcReferenceMeasure.restrict A
      have hA : MeasurableSet A := Metric.isOpen_ball.measurableSet
      have hνfin  := isFiniteMeasure_restrict.mpr
        (ne_top_of_le_ne_top gmcReferenceMeasure_univ_ne_top (measure_mono (subset_univ A)))
      have hk := kahane_field_power_convex ν _ measurable_const g ⟨1, fun _ => le_rfl⟩ (circleAverage_smul_isCenteredGaussianField hX hXc ..) (circleAverage_isCenteredGaussianField hY hYc r) (by
          rw [show ν.prod ν = (gmcReferenceMeasure.prod gmcReferenceMeasure).restrict _ by
              have : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
              rw [Measure.prod_restrict]]
          filter_upwards [ae_restrict_mem (hA.prod hA)] with xy hxy
          rw [show (fun ω => c * Xc ω xy.1 r * (c * Xc ω xy.2 r)) =
              fun ω => c ^ 2 * (Xc ω xy.1 r * Xc ω xy.2 r) by grind, integral_const_mul]
          have h0 := circleField_covariance_nonneg_reference hX hXc r hr hxy.1 xy.2 hxy.2
          rw [show  ∫ ω, Yc ω xy.1 r * Yc ω xy.2 r ∂P  =
              ∫ ω, Xc ω xy.1 r * Xc ω xy.2 r ∂P by
              rw [(fun x y r => circleField_covariance_eq hY hYc r x y),
                (fun x y r => circleField_covariance_eq hX hXc r x y)]]
          nlinarith) (by
          filter_upwards [] with x
          rw [show (fun ω => (c * Xc ω x r) ^ 2) = fun ω => c ^ 2 * Xc ω x r ^ 2 by grind, integral_const_mul, show  ∫ ω, Yc ω x r ^ 2 ∂P  = ∫ ω, Xc ω x r ^ 2 ∂P by
              simp only [pow_two]
              rw [(fun x y r => circleField_covariance_eq hY hYc r x y),
                (fun x y r => circleField_covariance_eq hX hXc r x y)]]
          have h0 : 0 ≤ ∫ ω, Xc ω x r ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
          nlinarith) (hp.imp le_of_lt id)
      change  ∫⁻ ω,  regularizedGMC P Xc γ r ω A  ^ p ∂P  ≤
        ∫⁻ ω,  regularizedGMC P Yc g r ω A  ^ p ∂P
      grind [regularizedGMC_apply_eq_fieldChaosMass_scaled]).trans (hbound r (by positivity))

/-- A uniform reference inverse moment supplies a uniform annulus inverse moment by retaining
the same-radius disk inside the unit annulus. -/
theorem twosided_source_annulus_inverse_le_reference {X : Ω → Distr} {γ : ℝ} {M : Ω → Measure ℂ} {Z : Ω → Measure ℝ} (hS : IsSourceLateralProjection P X γ M Z) (hγ : 0 < γ) (hγ2 : γ < 2) (hp : p ≤ 0) :
     ∫⁻ ω,  M ω (lateralLogAnnulus 0 1)  ^ p ∂P  ≤
      gmcMassMoment P M (Metric.ball 0 (1 / 8)) p := by
  rw [← gmc_local_ball_moment_center_eq hS.1 γ hγ hγ2 hS.2.1 (3 / 4 : ℝ) _ (by positivity) (by positivity) le_rfl (by norm_num) (by norm_num) p 0 (by norm_num)]
  apply lintegral_mono
  intro ω
  exact ennreal_rpow_antitone_of_nonpos
    (measure_mono lateralUnitBlock_retained_disk_subset_annulus) hp

/-- The two-sided conditioned integral has every real moment below `4/γ²`, locally uniformly on
compact positive-drift and strict subcritical parameter ranges. See [KRV, Lemma 3.3] and its
proof in [KRV, §12.3]. -/
theorem twoSidedReflectionMass_moment_range {Kγ Kν Kq : Set ℝ} (hKγ : IsCompact Kγ) (hKν : IsCompact Kν) (hKq : IsCompact Kq) (B : ℝ → Ω → BrownianPath × BrownianPath) (Z : ℝ → Ω → Measure ℝ) (hData : ∀ γ ∈ Kγ, ∀ ν ∈ Kν,
      IsTwoSidedConditionedBrownianProcess P (B ν) ν ∧
        IsLateralGMCOf P γ (Z γ) ∧ IndepFun (B ν) (Z γ) P) (hν : ∀ ν ∈ Kν, 0 < ν) (hq : ∀ γ ∈ Kγ, ∀ q ∈ Kq, q < 4 / γ ^ 2) :
    ∃ C , C < ⊤ ∧
      ∀ γ ∈ Kγ, ∀ ν ∈ Kν, ∀ q ∈ Kq,
         ∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ (B ν) (Z γ) ω) q ∂P  ≤ C := by
  classical
  by_cases hγne : Kγ.Nonempty
  · by_cases hνne : Kν.Nonempty
    · obtain ⟨νstar, hνstar⟩ := hνne
      have hZ : ∀ γ _, IsLateralGMCOf P γ _ :=
        fun γ hγ => (hData γ hγ νstar hνstar).2.1
      obtain ⟨γ₀, hγ₀mem, hmin⟩ := hKγ.exists_isMinOn hγne continuous_id.continuousOn
      let g  := sSup Kγ
      have hgm  := hKγ.sSup_mem hγne
      have hg  := (hZ g hgm).1
      have hg2  := (hZ g hgm).2.1
      have hγbound : ∀ γ _, γ₀ ≤ γ ∧ γ ≤ g :=
        fun γ hγ => ⟨hmin hγ, le_csSup hKγ.bddAbove hγ⟩
      obtain ⟨ν₀, N, hν₀, hνbound⟩ :=
        (show ∃ ν₀ N : ℝ, 0 < ν₀ ∧ ∀ ν ∈ Kν, ν₀ ≤ ν ∧ ν ≤ N by
          have hne : Kν.Nonempty := ⟨νstar, hνstar⟩
          obtain ⟨ν₀, hlo, hmin⟩ := hKν.exists_isMinOn hne continuous_id.continuousOn
          obtain ⟨N, hhi, hmax⟩ := hKν.exists_isMaxOn hne continuous_id.continuousOn
          exact ⟨ν₀, N, hν ν₀ hlo, fun ν h => ⟨hmin h, hmax h⟩⟩)
      obtain ⟨l, u, δ, hl, hu, hδ, hend, hmargin⟩ :=
        (show ∃ l u δ : ℝ, l < 0 ∧ 1 < u ∧ 0 < δ ∧ (∀ q ∈ Kq, l < q ∧ q < u) ∧ (∀ γ ∈ Kγ, u + δ ≤ 4 / γ ^ 2) by
          let K := Kq ∪ ({0, 1} : Set ℝ)
          have hK : IsCompact K := hKq.union (by simp)
          have h0 : (0 : ℝ) ∈ K := Or.inr (by simp)
          have h1 : (1 : ℝ) ∈ K := Or.inr (by simp)
          have hsub : ∀ γ ∈ Kγ, ∀ q ∈ K, q < 4 / γ ^ 2 := by
            intro γ hγ q hqm
            have hγp := (hZ γ hγ).1
            have hγhi := (hZ γ hγ).2.1
            have hs : 0 < γ ^ 2 := sq_pos_of_pos hγp
            rcases hqm with hqm | hqm
            · exact hq γ hγ q hqm
            · have hq01 : q = 0 ∨ q = 1 := by grind
              rcases hq01 with rfl | rfl
              · apply div_pos <;> grind
              · apply (lt_div_iff₀ hs).mpr
                nlinarith
          obtain ⟨l, u, δ, hδ, hend, hmargin⟩ := (show ∃ l u δ : ℝ, 0 < δ ∧ (∀ q ∈ K, l < q ∧ q < u) ∧ (∀ γ ∈ Kγ, u + δ ≤ 4 / γ ^ 2) by
              have hqne : K.Nonempty := ⟨0, h0⟩
              have hγ : ∀ γ ∈ Kγ, 0 < γ := (fun γ hγ => (hZ γ hγ).1)
              obtain ⟨qlo, hlo, hmin⟩ := hK.exists_isMinOn hqne continuous_id.continuousOn
              obtain ⟨qhi, hhi, hmax⟩ := hK.exists_isMaxOn hqne continuous_id.continuousOn
              obtain ⟨δ, hδ, hmargin⟩ := (show ∃ δ : ℝ, 0 < δ ∧ ∀ γ ∈ Kγ, ∀ q ∈ K, q + δ ≤ 4 / γ ^ 2 by
                  let D : ℝ × ℝ → ℝ := fun p => 4 / p.1 ^ 2 - p.2
                  have hc : ContinuousOn D (Kγ ×ˢ K) := (continuousOn_const.div (by fun_prop)
                                                     fun p hp => pow_ne_zero 2 (hγ p.1 hp.1).ne').sub continuous_snd.continuousOn
                  obtain ⟨p, hp, hmin⟩ := (hKγ.prod hK).exists_isMinOn (hγne.prod hqne) hc
                  have hd  := sub_pos.mpr (hsub p.1 hp.1 p.2 hp.2)
                  refine ⟨D p, hd, ?_⟩
                  intro γ hγm q hqm
                  have h := hmin (show (γ, q) ∈ _ from ⟨hγm, hqm⟩)
                  grind)
              refine ⟨qlo - 1, qhi + δ / 2, δ / 2, by positivity, ?_, ?_⟩
              · intro q hqm
                have hloq  := hmin hqm
                have hhiq  := hmax hqm
                grind
              grind)
          exact ⟨l, u, δ, (hend 0 h0).1, (hend 1 h1).2, hδ,
            fun q hqm => hend q (Or.inl hqm), hmargin⟩)
      obtain ⟨Y, Mg, hS⟩ := (hZ g hgm).2.2.2.2.2.2.2.2
      obtain ⟨Yc, hYc, -⟩ := hS.2.1.2
      obtain ⟨Cl, hCl, hRefl⟩ := twosided_reference_convex_moments_uniform     P hS.1 hYc hg hg2 (Or.inl hl) (hl.trans (by positivity))
      obtain ⟨Cu, hCu, hRefu⟩ := twosided_reference_convex_moments_uniform     P hS.1 hYc hg hg2 (Or.inr hu.le) (by grind)
      obtain ⟨Ll, hLl, hUnitl⟩ := (show ∃ C' : ℝ≥0∞, C' < ⊤ ∧ ∀ γ ∈ Kγ, (∫⁻ ω, (Z γ ω (Ioc 0 1)) ^ l ∂P) ≤ C' by
          obtain ⟨C', hC', hb⟩ := lateralGMC_uniform_interval_moments_of_all_source_annular      0 1 isCompact_singleton hZ hCl (by
              intro γ hγ q hq X M hS
              have hqp  := mem_singleton_iff.mp hq
              subst q
              exact (twosided_source_annulus_inverse_le_reference     P hS (hZ γ hγ).1 (hZ γ hγ).2.1 hl.le).trans ((fun γ hγ X M hX => hRefl γ (hZ γ hγ).1 (hγbound γ hγ).2 X M hX) γ hγ X M hS.1 hS.2.1))
          refine ⟨C', hC', ?_⟩
          intro γ hγ
          simpa using hb γ hγ l (mem_singleton l) 0)
      obtain ⟨Lu, hLu, hUnitu⟩ := (show ∃ C' : ℝ≥0∞, C' < ⊤ ∧ ∀ γ ∈ Kγ, (∫⁻ ω, (Z γ ω (Ioc 0 1)) ^ u ∂P) ≤ C' by
          obtain ⟨C', hC', hb⟩ := lateralGMC_uniform_interval_moments_of_all_source_annular   (Kq := {u}) (Z := Z) (C := Cu) (Real.log 8) (1 + Real.log 8) isCompact_singleton hZ hCu (by
              intro γ hγ q hq X M hS
              have hqp  := mem_singleton_iff.mp hq
              subst q
              apply le_trans _ ((fun γ hγ X M hX => hRefu γ (hZ γ hγ).1 (hγbound γ hγ).2 X M hX) γ hγ X M hS.1 hS.2.1)
              exact lintegral_mono fun ω => ENNReal.rpow_le_rpow (measure_mono (by simpa using lateral_shifted_annulus_subset_reference_ball 0 1)) (by positivity))
          refine ⟨C', hC', ?_⟩
          intro γ hγ
          simpa only [add_neg_cancel, add_neg_cancel_right] using hb γ hγ u (mem_singleton u)
            (-Real.log 8))
      obtain ⟨Rl, hRl, hLower⟩ := (show ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Kγ, ∀ ν ∈ Kν, (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ (B ν) (Z γ) ω) l ∂P) ≤ C by
          let θ  :=  -l  * 2
          obtain ⟨C, hC, hOsc⟩ := isNegativeConditionedBrownianLaw_unitIncrement_exp_le θ N (by linarith)
          refine ⟨C * Ll, ENNReal.mul_lt_top hC hLl, ?_⟩
          intro γ hγ ν hν
          obtain ⟨hB, hZ, hi⟩ := hData γ hγ ν hν
          let X : Ω → BrownianPath := fun ω => (B ν ω).1
          have hX : IsNegativeConditionedBrownianProcess P X ν := hB.1
          let f : BrownianPath → ℝ≥0∞ := fun l =>
            ENNReal.ofReal (Real.exp (θ * brownianUnitNorm (brownianShiftPath 0 l)))
          let g : Measure ℝ → ℝ≥0∞ := fun μ =>  μ (Icc 0 1)  ^ l
          have hf : Measurable f := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
            (measurable_const.mul (continuous_brownianUnitNorm.comp (continuous_brownianShiftPath.comp (continuous_const.prodMk continuous_id))).measurable))
          have hg : Measurable g := ENNReal.continuous_rpow_const.measurable.comp
            (Measure.measurable_coe measurableSet_Icc)
          have hfX :  ∫⁻ ω, f (X ω) ∂P  ≤ C := by
            rw [← lintegral_map' hf.aemeasurable hX.1]
            exact hOsc ν ((fun ν hν => (hνbound ν hν).2) ν hν) _ hX.2 0
          have hUnit' :  ∫⁻ ω, g (Z γ ω) ∂P  ≤ Ll := by
            rw [lateralGMC_Icc_moment_eq_Ioc (P := P) (γ := γ) 0 1 l hZ (by norm_num)]
            grind
          exact LE.le.trans (by
                  apply lintegral_mono_ae
                  filter_upwards [ ae_of_ae_map hX.1 hX.2.2.2.1 , hZ.2.2.2.2.1] with ω h0 hfin
                  have hlow := (initialUnitBlockMass_ge (γ := γ) hZ.1.le (X ω) (Z γ ω)).trans
                    (twosided_initial_block_le_mass γ _ ω)
                  rw [h0, zero_sub] at hlow
                  have h := ennreal_rpow_antitone_nonpos l hlow hl.le
                  rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (hfin 0 1).ne,
                    ennreal_exp_rpow, show γ * -brownianUnitNorm _ * l =
                       -l  * γ * brownianUnitNorm _ by ring] at h
                  apply h.trans
                  apply mul_le_mul_left
                  apply ENNReal.ofReal_le_ofReal
                  apply Real.exp_le_exp.mpr
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hZ.2.1.le (neg_nonneg.mpr hl.le)) (norm_nonneg _)) ((lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
                                                                                        (hf.comp_aemeasurable hX.1) (hg.comp_aemeasurable hZ.2.2.2.1) ((hi.comp measurable_fst measurable_id).comp hf hg)).trans_le (mul_le_mul' hfX hUnit')))
      obtain ⟨Ru, hRu, hUpper⟩ := (show ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Kγ, ∀ ν ∈ Kν, (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ (B ν) (Z γ) ω) u ∂P) ≤ C by
          have hq := (lt_trans zero_lt_one hu)
          have hγ₀ := (hZ γ₀ hγ₀mem).1
          let r : ℝ := 5 / 4
          have hr0 : 0 < r := by positivity
          have he : 0 ≤ (r - 1) / r := by positivity
          obtain ⟨K, c, hK, hc, C, hC, hEnvelope⟩ := (show ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ θ : ℝ, (u * γ₀) ≤ θ → θ ≤ (u * g) → ∀ ν : ℝ, ν₀ ≤ ν → ν ≤ N → ∀ Q : Measure BrownianPath, IsNegativeConditionedBrownianLaw ν Q → ∀ n : ℕ, (∫⁻ p, positiveBlockEnvelope θ n p ∂Q) ≤ ENNReal.ofReal (K * Real.exp (-c * n)) ^ (1 / (5 / 4 : ℝ)) * C ^ (((5 / 4 : ℝ) - 1) / (5 / 4 : ℝ)) by
              have hθ₀ := (mul_pos hq hγ₀)
              let r : ℝ := 5 / 4
              have hr : 1 < r := by grind
              have hr0 : 0 < r := by positivity
              obtain ⟨K, c, hK, hc, hEval⟩ := isNegativeConditionedBrownianLaw_exp_eval_le_exp (mul_pos hr0 hθ₀) hν₀
              obtain ⟨C, hC, hOsc⟩ := isNegativeConditionedBrownianLaw_unitIncrement_exp_le
                (r / (r - 1) * max (u * g) 0) N (by positivity)
              refine ⟨K, c, hK, hc, C, hC, ?_⟩
              intro θ hθ₀θ hθΘ ν hν₀ν hνN Q hQ n
              exact (positiveBlockEnvelope_lintegral_le (θ := θ) (r := r) n Q (lt_of_lt_of_le hθ₀ hθ₀θ).le hr).trans
                (mul_le_mul' (ENNReal.rpow_le_rpow (by
                  apply le_trans _ (hEval ν hν₀ν hνN Q hQ n)
                  apply lintegral_mono_ae
                  filter_upwards [isNegativeConditionedBrownianLaw_ae_nonpos hQ] with p hp
                  apply ENNReal.ofReal_le_ofReal
                  apply Real.exp_le_exp.mpr
                  apply mul_le_mul_of_nonpos_right <;> grind) (one_div_nonneg.mpr hr0.le))
                  (ENNReal.rpow_le_rpow (by
                  apply le_trans _ (hOsc ν hνN Q hQ n)
                  apply lintegral_mono
                  intro p
                  apply ENNReal.ofReal_le_ofReal
                  apply Real.exp_le_exp.mpr
                  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
                  grind) (by positivity))))
          let g : ℕ → ℝ≥0∞ := fun n =>
            ENNReal.ofReal (K * Real.exp (-c * n)) ^ (1 / r) * C ^ ((r - 1) / r)
          have hSum : halfLineBlockBound u Lu g < ⊤ := by
            refine halfLineBlockBound_lt_top hq hLu (fun _ => (ennreal_tsum_exp_envelope_lt_top   C hK hc hC hr0 he)) (fun _ => ?_)
            · simp_rw [g, exp_envelope_rpow_eq   C K c hr0 hq]
              exact ennreal_tsum_exp_envelope_lt_top   C hK hc hC (by positivity) (by positivity)
          refine ⟨3 ^ u * (halfLineBlockBound u Lu g + halfLineBlockBound u Lu g),
            ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq.le (by norm_num))
              (ENNReal.add_lt_top.mpr ⟨hSum, hSum⟩), ?_⟩
          intro γ hγ ν hν
          obtain ⟨hB, hZ, hi⟩ := hData γ hγ ν hν
          apply twoSidedReflectionMass_rpow_lintegral_le_blockBound   (L := Lu) (g := g) γ (lt_of_lt_of_le hγ₀ (hγbound γ hγ).1).le hq (aemeasurable_of_twoSidedConditioned hB) hZ.2.2.2.1 hZ.2.2.2.2.1 (lateralGMC_singleton_ae (P := P) (γ := γ) 0 hZ) hi (fun a => (lateralGMC_Icc_unit_moment_le P γ u _ hZ a).trans (hUnitu γ hγ))
          · intro n
            rw [lintegral_positiveBlockEnvelope_comp (P := P) hB.1.1]
            exact hEnvelope _ (mul_le_mul_of_nonneg_left (hγbound γ hγ).1 hq.le)
              (mul_le_mul_of_nonneg_left (hγbound γ hγ).2 hq.le) ν
              (hνbound ν hν).1 (hνbound ν hν).2 _ hB.1.2 n
          · intro n
            rw [lintegral_positiveBlockEnvelope_comp (P := P) hB.2.1.1]
            exact hEnvelope _ (mul_le_mul_of_nonneg_left (hγbound γ hγ).1 hq.le)
              (mul_le_mul_of_nonneg_left (hγbound γ hγ).2 hq.le) ν
              (hνbound ν hν).1 (hνbound ν hν).2 _ hB.2.1.2 n)
      refine ⟨Rl + Ru, ENNReal.add_lt_top.mpr ⟨hRl, hRu⟩, ?_⟩
      intro γ hγ ν hν q hq
      have hd := hData γ hγ ν hν
      exact ((lintegral_mono fun ω => (by
          rcases le_total (twoSidedReflectionMass γ (B ν) (Z γ) ω) 1 with hx | hx
          · exact (ENNReal.rpow_le_rpow_of_exponent_ge hx ((fun q hq => (hend q hq).1.le) q hq)).trans (le_add_right le_rfl)
          · exact (ENNReal.rpow_le_rpow_of_exponent_le hx ((fun q hq => (hend q hq).2.le) q hq)).trans (le_add_left le_rfl))).trans_eq (lintegral_add_left' (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable (twoSidedReflectionMass_aemeasurable_of_lateral    γ (conditionedPair_aemeasurable    hd.left) hd.2.1)) _)).trans
        (add_le_add (hLower γ hγ ν hν) (hUpper γ hγ ν hν))
    · refine ⟨0, bot_lt_top, ?_⟩
      intro γ hγ ν hν
      exact False.elim (hνne ⟨ν, hν⟩)
  · refine ⟨0, bot_lt_top, ?_⟩
    intro γ hγ
    exact False.elim (hγne ⟨γ, hγ⟩)

end DOZZ.Proofs
