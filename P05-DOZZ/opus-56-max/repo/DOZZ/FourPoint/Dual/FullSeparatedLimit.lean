module

public import DOZZ.FourPoint.Reflected.WeightedSpatialLimit
public import DOZZ.FourPoint.Reflected.CopiedWilliamsLaw
public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
import Mathlib.Tactic
public import DOZZ.FourPoint.Dual.OuterInverseGuard
public import DOZZ.FourPoint.Reflected.Normalization
import DOZZ.FourPoint.Fusion.RootOnlyMass
import DOZZ.GMC.SharpMoments.SeibergWeight
import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.FourPoint.ReflectedOuter.KernelPerturbation
public import DOZZ.GMC.SharpMoments.LimitWeightedFatou
public import DOZZ.GMC.Construction.RootedIdentity
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.FourPoint.Reflected.SourceOuterMoments
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.FourPoint.Dual.SourceDecouplingBound
public import DOZZ.FourPoint.Reflected.MassFiniteness
public import DOZZ.FourPoint.Reflected.SpatialBoundary
public import DOZZ.GMC.SharpMoments.ExteriorScale
public import DOZZ.GMC.SharpMoments.SeibergPieces

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (γ : ℝ) {X : Ω → Distr}
  (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ₂ : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M)
  (z : ℂ) (μ : Measure ℂ)

include hX hγ hγ₂ hM in
/-- Rooting and spatial integration give the deleted-disk power for the actual
retained inverse mass, uniformly in the insertion and retained radius. -/
theorem dual_deleted_disk_rooted_bound {α₁ : ℝ} (α₂ α₃ q : ℝ) (hq : 0 ≤ q) (hβ : γ * α₁ < 4) :
    ∃ C , 0 < C ∧ ∀ z ξ r, ‖z‖ ≤ 1 → ‖z‖ ^ (1 - ξ) ≤ 1 →
      0 < r → r ≤ 1 / 2 →
       ∫⁻ ω, (∫⁻ x in Metric.ball 0 r,
        ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x) ∂M ω) *
          dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ∂P  ≤
            ENNReal.ofReal (C * r ^ (4 - γ * α₁)) := by
  obtain ⟨C₁, hC₁, hb⟩ :=  show ∃ C , 0 < C ∧ ∀ (z : ℂ) (ξ : ℝ), ‖z‖ ≤ 1 → ‖z‖ ^ (1 - ξ) ≤ 1 → ∀ f : ℂ → ℝ, Measurable f →  ∫⁻ ω, ∫⁻ u, ENNReal.ofReal _ *  dualOuterMass γ α₁ α₂ α₃ _ z ξ  ^ (-q) ∂M ω ∂P  ≤ ENNReal.ofReal C *  ∫⁻ u, ENNReal.ofReal (f u) ∂gmcReferenceMeasure  by
      obtain ⟨C, hC, hb⟩ :=  show ∃ C , 0 < C ∧ ∀ (z u : ℂ) (ξ : ℝ), ‖z‖ ≤ 1 → ‖z‖ ^ (1 - ξ) ≤ 1 →  ∫⁻ ω, dualOuterMass γ α₁ α₂ α₃ (gmcRootedMeasure γ u (M ω)) z ξ ^ (-q) ∂P  ≤ ENNReal.ofReal C by
          let w  := Real.exp (-γ ^ 2 * Real.log 2) * ((2 : ℝ) ^ (-∑ i : Fin 3, |γ *  ![-2 / γ, α₁, α₂]  i|) *
            (4 : ℝ) ^ (-|γ * α₃|))
          obtain ⟨Cb, hCb, hball⟩ := equatorGFF_GMC_ball_moment_bound (P := P) (X := X) (γ := γ) (M := M) (p := -q) (K := {(3 : ℂ)}) hX hγ hγ₂ hM (lt_of_le_of_lt (neg_nonpos.mpr hq) (by positivity)) isCompact_singleton
          refine ⟨w ^ (-q) * (Cb * (1 / 8) ^ (γ * Q γ *  -q  - γ ^ 2 * (-q) ^ 2 / 2)), by positivity, ?_⟩
          intro z u ξ hz hr
          have hb ω : dualOuterMass γ α₁ α₂ α₃ (gmcRootedMeasure γ u (M ω)) z ξ ^ (-q) ≤
              ENNReal.ofReal (w ^ (-q)) * M ω (Metric.ball (3 : ℂ) (1 / 8)) ^ (-q) := by
            have hlow : ENNReal.ofReal (Real.exp (-γ ^ 2 * Real.log 2) * ((2 : ℝ) ^ (-∑ i : Fin 3, |γ * (![-2 / γ, α₁, α₂] : Fin 3 → ℝ) i|) * (4 : ℝ) ^ (-|γ * α₃|))) * (M ω) (Metric.ball (3 : ℂ) (1 / 8)) ≤ dualOuterMass γ α₁ α₂ α₃ (gmcRootedMeasure γ u (M ω)) z ξ := by
                rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
                exact (mul_le_mul' le_rfl (dual_outerMass_fixed_disk_lower (ξ := ξ) (z := z) γ α₁ α₂ α₃ (M ω) hz hr)).trans (by
                    let D : Set ℂ := {x | ‖z‖ ^ (1 - ξ) ≤ ‖x‖}
                    have he : (gmcRootedMeasure γ u (M ω)).restrict D = gmcRootedMeasure γ u ((M ω).restrict D) := by
                      unfold gmcRootedMeasure
                      exact restrict_withDensity (isClosed_le continuous_const continuous_norm).measurableSet _
                    unfold dualOuterMass
                    grind [fusion_rootedCoulombMass_lower])
            have hanti : dualOuterMass γ α₁ α₂ α₃ (gmcRootedMeasure γ u (M ω)) z ξ ^ (-q) ≤
                (ENNReal.ofReal w * M ω (Metric.ball (3 : ℂ) (1 / 8))) ^ (-q) := by
              rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
              gcongr
            rwa [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (by
                let _ := hM.1 ω
                simp),
              ENNReal.ofReal_rpow_of_pos (by positivity)] at hanti
          exact ((lintegral_mono hb).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans ((mul_le_mul' le_rfl (hball 3 (Set.mem_singleton _) _ (by norm_num) (by norm_num)).2).trans_eq (ENNReal.ofReal_mul (by positivity)).symm) 
      refine ⟨C, hC, ?_⟩
      intro z ξ hz hr f hf
      rw [show  ∫⁻ ω, ∫⁻ u, ( fun u => ENNReal.ofReal _  : ℂ → ℝ≥0∞) u *  dualOuterMass γ α₁ α₂ α₃ _ z ξ  ^ (-q) ∂M ω ∂P  = ∫⁻ u, ∫⁻ ω, ( fun u => ENNReal.ofReal _  : ℂ → ℝ≥0∞) u *  dualOuterMass γ α₁ α₂ α₃ _ z ξ  ^ (-q) ∂P ∂gmcReferenceMeasure by
          apply equatorGFF_rooted_GMC_identity (P := P) (X := X) (M := M) (H := fun u _ μ => ( fun u => ENNReal.ofReal (f u)  : ℂ → ℝ≥0∞) u *  dualOuterMass γ α₁ α₂ α₃ μ z ξ  ^ (-q)) hX γ hγ hγ₂ hM
          exact ((ENNReal.measurable_ofReal.comp hf).comp measurable_fst).mul
            (((dual_outerMass_measure_measurable γ α₁ z α₂ α₃ ξ).comp
              (measurable_snd.comp measurable_snd)).pow_const _)]
      calc
        _ ≤ ∫⁻ u, ENNReal.ofReal (f u) * ENNReal.ofReal C ∂gmcReferenceMeasure := by
          apply lintegral_mono
          intro u
          dsimp only
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          bound
        _ = _ := by
          have he := lintegral_mul_const (μ := gmcReferenceMeasure) (ENNReal.ofReal C) (ENNReal.measurable_ofReal.comp hf)
          grind 
  obtain ⟨C₂, hC₂, hs⟩ := dual_deleted_disk_spatial_bound (α₁ := α₁) γ α₂ α₃ hβ
  refine ⟨C₁ * C₂, by positivity, ?_⟩
  intro z ξ r hz hcut hr hr₁
  let D := Metric.ball (0 : ℂ) r
  let f := D.indicator (dualFusionKernel γ α₁ α₂ α₃ 0)
  have he : (fun x => ENNReal.ofReal (f x)) =
      D.indicator  fun x => ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x)  := by
    funext x
    by_cases hx : x ∈ D <;> simp [f, hx]
  have ht := hb z ξ hz hcut f ((dual_kernel_measurable ..).indicator measurableSet_ball : Measurable f)
  simp_rw [ congrFun he ] at ht
  rw [lintegral_indicator measurableSet_ball] at ht
  have heω ω :  ∫⁻ u, D.indicator
      (fun x => ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x)) u *
        dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) ∂M ω  =
      (∫⁻ x in D, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x) ∂M ω) *
        dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-q) := by
    have hfi : Measurable (D.indicator
        fun x => ENNReal.ofReal _) :=
      (ENNReal.measurable_ofReal.comp (dual_kernel_measurable γ α₁ α₂ α₃ 0)).indicator measurableSet_ball
    rw [lintegral_mul_const _ hfi, lintegral_indicator measurableSet_ball]
  simp_rw [heω] at ht
  exact ht.trans ((mul_le_mul' le_rfl (hs r hr hr₁)).trans_eq (by
    rw [← ENNReal.ofReal_mul hC₁.le]
    ring_nf))

/-- The literal intermediate annular mass is bounded by a multiple of the deleted zero disk
for any measure, before averaging. -/
theorem dual_discarded_annulus_mass_bound (α₁ α₂ α₃ h r : ℝ) :
     ∫⁻ x in {x  | Real.exp (-h)*‖z‖ ≤ ‖x‖ ∧ ‖x‖ < r},
      ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂μ  ≤
      ENNReal.ofReal ((1+Real.exp h)^2)*
        ∫⁻ x in Metric.ball 0 r, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x) ∂μ := LE.le.trans (by
                                                                                                apply lintegral_mono_ae
                                                                                                filter_upwards [ae_restrict_mem (by measurability)] with x hx
                                                                                                rw [← ENNReal.ofReal_mul (by positivity)]
                                                                                                exact ENNReal.ofReal_le_ofReal (by
                                                                                                    have _hR : 0 ≤  Real.exp h  := (Real.exp_pos _).le
                                                                                                    have hsep : ‖z‖ ≤  Real.exp h *‖x‖ :=  by
                                                                                                            have hb := mul_le_mul_of_nonneg_left hx.1 (by positivity)
                                                                                                            simp_all [← mul_assoc, ← Real.exp_add] 
                                                                                                    have hp : 0 ≤ normPlus x := (zero_lt_one.trans_le (le_max_left ..)).le
                                                                                                    have hW : 0 ≤  normPlus x^(γ*(α₁+α₂+α₃-2/γ)) /
                                                                                                            (‖x‖^(γ*α₁)*‖x-1‖^(γ*α₂))  := by positivity
                                                                                                    have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans (by linarith) : ‖x-z‖ ≤ (1+( Real.exp h  : ℝ))*‖x‖) 2) hW
                                                                                                    unfold dualFusionKernel
                                                                                                    simp only [sub_zero, Real.rpow_two]
                                                                                                    grind)) ((lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans_le (mul_le_mul' le_rfl (lintegral_mono_set (by
                                                                                            intro x hx
                                                                                            simpa using hx.2))))

/-- The actual full kernel mass splits into the two separated comparison masses plus the
literal intervening annulus. Only the null outer circle and null insertion roots are removed. -/
theorem dual_kernel_separated_split (α₁ α₂ α₃ : ℝ) {s r : ℝ} (_hs : 0 < s) (hsr : s ≤ r) (h0 : μ {0} = 0) (h1 : μ {1} = 0) (hc : μ (Metric.sphere 0 r) = 0) :
     ∫⁻ x, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂μ  =
        ∫⁻ x in reflected_innerRegion s, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂μ +
        ∫⁻ x in reflected_outerRegion r, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂μ  +
       ∫⁻ x in {x  | s ≤ ‖x‖ ∧ ‖x‖ < r},
         ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂μ := by
  let k x := ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)
  let D := {x : ℂ | s ≤ ‖x‖ ∧ ‖x‖ < r}
  have hI : MeasurableSet (reflected_innerRegion s) :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have hO : MeasurableSet (reflected_outerRegion r) :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (by measurability)
  have hD : MeasurableSet D :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have he : k =ᵐ[μ] fun x =>
       (reflected_innerRegion s).indicator k x+(reflected_outerRegion r).indicator k x +D.indicator k x := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0,
      measure_eq_zero_iff_ae_notMem.mp h1, measure_eq_zero_iff_ae_notMem.mp hc] with x hx0 hx1 hxc
    have hx0' : x ≠ 0 := by assumption
    have hxp  := norm_pos_iff.mpr hx0'
    have hxr : ‖x‖ ≠ r := by simp_all
    by_cases hxs : ‖x‖ < s
    · have hxxr  := hxs.trans_le hsr
      have hix : x ∈ reflected_innerRegion s := ⟨hxp,hxs⟩
      have hox : x ∉ reflected_outerRegion r := fun hh => (not_lt_of_ge hxxr.le) hh.1
      have hdx : x ∉ D := fun hh => (not_le_of_gt hxs) hh.1
      simp_all
    · have hsx  := le_of_not_gt hxs
      have hix : x ∉ reflected_innerRegion s := fun hh => hxs hh.2
      by_cases hxxr : ‖x‖ < r
      · have hdx : x ∈ D := ⟨hsx,hxxr⟩
        have hox : x ∉ reflected_outerRegion r := fun hh => (not_lt_of_ge hxxr.le) hh.1
        simp_all
      · have hrx  := lt_of_le_of_ne (le_of_not_gt hxxr) hxr.symm
        have hox : x ∈ reflected_outerRegion r := ⟨hrx, by grind⟩
        have hdx : x ∉ D := fun hh => hxxr hh.2
        simp_all
  rw [lintegral_congr_ae he, lintegral_add_left]
  · rw [lintegral_add_left, lintegral_indicator hI, lintegral_indicator hO, lintegral_indicator hD]
    exact  (dual_kernel_measurable ..).ennreal_ofReal.indicator hI 
  · exact ((dual_kernel_measurable γ α₁ α₂ α₃ z).ennreal_ofReal.indicator hI).add
      ((dual_kernel_measurable γ α₁ α₂ α₃ z).ennreal_ofReal.indicator hO)

include hX hγ hγ₂ hM

/-- The supplied full dual inverse expectation and the actual separated observable differ by
little-o at the fusion scale. Every positivity, finiteness and annular moment input is proved. -/
theorem dual_full_separated_inverse_littleO {α₁ α₂ α₃ p ξ κ : ℝ} (h : ℝ) (hp : 0 < p) (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hβ : γ*α₁ < 4) (hξ : 0 < ξ) (hξ1 : ξ < 1) (hslack : κ < (1-ξ)*(4-γ*α₁)) :
    Tendsto (fun z  =>
      ((∫⁻ ω, (∫⁻ x, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω)^(-p) ∂P).toReal-
        (dualSeparatedInverseMoment P M γ α₁ α₂ α₃ p z
          (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ))).toReal)/‖z‖^κ)
      (𝓝[≠] 0) (𝓝 0) := by
  let s := fun z : ℂ => Real.exp (-h)*‖z‖
  let r := fun z : ℂ => ‖z‖^(1-ξ)
  let I := fun z ω => ∫⁻ x in {x : ℂ | s z ≤ ‖x‖ ∧ ‖x‖ < r z},
    ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω
  let B := fun z ω => dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ
  let F := fun z ω => ∫⁻ x, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω
  let S := fun z ω =>  ∫⁻ x in reflected_innerRegion (s z),
    ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω +
     ∫⁻ x in reflected_outerRegion (r z), ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω 
  have ht := (show Tendsto (fun z : ℂ => (∫⁻ ω, (∫⁻ x in {x : ℂ | Real.exp (-h)*‖z‖ ≤ ‖x‖ ∧ ‖x‖ < ‖z‖^(1-ξ)}, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω)* dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+1)) ∂P).toReal / ‖z‖^κ) (𝓝[≠] (0 : ℂ)) (𝓝 0) by
      have hq : 0 ≤  p+1  :=  by positivity 
      have hmajor := (show Tendsto (fun z : ℂ => (∫⁻ ω, (∫⁻ x in Metric.ball (0 : ℂ) (‖z‖ ^ (1 - ξ)), ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x) ∂M ω) * dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-(p+1)) ∂P).toReal / ‖z‖ ^ κ) (nhdsWithin 0 {z : ℂ | z ≠ 0}) (nhds 0) by
          obtain ⟨C, hC, hb⟩ := dual_deleted_disk_rooted_bound (P := P) (X := X) (M := M) (α₁ := α₁) γ hX hγ hγ₂ hM α₂ α₃ (p+1) hq hβ
          have hn : Tendsto (fun z  => ‖z‖)
              (nhdsWithin 0 {z : ℂ | z ≠ 0}) (nhds 0) := by
            simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
          exact (isComplexLittleOAtZero_ofReal_iff (κ := κ) _).mp
            (isComplexLittleOAtZero_of_norm_le_power hslack (by
              filter_upwards [hn.eventually (gt_mem_nhds zero_lt_one),
                (show Tendsto (fun z : ℂ => ‖z‖ ^ (1 - ξ))
              (nhdsWithin 0 {z : ℂ | z ≠ 0}) (nhds 0) by
                  have he := sub_pos.mpr hξ1
                  simpa only [Function.comp_def, Real.zero_rpow he.ne'] using
                    ((Real.continuous_rpow_const he.le).tendsto (0 : ℝ)).comp hn).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
                self_mem_nhdsWithin] with z hz hzcut hz0
              have hbz := hb z ξ (‖z‖ ^ (1 - ξ)) hz.le (by linarith)
                (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0) _) hzcut.le
              rw [← Real.rpow_mul (norm_nonneg z)] at hbz
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
              exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbz).trans_eq
                (ENNReal.toReal_ofReal (by positivity))))).const_mul ((1+Real.exp h)^2)
      simp only [mul_zero] at hmajor
      apply squeeze_zero' (Eventually.of_forall fun z =>
        div_nonneg ENNReal.toReal_nonneg (by positivity)) ?_ hmajor
      obtain ⟨C₀, _, hb⟩ := dual_deleted_disk_rooted_bound (P := P) (X := X) (M := M) (α₁ := α₁) γ hX hγ hγ₂ hM α₂ α₃ (p+1) hq hβ
      have hn : Tendsto (fun z  => ‖z‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
        simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, hn.eventually (gt_mem_nhds zero_lt_one),
        (show Tendsto (fun z  => ‖z‖^(1-ξ)) (𝓝[≠] (0 : ℂ)) _ by
          simpa only [Function.comp_def, Real.zero_rpow (sub_pos.mpr hξ1).ne'] using
            ((Real.continuous_rpow_const (sub_nonneg.mpr hξ1.le)).tendsto _).comp hn).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with z hz0 hz hcut
      have hre := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
                                                                     (hb z ξ (‖z‖^(1-ξ)) hz.le (by linarith)
                                                                       (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0) _) hcut.le))) ((lintegral_mono fun ω => mul_le_mul' (dual_discarded_annulus_mass_bound γ z _ α₁ α₂ α₃ h _) le_rfl).trans_eq (by simp_rw [mul_assoc]; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top))
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hre
      have hdiv := div_le_div_of_nonneg_right hre (Real.rpow_nonneg (norm_nonneg z) κ)
      grind).const_mul p
  simp only [mul_zero] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun z => norm_nonneg _) ?_ ht
  have hn : Tendsto (fun z  => ‖z‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have hpow (v : ℝ) (hv : 0 < v) : Tendsto (fun z : ℂ => ‖z‖^v) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow hv.ne'] using
      ((Real.continuous_rpow_const hv.le).tendsto _).comp hn
  have hratio := (hpow ξ hξ).const_mul (Real.exp (-h))
  simp at hratio
  obtain ⟨Cb, _, hbi⟩ := dual_outerMass_inverse_moment_uniform (P := P) (X := X) (γ := γ) (M := M) (q := p) hX hγ hγ₂ hM α₁ α₂ α₃ hp.le
  obtain ⟨Cd, _, hdb⟩ := dual_deleted_disk_rooted_bound (P := P) (X := X) (M := M) (α₁ := α₁) γ hX hγ hγ₂ hM α₂ α₃ (p+1) (by positivity) hβ
  filter_upwards [self_mem_nhdsWithin, hn.eventually (gt_mem_nhds zero_lt_one),
    (hpow (1-ξ) (sub_pos.mpr hξ1)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)),
    (hpow ξ hξ).eventually (gt_mem_nhds zero_lt_one),
    hratio.eventually (gt_mem_nhds zero_lt_one)] with z hz0 hz hcut hsmall hsr
  have hz1 : z ≠ 1 := by intro he; simp [he] at hz
  have hr : 0 < r z := Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0) _
  have hsource : ∀ᵐ ω ∂P, 0 < B z ω ∧ F z ω < ⊤ ∧ F z ω = S z ω+I z ω ∧ B z ω ≤ S z ω := by
    filter_upwards [dual_source_outerMass_positive_finite_ae      γ α₁ z hX hγ hγ₂ hM ξ hα₁ hα₂ hα₃ hz0 hz1 hz.le (by linarith only [hcut]),
       show ∀ᵐ ω ∂P,  ∫⁻ x, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω  < ⊤ by
        have hinj : Function.Injective  ![z,0,1]  := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp_all
        have hcharges : ∀ i : Fin 3,  ![-2/γ,α₁,α₂]  i < Q γ := by
          intro i
          fin_cases i
          · change -2/γ < Q γ
            rw [neg_div]
            unfold Q
            have hinv : 0 < 2/γ := div_pos (by norm_num) hγ
            grind
          · exact hα₁
          · exact hα₂
        have hfull := reflected_coulombMass_ae_finite     γ hX hγ hγ₂ hM ![z,0,1] hinj ![-2/γ,α₁,α₂] hcharges hα₃
        filter_upwards [hfull,
          gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ₂ M hM z,
          gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ₂ M hM 0,
          gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ₂ M hM 1] with ω hf hz h0 h1
        grind [dual_kernel_integral_eq_coulombMass] ,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ₂ M hM 0,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ₂ M hM 1,
      reflected_gmc_sphere_null     hX hγ (r z) hγ₂ hM 0] with ω hb hf h0 h1 hc
    have he := dual_kernel_separated_split (s := s z) γ z _ α₁ α₂ α₃ (mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hz0)) ((div_lt_one hr).mp (by simp_all [s, r, dual_restart_radius_ratio z hz0 h ξ])).le h0 h1 hc
    refine ⟨hb.1,hf,he,?_⟩
    dsimp only [B,S]
    rw [dual_outerMass_eq_comparison_region (γ := γ) (ξ := ξ) (z := z) α₁ α₂ α₃ hγ.ne' (by
  have he : ‖z‖ = r z*‖z‖^ξ := by
    rw [← Real.rpow_add (norm_pos_iff.mpr hz0), sub_add_cancel, Real.rpow_one]
  nlinarith) h0 h1 hc]
    exact le_add_left le_rfl
  have hmM := equatorGFF_GMC_aemeasurable   (γ := γ) (M := M) hX hγ hγ₂ hM
  have hk := (dual_kernel_measurable γ α₁ α₂ α₃ z).ennreal_ofReal
  have hSt :  ∫⁻ ω, S z ω^(-p) ∂P  ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    apply le_trans (lintegral_mono_ae (hsource.mono fun ω hh =>
      ennreal_rpow_antitone_of_nonpos hh.2.2.2 (neg_nonpos.mpr hp.le)))
    exact hbi z ξ hz.le (by linarith only [hcut])
  have hb := reflected_lintegral_toReal_difference_bound (P := P) (F := fun ω => F z ω^(-p)) (R := (fun z ω => ENNReal.ofReal p*(I z ω*B z ω^(-(p+1)))) z) (((Measure.measurable_lintegral hk).comp_aemeasurable hmM).pow_const _) ((show AEMeasurable _ P by
      have hi : MeasurableSet (reflected_innerRegion (s z)) :=
        (isOpen_lt continuous_const continuous_norm).measurableSet.inter
          (isOpen_lt continuous_norm continuous_const).measurableSet
      have ho : MeasurableSet (reflected_outerRegion (r z)) :=
        (isOpen_lt continuous_const continuous_norm).measurableSet.inter
          (isClosed_singleton.union isClosed_singleton).measurableSet.compl
      convert ((Measure.measurable_lintegral (hk.indicator hi)).comp_aemeasurable hmM).add ((Measure.measurable_lintegral (hk.indicator ho)).comp_aemeasurable hmM) using 1
      funext ω
      simp [S, lintegral_indicator hi, lintegral_indicator ho]).pow_const _) (ne_top_of_le_ne_top hSt
                                                          (lintegral_mono_ae (hsource.mono fun ω hh => ennreal_rpow_antitone_of_nonpos
                                                            (le_self_add.trans_eq hh.2.2.1.symm) (neg_nonpos.mpr hp.le)))) hSt (by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
                                                  (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdb z ξ (r z) hz.le (by linarith only [hcut]) hr hcut.le))) ((lintegral_mono fun ω => mul_le_mul'
                                                                                                                                                             (dual_discarded_annulus_mass_bound γ z (M ω) α₁ α₂ α₃ h (r z)) le_rfl).trans_eq (by simp_rw [mul_assoc]; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)))) (hsource.mono fun ω hh => (ennreal_rpow_antitone_of_nonpos
                                                                                   (le_self_add.trans_eq hh.2.2.1.symm) (neg_nonpos.mpr hp.le)).trans le_self_add) (by
      filter_upwards [hsource] with ω hh
      have hb := reflected_ennreal_inverse_add_bound (p := p) (S := S z ω) (I := I z ω) hp (hh.1.trans_le hh.2.2.2).ne' (ne_top_of_le_ne_top hh.2.1.ne
                                                                   (le_self_add.trans_eq hh.2.2.1.symm)) (ne_top_of_le_ne_top hh.2.1.ne
                                                                         (le_add_self.trans_eq hh.2.2.1.symm))
      rw [← hh.2.2.1] at hb
      exact hb.trans (add_le_add le_rfl (by
        grind [mul_assoc, mul_le_mul', ennreal_rpow_antitone_of_nonpos])))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp.le] at hb
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) κ)]
  simpa only [dualSeparatedInverseMoment, mul_div_assoc] using  div_le_div_of_nonneg_right hb (Real.rpow_nonneg (norm_nonneg z) κ)

end DOZZ.Proofs
