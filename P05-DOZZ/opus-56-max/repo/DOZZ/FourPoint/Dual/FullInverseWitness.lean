module

public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic
public import DOZZ.FourPoint.ReflectedOuter.ZeroMassRelations
public import DOZZ.FourPoint.Fusion.RootOnlyMass
public import DOZZ.FourPoint.Reflected.WeightedSpatialLimit
public import DOZZ.FourPoint.ReflectedOuter.KernelPerturbation
public import DOZZ.GMC.Moments.WeightedCutoffSubunit
public import DOZZ.FourPoint.Reflected.MassFiniteness
public import DOZZ.GMC.SharpMoments.ArbitraryCenter
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.FourPoint.Reflected.CopiedWilliamsLaw
public import DOZZ.FourPoint.Dual.OuterInverseGuard
import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.GMC.SharpMoments.LimitWeightedFatou
public import DOZZ.GMC.Construction.RootedIdentity
public import DOZZ.GMC.SharpMoments.ExteriorScale
public import DOZZ.GMC.SharpMoments.SeibergMoment
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Exp
public import DOZZ.FourPoint.Reflected.Normalization
public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
public import DOZZ.FourPoint.ReflectedOuter.GammaHalfReflectedOuterLittleO
public import DOZZ.FourPoint.ReflectedOuter.MassPerturbation
public import DOZZ.Brownian.Barrier.FirstPassage
public import DOZZ.Brownian.ReflectionRLimit
public import DOZZ.FourPoint.Dual.SourceRadialMoments
public import DOZZ.FourPoint.Reflected.IndependentRegroup
public import DOZZ.FourPoint.Reflected.SourceOuterMoments
public import DOZZ.FourPoint.Dual.SourceParetoIncrement
public import DOZZ.FourPoint.Reflected.OrderedCutSqueeze
import DOZZ.Brownian.Reflection.LastCut
public import DOZZ.FourPoint.Dual.LeadingRadialMoment
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.FourPoint.ReflectedOuter.DeletedDisk
public import DOZZ.Brownian.Reflection.MassBlocks
public import DOZZ.Correlations.Tails.OffCenterMultiplier
public import DOZZ.FourPoint.Dual.SourceCopiedInverseBound
public import DOZZ.FourPoint.Reflected.SourceLateralWitness
public import DOZZ.Brownian.Lateral.GlobalIndependence
public import DOZZ.FourPoint.Dual.SourceDecouplingBound
public import DOZZ.Statements.Brownian.IsSourceLateralProjection
public import DOZZ.Statements.GFFStructure.DiskGreenKernel

@[expose] public noncomputable section

open Filter Topology MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω A : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : Filter A} {X : Ω → Distr} (γ : ℝ)
  {f : A → ℝ} {M : Ω → Measure ℂ} {Xc : Ω → ℂ → ℝ → ℝ} (hc : IsCircleAverage P X Xc) (α₁ : ℝ)
  (hγ : 0 < γ) (hγ₂ : γ < 2) (α₂ : ℝ) {N : Ω → Measure ℂ} (hX : IsEquatorGFF P X) (α₃ : ℝ)
  (hNm : Measurable N) {C : ℝ → ℝ} (hfin : ∀ ω K, IsCompact K → K ⊆ ({0} : Set ℂ)ᶜ → N ω K < ⊤)
  {ξ L p : ℝ} (r : ℝ) (hM : IsGMCOf P X γ M) (hp : 0 < p) (hreflect : Q γ-α₁ < γ/2) (h : ℝ)
  (z : ℂ) {x : ℂ} (hα₁ : α₁ - 2 / γ < Q γ) (hα₂ : α₂ < Q γ) (hh : 0 ≤ h) {μ : Measure ℂ}
  (hs : 2*Q γ+2/γ < α₁+α₂+α₃) (hα₃ : α₃ < Q γ) (hξ : 0 < ξ) (hshifted : 2*Q γ-α₁-2/γ < Q γ)
  (h0 : μ {0} = 0) (hβ : γ * α₁ < 4) (hslack : (4/γ)*(Q γ-α₁) < 2+γ*(Q γ-α₁)-γ^2/2) (hx : 0 < ‖x‖)
  {Z : Ω → Measure ℝ} (hξ1 : ξ < 1) (h1 : μ {1} = 0) {B : Ω → BrownianPath × BrownianPath}
  (hData : IsReflectionData P γ α₁ B Z) (hiZ : IndepFun (originRadialPath Xc) Z P)

/-- First take the spatial limit at each fixed cut, then send the cut level to infinity.
The proof retains the one-sided signed bounds rather than taking absolute values early. -/
theorem dual_cut_squeeze_tendsto {lower : A → ℝ} {upper error : ℝ → A → ℝ} (hLower : Tendsto lower l (𝓝 L)) (hUpper : ∀ c, Tendsto (fun x => upper c x + error c x) l (𝓝 (C c))) (hC : Tendsto C atTop (𝓝 L)) (hBound : ∀ c, ∀ᶠ x in l, lower x ≤ f x ∧ f x ≤ upper c x + error c x) :
    Tendsto f l (𝓝 L) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [hLower.eventually (lt_mem_nhds ha), hBound 0] with x hx hb
    linarith
  · intro b hb
    obtain ⟨c, hc⟩ := (hC.eventually (gt_mem_nhds hb)).exists
    filter_upwards [(hUpper c).eventually (gt_mem_nhds hc), hBound c] with x hx hb
    linarith

/-- Fixed-buffer polar limits, vanishing copied-model errors and the literal relative
kernel errors imply the original fusion limit in the spatial-then-buffer order. -/
theorem dual_buffer_relative_squeeze_tendsto {g d e : ℝ → A → ℝ} (hg : ∀ h, 0 < h → Tendsto (g h) l (𝓝 L)) (hd : ∀ h, 0 < h → Tendsto (d h) l (𝓝 0)) (he : ∀ h, 0 < h → Tendsto (e h) l (𝓝 (C h))) (hC : Tendsto C atTop (𝓝 0)) (hb : ∀ h, 0 < h → ∀ᶠ x in l, |f x-g h x| ≤ d h x+e h x* -g h x ) :
    Tendsto f l (𝓝 L) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨h, hh, hc⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      ((show Tendsto .. by
        simpa only [zero_mul, add_zero, sub_zero] using
          (tendsto_const_nhds (x := L)).sub ((tendsto_const_nhds (x := (0 : ℝ))).add
            (hC.mul (tendsto_const_nhds (x := -L))))).eventually (lt_mem_nhds ha))).exists
    filter_upwards [((hg h hh).sub ((hd h hh).add ((he h hh).mul (hg h hh).neg))).eventually (lt_mem_nhds hc), hb h hh] with x hx hbound
    grind
  · intro b hb'
    obtain ⟨h, hh, hc⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      ((show Tendsto .. by
        simpa only [zero_mul, add_zero] using
          (tendsto_const_nhds (x := L)).add ((tendsto_const_nhds (x := (0 : ℝ))).add
            (hC.mul (tendsto_const_nhds (x := -L))))).eventually (gt_mem_nhds hb'))).exists
    filter_upwards [((hg h hh).add ((hd h hh).add ((he h hh).mul (hg h hh).neg))).eventually (gt_mem_nhds hc), hb h hh] with x hx hbound
    grind

include h0 h1 in
/-- The retained zero mass equals its real-kernel integral when the fixed roots have no atoms. -/
theorem dual_retainedZero_kernel_integral (hγ : γ ≠ 0) :
    dualRetainedZeroMass γ α₁ α₂ α₃ r μ =
      ∫⁻ x in {x  | r ≤ ‖x‖}, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x) ∂μ := by
  have h0r : (μ.restrict  {x | r ≤ ‖x‖} ) {0} = 0 := by
    apply le_zero_iff.mp
    rw [Measure.restrict_apply (measurableSet_singleton 0)]
    exact (measure_mono inter_subset_left).trans_eq h0
  exact (dual_kernel_integral_eq_coulombMass γ α₁ α₂ α₃ hγ 0 h0r (by
      apply le_zero_iff.mp
      rw [Measure.restrict_apply (measurableSet_singleton 1)]
      exact (measure_mono inter_subset_left).trans_eq h1) h0r).symm

/-- The retained zero mass is bounded by the full zero mass without any atom hypothesis. -/
theorem dual_retainedZero_le_full :
    dualRetainedZeroMass γ α₁ α₂ α₃ r μ ≤
      coulombMass γ μ ![-2 / γ, α₁, α₂] ![0, 0, 1] α₃ :=
  lintegral_mono' Measure.restrict_le_self fun _ => le_rfl

include h0 h1 in
/-- The full zero mass splits into the retained mass and exactly the deleted open disk. -/
theorem dual_retainedZero_split (hγ : γ ≠ 0) :
    coulombMass γ μ ![-2 / γ, α₁, α₂] ![0, 0, 1] α₃ =
      dualRetainedZeroMass γ α₁ α₂ α₃ r μ +
        ∫⁻ x in Metric.ball 0 r, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x) ∂μ := by
  rw [← dual_kernel_integral_eq_coulombMass γ α₁ α₂ α₃ hγ 0 h0 h1 h0,
    dual_retainedZero_kernel_integral γ α₁ α₂ α₃ r h0 h1 hγ]
  exact (lintegral_add_compl _ (isClosed_le continuous_const continuous_norm).measurableSet).symm.trans (by rw [show ({x  | r ≤ ‖x‖})ᶜ = Metric.ball (0 : ℂ) r by
                                                                                                                ext x
                                                                                                                simp])

include hγ hγ₂ hX hM hα₁ hα₂ hα₃

/-- The retained zero mass of a supplied GMC is almost surely strictly positive and finite. -/
theorem dual_retainedZero_ae_positive_finite (hr : r ≤ 1) :
    ∀ᵐ ω ∂P, 0 < dualRetainedZeroMass γ α₁ α₂ α₃ r (M ω) ∧
      coulombMass γ (M ω) ![-2 / γ, α₁, α₂] ![0, 0, 1] α₃ < ⊤ := by
  filter_upwards [gmc_ball_mass_pos_ae hX hγ hγ₂ hM 3 (1 / 8) (by norm_num),
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ₂ M hM 0,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ₂ M hM 1,
    reflected_rho_ae_finite γ hX hγ hγ₂ hM hα₁ hα₂ hα₃]
      with ω hb h0 h1 hf
  refine ⟨(ENNReal.mul_pos (by positivity) hb.ne').trans_le (dual_retainedZero_fixed_disk_lower γ α₁ α₂ α₃ r _ hr), ?_⟩
  rw [← dual_kernel_integral_eq_coulombMass γ α₁ α₂ α₃ hγ.ne' 0 h0 h1 h0,
    dual_zero_kernel_integral_eq_rho γ α₁ α₂ α₃ hγ.ne' h0 h1]
  assumption

include hp hβ in
/-- The retained zero inverse expectation differs from the full zero inverse expectation
by at most the deleted-disk radial power. -/
theorem dual_retainedZero_deleted_moment_bound :
    ∃ C , 0 < C ∧ ∀ r , 0 < r → r ≤ 1 / 2 →
      |(∫⁻ ω, dualRetainedZeroMass γ α₁ α₂ α₃ r (M ω) ^ (-p) ∂P).toReal -
        (∫⁻ ω, coulombMass γ (M ω) ![-2 / γ, α₁, α₂] ![0, 0, 1] α₃ ^ (-p) ∂P).toReal| ≤
          C * r ^ (4 - γ * α₁) := by
  let e  := 4 - γ * α₁
  obtain ⟨Cd, hCd, hdb⟩ :=  show ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →  ∫⁻ ω, (∫⁻ x in Metric.ball (0 : ℂ) r, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x) ∂M ω) * dualRetainedZeroMass γ α₁ α₂ α₃ r (M ω) ^ (-(p + 1)) ∂P  ≤ ENNReal.ofReal (C * r ^ (4 - γ * α₁)) by
      obtain ⟨C₁, hC₁, hb⟩ :=  show ∃ C : ℝ, 0 < C ∧ ∀ (u : ℂ) (r : ℝ), r ≤ 1 →  ∫⁻ ω, dualRetainedZeroMass γ α₁ α₂ α₃ r (gmcRootedMeasure γ u (M ω)) ^ (-(p + 1)) ∂P  ≤ ENNReal.ofReal C by
          let w  := Real.exp (-γ ^ 2 * Real.log 2) * ((2 : ℝ) ^ (-∑ i : Fin 3, |γ *  ![-2 / γ, α₁, α₂]  i|) *
            (4 : ℝ) ^ (-|γ * α₃|))
          have hw : 0 < w := by positivity
          obtain ⟨Cb, hCb, hball⟩ := equatorGFF_GMC_ball_moment_bound (P := P) (X := X) (γ := γ) (M := M) (p := -(p + 1)) (K := {(3 : ℂ)}) hX hγ hγ₂ hM (lt_of_le_of_lt (neg_nonpos.mpr (by positivity)) (by positivity)) isCompact_singleton
          refine ⟨w ^ (-(p + 1)) * (Cb * (1 / 8) ^ (γ * Q γ *  -(p + 1)  - γ ^ 2 * (-(p + 1)) ^ 2 / 2)), by positivity, ?_⟩
          intro u r hr
          have hb ω : dualRetainedZeroMass γ α₁ α₂ α₃ r (gmcRootedMeasure γ u (M ω)) ^ (-(p + 1)) ≤
              ENNReal.ofReal (w ^ (-(p + 1))) * M ω (Metric.ball (3 : ℂ) (1 / 8)) ^ (-(p + 1)) := by
            have hlow : ENNReal.ofReal (Real.exp (-γ ^ 2 * Real.log 2) * ((2 : ℝ) ^ (-∑ i : Fin 3, |γ * (![-2 / γ, α₁, α₂] : Fin 3 → ℝ) i|) * (4 : ℝ) ^ (-|γ * α₃|))) * (M ω) (Metric.ball (3 : ℂ) (1 / 8)) ≤ dualRetainedZeroMass γ α₁ α₂ α₃ r (gmcRootedMeasure γ u (M ω)) := by
                have hb := dual_retainedZero_fixed_disk_lower γ α₁ α₂ α₃ r (M ω) hr
                have hroot : ENNReal.ofReal (Real.exp (-γ ^ 2 * Real.log 2)) * dualRetainedZeroMass γ α₁ α₂ α₃ r (M ω) ≤ dualRetainedZeroMass γ α₁ α₂ α₃ r (gmcRootedMeasure γ u (M ω)) := by
                    let D : Set ℂ := {x | r ≤ ‖x‖}
                    have hD : MeasurableSet D := (isClosed_le continuous_const continuous_norm).measurableSet
                    have he : (gmcRootedMeasure γ u (M ω)).restrict D = gmcRootedMeasure γ u ((M ω).restrict D) := by
                      unfold gmcRootedMeasure
                      exact restrict_withDensity hD _
                    unfold dualRetainedZeroMass
                    grind [fusion_rootedCoulombMass_lower]
                rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
                exact (mul_le_mul' le_rfl hb).trans hroot
            have hanti : dualRetainedZeroMass γ α₁ α₂ α₃ r (gmcRootedMeasure γ u (M ω)) ^ (-(p + 1)) ≤
                (ENNReal.ofReal w * M ω (Metric.ball (3 : ℂ) (1 / 8))) ^ (-(p + 1)) := by
              rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
              gcongr
            rwa [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (by
                let _ := hM.1 ω
                simp),
              ENNReal.ofReal_rpow_of_pos hw] at hanti
          exact ((lintegral_mono hb).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans ((mul_le_mul' le_rfl (hball 3 (Set.mem_singleton _) _ (by norm_num) (by norm_num)).2).trans_eq (ENNReal.ofReal_mul (by positivity)).symm) 
      obtain ⟨C₂, hC₂, hs⟩ := dual_deleted_disk_spatial_bound (α₁ := α₁) γ α₂ α₃ hβ
      refine ⟨C₁ * C₂, by positivity, ?_⟩
      intro r hr hr₁
      let f  := (Metric.ball (0 : ℂ) r).indicator
        fun x => ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x)
      have hf : Measurable f := (ENNReal.measurable_ofReal.comp
        (dual_kernel_measurable γ α₁ α₂ α₃ 0)).indicator measurableSet_ball
      have he (ν : Measure ℂ) :  ∫⁻ x, f x ∂ν  =
          ∫⁻ x in Metric.ball (0 : ℂ) r, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x) ∂ν :=
        lintegral_indicator measurableSet_ball _
      have hroot :  ∫⁻ ω, ∫⁻ u, f u *  dualRetainedZeroMass γ α₁ α₂ α₃ r (M ω)  ^ (-(p + 1)) ∂M ω ∂P  = ∫⁻ u, ∫⁻ ω, f u *  dualRetainedZeroMass γ α₁ α₂ α₃ r (gmcRootedMeasure γ u (M ω))  ^ (-(p + 1)) ∂P ∂gmcReferenceMeasure := by
          apply equatorGFF_rooted_GMC_identity (P := P) (X := X) (M := M) (H := fun u _ μ => f u *  dualRetainedZeroMass γ α₁ α₂ α₃ r μ  ^ (-(p + 1))) hX γ hγ hγ₂ hM
          exact (hf.comp measurable_fst).mul
            (((dual_retainedZero_measure_measurable γ α₁ α₂ α₃ r).comp
              (measurable_snd.comp measurable_snd)).pow_const _)
      simp_rw [lintegral_mul_const _ hf, he] at hroot
      rw [hroot]
      calc
        _ ≤ ENNReal.ofReal (C₂ * r ^ (4 - γ * α₁)) * ENNReal.ofReal C₁ := (LE.le.trans_eq (by
apply lintegral_mono
intro u
dsimp only
rw [lintegral_const_mul' _ _ (by by_cases hu : u ∈ Metric.ball (0 : ℂ) r <;> simp [f, hu])]
exact mul_le_mul' le_rfl (hb u r (by linarith only [hr₁]))) (lintegral_mul_const _ hf)).trans (mul_le_mul' (by simp_all) le_rfl)
        _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring 
  obtain ⟨Cs, _, hsb⟩ := dual_retainedZero_inverse_moment_uniform (P := P) (X := X) (M := M) γ hX hγ hγ₂ α₁ hM α₂ α₃ p hp.le
  refine ⟨p * Cd, by positivity, ?_⟩
  intro r hr hr₀
  have hr₁ : r ≤ 1 := by linarith
  let S : Ω → ℝ≥0∞ := fun ω => dualRetainedZeroMass γ α₁ α₂ α₃ r (M ω)
  let F : Ω → ℝ≥0∞ := fun ω => coulombMass γ (M ω) ![-2 / γ, α₁, α₂] ![0, 0, 1] α₃
  let I : Ω → ℝ≥0∞ := fun ω => ∫⁻ x in Metric.ball (0 : ℂ) r,
    ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x) ∂M ω
  let R : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal p * (I ω * S ω ^ (-(p + 1)))
  have hSt  := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsb r hr₁)
  have hRb :  ∫⁻ ω, R ω ∂P  ≤ ENNReal.ofReal ( p * Cd  * r ^ e) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc
      _ ≤ ENNReal.ofReal p * ENNReal.ofReal (Cd * r ^ e) := mul_le_mul' le_rfl (hdb r hr hr₀)
      _ = _ := by rw [← ENNReal.ofReal_mul hp.le]; ring_nf
  exact (reflected_lintegral_toReal_difference_bound (P := P) (F := fun ω => S ω ^ (-p)) (G := fun ω => F ω ^ (-p)) (R := R) (((dual_retainedZero_measure_measurable γ α₁ α₂ α₃ r).comp_aemeasurable (equatorGFF_GMC_aemeasurable (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ₂ hM)).pow_const _) ((gmc_coulombMass_aemeasurable (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ₂ hM _ _ _).pow_const _) hSt (by
  apply ne_top_of_le_ne_top hSt
  exact lintegral_mono fun ω => ennreal_rpow_antitone_of_nonpos
    (dual_retainedZero_le_full γ α₁ α₂ α₃ r) (neg_nonpos.mpr hp.le)) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hRb) (by
  filter_upwards [dual_retainedZero_ae_positive_finite (P := P) (X := X) (M := M) γ α₁ hγ hγ₂ α₂ hX α₃ r hM hα₁ hα₂ hα₃ hr₁,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ₂ M hM 0,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ₂ M hM 1] with ω hpf h0 h1
  have he : F ω = S ω + I ω := dual_retainedZero_split γ α₁ α₂ α₃ r h0 h1 hγ.ne'
  rw [he]
  simpa only [mul_assoc] using reflected_ennreal_inverse_add_bound (p := p) hp hpf.1.ne' (ne_top_of_le_ne_top hpf.2.ne
  (dual_retainedZero_le_full γ α₁ α₂ α₃ r)) (ne_top_of_le_ne_top hpf.2.ne (le_add_self.trans_eq he.symm))) (Filter.Eventually.of_forall fun ω =>
                          (ennreal_rpow_antitone_of_nonpos (dual_retainedZero_le_full (μ := M ω) γ α₁ α₂ α₃ r)
                            (neg_nonpos.mpr hp.le)).trans le_self_add)).trans (by
          simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤  p * Cd  * r ^ e)] using  ENNReal.toReal_mono ENNReal.ofReal_ne_top hRb )

omit hγ hγ₂ hX hM hα₁ hα₂ hα₃

/-- At fixed radial buffer, the origin-distance factor tends to one. -/
theorem dual_inner_kernel_factor_spatial_tendsto (R a : ℝ) :
    Tendsto (fun z : ℂ => (1+R)^(2 : ℝ)*
      (1-Real.exp (-h)*‖z‖)⁻¹^a) (𝓝[≠] 0) (𝓝 ((1+R)^(2 : ℝ))) := by
  have hbase := (tendsto_const_nhds.sub ((show Tendsto (fun z  => ‖z‖) (𝓝[≠] (0 : ℂ)) _ by simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds).const_mul (Real.exp (-h)))).inv₀
    (by norm_num : (1 : ℝ)-Real.exp _*0 ≠ 0)
  simpa using ((Real.continuousAt_rpow_const 1 a (Or.inl one_ne_zero)).tendsto.comp (by grind)).const_mul _

/-- After the spatial limit, both relative kernel factors approach one as the buffer grows. -/
theorem dual_inner_kernel_factor_buffer_tendsto (s : ℝ) :
    Tendsto (fun h  => (1+s*Real.exp (-h))^(2 : ℝ)) atTop (𝓝 1) := by
  have hb := (tendsto_const_nhds (x := (1 : ℝ))).add ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul s)
  simpa only [Real.one_rpow, Function.comp_def] using (Real.continuousAt_rpow_const 1 2 (Or.inl one_ne_zero)).tendsto.comp (by grind)

include hx

/-- The perturbed kernel factors through the ratio of its two distances. -/
theorem dual_kernel_distance_ratio :
    dualFusionKernel γ α₁ α₂ α₃ z x =
      (‖x - z‖ / ‖x‖) ^  (2 : ℝ)  * dualFusionKernel γ α₁ α₂ α₃ 0 x := by
  have hn : ‖x‖ ^  (2 : ℝ)  ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  unfold dualFusionKernel
  grind [sub_zero, Real.div_rpow]

/-- On a separated retained region, moving the root gives a relative first-order error. -/
theorem dual_kernel_relative_difference (hz : ‖z‖ ≤ ‖x‖ / 2) :
    |dualFusionKernel γ α₁ α₂ α₃ z x - dualFusionKernel γ α₁ α₂ α₃ 0 x| ≤
       4 * (‖z‖ / ‖x‖)  * dualFusionKernel γ α₁ α₂ α₃ 0 x := by
  let b  := (2 : ℝ)
  let t  := ‖x - z‖ / ‖x‖
  have hK : 0 ≤ dualFusionKernel γ α₁ α₂ α₃ 0 x := by unfold dualFusionKernel normPlus; positivity
  rw [dual_kernel_distance_ratio γ α₁ α₂ α₃ z hx, show t ^ b * dualFusionKernel .. - dualFusionKernel .. =
      (t ^ b - 1) * dualFusionKernel .. by ring, abs_mul, abs_of_nonneg hK]
  exact mul_le_mul_of_nonneg_right
    ((reflected_rpow_near_one b t (by positivity) (by linarith) (by
      apply (le_div_iff₀ hx).mpr
      grind [norm_sub_norm_le]) (by
      apply (div_le_iff₀ hx).mpr
      grind [norm_sub_le])).trans (mul_le_mul_of_nonneg_left (by
      have hn := abs_norm_sub_norm_le (x - z) x
      rw [sub_sub_cancel_left, norm_neg] at hn
      rw [div_sub_one hx.ne', abs_div, abs_of_pos hx]
      gcongr) (by norm_num))) hK

omit hx

/-- The inverse expectation of the actual retained dual mass. -/
def dualOuterMoment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p : ℝ) (z : ℂ) (ξ : ℝ) : ℝ :=
  (∫⁻ ω, dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^ (-p) ∂P).toReal

include hγ hγ₂ hX hM

include hα₁ hα₂ hα₃ hp hβ hξ in
/-- The actual retained inverse expectation differs from the full zero inverse expectation
by o(|z|^κ) under the two strict dual outer margins. -/
theorem dual_outer_inverse_moment_littleO {κ : ℝ} (hξ₁ : ξ < 1) (hκξ : κ < ξ) (hslack : κ < (1 - ξ) * (4 - γ * α₁)) :
    Tendsto (fun z  =>
      (dualOuterMoment P M γ α₁ α₂ α₃ p z ξ -
        (∫⁻ ω, coulombMass γ (M ω) ![-2 / γ, α₁, α₂] ![0, 0, 1] α₃ ^ (-p) ∂P).toReal) /
          ‖z‖ ^ κ) (nhdsWithin 0 {z  | z ≠ 0}) (nhds 0) := by
  obtain ⟨C₁, _, hmove⟩ :=  show ∃ C : ℝ, 0 < C ∧ ∀ (z : ℂ) (ξ : ℝ), 0 < ‖z‖ ^ (1 - ξ) → ‖z‖ ^ (1 - ξ) ≤ 1 → ‖z‖ ≤ 1 → ‖z‖ ≤ ‖z‖ ^ (1 - ξ) / 2 → |dualOuterMoment P M γ α₁ α₂ α₃ p z ξ - (∫⁻ ω,  dualRetainedZeroMass γ α₁ α₂ α₃ (‖z‖ ^ (1 - ξ)) (M ω)  ^ (-p) ∂P).toReal| ≤ C * (‖z‖ / ‖z‖ ^ (1 - ξ)) by
      obtain ⟨Cs, hCs, hsb⟩ := dual_retainedZero_inverse_moment_uniform γ hX hγ hγ₂ α₁ hM α₂ α₃ p hp.le
      obtain ⟨Ct, _, htb⟩ := dual_outerMass_inverse_moment_uniform hX hγ hγ₂ hM α₁ α₂ α₃ hp.le
      let A  := p * (1 / 4) ^ (-(p + 1))
      refine ⟨A * 4 * Cs, by positivity, ?_⟩
      intro z ξ hr hr₁ hz₁ hz
      let r  := ‖z‖ ^ (1 - ξ)
      let d  := 4 * (‖z‖ / r)
      let S : Ω → ℝ≥0∞ := fun ω => dualRetainedZeroMass γ α₁ α₂ α₃ r (M ω)
      let T : Ω → ℝ≥0∞ := fun ω => dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ
      let R : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (A * d) * S ω ^ (-p)
      have hd : 0 ≤ d := by positivity
      have hm := equatorGFF_GMC_aemeasurable hX hγ hγ₂ hM
      have hRb :  ∫⁻ ω, R ω ∂P  ≤ ENNReal.ofReal ( A * 4 * Cs  * (‖z‖ / r)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact (mul_le_mul' le_rfl (hsb r hr₁)).trans_eq (by rw [← ENNReal.ofReal_mul (by positivity)]; grind)
      have hcomp : ∀ᵐ ω ∂P,
          T ω ^ (-p) ≤ S ω ^ (-p) + R ω ∧ S ω ^ (-p) ≤ T ω ^ (-p) + R ω := by
        filter_upwards [dual_retainedZero_ae_positive_finite γ α₁ hγ hγ₂ α₂ hX α₃ r hM hα₁ hα₂ hα₃ hr₁,
          gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ₂ M hM 0,
          gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ₂ M hM 1] with ω hpf h0 h1
        obtain ⟨hl, hu, hv⟩ :=  show ENNReal.ofReal (1 / 4 : ℝ) * dualRetainedZeroMass γ α₁ α₂ α₃ (‖z‖ ^ (1 - ξ)) ( M ω  : Measure ℂ) ≤ dualOuterMass γ α₁ α₂ α₃ ( M ω  : Measure ℂ) z ξ ∧ dualOuterMass γ α₁ α₂ α₃ ( M ω  : Measure ℂ) z ξ ≤ dualRetainedZeroMass γ α₁ α₂ α₃ (‖z‖ ^ (1 - ξ)) ( M ω  : Measure ℂ) + ENNReal.ofReal (4 * (‖z‖ / ‖z‖ ^ (1 - ξ))) * dualRetainedZeroMass γ α₁ α₂ α₃ (‖z‖ ^ (1 - ξ)) ( M ω  : Measure ℂ) ∧ dualRetainedZeroMass γ α₁ α₂ α₃ (‖z‖ ^ (1 - ξ)) ( M ω  : Measure ℂ) ≤ dualOuterMass γ α₁ α₂ α₃ ( M ω  : Measure ℂ) z ξ + ENNReal.ofReal (4 * (‖z‖ / ‖z‖ ^ (1 - ξ))) * dualRetainedZeroMass γ α₁ α₂ α₃ (‖z‖ ^ (1 - ξ)) ( M ω  : Measure ℂ) by
            let r : ℝ := ‖z‖ ^ (1 - ξ)
            let d  := 4 * (‖z‖ / r)
            let D : Set ℂ := {x | r ≤ ‖x‖}
            let K : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)
            let K₀ : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x)
            have hd : 0 ≤ d := by positivity
            have hD : MeasurableSet D := (isClosed_le continuous_const continuous_norm).measurableSet
            have hK : Measurable K := ENNReal.measurable_ofReal.comp (dual_kernel_measurable γ α₁ α₂ α₃ z)
            have hK₀ : Measurable K₀ := ENNReal.measurable_ofReal.comp (dual_kernel_measurable γ α₁ α₂ α₃ 0)
            rw [dual_retainedZero_kernel_integral γ α₁ α₂ α₃ r h0 h1 hγ.ne',
              dual_outerMass_eq_kernel_integral γ α₁ α₂ ξ α₃ hγ.ne' z h0 h1 (by linarith)]
            have hp x (hx : x ∈ D) :
                ENNReal.ofReal (1 / 4) * K₀ x ≤ K x ∧
                  K x ≤ K₀ x + ENNReal.ofReal d * K₀ x ∧
                    K₀ x ≤ K x + ENNReal.ofReal d * K₀ x := by
              have hn  := hr.trans_le hx
              have hsep  := hz.trans (div_le_div_of_nonneg_right hx (by norm_num))
              have hbase : 0 ≤ dualFusionKernel γ α₁ α₂ α₃ 0 x := by unfold dualFusionKernel normPlus; positivity
              have herr : |dualFusionKernel γ α₁ α₂ α₃ z x - dualFusionKernel γ α₁ α₂ α₃ 0 x| ≤
                  d * dualFusionKernel γ α₁ α₂ α₃ 0 x := by
                apply (dual_kernel_relative_difference γ α₁ α₂ α₃ z hn hsep).trans
                bound
              have hl : dualFusionKernel γ α₁ α₂ α₃ 0 x / 4 ≤ dualFusionKernel γ α₁ α₂ α₃ z x := by
                  have hb : 0 ≤ (2 : ℝ) := by positivity
                  have hb₂ : (2 : ℝ) ≤ 2 := by norm_num
                  have hd : 1 / 2 ≤ ‖x - z‖ / ‖x‖ := by
                    apply (le_div_iff₀ hn).mpr
                    grind [norm_sub_norm_le]
                  rw [dual_kernel_distance_ratio γ α₁ α₂ α₃ z hn]
                  simpa only [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right (Eq.trans_le (by norm_num) ((Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hb₂).trans (Real.rpow_le_rpow (by norm_num) hd hb)))
                    (show 0 ≤ dualFusionKernel γ α₁ α₂ α₃ 0 x by assumption)
              have hu := le_abs_self (dualFusionKernel γ α₁ α₂ α₃ z x - dualFusionKernel γ α₁ α₂ α₃ 0 x)
              have hv := neg_le_abs (dualFusionKernel γ α₁ α₂ α₃ z x - dualFusionKernel γ α₁ α₂ α₃ 0 x)
              refine ⟨?_, ?_, ?_⟩
              · rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
                bound
              · rw [← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_add hbase (mul_nonneg hd hbase)]
                bound
              · rw [← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_add (by linarith) (mul_nonneg hd hbase)]
                bound
            refine ⟨?_, (setLIntegral_mono' hD fun x hx => (hp x hx).2.1).trans_eq (by grind [lintegral_add_left, lintegral_const_mul', ENNReal.ofReal_ne_top]), (setLIntegral_mono' hD fun x hx => (hp x hx).2.2).trans_eq (by grind [lintegral_add_left, lintegral_const_mul', ENNReal.ofReal_ne_top])⟩
            grind [lintegral_const_mul', ENNReal.ofReal_ne_top, setLIntegral_mono'] 
        exact reflected_ennreal_inverse_relative_comparison hp hd hpf.1.ne' (ne_top_of_le_ne_top hpf.2.ne
        (dual_retainedZero_le_full γ α₁ α₂ α₃ r)) hl hu hv
      exact (reflected_lintegral_toReal_difference_bound (((dual_outerMass_measure_measurable γ α₁ z α₂ α₃ ξ).comp_aemeasurable hm).pow_const _) (((dual_retainedZero_measure_measurable γ α₁ α₂ α₃ r).comp_aemeasurable hm).pow_const _) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (htb z ξ hz₁ hr₁)) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsb r hr₁)) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hRb) (hcomp.mono fun _ h => h.1) (hcomp.mono fun _ h => h.2)).trans (by
              simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤  A * 4 * Cs  * (‖z‖ / r))] using  ENNReal.toReal_mono ENNReal.ofReal_ne_top hRb ) 
  obtain ⟨C₂, _, hdel⟩ := dual_retainedZero_deleted_moment_bound γ α₁ hγ hγ₂ α₂ hX α₃ hM hp hα₁ hα₂ hα₃ hβ
  let l := nhdsWithin (0 : ℂ) {z : ℂ | z ≠ 0}
  have hn : Tendsto (fun z  => ‖z‖) l (nhds 0) := by
    simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have hpow (s : ℝ) (hs : 0 < s) : Tendsto (fun z  => ‖z‖ ^ s) l (nhds 0) := by
    simpa only [Function.comp_def, Real.zero_rpow hs.ne'] using
      ((Real.continuous_rpow_const hs.le).tendsto _).comp hn
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hu := ((reflected_radius_power_ratio_tendsto hκξ).const_mul C₁).add
    ((reflected_radius_power_ratio_tendsto hslack).const_mul C₂)
  apply squeeze_zero' (Eventually.of_forall fun z => norm_nonneg _) ?_
    (show Tendsto (fun z  => C₁ * (‖z‖ ^ ξ / ‖z‖ ^ κ) +
      C₂ * (‖z‖ ^ ((1 - ξ) * (4 - γ * α₁)) / ‖z‖ ^ κ)) l _ by
      grind)
  filter_upwards [ by
      filter_upwards [hn.eventually (gt_mem_nhds zero_lt_one),
        (hpow (1 - ξ) (sub_pos.mpr hξ₁)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        (hpow ξ hξ).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        self_mem_nhdsWithin] with z hz hcut hsmall hz0
      have hpz  := norm_pos_iff.mpr hz0
      have hr : 0 < ‖z‖ ^ (1 - ξ) := Real.rpow_pos_of_pos hpz _
      have he : ‖z‖ = ‖z‖ ^ (1 - ξ) * ‖z‖ ^ ξ := by
        simp [← Real.rpow_add hpz]
      have h₁ := hmove z ξ hr (by linarith) hz.le (by nlinarith)
      have h₂ := hdel _ hr hcut.le
      rw [show ‖z‖ / ‖z‖ ^ (1 - ξ) = ‖z‖ ^ ξ by grind] at h₁
      rw [← Real.rpow_mul hpz.le] at h₂
      exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂) ] with z hz
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
  exact (div_le_div_of_nonneg_right hz (Real.rpow_nonneg (norm_nonneg z) _)).trans_eq (by ring)

include hc hNm hfin in
/-- The original source outer/restart polar increment equals the copied exterior/path
increment, with an independent translated inner lateral copy. The full path law preserves
both terminal likelihood and future Brownian increments. -/
theorem dual_source_copied_polar_increment_eq (hcont : ∀ᵐ ω ∂P, Continuous  fun p : ℂ × ℝ => Xc ω p.1 p.2 ) (hZ : IsLateralGMCOf P γ Z) (T : ℝ≥0) (hlaw : P.map (fun ω => (originRadialPath Xc ω,dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ)) =
      (P.prod P).map  fun ω  => (originRadialPath Xc ω.1,
        ∫⁻ x in reflected_outerRegion (‖z‖^(1-ξ)),
          ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
            ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc ω.1) x) ∂N ω.2) ) :
    let A := originRadialPath Xc
    let O := fun ω => dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ
    let O' := fun ω  => ∫⁻ x in reflected_outerRegion (‖z‖^(1-ξ)),
      ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
        ENNReal.ofReal (reflected_global_reinsertionWeight γ (A ω.1) x) ∂N ω.2
    let V := fun a ω => ∫⁻ t,
       if 0 < t then ENNReal.ofReal (Real.exp (γ*
        (brownianShiftPath T (radialPositiveHalf a) (Real.toNNReal t)-(Q γ-α₁)*t))) else 0 
        ∂(Z ω).map  fun s => s-(T : ℝ) 
     ∫ ω , ((O ω.1).toReal+dual_radial_scale γ (Q γ-α₁) h Xc z ω.1*
      (V (A ω.1) ω.2).toReal)^(-p)-(O ω.1).toReal^(-p) ∂P.prod P  =
    ∫ ω ,
      ((O' ω.1).toReal+dualPathRadialScale γ (Q γ-α₁) h z (A ω.1.1)*
        (V (A ω.1.1) ω.2).toReal)^(-p)-(O' ω.1).toReal^(-p) ∂(P.prod P).prod P := by
  let _  := hX.1
  let A := originRadialPath Xc
  let U := reflected_outerRegion (‖z‖^(1-ξ))
  have hA := originRadialPath_aemeasurable    hc hcont
  apply Eq.trans ?_ (dual_path_outer_polar_integral_transport (P := P) (S := P) (A := A) (O := fun ω => dualOuterMass ..) (Z :=  fun ω => (Z ω).map fun s : ℝ => s-(T : ℝ) ) γ hA hA.comp_fst h ((dual_outerMass_measure_measurable ..).comp_aemeasurable
        (equatorGFF_GMC_aemeasurable (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ₂ hM)) ((reflected_chart_parameter_mass_measurable (U := U) (N := N) ((isOpen_lt continuous_const continuous_norm).inter (by simp)) hNm (by
                                                       intro ω K hK hKU
                                                       apply hfin ω K hK
                                                       intro x hx hx0
                                                       exact (hKU hx).2 (by grind)) (((dual_kernel_measurable ..).comp measurable_snd).ennreal_ofReal.mul
                                                       (reflected_global_reinsertionWeight_measurable γ).ennreal_ofReal)).comp_aemeasurable (hA.comp_fst.prodMk measurable_snd.aemeasurable)) z ((Measure.measurable_map _ (measurable_id.sub_const _)).comp_aemeasurable hZ.2.2.2.1) (by
              filter_upwards [hZ.2.2.2.2.1] with ω hω a b
              rw [Measure.map_apply (by fun_prop)
                measurableSet_Icc, show (fun s : ℝ => s-(T : ℝ)) ⁻¹' Icc a b = Icc (a+T) (b+T) by simp]
              grind) hlaw T p)
  apply integral_congr_ae
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (dual_source_radial_scale_eq_path_ae   γ (Q γ-α₁) h z hcont)] with ω hω
  grind

include hα₂ hα₃ hξ hc hreflect hh hs hshifted hslack hξ1 hData

/-- The actual independent Pareto maximum, full reflection mass, retained source mass and
radial restart scale give the required leading coefficient for each fixed radial buffer. -/
theorem dual_source_williams_cut_increment_tendsto (hα₁ : α₁ < Q γ) :
    let ν := Q γ-α₁
    let a := 2*ν/γ
    let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
    let D := fun z  => ∫ v ,
       ((dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
        dual_radial_scale γ ν h Xc z v.1*(Real.exp (γ*v.2.1)*(twoSidedReflectionCutMass γ v.2.1 B Z v.2.2).toReal))^(-p)-
        (dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal ^(-p) 
        ∂P.prod ((brownianMaximumReferenceLaw ν).prod P)
    Tendsto (fun z => D z/‖z‖^( 4/γ *ν)) (𝓝[≠] 0)
      (𝓝 ( a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p *
        (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-2/γ) α₂ α₃ ^(-(p+a)) ∂P).toReal*
        (∫⁻ ω, twoSidedReflectionMass γ B Z ω ^a ∂P).toReal)) := by
  let ν := Q γ-α₁
  let a := 2*ν/γ
  let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
  let κ := (4/γ)*ν
  let R := (brownianMaximumReferenceLaw ν).prod P
  let A := fun z ω => (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
  let b := dual_radial_scale γ ν h Xc
  let E := fun (J : ℝ × Ω → ℝ) (z : ℂ) => ∫ v ,
    ((A z v.1+b z v.1*(Real.exp (γ*v.2.1)*J v.2))^(-p)-(A z v.1)^(-p)) ∂P.prod R
  let D := E fun q => (twoSidedReflectionCutMass γ q.1 B Z q.2).toReal
  let Dfull := E fun q => (twoSidedReflectionMass γ B Z q.2).toReal
  let Dc := fun c => E fun q => (twoSidedReflectionCutMass γ c B Z q.2).toReal
  let C := (a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p)*
    (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-2/γ) α₂ α₃ ^(-(p+a)) ∂P).toReal
  let L := C*(∫⁻ ω, twoSidedReflectionMass γ B Z ω^a ∂P).toReal
  let Cc := fun c => C*(∫⁻ ω, twoSidedReflectionCutMass γ c B Z ω^a ∂P).toReal
  let F := fun z : ℂ => ∫ ω, b z ω*(A z ω)^(-p-1) ∂P
  let J₁ := ∫ ω, (twoSidedReflectionMass γ B Z ω).toReal ∂P
  let Err := fun c z => p*Real.exp (γ*c)*F z*J₁
  have hp : 0 < p := div_pos (by linarith) hγ
  have ha : 0 < a := div_pos (by positivity) hγ
  have ha1 : a < 1 := by
    bound
  have h4 : 1 < 4/γ^2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hγ)]
    nlinarith only [hγ, hγ₂]
  have hfull : Tendsto (fun z => Dfull z/_^κ) _ (𝓝 L) :=
    dual_source_full_maximum_increment_tendsto (P := P) (X := X) (M := M) (Xc := Xc) (ξ := ξ) (B := B) (Z := Z) hX γ hγ α₁ hM hγ₂ α₂ hc α₃ hα₁ hreflect hα₂ h hα₃ hh hs hshifted hslack hξ hξ1 hData
  have hcut c : Tendsto (fun z => Dc c z/_^κ) _ (𝓝 (Cc c)) :=
    dual_source_cut_maximum_increment_tendsto (P := P) (X := X) (γ := γ) (M := M) (Xc := Xc) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) (ξ := ξ) (h := h) (B := B) (Z := Z) hγ hc hγ₂ hX hM c hreflect hα₁ hα₂ hh hα₃ hs hξ hshifted hslack hξ1 hData
  have hCoeff : Tendsto Cc atTop (𝓝 L) :=
    (show Tendsto (fun c : ℝ => (∫⁻ ω, twoSidedReflectionCutMass γ c B Z ω^a ∂P).toReal) atTop (𝓝 (∫⁻ ω, twoSidedReflectionMass γ B Z ω^a ∂P).toReal) by
      have hq := (ha1.trans h4)
      obtain ⟨C, _, hb⟩ := dual_reflection_cut_moment_gap (P := P) (α := α₁) (q := a) (B := B) (Z := Z) γ hγ hγ₂ hα₁ hData ha hq
      have hscale : Tendsto (fun c : ℝ => γ*c) atTop atTop :=
        (tendsto_const_mul_atTop_of_pos hγ).mpr tendsto_id
      have he : Tendsto (fun c : ℝ => C*Real.exp (-γ*c)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale).const_mul C
      have hgap : Tendsto (fun c : ℝ =>
          (∫⁻ ω, twoSidedReflectionMass γ B Z ω^a ∂P).toReal-
            (∫⁻ ω, twoSidedReflectionCutMass γ c B Z ω^a ∂P).toReal) atTop (𝓝 0) := by
        apply squeeze_zero' ?_ ?_ he
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with c hc
          grind
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with c hc
          grind
      have ht := (tendsto_const_nhds (x :=
        (∫⁻ ω, twoSidedReflectionMass γ B Z ω^a ∂P).toReal)).sub hgap
      grind).const_mul C
  have hn : Tendsto (fun z : ℂ => ‖z‖) (𝓝[≠] (0 : ℂ)) (𝓝 ‖(0 : ℂ)‖) :=
    (continuous_norm.tendsto _).mono_left nhdsWithin_le_nhds
  have hF : Tendsto (fun z => F z/‖z‖^κ) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have ht := dual_radial_first_order_littleO (P := P) (X := X) (M := M) (Xc := Xc) (ξ := ξ) (κ := κ) γ hX hγ hγ₂ α₁ hM α₂ h α₃ hh (p+1) hξ (by positivity) hc hξ1 hslack
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin, hn.eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))]
      with z hz0 hz
    have he := (dual_radial_scale_real_expectation (P := P) (X := X) (γ := γ) (M := M) (Xc := Xc) (h := h) (ξ := ξ) (z := z) ν hX hγ hγ₂ hM hc 1 α₁ α₂ α₃ (p+1) hh hξ hξ1 (by positivity) hz0 hz.le).2
    grind [Real.rpow_one, dual_radial_scale_eq_restart]
  have hErr c : Tendsto (fun z => Err c z/‖z‖^κ) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have ht := hF.const_mul (p*Real.exp (γ*c)*J₁)
    grind
  change Tendsto (fun z => D z/_^κ) _ (𝓝 L)
  apply dual_cut_squeeze_tendsto (C := Cc) (L := L) hfull (fun c => by simpa using (hcut c).add (hErr c)) hCoeff
  intro c
  filter_upwards [self_mem_nhdsWithin, hn.eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))]
    with z hz0 hz
  have hb := dual_source_williams_expectation_sandwich (P := P) (X := X) (γ := γ) (M := M) (Xc := Xc) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) (ξ := ξ) (h := h) (p := p) (B := B) (Z := Z) (z := z) hγ hc hγ₂ hX c hM hp hα₁ hα₂ hh hα₃ hξ hξ1 hData hz0 (by intro he; simp [he] at hz) hz.le
  have hden : 0 ≤ ‖z‖^κ := Real.rpow_nonneg (norm_nonneg z) _
  refine ⟨div_le_div_of_nonneg_right hb.1 hden, ?_⟩
  have hu := div_le_div_of_nonneg_right hb.2 hden
  grind

include hiZ

/-- The actual independent Pareto maximum, full reflection mass, retained source mass and
radial restart scale give the required leading coefficient for each fixed radial buffer. -/
theorem dual_source_restarted_polar_increment_tendsto (hm : Measurable  fun p : Ω ×  ℂ × ℝ  => Xc p.1 p.2.1 p.2.2 ) (hcont : ∀ᵐ ω ∂P, Continuous  fun p : ℂ × ℝ => Xc ω p.1 p.2 ) (hα₁ : α₁ < Q γ) :
    let ν := Q γ-α₁
    let a := 2*ν/γ
    let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
    let T := fun z  => Real.toNNReal (-Real.log ‖z‖+h)
    let D := fun z  => ∫ v ,
       ((dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
        dual_radial_scale γ ν h Xc z v.1*(∫⁻ t,
           if 0 < t then ENNReal.ofReal (Real.exp (γ*
            (brownianShiftPath (T z) (radialPositiveHalf (originRadialPath Xc v.1)) (Real.toNNReal t)-ν*t))) else 0 
              ∂(Z v.2).map  fun s => s-(T z : ℝ) ).toReal)^(-p)-
        (dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal^(-p)  ∂P.prod P
    Tendsto (fun z => D z/‖z‖^( 4/γ *ν)) (𝓝[≠] 0)
      (𝓝 ( a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p *
        (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-2/γ) α₂ α₃ ^(-(p+a)) ∂P).toReal*
        (∫⁻ ω, twoSidedReflectionMass γ B Z ω ^a ∂P).toReal)) := by
  let _  := hX.1
  let ν := Q γ-α₁
  let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
  have hA := originRadialPath_aemeasurable    hc hcont
  let _ := isProbabilityMeasure_brownianMaximumReferenceLaw (sub_pos.mpr hα₁)
  apply (dual_source_williams_cut_increment_tendsto       (Z := Z) γ hc α₁ hγ hγ₂ α₂ hX α₃ hM hreflect h hα₂ hh hs hα₃ hξ hshifted hslack hξ1 hData hα₁).congr'
  filter_upwards [self_mem_nhdsWithin, ((continuous_norm.tendsto _).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))]
    with z hz0 hz
  have hn0 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  let T := Real.toNNReal (-Real.log ‖z‖+h)
  have hT : (T : ℝ) = _ := Real.coe_toNNReal _ (by
      grind [Real.log_nonpos])
  have hstrict : ‖z‖ < ‖z‖^(1-ξ) := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hn0 hz
      (by linarith : 1-ξ < 1)
  let D := fun ω => brownianShiftPath T (radialPositiveHalf (originRadialPath Xc ω))
  let Y := fun ω => (dual_radial_scale γ ν h Xc z ω,
    (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal)
  let J := fun q : ℝ × Ω => ENNReal.ofReal (Real.exp (γ*q.1))*twoSidedReflectionCutMass γ q.1 B Z q.2
  let G : (ℝ × ℝ) × ℝ≥0∞ → ℝ := fun v => (v.1.2+v.1.1*v.2.toReal)^(-p)-v.1.2^(-p)
  have he := dual_copied_joint_law_integral   (Y := Y) (J := J) (((((hc.2.1 0 _).aemeasurable.const_mul γ).sub aemeasurable_const).sub aemeasurable_const |>.exp).prodMk
                       ((dual_outerMass_measure_measurable γ α₁ z α₂ α₃ ξ).comp_aemeasurable
                        (equatorGFF_GMC_aemeasurable (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ₂ hM)).ennreal_toReal ) (dual_translated_polar_mass_aemeasurable (P := P) (D := D) (Z := Z) γ ν T ((continuous_brownianShiftPath.measurable.comp
                                                                                                        (measurable_const.prodMk continuous_radialPositiveHalf.measurable)).comp_aemeasurable hA) hData.2.1 (hiZ.comp₀ hA hData.2.1.2.2.2.1
                                                                                        (continuous_brownianShiftPath.measurable.comp
                                                                                          (measurable_const.prodMk continuous_radialPositiveHalf.measurable)).aemeasurable measurable_id.aemeasurable)) ((measurable_fst.aemeasurable.const_mul γ).exp.ennreal_ofReal.mul
                                                                 (actual_cut_mass_joint_aemeasurable (P := P) (B := B) (Z := Z) γ (aemeasurable_of_twoSidedConditioned hData.1) hData.2.1.2.2.2.1 hData.2.1.2.2.2.2.1)) (dual_source_restart_outer_williams_law (P := P) (X := X) (Xc := Xc) (γ := γ) (M := M) (h := h) (ξ := ξ) (T := T) (Z := Z) (B := B) (Z₀ := Z) α₁ hγ α₂ hγ₂ α₃ hX z hα₁ hM hstrict hc hm hcont hz0 hT (by
                                                                                                                                   apply le_trans ?_ hstrict.le
                                                                                                                                   rw [hT]
                                                                                                                                   have he : -(-Real.log ‖z‖+h) ≤ Real.log ‖z‖ := by linarith
                                                                                                                                   simpa only [Real.exp_log hn0] using Real.exp_le_exp.mpr he) hData.2.1 hiZ hData) G (by fun_prop)
  simp only [G, Y, J, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at he
  grind

include hNm hfin in
/-- Exact copied-carrier transport of the proved source polar increment limit. -/
theorem dual_source_copied_polar_increment_tendsto (hm : Measurable  fun p : Ω ×  ℂ × ℝ  => Xc p.1 p.2.1 p.2.2 ) (hcont : ∀ᵐ ω ∂P, Continuous  fun p : ℂ × ℝ => Xc ω p.1 p.2 ) (hlaw : ∀ β₁ β₂ β₃ ξ' , ∀ z , ‖z‖ < ‖z‖^(1-ξ') →
      P.map (fun ω => (originRadialPath Xc ω,dualOuterMass γ β₁ β₂ β₃ (M ω) z ξ')) =
        (P.prod P).map  fun ω  => (originRadialPath Xc ω.1,
          ∫⁻ x in reflected_outerRegion (‖z‖^(1-ξ')),
            ENNReal.ofReal (dualFusionKernel γ β₁ β₂ β₃ z x)*
              ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc ω.1) x) ∂N ω.2) ) (hα₁ : α₁ < Q γ) :
    let ν := Q γ-α₁
    let a := 2*ν/γ
    let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
    let T := fun z  => Real.toNNReal (-Real.log ‖z‖+h)
    let A := originRadialPath Xc
    let O := fun z v => ∫⁻ x in reflected_outerRegion (‖z‖^(1-ξ)),
      ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
        ENNReal.ofReal (reflected_global_reinsertionWeight γ (A v.1) x) ∂N v.2
    let D := fun z  => ∫ v ,
       ((O z v.1).toReal+dualPathRadialScale γ ν h z (A v.1.1)*
        (∫⁻ t,  if 0 < t then ENNReal.ofReal (Real.exp (γ*
          (brownianShiftPath (T z) (radialPositiveHalf (A v.1.1)) (Real.toNNReal t)-ν*t))) else 0 
            ∂(Z v.2).map  fun s => s-(T z : ℝ) ).toReal)^(-p)-(O z v.1).toReal^(-p) 
          ∂(P.prod P).prod P
    Tendsto (fun z => D z/‖z‖^( 4/γ *ν)) (𝓝[≠] 0)
      (𝓝 ( a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p *
        (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-2/γ) α₂ α₃ ^(-(p+a)) ∂P).toReal*
        (∫⁻ ω, twoSidedReflectionMass γ B Z ω ^a ∂P).toReal)) := by
  apply (dual_source_restarted_polar_increment_tendsto       (Z := Z) γ hc α₁ hγ hγ₂ α₂ hX α₃ hM hreflect h hα₂ hh hs hα₃ hξ hshifted hslack hξ1 hData hiZ hm hcont hα₁).congr'
  filter_upwards [self_mem_nhdsWithin,
    ((continuous_norm.tendsto _).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))] with z hz0 hz
  have he := dual_source_copied_polar_increment_eq (P := P) (X := X) (Xc := Xc) (M := M) (N := N) (Z := Z) (ξ := ξ) (p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ) γ hc α₁ hγ hγ₂ α₂ hX α₃ hNm hfin hM h z hcont hData.2.1 (Real.toNNReal (-Real.log ‖z‖+h)) (hlaw α₁ α₂ α₃ ξ z (by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt
        (norm_pos_iff.mpr hz0) hz (by linarith : 1-ξ < 1)))
  grind

omit hc hreflect hh hs hshifted hslack hξ1 hData hiZ

/-- Choose the complete reflection family and original source lateral projection before
specializing the parameter; the actual full stochastic fusion limit holds on that witness. -/
theorem dual_source_full_inverse_fusion_witness {η : ℝ} (hη : 0 < η) (hη₂ : η < γ / 2) (hξ₂ : ξ < 1) (hαlo : Q γ - η < α₁) (hαhi : α₁ < Q γ) (hs : 2 * Q γ + 2 / γ < α₁ + α₂ + α₃) (hslack₁ :  4 / γ  * (Q γ - α₁) < ξ) (hslack₂ :  4 / γ  * (Q γ - α₁) <
      (1 - ξ) * (4 - γ * α₁ - 2 * γ * η)) :
    ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z ,
      IsSourceLateralProjection P X γ M Z ∧ IsReflectionData P γ α₁ (B α₁) Z ∧
        let ν := Q γ-α₁
        let a := 2*ν/γ
        let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
        Tendsto (fun z  =>
          ((∫⁻ ω, (∫⁻ x, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω)^(-p) ∂P).toReal-
            (∫⁻ ω, coulombMass γ (M ω) ![-2/γ,α₁,α₂] ![0,0,1] α₃^(-p) ∂P).toReal)/
              ‖z‖^( 4/γ *ν)) (𝓝[≠] 0)
          (𝓝 ( a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p *
            (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-2/γ) α₂ α₃^(-(p+a)) ∂P).toReal*
            (∫⁻ ω, twoSidedReflectionMass γ (B α₁) Z ω^a ∂P).toReal)) := by
  obtain ⟨Xc, B, hc, hm, hcont, hSource, hZ, hB⟩ :=
    reflected_regular_source_reflection_family hX hγ hM hγ₂
  let Z := fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)
  have hData  := hB α₁ hαhi
  obtain ⟨hν, hreflect, hκ, hκ1, houter, hα2, hαup, hβ, hν2, hfirst⟩ :=
    (show 0 < Q γ - α₁ ∧ Q γ - α₁ < γ / 2 ∧ 0 < (4 / γ) * (Q γ - α₁) ∧ (4 / γ) * (Q γ - α₁) < 1 ∧ (4 / γ) * (Q γ - α₁) < (1 - ξ) * (4 - γ * α₁) ∧ 2 < γ * α₁ ∧ γ * α₁ < 2 + γ ^ 2 / 2 ∧ 0 < 4 - γ * α₁ ∧ γ * (Q γ - α₁) < 2 ∧ (4 / γ) * (Q γ - α₁) < 2 - γ ^ 2 / 2 + γ * (Q γ - α₁) by
      have hνb  := (show Q γ - α₁ < η by linarith).trans hη₂
      have hκ : 0 <  4 / γ  * (_ - α₁) :=
        mul_pos (div_pos (by norm_num) hγ) (sub_pos.mpr hαhi)
      have hQ : γ * Q γ = 2 + γ ^ 2 / 2 := by
        unfold Q
        field_simp
      have hγsq : γ ^ 2 < 4 := by nlinarith only [hγ, hγ₂]
      have hνmul : γ * (Q γ - α₁) < γ ^ 2 / 2 := by
        nlinarith
      have hαmul : 2 < γ * α₁ := by
        linarith
      have hαmul₂ : γ * α₁ < 2 + γ ^ 2 / 2 := by
        nlinarith
      have houter :  4 / γ  * (Q γ - α₁) < (1 - ξ) * (4 - γ * α₁) := by
        have hbuffer : 0 < (1 - ξ) * (2 * γ * η) :=
          mul_pos (sub_pos.mpr hξ₂) (mul_pos (mul_pos (by norm_num) hγ) hη)
        linarith
      have hfirst :  4 / γ  * (Q γ - α₁) <
          2 - γ ^ 2 / 2 + γ * (Q γ - α₁) := by
        nlinarith
      grind)
  exact ⟨B, Z, hSource, hData, by
      have hshifted : 2*Q γ-α₁-2/γ < Q γ := (show 2 * Q γ - α₁ - 2 / γ < Q γ ∧ α₂ < Q γ ∧ α₃ < Q γ ∧ 2 * Q γ < (2 * Q γ - α₁ - 2 / γ) + α₂ + α₃ by
          have hd : γ / 2 < 2 / γ := by
            gcongr
          grind).1
      have hslack : (4/γ)*(Q γ-α₁) < 2+γ*(Q γ-α₁)-γ^2/2 := (by linarith)
      have hβ : γ*α₁ < 4 := (sub_pos.mp hβ)
      have hiZ : IndepFun (originRadialPath Xc) Z P := (lateralProjectedGMC_indep hX hc γ hm hcont hγ hγ₂ hM)
      let ν := Q γ-α₁
      let a := 2*ν/γ
      let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
      let κ :=  4/γ *ν
      have hp : 0 < p := div_pos (by linarith) hγ
      let W := fun h : ℝ => dual_full_copied_path_law_carrier (h := h) hγ hc hγ₂ hX hM hαhi hα₂ hα₃ hξ hξ₂ hm hcont hp hβ houter hslack₁
      let N := fun h => Classical.choose (W h)
      have hN (h : ℝ) := Classical.choose_spec (W h)
      let A := originRadialPath Xc
      let T := fun h (z : ℂ) => Real.toNNReal (-Real.log ‖z‖+h)
      let O := fun h z (v : Ω × Ω) => ∫⁻ x in reflected_outerRegion (‖z‖^(1-ξ)),
        ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
          ENNReal.ofReal (reflected_global_reinsertionWeight γ (A v.1) x) ∂N h v.2
      let D := fun h z => ∫ v ,
        ((O h z v.1).toReal+dualPathRadialScale γ ν h z (A v.1.1)*
          (∫⁻ t,  if 0 < t then ENNReal.ofReal (Real.exp (γ*
            (brownianShiftPath (T h z) (radialPositiveHalf (A v.1.1)) (Real.toNNReal t)-ν*t))) else 0 
              ∂(Z v.2).map fun s => s-(T h z : ℝ)).toReal)^(-p)-(O h z v.1).toReal^(-p)
          ∂(P.prod P).prod P
      let full := fun z  => (∫⁻ ω, (∫⁻ x,
        ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω)^(-p) ∂P).toReal
      let outer := fun z  => (∫⁻ ω, dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ^(-p) ∂P).toReal
      let zero := (∫⁻ ω, coulombMass γ (M ω) ![-2/γ,α₁,α₂] ![0,0,1] α₃^(-p) ∂P).toReal
      let copied := fun h z => (dualCopiedSeparatedInverseMoment P Xc (N h) γ α₁ α₂ α₃ p z
        (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ))).toReal
      let f := fun z  => (full z-zero)/‖z‖^κ
      let g := fun h z => D h z/‖z‖^κ
      let d := fun h z => |(full z-copied h z)/‖z‖^κ|+|(outer z-zero)/‖z‖^κ|
      have hg (h : ℝ) (hh : 0 < h)  :=
        dual_source_copied_polar_increment_tendsto γ hc α₁ hγ hγ₂ α₂ hX α₃ (hN h).1 (hN h).2.2.1 hM hreflect h hα₂ hh.le hs hα₃ hξ hshifted hslack hξ₂ hData hiZ hm hcont (hN h).2.2.2.2.1 hαhi
      have htOuter : Tendsto (fun z : ℂ => (outer z-zero)/_) (𝓝[≠] _) _ :=
        dual_outer_inverse_moment_littleO γ α₁ hγ hγ₂ α₂ hX α₃ hM hp (by linarith) hα₂ hα₃ hξ hβ hξ₂ hslack₁ houter
      have hd h (_hh : 0 < h) : Tendsto (d h) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
        simpa only [abs_zero, zero_add] using ((hN h).2.2.2.2.2.abs).add htOuter.abs
      have he h (_hh : 0 < h) : Tendsto (fun z : ℂ => max |(1-Real.exp (-h))^(2 : ℝ)*(1-Real.exp (-h)*‖z‖)⁻¹^(-|γ*α₂|)-1| |(1+Real.exp (-h))^(2 : ℝ)*(1-Real.exp (-h)*‖z‖)⁻¹^|γ*α₂|-1|) (𝓝[≠] (0 : ℂ)) (𝓝 (max |(1-Real.exp (-h))^(2 : ℝ)-1| |(1+Real.exp (-h))^(2 : ℝ)-1|)) := by exact (((dual_inner_kernel_factor_spatial_tendsto h (-Real.exp (-h)) (-|γ*α₂|)).sub  tendsto_const_nhds ).abs).max  ((dual_inner_kernel_factor_spatial_tendsto h (Real.exp (-h)) |γ*α₂|).sub  tendsto_const_nhds ).abs
      apply dual_buffer_relative_squeeze_tendsto hg hd he (by
          simpa only [neg_one_mul, one_mul, sub_eq_add_neg, add_neg_cancel, abs_zero, max_self] using
            (((dual_inner_kernel_factor_buffer_tendsto (-1)).sub (tendsto_const_nhds (x := (1 : ℝ)))).abs).max  ((dual_inner_kernel_factor_buffer_tendsto 1).sub (tendsto_const_nhds (x := (1 : ℝ)))).abs)
      intro h hh
      filter_upwards [self_mem_nhdsWithin, (show Tendsto (fun z  => ‖z‖) _ _ by simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
        with z hz0 hz
      have hzpos  := norm_pos_iff.mpr hz0
      have hstrict : ‖z‖ < ‖z‖^(1-ξ) := by
        simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hzpos hz
          (by linarith only [hξ] : 1-ξ < 1)
      have htime : 0 ≤ -Real.log ‖z‖+h := by
        grind [Real.log_nonpos]
      have hT  := Real.coe_toNNReal _ htime
      have hηEq : Real.exp (- T h z ) = Real.exp (-h)*‖z‖ := by
        rw [hT, show -(-Real.log _+h) = -h+Real.log _ by ring, Real.exp_add, Real.exp_log hzpos]
      have hR  := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
      have hb := dual_source_copied_kernel_inverse_bound hc hm α₁ hM α₂ p α₃ (hN h).2.2.1 hData.2.1 hp hαhi hstrict hT (by
          rw [hηEq]
          exact (mul_le_of_le_one_left hzpos.le hR.le).trans hstrict.le) hiZ (by
          rw [hηEq]
          exact (mul_lt_mul_of_pos_left hz (Real.exp_pos _)).trans_le (by simpa using hR.le)) hData ((hN h).2.2.2.2.1 α₁ α₂ α₃ ξ z hstrict) hX hcont hγ hγ₂ (hN h).1 (hN h).2.2.2.1 ((Eventually.of_forall fun x => rfl) : Z =ᵐ[P] (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω))) hh hα₂ hα₃ hξ hξ₂ hz0 (by grind [norm_one]) hz.le
      dsimp only at hb
      rw [hηEq] at hb
      have hκpos : 0 < ‖z‖^κ := Real.rpow_pos_of_pos hzpos _
      rw [show f z-g h z = (full z-copied h z)/‖z‖^κ+
          (outer z-zero)/‖z‖^κ+(copied h z-outer z-D h z)/‖z‖^κ by ring]
      exact (abs_add_le _ _).trans (add_le_add
        (abs_add_le _ _) (by
          rw [abs_div, abs_of_pos hκpos]
          apply (div_le_div_of_nonneg_right hb hκpos.le).trans_eq
          ring))⟩

end DOZZ.Proofs
