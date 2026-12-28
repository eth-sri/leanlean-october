module

public import DOZZ.FourPoint.Reflected.OrderedCutSqueeze
public import DOZZ.GMC.Construction.RootedMeasureKernel
public import DOZZ.GMC.Moments.WeightedCutoffSubunit
import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.GMC.Construction.GMCMeasurableVersion
public import DOZZ.GMC.Construction.RootedIdentity
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Hypergeom.Planar.DerivativeIntegrable
public import DOZZ.FourPoint.TwoRootedDomination
public import DOZZ.Statements.FourPoint.DualCrossingL

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] (e : ℝ) {P : Measure Ω} {X : Ω → Distr}
  (hX : IsEquatorGFF P X) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (he : -1 < e) {M : Ω → Measure ℂ}
  (hM : IsGMCOf P X γ M) {f : ℂ → ℝ} (hf : Measurable f) {G : Measure ℂ → ℝ≥0∞}
  (hG : Measurable G)

include hX hγ hγ2 hM hf hG

/-- Finite absolute rooted integrals allow the nonnegative identity to be read as a real identity.
Both sides are integrable; no first moment of the Coulomb mass is required. -/
theorem fusion_rooted_nonnegative_integral (hf0 : ∀ u, 0 ≤ f u) (hb :  ∫⁻ u, ENNReal.ofReal (f u) *
       ∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P  ∂gmcReferenceMeasure  < ⊤) :
    Integrable (fun ω => (G (M ω)).toReal *  ∫ u, f u ∂M ω ) P ∧
    Integrable (fun u => f u * (∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P).toReal)
      gmcReferenceMeasure ∧
     ∫ ω, (G (M ω)).toReal *  ∫ u, f u ∂M ω  ∂P  =
      ∫ u, f u * (∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P).toReal
        ∂gmcReferenceMeasure := by
  let L ω := (∫⁻ u, ENNReal.ofReal (f u) ∂M ω) * G (M ω)
  let R u := ENNReal.ofReal (f u) *
 ∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P 
  have hL : AEMeasurable L P := by
    have hM' := equatorGFF_GMC_aemeasurable     hX hγ hγ2 hM
    fun_prop
  have hR  := (ENNReal.measurable_ofReal.comp hf).mul
    (show Measurable  fun u => ∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P  by
      let _  := hX.1
      obtain ⟨N, hN, hf, he⟩ := equatorGFF_GMC_measurable_version     hX hγ hγ2 hM
      have hmeas : Measurable  fun u => ∫⁻ ω, G (gmcRootedMeasure ..) ∂P  :=
        (hG.comp (measurable_gmcRootedMeasure_family (M := N) γ hN hf)).lintegral_prod_right'
      rw [show (fun u => ∫⁻ ω, G _ ∂P) =
           fun u => ∫⁻ ω, G (gmcRootedMeasure γ u (N ω)) ∂P  by
          funext u
          exact lintegral_congr_ae (he.mono fun ω h => by grind)]
      assumption)
  have hid  := (Eq.trans (by
                                                             apply lintegral_congr
                                                             intro ω
                                                             exact (lintegral_mul_const _ (ENNReal.measurable_ofReal.comp hf)).symm) (equatorGFF_rooted_GMC_identity (P := P) (X := X) (M := M) (H := fun u _ μ => ENNReal.ofReal _ * G μ) hX γ hγ hγ2 hM (by fun_prop))).trans (by
                                                                  apply lintegral_congr
                                                                  intro u
                                                                  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
  have hLb  := hid ▸ hb
  have heL ω : (L ω).toReal = (G (M ω)).toReal *  ∫ u, f u ∂M ω  := by
    rw [ENNReal.toReal_mul, mul_comm,
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hf.aestronglyMeasurable]
  have heR u : (R u).toReal = f u *
      (∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P).toReal := by
    dsimp only [R]
    simp_all
  exact ⟨(integrable_toReal_of_lintegral_ne_top hL hLb.ne).congr (ae_of_all _ heL), (integrable_toReal_of_lintegral_ne_top hR.aemeasurable hb.ne).congr (ae_of_all _ heR), (integral_congr_ae (ae_of_all _ fun ω => (heL ω).symm)).trans (((integral_toReal hL (ae_lt_top' hL hLb.ne)).trans (congrArg ENNReal.toReal hid)).trans ((integral_toReal hR.aemeasurable (ae_lt_top hR hb.ne)).symm.trans (integral_congr_ae (ae_of_all _ heR))))⟩

/-- The signed rooted formula follows by separately integrating the positive and negative parts.
The sole analytic condition is the finite absolute rooted integral. -/
theorem fusion_rooted_real_integral (hfi : ∀ᵐ ω ∂P, Integrable f (M ω)) (hb :  ∫⁻ u, ENNReal.ofReal |f u| *
       ∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P  ∂gmcReferenceMeasure  < ⊤) :
    Integrable (fun ω => (G (M ω)).toReal *  ∫ u, f u ∂M ω ) P ∧
    Integrable (fun u => f u * (∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P).toReal)
      gmcReferenceMeasure ∧
     ∫ ω, (G (M ω)).toReal *  ∫ u, f u ∂M ω  ∂P  =
      ∫ u, f u * (∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P).toReal
        ∂gmcReferenceMeasure := by
  let fp u := max (f u) 0
  let fn u := max (-f u) 0
  obtain ⟨hLp, hRp, hep⟩ := fusion_rooted_nonnegative_integral      (G := G) hX hγ hγ2 hM (hf.max measurable_const) hG (fun _ => le_max_right ..) (by
      apply lt_of_le_of_lt (lintegral_mono ?_) hb
      intro u
      bound)
  obtain ⟨hLn, hRn, hen⟩ := fusion_rooted_nonnegative_integral (P := P) (X := X) (γ := γ) (M := M) (f := fn)  hX hγ hγ2 hM (hf.neg.max measurable_const) hG (fun _ => le_max_right _ _) (by
      apply lt_of_le_of_lt (lintegral_mono ?_) hb
      intro u
      grind [mul_le_mul', ENNReal.ofReal_le_ofReal])
  have heL : (fun ω => (G (M ω)).toReal * (∫ u, fp u ∂M ω) -
      (G (M ω)).toReal * (∫ u, fn u ∂M ω)) =ᵐ[P]
      (fun ω => (G (M ω)).toReal * (∫ u, f u ∂M ω)) := by
    filter_upwards [hfi] with ω hω
    rw [← mul_sub, ← integral_sub hω.pos_part hω.neg_part]
    simp
  have heR : (fun u => fp u * (∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P).toReal -
      fn u * (∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P).toReal) =
      (fun u => f u * (∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P).toReal) := by
    grind
  refine ⟨(hLp.sub hLn).congr heL, heR ▸ hRp.sub hRn, ?_⟩
  calc
    _ = _ := (integral_congr_ae heL.symm).trans (integral_sub hLp hLn)
    _ = (∫ u, fp u * (∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P).toReal
        ∂gmcReferenceMeasure) -
      (∫ u, fn u * (∫⁻ ω, G (gmcRootedMeasure γ u (M ω)) ∂P).toReal
        ∂gmcReferenceMeasure) := by grind
    _ = _ := by grind [integral_sub]

omit hX hγ hγ2 hM hf hG

/-- Two rooted singularities with the degenerate numerator are bounded by the two fused
singularities whenever the numerator is controlled by the larger distance. -/
theorem fusion_mixed_power_bound {a b c L : ℝ} (k β : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hL : 0 < L) (hk : 0 ≤ k) (hβ : k ≤ β) (hcb : c ≤ L * max a b) :
    c ^ k / (a ^ β * b ^ (2 * k)) ≤
      L ^ k * (a ^ (-(β + k)) + b ^ (-(β + k))) := by
  have hak : 0 < a ^ k := Real.rpow_pos_of_pos ha _
  have hbk : 0 < b ^ k := Real.rpow_pos_of_pos hb _
  have haβ : 0 < a ^ β := Real.rpow_pos_of_pos ha _
  have hbβ : 0 < b ^ β := Real.rpow_pos_of_pos hb _
  have hLk : 0 ≤ L ^ k := Real.rpow_nonneg hL.le _
  rcases le_total a b with hab | hba
  · have hc' : c ^ k ≤ L ^ k * b ^ k := by
      rw [← Real.mul_rpow hL.le hb.le]
      apply Real.rpow_le_rpow <;> grind
    have hb2 : b ^ (2 * k) = b ^ k * b ^ k := by
      rw [show 2 * k = k + k by ring, Real.rpow_add hb]
    have hbk'  := Real.rpow_le_rpow ha.le hab hk
    have hs : b ^ k / (a ^ β * b ^ (2 * k)) ≤ a ^ (-(β + k)) := by
      rw [hb2, Real.rpow_neg ha.le, Real.rpow_add ha]
      apply (div_le_iff₀ (by positivity)).mpr
      rw [inv_mul_eq_div]
      apply (le_div_iff₀ (by positivity)).mpr
      simp_all [mul_left_comm]
    exact ((div_le_div_of_nonneg_right hc' (by positivity)).trans_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hs hLk).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hLk))
  · have hc' : c ^ k ≤ L ^ k * a ^ k := by
      rw [← Real.mul_rpow hL.le ha.le]
      apply Real.rpow_le_rpow <;> grind
    have haβ' : a ^ β = a ^ k * a ^ (β - k) := by
      simp [← Real.rpow_add ha]
    have hbβ' : b ^ (β + k) = b ^ (β - k) * b ^ (2 * k) := by
      rw [← Real.rpow_add hb]
      ring_nf
    have hpow  :=
      Real.rpow_le_rpow hb.le hba (sub_nonneg.mpr hβ)
    have hs : a ^ k / (a ^ β * b ^ (2 * k)) ≤ b ^ (-(β + k)) := by
      rw [Real.rpow_neg hb.le, hbβ']
      apply (div_le_iff₀ (by positivity)).mpr
      rw [inv_mul_eq_div]
      apply (le_div_iff₀ (by positivity)).mpr
      grind [mul_assoc, mul_le_mul_of_nonneg_left, mul_le_mul_of_nonneg_right, Real.rpow_nonneg]
    exact ((div_le_div_of_nonneg_right hc' (by positivity)).trans_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hs hLk).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hLk))

include he

/-- The corrected time power is integrable whenever its exponent is greater than -1. -/
theorem time_rpow_integral :
    IntegrableOn (fun t : ℝ => t ^ e) (Icc 0 1) volume ∧
       ∫ t in Icc 0 1, t ^ e  = 1 / (e + 1) := by
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp
    (intervalIntegral.intervalIntegrable_rpow' he), ?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity)]
  simpa only [Real.one_rpow, Real.zero_rpow (by grind : e + 1 ≠ 0), sub_zero]
    using integral_rpow (a := 0) (b := 1) (Or.inl he)

/-- The time integration requires neither continuity nor a value for the integrand at t=0. -/
theorem time_integral_bound (F : ℂ → ℂ) {C r : ℝ} (_hC : 0 ≤ C) (_hr : 0 < r) (hF : ∀ w , w ≠ 0 → ‖w‖ ≤ r → ‖F w‖ ≤ C * ‖w‖ ^ e) {z : ℂ} (hz : z ≠ 0) (hzr : ‖z‖ ≤ r) :
    ‖∫ t in Icc 0 1, (1 - t : ℝ) * F (t * z)‖ ≤
      C * ‖z‖ ^ e / (e + 1) := by
  obtain ⟨hint, hval⟩ := time_rpow_integral e he
  have hae : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    rw [ae_iff]
    simp
  have hdom : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      ‖(1 - t : ℝ) * F ((t : ℂ) * z)‖ ≤  C * ‖z‖ ^ e  * t ^ e := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hae] with t ht ht0
    have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have htz : ‖(t : ℂ) * z‖ = t * ‖z‖ := by
      simp_all
    have hfn := hF _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0) hz) (by
        rw [htz]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hzr)
    rw [htz, Real.mul_rpow ht.1 (norm_nonneg _)] at hfn
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans (by linarith)
  have h := norm_integral_le_of_norm_le (hint.const_mul _) hdom
  grind [integral_const_mul]

omit he

/-- A uniform strict power bound implies the literal punctured-origin little-o convention. -/
theorem power_bound_littleO {f : ℂ → ℂ} {κ : ℝ} (η C r : ℝ) (hη : 0 < η) (hr : 0 < r) (hf : ∀ z , z ≠ 0 → ‖z‖ ≤ r → ‖f z‖ ≤ C * ‖z‖ ^ (κ + η)) :
    IsComplexLittleOAtZero κ f := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      simpa only [Function.comp_apply, Real.zero_rpow hη.ne', mul_zero] using (((Real.continuous_rpow_const hη.le).continuousAt.tendsto.comp
                                                                       tendsto_norm_zero).const_mul C).mono_left nhdsWithin_le_nhds)
  · exact Eventually.of_forall fun z => div_nonneg (norm_nonneg _) (by positivity)
  · filter_upwards [(show ∀ᶠ z  in nhds _, ‖z‖ < r by
        have hball : ∀ᶠ z  in nhds (0 : ℂ), z ∈ Metric.ball 0 r :=
          Metric.ball_mem_nhds _ hr
        simp_all).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hzr hz
    have hnz  := norm_pos_iff.mpr hz
    have h := div_le_div_of_nonneg_right (hf z hz hzr.le) (Real.rpow_pos_of_pos hnz κ).le
    rw [Real.rpow_add hnz] at h
    have heq : C * (‖z‖ ^ κ * ‖z‖ ^ η) / ‖z‖ ^ κ = C * ‖z‖ ^ η := by
      field_simp
    linarith

end DOZZ.Proofs
