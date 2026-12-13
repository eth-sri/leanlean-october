/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.Dual.SourceParetoLimit

public section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-! The signed Pareto estimate on the supplied field, chaos and reflection data. -/

/-- All random moment and measurability hypotheses of the Pareto product estimate are proved
from the supplied field/chaos and reflection data. Its two scalar factors are the actual leading
charge-shift moment and first-order freezing moment. -/
theorem dual_source_pareto_cut_increment_error
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (α₁ α₂ α₃ ξ h p c : ℝ) (hα₁ : α₁ < Q γ) (hreflect : Q γ-α₁ < γ/2)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hh : 0 ≤ h) (hp : 0 < p)
    (hξ : 0 < ξ) (hξ1 : ξ < 1)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hData : IsReflectionData P γ α₁ B Z)
    (z : ℂ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz : ‖z‖ ≤ 1) :
    let ν := Q γ-α₁
    let a := 2*ν/γ
    let A := fun ω => (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
    let b := dual_radial_scale γ ν h Xc z
    let S := fun ω => (twoSidedReflectionCutMass γ c B Z ω).toReal
    let E := fun v => ∫ w,
      ((A v.1+b v.1*S v.2*w)^(-p)-A v.1^(-p)) ∂paretoMeasure 1 a
    let L := (∫⁻ ω, ENNReal.ofReal (b ω^a)*
      dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+a)) ∂P).toReal
    let F := (∫⁻ ω, ENNReal.ofReal (b ω)*
      dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+1)) ∂P).toReal
    Integrable E (P.prod P) ∧
      |(∫ v, E v ∂P.prod P)-(a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p)*
        L*(∫⁻ ω, twoSidedReflectionCutMass γ c B Z ω ^a ∂P).toReal| ≤
      (a*p/(1-a))*F*(∫⁻ ω, twoSidedReflectionCutMass γ c B Z ω ∂P).toReal := by
  /- The initial positive unit block makes every actual last-cut reflection mass positive;
its finite full mass supplies the simultaneous upper guard. -/
  have dual_reflection_cut_positive_finite_ae :
      ∀ᵐ ω ∂P, 0 < twoSidedReflectionCutMass γ c B Z ω ∧
        twoSidedReflectionCutMass γ c B Z ω < ⊤ := by
    have hZ := hData.2.1
    have hBm := conditionedPair_aemeasurable P B (Q γ-α₁) hData.1
    have hZm := hZ.2.2.2.1
    have hm := twoSidedReflectionCutMass_aemeasurable P γ c B Z hBm hZm hZ.2.2.2.2.1
    have hi :=
      hData.2.2.comp₀ hBm hZm measurable_fst.aemeasurable measurable_id.aemeasurable
    obtain ⟨C, hC, hb⟩ := initialUnitBlockMass_inverse_moment_le P γ (Q γ-α₁) 1 hγ
      zero_lt_one Z hZm hZ.2.2.2.2.1
    have hblock : (∫⁻ ω, initialUnitBlockMass γ (B ω).1 (Z ω)^(-(1 : ℝ)) ∂P) < ⊤ :=
      (hb (Q γ-α₁) le_rfl (fun ω => (B ω).1) hData.1.1 hi).trans_lt (ENNReal.mul_lt_top hC
        (lateralGMC_unit_inverse_moment_lt_top P γ Z hZ 1 zero_lt_one))
    have hInv : (∫⁻ ω, twoSidedReflectionCutMass γ c B Z ω^(-(1 : ℝ)) ∂P) < ⊤ :=
      lt_of_le_of_lt (lintegral_mono fun ω => by
        rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
        exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow
          (initialUnitBlockMass_le_cutMass γ c B Z ω) (by norm_num))) hblock
    filter_upwards [ae_lt_top' (hm.pow_const _) hInv.ne,
      reflected_reflection_mass_positive_finite_ae P γ α₁ B Z hγ hγ₂ hα₁ hData] with ω hInv hfull
    constructor
    · apply pos_iff_ne_zero.mpr
      intro he
      rw [he, ENNReal.zero_rpow_of_neg (by norm_num : -(1 : ℝ) < 0)] at hInv
      exact lt_irrefl _ hInv
    · exact (twoSidedReflectionCutMass_le_mass γ c B Z ω).trans_lt hfull.2
  let _ : IsProbabilityMeasure P := hX.1
  let ν := Q γ-α₁
  let a := 2*ν/γ
  let A := fun ω => (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
  let b := dual_radial_scale γ ν h Xc z
  let S := fun ω => (twoSidedReflectionCutMass γ c B Z ω).toReal
  have hν : 0 < ν := sub_pos.mpr hα₁
  have ha : 0 < a := div_pos (mul_pos (by norm_num) hν) hγ
  have ha1 : a < 1 := by
    rw [div_lt_one hγ]
    linarith only [hreflect]
  have h4 : 1 < 4/γ^2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hγ)]
    nlinarith only [hγ,hγ₂]
  have hS1 := dual_reflection_cut_real_moment P γ α₁ 1 c B Z hα₁ hData (by norm_num) h4
  have hSa := dual_reflection_cut_real_moment P γ α₁ a c B Z hα₁ hData ha.le (ha1.trans h4)
  have hbm : AEMeasurable b P := by
    exact (((hc.2.1 0 (-Real.log ‖z‖+h)).aemeasurable.const_mul γ).sub aemeasurable_const).sub aemeasurable_const |>.exp
  have hbp (ω : Ω) : 0 < b ω := by
    exact Real.exp_pos _
  obtain ⟨hAp,hF0,hF1⟩ := dual_source_pareto_weights_integrable P X hX γ hγ hγ₂ M hM
    Xc hc ν h p α₁ α₂ α₃ ξ hν hh hp hξ hξ1 hα₁ hα₂ hα₃ z hz0 hz1 hz
  have hhpareto := reflected_pareto_product_increment_error P P p a hp ha ha1 A b S
    hAp (ae_of_all P hbp) ((dual_reflection_cut_positive_finite_ae).mono
      fun ω hω => ENNReal.toReal_pos hω.1.ne' hω.2.ne) hF0 hF1 hSa.1 (by simpa using hS1.1)
    ((dual_outerMass_measure_measurable γ α₁ α₂ α₃ ξ z).comp_aemeasurable
      (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ₂ M hM)).ennreal_toReal hbm (twoSidedReflectionCutMass_aemeasurable P γ c B Z
      (conditionedPair_aemeasurable P B ν hData.1) hData.2.1.2.2.2.1 hData.2.1.2.2.2.2.1).ennreal_toReal
  conv at hhpareto => rhs; lhs; rhs; rhs; lhs; rhs; equals (∫⁻ ω, ENNReal.ofReal (b ω^a)*
    dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+a)) ∂P).toReal =>
    rw [integral_congr_ae (hAp.mono fun ω hω =>
      (reflected_pareto_parameter_weights p a (A ω) (b ω) hω (hbp ω).le).1)]
    simpa only [show -(p+a) = -p-a by ring] using (dual_radial_scale_real_expectation P X hX γ hγ hγ₂ M hM Xc hc
      ν h a α₁ α₂ α₃ ξ _ hh hξ hξ1 (add_pos hp ha).le z hz0 hz).2
  conv at hhpareto => rhs; rhs; lhs; rhs; equals (∫⁻ ω, ENNReal.ofReal (b ω)*
    dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+1)) ∂P).toReal =>
    rw [integral_congr_ae (hAp.mono fun ω hω =>
      (reflected_pareto_parameter_weights p a (A ω) (b ω) hω (hbp ω).le).2)]
    simpa only [Real.rpow_one,show -(p+1) = -p-1 by ring] using (dual_radial_scale_real_expectation P X hX γ hγ hγ₂ M hM Xc hc
      ν h 1 α₁ α₂ α₃ ξ (p+1) hh hξ hξ1 (by linarith) z hz0 hz).2
  rw [hSa.2] at hhpareto
  convert hhpareto using 3
  symm
  simpa using hS1.2

/-! The full independent-maximum source observable has its normalized Pareto limit. -/

/-- The actual independent Pareto maximum, full reflection mass, retained source mass and
radial restart scale give the required leading coefficient for each fixed radial buffer. -/
theorem dual_source_pareto_cut_increment_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (α₁ α₂ α₃ ξ h c₀ : ℝ) (hα₁ : α₁ < Q γ) (hreflect : Q γ-α₁ < γ/2)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hh : 0 ≤ h)
    (hs : 2*Q γ+2/γ < α₁+α₂+α₃)
    (hshifted : 2*Q γ-α₁-2/γ < Q γ)
    (hslack : (4/γ)*(Q γ-α₁) < 2+γ*(Q γ-α₁)-γ^2/2) (hξ : 0 < ξ) (hξ1 : ξ < 1)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hData : IsReflectionData P γ α₁ B Z) :
    let ν := Q γ-α₁
    let a := 2*ν/γ
    let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
    let D := fun z : ℂ => ∫ v : Ω × Ω, (∫ w,
      (((dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
        dual_radial_scale γ ν h Xc z v.1*(twoSidedReflectionCutMass γ c₀ B Z v.2).toReal*w)^(-p)-
        (dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal ^(-p)) ∂paretoMeasure 1 a) ∂P.prod P
    Tendsto (fun z => D z/‖z‖^((4/γ)*ν)) (𝓝[≠] 0)
      (𝓝 ((a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p)*
        (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-2/γ) α₂ α₃ ^(-(p+a)) ∂P).toReal*
        (∫⁻ ω, twoSidedReflectionCutMass γ c₀ B Z ω ^a ∂P).toReal)) := by
  let ν := Q γ-α₁
  let a := 2*ν/γ
  let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
  let κ := (4/γ)*ν
  let c := a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p
  let C := a*p/(1-a)
  let S := (∫⁻ ω, twoSidedReflectionCutMass γ c₀ B Z ω ^a ∂P).toReal
  let J := (∫⁻ ω, twoSidedReflectionCutMass γ c₀ B Z ω ∂P).toReal
  let L := fun z => (∫⁻ ω, ENNReal.ofReal
    (dual_radial_scale γ ν h Xc z ω^a)*
      dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+a)) ∂P).toReal
  let F := fun z => (∫⁻ ω, ENNReal.ofReal (dual_radial_scale γ ν h Xc z ω)*
    dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+1)) ∂P).toReal
  let D := fun z : ℂ => ∫ v : Ω × Ω, (∫ w,
    (((dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
      dual_radial_scale γ ν h Xc z v.1*(twoSidedReflectionCutMass γ c₀ B Z v.2).toReal*w)^(-p)-
      (dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal ^(-p)) ∂paretoMeasure 1 a) ∂P.prod P
  have hν := sub_pos.mpr hα₁
  have ha : 0 < a := div_pos (mul_pos (by norm_num) hν) hγ
  have hp : 0 < p := div_pos (by linarith) hγ
  have hshift : α₁+2*ν-2/γ < Q γ := by linarith only [hshifted]
  have hcharge : α₁+2*ν-2/γ = 2*Q γ-α₁-2/γ := by ring
  let Λ := (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-2/γ) α₂ α₃ ^(-(p+a)) ∂P).toReal
  have hL : Tendsto (fun z => L z/‖z‖^κ) (𝓝[≠] 0) (𝓝 Λ) := by
    simpa only [L,κ,a,hcharge,Λ] using dual_leading_radial_moment_toReal_tendsto
      P X hX γ hγ hγ₂ M hM Xc hc ν α₁ α₂ α₃ ξ _ h hh hξ hξ1
        (add_pos hp ha).le hshift hα₂ hα₃
  have hF : Tendsto (fun z => F z/‖z‖^κ) (𝓝[≠] 0) (𝓝 0) := by
    have ht := dual_radial_first_order_littleO P X hX γ hγ hγ₂ M hM Xc hc
      α₁ α₂ α₃ ξ (p+1) h κ hh hξ hξ1 (by linarith) hslack
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [F, dual_radial_scale_eq_restart γ ν h Xc z hz]
    rfl
  have hsmall : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 ∧ z ≠ 1 ∧ ‖z‖ ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, ((continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))]
      with z hz hzn
    have hz1 : z ≠ 1 := by intro he; simp [he] at hzn
    exact ⟨hz,hz1,hzn.le⟩
  have hbound : ∀ᶠ z : ℂ in 𝓝[≠] 0, |D z-c*L z*S| ≤ C*F z*J := by
    filter_upwards [hsmall] with z hz
    exact (dual_source_pareto_cut_increment_error P X hX γ hγ hγ₂ M hM Xc hc
      α₁ α₂ α₃ ξ h p c₀ hα₁ hreflect hα₂ hα₃ hh hp hξ hξ1 B Z hData z hz.1 hz.2.1 hz.2.2).2
  have herr : Tendsto (fun z => (D z-c*L z*S)/‖z‖^κ) (𝓝[≠] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Filter.Eventually.of_forall fun z => norm_nonneg _) ?_ (by simpa using hF.const_mul (C*J))
    filter_upwards [hbound] with z hz
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
    convert div_le_div_of_nonneg_right hz (Real.rpow_nonneg (norm_nonneg z) κ) using 1; ring
  change Tendsto (fun z => D z / ‖z‖^κ) (𝓝[≠] 0) (𝓝 (c*Λ*S))
  have he : (fun z => (D z-c*L z*S)/‖z‖^κ+c*(L z/‖z‖^κ)*S) =
      (fun z => D z/‖z‖^κ) := by funext z; ring
  simpa [Pi.add_apply, zero_add, he] using herr.add ((hL.const_mul c).mul_const S)

/-! The actual dual inner kernel on the independent lateral plane carrier. -/

/-- The independently reinserted dual inner mass is squeezed by the restarted radial
functional of the translated lateral projection. The chaos parameter remains `γ`. -/
theorem dual_copied_inner_mass_squeeze
    (γ α₁ α₂ α₃ R : ℝ) (hγ : γ ≠ 0) (z : ℂ) (A : TwoSidedPath)
    (N : Measure ℂ) (h0 : N {0} = 0) (T : ℝ≥0)
    (hR : 0 ≤ R) (hR₁ : R < 1) (hz : 0 < ‖z‖)
    (hT : Real.exp (-T) < 1) (hsep : Real.exp (-T) ≤ R * ‖z‖) :
    let η := Real.exp (-T)
    let V := ∫⁻ u, (if 0 < u then ENNReal.ofReal (Real.exp
      (γ * (brownianShiftPath T (radialPositiveHalf A) (Real.toNNReal u) -
        (Q γ - α₁) * u))) else 0)
      ∂(N.map (fun x => -Real.log ‖x‖)).map (fun s => s - (T : ℝ))
    let β := ‖z‖ ^ (2 : ℝ) * Real.exp (γ * (A T - (Q γ - α₁) * T))
    let I := ∫⁻ x in {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ < η},
      ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) *
        ENNReal.ofReal (reflected_global_reinsertionWeight γ A x) ∂N
    ENNReal.ofReal ((1-R) ^ (2 : ℝ) * (1-η)⁻¹ ^ (-|γ*α₂|) * β) * V ≤ I ∧
      I ≤ ENNReal.ofReal ((1+R) ^ (2 : ℝ) * (1-η)⁻¹ ^ |γ*α₂| * β) * V := by
  let W := fun x => ENNReal.ofReal (reflected_global_reinsertionWeight γ A x)
  have hW : Measurable W :=
    ((reflected_global_reinsertionWeight_measurable γ).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hk :=
    (dual_kernel_measurable γ α₁ α₂ α₃ z).ennreal_ofReal
  have hU : MeasurableSet {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ < Real.exp (-(T : ℝ))} :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  /- The actual inner kernel integral is squeezed by its radial polar mass, with both explicit
scalar factors. The bound is valid before taking any stochastic expectation. -/
  have hb :
      let η := Real.exp (-T)
        let V := ∫⁻ s in Ioi T, ENNReal.ofReal
          (Real.exp (γ * (A s - (Q γ - α₁) * s))) ∂lateralProjectedGMC γ A (N.withDensity W)
        ENNReal.ofReal ((1-R) ^ (2 : ℝ) * (1-η)⁻¹ ^ (-|γ*α₂|) * ‖z‖ ^ (2 : ℝ)) * V ≤
          (∫⁻ x in {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ < η},
            ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂(N.withDensity W)) ∧
        (∫⁻ x in {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ < η},
            ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂(N.withDensity W)) ≤
          ENNReal.ofReal ((1+R) ^ (2 : ℝ) * (1-η)⁻¹ ^ |γ*α₂| * ‖z‖ ^ (2 : ℝ)) * V := by
    simp only [← reflected_inner_radial_polar γ α₁ A (N.withDensity W) T]
    let E := {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ < Real.exp (-T)}
    have hE : MeasurableSet E :=
      (measurableSet_lt measurable_const measurable_norm).inter
        (measurableSet_lt measurable_norm measurable_const)
    have hb (x : ℂ) (hx : x ∈ E) := dual_inner_kernel_squeeze γ α₁ α₂ α₃ R
      _ hγ z x hR hR₁ (Real.exp_pos _).le hT hz hx.1
      (hx.2.le.trans hsep) hx.2.le
    constructor
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hE] with x hx
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      grind
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hE] with x hx
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      grind
  rw [reflected_reinserted_lateral_projection γ A N h0,
    reflected_inner_polar_restart γ (Q γ - α₁) A _ T] at hb
  dsimp only at hb ⊢
  rw [setLIntegral_withDensity_eq_setLIntegral_mul N hW hk hU] at hb
  have he (c : ℝ) : ENNReal.ofReal (c * ‖z‖ ^ (2 : ℝ)) *
      (ENNReal.ofReal (Real.exp (γ * (A T - (Q γ - α₁) * T))) *
        (∫⁻ u, (if 0 < u then ENNReal.ofReal (Real.exp
          (γ * (brownianShiftPath T (radialPositiveHalf A) (Real.toNNReal u) -
            (Q γ - α₁) * u))) else 0)
          ∂(N.map (fun x => -Real.log ‖x‖)).map (· - (T : ℝ)))) =
      ENNReal.ofReal (c * (‖z‖ ^ (2 : ℝ) *
        Real.exp (γ * (A T - (Q γ - α₁) * T)))) *
        (∫⁻ u, (if 0 < u then ENNReal.ofReal (Real.exp
          (γ * (brownianShiftPath T (radialPositiveHalf A) (Real.toNNReal u) -
            (Q γ - α₁) * u))) else 0)
          ∂(N.map (fun x => -Real.log ‖x‖)).map (· - (T : ℝ))) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul' (by positivity), mul_assoc]
  simp only [Pi.mul_apply] at hb
  rw [he, he] at hb
  simpa only [W, mul_comm] using hb

/-! Integrability of signed inverse-power increments from the retained inverse moment. -/

/-- A nonnegative inner addition bounds the entire signed increment by the retained
inverse power, uniformly in the added mass. -/
theorem dual_negative_increment_abs_le (p A t : ℝ) (hp : 0 ≤ p)
    (hA : 0 < A) (ht : 0 ≤ t) :
    |(A+t)^(-p)-A^(-p)| ≤ A^(-p) := by
  have hu : (A+t)^(-p) ≤ A^(-p) :=
    Real.rpow_le_rpow_of_nonpos hA (by linarith) (neg_nonpos.mpr hp)
  have hl : 0 ≤ (A+t)^(-p) := Real.rpow_nonneg (by positivity) _
  grind

/-- No moment of the inner mass is needed for integrability of the signed increment
when the retained inverse moment is finite. -/
theorem dual_negative_increment_integrable
    {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (P : Measure Ω) (R : Measure Λ) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (p : ℝ) (hp : 0 ≤ p) (A b : Ω → ℝ) (S : Λ → ℝ)
    (hA : ∀ᵐ ω ∂P, 0 < A ω) (hb : ∀ᵐ ω ∂P, 0 ≤ b ω)
    (hS : ∀ᵐ v ∂R, 0 ≤ S v)
    (hAm : AEMeasurable A P) (hbm : AEMeasurable b P) (hSm : AEMeasurable S R)
    (hInv : Integrable (fun ω => A ω^(-p)) P) :
    Integrable (fun v =>
      (A v.1+b v.1*S v.2)^(-p)-A v.1^(-p)) (P.prod R) := by
  apply (hInv.comp_fst R).mono' (by convert (((hAm.comp_fst.add (hbm.comp_fst.mul hSm.comp_snd)).pow_const (-p)).sub
    (hAm.comp_fst.pow_const (-p))).aestronglyMeasurable using 1)
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hA,
    measurePreserving_fst.quasiMeasurePreserving.ae hb,
    measurePreserving_snd.quasiMeasurePreserving.ae hS] with v hAv hbv hSv
  simpa only [Real.norm_eq_abs] using
    dual_negative_increment_abs_le p _ _ hp hAv (mul_nonneg hbv hSv)

/-! Integrated signed maximum sandwich with its explicit first-order error. -/

/-- Integrating the Williams cut sandwich preserves its signs. The bounded maximum costs
only the already controlled first-order retained moment times the full reflection moment. -/
theorem dual_williams_increment_expectation_sandwich
    {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (P : Measure Ω) (R : Measure Λ) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (p γ c : ℝ) (hp : 0 < p) (hγ : 0 ≤ γ)
    (A b : Ω → ℝ) (m J Jc j : Λ → ℝ)
    (hA : ∀ᵐ ω ∂P, 0 < A ω) (hb : ∀ᵐ ω ∂P, 0 ≤ b ω)
    (hcut : ∀ᵐ v ∂R, 0 ≤ j v ∧ j v ≤ J v ∧ 0 ≤ Jc v ∧ Jc v ≤ J v ∧
      (c ≤ m v → Jc v ≤ j v))
    (hAm : AEMeasurable A P) (hbm : AEMeasurable b P)
    (hmm : AEMeasurable m R) (hJm : AEMeasurable J R)
    (hJcm : AEMeasurable Jc R) (hjm : AEMeasurable j R)
    (hInv : Integrable (fun ω => A ω^(-p)) P)
    (hF : Integrable (fun ω => b ω*A ω^(-p-1)) P) (hJ : Integrable J R) :
    let E := fun S (v : Ω × Λ) =>
      (A v.1+b v.1*(Real.exp (γ*m v.2)*S v.2))^(-p)-(A v.1)^(-p)
    (∫ v, E J v ∂P.prod R) ≤ (∫ v, E j v ∂P.prod R) ∧
    (∫ v, E j v ∂P.prod R) ≤ (∫ v, E Jc v ∂P.prod R) +
      p*Real.exp (γ*c)*(∫ ω, b ω*(A ω)^(-p-1) ∂P)*(∫ v, J v ∂R) := by
  classical
  let E := fun (S : Λ → ℝ) (v : Ω × Λ) =>
    (A v.1+b v.1*(Real.exp (γ*m v.2)*S v.2))^(-p)-(A v.1)^(-p)
  have hInt (S : Λ → ℝ) (hSm : AEMeasurable S R) (hS : ∀ᵐ v ∂R, 0 ≤ S v) :
      Integrable (E S) (P.prod R) := by
    let H : Λ → ℝ := fun v => Real.exp (γ*m v)*S v
    have hHm : AEMeasurable H R := by
      fun_prop
    exact dual_negative_increment_integrable P R p hp.le A b H hA hb (hS.mono fun v => mul_nonneg (Real.exp_pos _).le) hAm hbm hHm hInv
  have hji := hInt j hjm (hcut.mono fun _ hv => hv.1)
  have hJci := hInt Jc hJcm (hcut.mono fun _ hv => hv.2.2.1)
  let G := fun v : Ω × Λ =>
    (p*Real.exp (γ*c))*((b v.1*(A v.1)^(-p-1))*J v.2)
  have hGi : Integrable G (P.prod R) := (hF.mul_prod hJ).const_mul _
  have hbound : ∀ᵐ v : Ω × Λ ∂P.prod R,
      E J v ≤ E j v ∧ E j v ≤ E Jc v + G v := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hA,
      measurePreserving_fst.quasiMeasurePreserving.ae hb,
      measurePreserving_snd.quasiMeasurePreserving.ae hcut] with v hAv hbv hv
    have hs := dual_negative_increment_sandwich p _ _ γ c _
      _ _ _ hp hAv hbv hγ hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2
    have hg : (if m v.2 < c then
        p*A v.1^(-p-1)*b v.1*Real.exp (γ*c)*J v.2 else 0) ≤ G v := by
      dsimp only [G]
      split_ifs
      · ring_nf
        exact le_rfl
      · bound
    dsimp only [E]
    simp only [mul_assoc] at hs hg
    exact ⟨hs.1, hs.2.trans (add_le_add le_rfl hg)⟩
  have he : (∫ v, G v ∂P.prod R) =
      p*Real.exp (γ*c)*(∫ ω, b ω*(A ω)^(-p-1) ∂P)*(∫ v, J v ∂R) := by
    rw [integral_const_mul]
    rw [integral_prod_mul (fun ω => b ω*(A ω)^(-p-1)) J]
    ring
  refine ⟨integral_mono_ae (hInt J hJm (hcut.mono fun _ hv => hv.1.trans hv.2.1)) hji (hbound.mono fun _ hv => hv.1), ?_⟩
  have hu := integral_mono_ae hji (hJci.add hGi) (hbound.mono fun _ hv => hv.2)
  change _ ≤ (∫ v, E Jc v + G v ∂P.prod R) at hu
  rw [integral_add hJci hGi, he] at hu
  exact hu

/-! Relative control of the signed inverse increment under the kernel squeeze factors. -/

/-- The positive inverse-power loss is concave in a nonnegative added mass. -/
theorem dual_inverse_increment_concave (p A : ℝ) (hp : 0 < p) (hA : 0 < A) :
    ConcaveOn ℝ (Ici 0) (fun t => A^(-p)-(A+t)^(-p)) := by
  let g := fun t : ℝ => A^(-p)-(A+t)^(-p)
  have hd (t : ℝ) (ht : t ∈ Ici 0) : HasDerivAt g (p*(A+t)^(-p-1)) t := by
    have ht0 : 0 ≤ t := ht
    have hh := (Real.hasDerivAt_rpow_const (x := A+t) (p := -p)
      (Or.inl (by linarith))).comp t ((hasDerivAt_id t).const_add A)
    convert hh.const_sub (A^(-p)) using 1 <;> simp only [g, Function.comp_def, mul_one, neg_mul, neg_neg]
  have hm : AntitoneOn (deriv g) (interior (Ici 0)) := by
    intro x hx y hy hxy
    have hx0 : 0 ≤ x := interior_subset hx
    have hy0 : 0 ≤ y := interior_subset hy
    rw [(hd x hx0).deriv, (hd y hy0).deriv]
    apply mul_le_mul_of_nonneg_left _ hp.le
    exact Real.rpow_le_rpow_of_nonpos (by linarith)
      (add_le_add le_rfl hxy) (by linarith)
  exact hm.concaveOn_of_deriv (convex_Ici 0)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)

/-- Concavity controls every contraction of the added mass without using a first moment. -/
theorem dual_inverse_increment_scale_lower (p A t θ : ℝ) (hp : 0 < p) (hA : 0 < A)
    (ht : 0 ≤ t) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ*(A^(-p)-(A+t)^(-p)) ≤ A^(-p)-(A+θ*t)^(-p) := by
  simpa using (dual_inverse_increment_concave p A hp hA).2
    (show 0 ∈ Ici 0 from le_rfl) (show t ∈ Ici 0 from ht)
    (sub_nonneg.mpr hθ1) hθ (by ring)

/-- A relative kernel factor changes the signed inverse increment by at most the same
relative factor times the unscaled loss. This avoids using the divergent inner first moment. -/
theorem dual_negative_increment_relative_scale (p A t θ : ℝ) (hp : 0 < p)
    (hA : 0 < A) (ht : 0 ≤ t) (hθ : 0 ≤ θ) :
    |((A+θ*t)^(-p)-A^(-p))-((A+t)^(-p)-A^(-p))| ≤
      |θ-1| *(A^(-p)-(A+t)^(-p)) := by
  by_cases hθ1 : θ ≤ 1
  · have hlow := dual_inverse_increment_scale_lower p A t θ hp hA ht hθ hθ1
    have hmono : (A+t)^(-p) ≤ (A+θ*t)^(-p) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (add_le_add le_rfl (mul_le_of_le_one_left ht hθ1)) (neg_nonpos.mpr hp.le)
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · have hθpos := lt_of_lt_of_le zero_lt_one (le_of_not_ge hθ1)
    have hlow := dual_inverse_increment_scale_lower p A _ _ hp hA
      (mul_nonneg hθ ht) (by positivity) ((div_le_one hθpos).mpr (le_of_not_ge hθ1))
    conv at hlow => rhs; rhs; lhs; rhs; equals t => field_simp
    have hscaled := mul_le_mul_of_nonneg_left hlow hθpos.le
    have hm : (A+θ*t)^(-p) ≤ (A+t)^(-p) :=
      Real.rpow_le_rpow_of_nonpos (by linarith)
        (add_le_add le_rfl (le_mul_of_one_le_left ht (le_of_not_ge hθ1))) (neg_nonpos.mpr hp.le)
    conv at hscaled => lhs; equals A^(-p)-(A+θ*t)^(-p) => field_simp
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    linarith

/-- The literal inner-kernel squeeze gives a relative error in the signed increment,
controlled by the unscaled inverse-power loss. -/
theorem dual_negative_increment_kernel_squeeze (p A t u θlo θhi : ℝ)
    (hp : 0 < p) (hA : 0 < A) (ht : 0 ≤ t) (hlo : 0 ≤ θlo) (hhi : 0 ≤ θhi)
    (hu : θlo*t ≤ u) (hv : u ≤ θhi*t) :
    |((A+u)^(-p)-A^(-p))-((A+t)^(-p)-A^(-p))| ≤
      max |θlo-1| |θhi-1| * (A^(-p)-(A+t)^(-p)) := by
  have hLoss : 0 ≤ A^(-p)-(A+t)^(-p) := sub_nonneg.mpr
    (Real.rpow_le_rpow_of_nonpos hA (by linarith) (neg_nonpos.mpr hp.le))
  have hLower := dual_negative_increment_antitone p A 1 u _ hp.le hA zero_le_one ((mul_nonneg hlo ht).trans hu) hv
  have hUpper := dual_negative_increment_antitone p A 1 (θlo*t) u hp.le hA zero_le_one (mul_nonneg hlo ht) hu
  simp only [one_mul] at hUpper
  have hLo := (dual_negative_increment_relative_scale p A t θlo hp hA ht hlo).trans
    (mul_le_mul_of_nonneg_right (le_max_left |θlo-1| |θhi-1|) hLoss)
  have hHi := (dual_negative_increment_relative_scale p A t θhi hp hA ht hhi).trans
    (mul_le_mul_of_nonneg_right (le_max_right |θlo-1| _) hLoss)
  grind

/-! Integrated relative kernel errors are controlled by the finite signed polar increment. -/

/-- Integrate a kernel squeeze using only the retained inverse moment. The two inner
masses can depend on the entire sample; no independence or inner first moment is needed. -/
theorem dual_negative_increment_kernel_integral
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (p θlo θhi : ℝ) (hp : 0 < p) (hlo : 0 ≤ θlo) (hhi : 0 ≤ θhi)
    (A t u : Ω → ℝ) (hA : ∀ᵐ ω ∂P, 0 < A ω) (ht : ∀ᵐ ω ∂P, 0 ≤ t ω)
    (hsqueeze : ∀ᵐ ω ∂P, θlo*t ω ≤ u ω ∧ u ω ≤ θhi*t ω)
    (hAm : AEMeasurable A P) (htm : AEMeasurable t P) (hum : AEMeasurable u P)
    (hInv : Integrable (fun ω => A ω^(-p)) P) :
    |(∫ ω, (A ω+u ω)^(-p)-A ω^(-p) ∂P)-
      (∫ ω, (A ω+t ω)^(-p)-A ω^(-p) ∂P)| ≤
      max |θlo-1| |θhi-1| * (∫ ω, A ω^(-p)-(A ω+t ω)^(-p) ∂P) := by
  have hInt (v : Ω → ℝ) (hv : ∀ᵐ ω ∂P, 0 ≤ v ω) (hvm : AEMeasurable v P) :
      Integrable (fun ω => (A ω+v ω)^(-p)-(A ω)^(-p)) P := by
    apply hInv.mono' (by convert (((hAm.add hvm).pow_const (-p)).sub (hAm.pow_const (-p))).aestronglyMeasurable using 1)
    filter_upwards [hA, hv] with ω hAω hvω
    simpa only [Real.norm_eq_abs] using
      dual_negative_increment_abs_le p _ _ hp.le hAω hvω
  have hit := hInt t ht htm
  have hLoss : Integrable (fun ω => A ω^(-p)-(A ω+t ω)^(-p)) P := by
    convert hit.neg using 1
    ext ω
    change _ = -((A ω+t ω)^(-p)-A ω^(-p))
    ring
  rw [← integral_sub (hInt u (by
    filter_upwards [ht, hsqueeze] with ω htω hs
    exact (mul_nonneg hlo htω).trans hs.1) hum) hit]
  have hb := norm_integral_le_of_norm_le
    (f := fun ω => ((A ω+u ω)^(-p)-A ω^(-p))-((A ω+t ω)^(-p)-A ω^(-p)))
    (hLoss.const_mul _) (by
      filter_upwards [hA, ht, hsqueeze] with ω hAω htω hs
      simpa only [Real.norm_eq_abs] using
        dual_negative_increment_kernel_squeeze p _ _ _ θlo θhi
          hp hAω htω hlo hhi hs.1 hs.2)
  simpa [Real.norm_eq_abs, integral_const_mul] using hb

/-! The literal extended-valued copied kernel squeeze gives a real signed increment bound. -/

/-- A finite polar comparison proves finiteness of the squeezed kernel mass and controls
its signed increment without a first moment of either inner mass. -/
theorem dual_ennreal_kernel_increment_error (I V : ℝ≥0∞) (p A β θlo θhi : ℝ)
    (hp : 0 < p) (hA : 0 < A) (hβ : 0 ≤ β) (hlo : 0 ≤ θlo) (hhi : 0 ≤ θhi)
    (hV : V ≠ ⊤) (hs : ENNReal.ofReal (θlo*β)*V ≤ I ∧
      I ≤ ENNReal.ofReal (θhi*β)*V) :
    I ≠ ⊤ ∧
    |((A+I.toReal)^(-p)-A^(-p))-((A+β*V.toReal)^(-p)-A^(-p))| ≤
      max |θlo-1| |θhi-1| * (A^(-p)-(A+β*V.toReal)^(-p)) := by
  have hI := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV) hs.2
  exact ⟨hI, dual_negative_increment_kernel_squeeze p A _ I.toReal θlo θhi
    hp hA (mul_nonneg hβ ENNReal.toReal_nonneg) hlo hhi (by
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hlo hβ), mul_assoc] using
        ENNReal.toReal_mono hI hs.1) (by
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hhi hβ), mul_assoc] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV) hs.2)⟩

/-! Compare the extended-valued copied inverse expectation with the real signed polar loss. -/

/-- The finite retained inverse expectation controls the actual copied inverse expectation.
Every extended-to-real conversion is justified by finite masses and finite inverse integrals. -/
theorem dual_ennreal_kernel_inverse_expectation_error
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (O I V : Ω → ℝ≥0∞) (β : Ω → ℝ) (p θlo θhi : ℝ)
    (hp : 0 < p) (hlo : 0 ≤ θlo) (hhi : 0 ≤ θhi)
    (hO : AEMeasurable O P) (hI : AEMeasurable I P) (hV : AEMeasurable V P)
    (hβ : AEMeasurable β P) (hβpos : ∀ᵐ ω ∂P, 0 ≤ β ω)
    (hpos : ∀ᵐ ω ∂P, 0 < (O ω).toReal) (hVfin : ∀ᵐ ω ∂P, V ω ≠ ⊤)
    (hInv : (∫⁻ ω, O ω^(-p) ∂P) ≠ ⊤)
    (hs : ∀ᵐ ω ∂P, ENNReal.ofReal (θlo*β ω)*V ω ≤ I ω ∧
      I ω ≤ ENNReal.ofReal (θhi*β ω)*V ω) :
    |(∫⁻ ω, (O ω+I ω)^(-p) ∂P).toReal-(∫⁻ ω, O ω^(-p) ∂P).toReal-
      (∫ ω, ((O ω).toReal+β ω*(V ω).toReal)^(-p)-(O ω).toReal^(-p) ∂P)| ≤
      max |θlo-1| |θhi-1| *
        (∫ ω, (O ω).toReal^(-p)-((O ω).toReal+β ω*(V ω).toReal)^(-p) ∂P) := by
  have hIfin : ∀ᵐ ω ∂P, I ω ≠ ⊤ := by
    filter_upwards [hpos, hβpos, hVfin, hs] with ω hOω hβω hVω hsω
    exact (dual_ennreal_kernel_increment_error (I ω) (V ω) p _ _
      θlo θhi hp hOω hβω hlo hhi hVω hsω).1
  have hOfin : ∀ᵐ ω ∂P, O ω ≠ ⊤ := by
    filter_upwards [hpos] with ω hω
    intro he
    simp only [he, ENNReal.toReal_top, lt_self_iff_false] at hω
  have hreal : (fun ω => ((O ω+I ω)^(-p)).toReal) =ᵐ[P]
      (fun ω => ((O ω).toReal+(I ω).toReal)^(-p)) := by
    filter_upwards [hOfin, hIfin] with ω hOω hIω
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_add hOω hIω]
  have hK : (∫⁻ ω, (O ω+I ω)^(-p) ∂P) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hInv
    apply lintegral_mono
    intro ω
    change _^_ ≤ O ω^(-p)
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow le_self_add hp.le)
  have hmK := (hO.add hI).pow_const (-p)
  have hmO := hO.pow_const (-p)
  have hiO : Integrable (fun ω => (O ω).toReal^(-p)) P := by
    simpa [ENNReal.toReal_rpow] using integrable_toReal_of_lintegral_ne_top hmO hInv
  have hbounds : ∀ᵐ ω ∂P, θlo*(β ω*(V ω).toReal) ≤ (I ω).toReal ∧
      (I ω).toReal ≤ θhi*(β ω*(V ω).toReal) := by
    filter_upwards [hs, hIfin, hVfin, hβpos] with ω hsω hIω hVω hβω
    constructor
    · simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hlo hβω), mul_assoc] using
        ENNReal.toReal_mono hIω hsω.1
    · simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hhi hβω), mul_assoc] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVω) hsω.2
  have hb := dual_negative_increment_kernel_integral P p θlo θhi hp hlo hhi
    (fun ω => (O ω).toReal) (fun ω => β ω*(V ω).toReal) (fun ω => (I ω).toReal)
    hpos (by filter_upwards [hβpos] with ω hω; positivity)
    hbounds hO.ennreal_toReal (hβ.mul hV.ennreal_toReal) hI.ennreal_toReal hiO
  rw [integral_sub ((integrable_toReal_of_lintegral_ne_top hmK hK).congr hreal) hiO] at hb
  conv at hb => lhs; rhs; lhs; lhs; equals (∫⁻ ω, (O ω+I ω)^(-p) ∂P).toReal =>
    rw [← integral_congr_ae hreal]
    exact integral_toReal hmK (ae_lt_top' hmK hK)
  conv at hb => lhs; rhs; lhs; rhs; equals (∫⁻ ω, O ω^(-p) ∂P).toReal =>
    simpa [ENNReal.toReal_rpow] using integral_toReal hmO (ae_lt_top' hmO hInv)
  exact hb

/-! Exact independent-maximum transport for the actual source outer mass. -/

/-- The actual source outer mass and likelihood allow Fubini transport of every
independent fixed nonnegative inner mass from the maximum to its Pareto variable. -/
theorem dual_source_fixed_maximum_increment_eq_pareto
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (α₁ α₂ α₃ ξ h p : ℝ) (hα₁ : α₁ < Q γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hh : 0 ≤ h) (hp : 0 < p)
    (hξ : 0 < ξ) (hξ1 : ξ < 1)
    (S : Ω → ℝ) (hSm : AEMeasurable S P) (hS : ∀ᵐ ω ∂P, 0 ≤ S ω)
    (W : Measure BrownianPath) (hW : IsBrownianReal (fun t p => p t) W)
    (z : ℂ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz : ‖z‖ ≤ 1) (hPareto : Integrable (fun v : Ω × Ω => ∫ w,
      ((dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
        dual_radial_scale γ (Q γ-α₁) h Xc z v.1*S v.2*w)^(-p)-
        (dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal^(-p)
        ∂paretoMeasure 1 (2*(Q γ-α₁)/γ)) (P.prod P)) :
    (∫ v : Ω × (ℝ × Ω),
      ((dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
        dual_radial_scale γ (Q γ-α₁) h Xc z v.1*(Real.exp (γ*v.2.1)*S v.2.2))^(-p)-
        (dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal^(-p)
        ∂P.prod ((brownianMaximumReferenceLaw (Q γ-α₁)).prod P)) =
    ∫ v : Ω × Ω, (∫ w,
      ((dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
        dual_radial_scale γ (Q γ-α₁) h Xc z v.1*S v.2*w)^(-p)-
        (dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal^(-p)
        ∂paretoMeasure 1 (2*(Q γ-α₁)/γ)) ∂P.prod P := by
  let _ : IsProbabilityMeasure P := hX.1
  let _ := isProbabilityMeasure_brownianMaximumReferenceLaw (sub_pos.mpr hα₁)
  let A := fun ω => (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
  let b := dual_radial_scale γ (Q γ-α₁) h Xc z
  let V := fun v : ℝ × Ω => Real.exp (γ*v.1)*S v.2
  have hr := Real.rpow_le_rpow (norm_nonneg z) hz
    (sub_nonneg.mpr hξ1.le)
  simp only [Real.one_rpow] at hr
  have hcoord := (hc.2.1 0 (-Real.log ‖z‖+h)).aemeasurable
  have hVm : AEMeasurable V ((brownianMaximumReferenceLaw (Q γ-α₁)).prod P) := by
    fun_prop
  have hInt := dual_negative_increment_integrable P _ p hp.le A b V ((dual_source_outerMass_positive_finite_ae P X hX γ hγ hγ₂ M hM
    α₁ α₂ α₃ ξ hα₁ hα₂ hα₃ z hz0 hz1 hz hr).mono
      (fun ω hω => ENNReal.toReal_pos hω.1.ne' hω.2.ne))
    (ae_of_all _ (fun _ => (Real.exp_pos _).le)) ((measurePreserving_snd.quasiMeasurePreserving.ae hS).mono
      (fun v hv => mul_nonneg (Real.exp_pos _).le hv)) ((dual_outerMass_measure_measurable γ α₁ α₂ α₃ ξ z).comp_aemeasurable
      (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ₂ M hM)).ennreal_toReal (((hcoord.const_mul γ).sub aemeasurable_const).sub aemeasurable_const |>.exp) hVm (by
      simpa only [Real.rpow_zero, one_mul] using (dual_radial_scale_real_expectation P X hX γ hγ hγ₂ M hM Xc hc
        (Q γ-α₁) h 0 α₁ α₂ α₃ ξ p hh hξ hξ1 hp.le z hz0 hz).1)
  exact dual_maximum_product_increment_eq_pareto P P W hW γ _
    hγ (sub_pos.mpr hα₁) p A b S hInt hPareto

/-! Integrated maximum sandwich on the actual source reflection witness. -/

/-- The actual source retained mass, radial likelihood and random last-cut Williams mass
have an integrable signed inverse-power increment. All inputs come from the supplied GMC
and reflection data. -/
theorem dual_source_williams_expectation_sandwich
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (α₁ α₂ α₃ ξ h p c : ℝ) (hα₁ : α₁ < Q γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hh : 0 ≤ h) (hp : 0 < p)
    (hξ : 0 < ξ) (hξ1 : ξ < 1)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hData : IsReflectionData P γ α₁ B Z)
    (z : ℂ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz : ‖z‖ ≤ 1) :
    let R := (brownianMaximumReferenceLaw (Q γ-α₁)).prod P
    let A := fun ω => (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
    let b := dual_radial_scale γ (Q γ-α₁) h Xc z
    let E := fun J v =>
      (A v.1+b v.1*(Real.exp (γ*v.2.1)*J v.2))^(-p)-A v.1^(-p)
    (∫ v, E (fun q => (twoSidedReflectionMass γ B Z q.2).toReal) v ∂P.prod R) ≤
      (∫ v, E (fun q => (twoSidedReflectionCutMass γ q.1 B Z q.2).toReal) v ∂P.prod R) ∧
    (∫ v, E (fun q => (twoSidedReflectionCutMass γ q.1 B Z q.2).toReal) v ∂P.prod R) ≤
      (∫ v, E (fun q => (twoSidedReflectionCutMass γ c B Z q.2).toReal) v ∂P.prod R) +
      p*Real.exp (γ*c)*(∫ ω, b ω*(A ω)^(-p-1) ∂P)*
        (∫ ω, (twoSidedReflectionMass γ B Z ω).toReal ∂P) := by
  let _ : IsProbabilityMeasure P := hX.1
  let _ := isProbabilityMeasure_brownianMaximumReferenceLaw (sub_pos.mpr hα₁)
  let A := fun ω => (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
  let b := dual_radial_scale γ (Q γ-α₁) h Xc z
  let R := (brownianMaximumReferenceLaw (Q γ-α₁)).prod P
  have hA :=
    (dual_source_outerMass_positive_finite_ae P X hX γ hγ hγ₂ M hM
      α₁ α₂ α₃ ξ hα₁ hα₂ hα₃ z hz0 hz1 hz (by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow (norm_nonneg z) hz
          (sub_nonneg.mpr hξ1.le))).mono
        (fun ω hω => ENNReal.toReal_pos hω.1.ne' hω.2.ne)
  have hcoord := (hc.2.1 0 (-Real.log ‖z‖+h)).aemeasurable
  have hJ₀ := reflected_reflection_real_moment P γ α₁ 1 B Z hα₁ hData (by
    rw [lt_div_iff₀ (sq_pos_of_pos hγ)]
    nlinarith only [hγ, hγ₂])
  have hJ : Integrable (fun ω => (twoSidedReflectionMass γ B Z ω).toReal) P := by
    simpa using hJ₀.1
  have hJfin := reflected_reflection_mass_positive_finite_ae P γ α₁ B Z
    hγ hγ₂ hα₁ hData
  have hF : Integrable (fun ω => b ω*A ω^(-p-1)) P := by
    simpa only [Real.rpow_one, show -(p+1) = -p-1 by ring] using (dual_radial_scale_real_expectation P X hX γ hγ hγ₂ M hM Xc hc
      _ h 1 α₁ α₂ α₃ ξ (p+1) hh hξ hξ1 (by linarith) z hz0 hz).1
  have hs := dual_williams_increment_expectation_sandwich P R p γ c hp hγ.le A b
    Prod.fst (fun q => (twoSidedReflectionMass γ B Z q.2).toReal)
    (fun q => (twoSidedReflectionCutMass γ c B Z q.2).toReal)
    (fun q => (twoSidedReflectionCutMass γ q.1 B Z q.2).toReal)
    hA (ae_of_all _ (fun _ => (Real.exp_pos _).le)) (by
      /- Above a fixed maximum cutoff the random cut lies between the fixed cut and the full
reflection mass, on the original reflection witness. All real conversions are justified
by the finite first moment of the full mass. -/
      have dual_williams_cut_real_bounds :
          ∀ᵐ q : ℝ × Ω ∂(brownianMaximumReferenceLaw (Q γ-α₁)).prod P,
            0 ≤ (twoSidedReflectionCutMass γ q.1 B Z q.2).toReal ∧
            (twoSidedReflectionCutMass γ q.1 B Z q.2).toReal ≤
              (twoSidedReflectionMass γ B Z q.2).toReal ∧
            (c ≤ q.1 → (twoSidedReflectionCutMass γ c B Z q.2).toReal ≤
              (twoSidedReflectionCutMass γ q.1 B Z q.2).toReal) := by
        let _ := isProbabilityMeasure_brownianMaximumReferenceLaw (sub_pos.mpr hα₁)
        have hmoment := reflected_reflection_mass_moment_lt_top P γ α₁ 1 B Z hα₁ hData (by
          rw [lt_div_iff₀ (sq_pos_of_pos hγ)]
          nlinarith only [hγ, hγ₂])
        simp only [ENNReal.rpow_one] at hmoment
        filter_upwards [(source_last_exit_mono_prod_ae P (Q γ-α₁) c
          (sub_pos.mpr hα₁) (fun ω => (B ω).2) hData.1.2.1), measurePreserving_snd.quasiMeasurePreserving.ae (ae_lt_top' (twoSidedReflectionMass_aemeasurable_of_lateral P γ B Z
            (aemeasurable_of_twoSidedConditioned hData.1) hData.2.1) hmoment.ne)] with q hq hf
        have hcut := twoSidedReflectionCutMass_le_mass γ q.1 B Z q.2
        refine ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono hf.ne hcut, ?_⟩
        intro hc
        exact ENNReal.toReal_mono (hcut.trans_lt hf).ne
          (reflection_cut_mass_le_of_last_exit_le γ c _ B Z _ (hq hc))
      filter_upwards [dual_williams_cut_real_bounds,
        measurePreserving_snd.quasiMeasurePreserving.ae hJfin] with q hq hf
      exact ⟨hq.1, hq.2.1, ENNReal.toReal_nonneg,
        ENNReal.toReal_mono hf.2.ne (twoSidedReflectionCutMass_le_mass γ c B Z _), hq.2.2⟩) ((dual_outerMass_measure_measurable γ α₁ α₂ α₃ ξ z).comp_aemeasurable
      (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ₂ M hM)).ennreal_toReal (by
      exact ((hcoord.const_mul γ).sub aemeasurable_const).sub aemeasurable_const |>.exp)
    measurable_fst.aemeasurable (twoSidedReflectionMass_aemeasurable_of_lateral P γ B Z
      (aemeasurable_of_twoSidedConditioned hData.1) hData.2.1).ennreal_toReal.comp_snd (twoSidedReflectionCutMass_aemeasurable P γ c B Z
      (aemeasurable_of_twoSidedConditioned hData.1) hData.2.1.2.2.2.1
        hData.2.1.2.2.2.2.1).ennreal_toReal.comp_snd (dual_williams_cut_real_aemeasurable P γ α₁ hα₁ B Z hData) (by
      have hi := (dual_radial_scale_real_expectation P X hX γ hγ hγ₂ M hM Xc hc
        (Q γ-α₁) h 0 α₁ α₂ α₃ ξ p hh hξ hξ1 hp.le z hz0 hz).1
      simpa only [Real.rpow_zero, one_mul] using hi) hF (hJ.comp_snd _)
  dsimp only at hs ⊢
  convert hs using 4
  symm
  simpa only [probReal_univ, one_smul] using
    (integral_fun_snd (μ := brownianMaximumReferenceLaw (Q γ-α₁))
      (fun ω => (twoSidedReflectionMass γ B Z ω).toReal))

/-! The Williams reference-maximum expectation has its normalized source limit. -/

/-- The actual independent Pareto maximum, full reflection mass, retained source mass and
radial restart scale give the required leading coefficient for each fixed radial buffer. -/
theorem dual_source_cut_maximum_increment_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (α₁ α₂ α₃ ξ h c₀ : ℝ) (hα₁ : α₁ < Q γ) (hreflect : Q γ-α₁ < γ/2)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hh : 0 ≤ h)
    (hs : 2*Q γ+2/γ < α₁+α₂+α₃)
    (hshifted : 2*Q γ-α₁-2/γ < Q γ)
    (hslack : (4/γ)*(Q γ-α₁) < 2+γ*(Q γ-α₁)-γ^2/2) (hξ : 0 < ξ) (hξ1 : ξ < 1)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hData : IsReflectionData P γ α₁ B Z) :
    let ν := Q γ-α₁
    let a := 2*ν/γ
    let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
    let D := fun z : ℂ => ∫ v : Ω × (ℝ × Ω),
      (((dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
        dual_radial_scale γ ν h Xc z v.1*(Real.exp (γ*v.2.1)*(twoSidedReflectionCutMass γ c₀ B Z v.2.2).toReal))^(-p)-
        (dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal ^(-p))
        ∂P.prod ((brownianMaximumReferenceLaw ν).prod P)
    Tendsto (fun z => D z/‖z‖^((4/γ)*ν)) (𝓝[≠] 0)
      (𝓝 ((a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p)*
        (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-2/γ) α₂ α₃ ^(-(p+a)) ∂P).toReal*
        (∫⁻ ω, twoSidedReflectionCutMass γ c₀ B Z ω ^a ∂P).toReal)) := by
  let _ : IsProbabilityMeasure P := hX.1
  let ν := Q γ-α₁
  let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
  have hp : 0 < p := div_pos (by linarith) hγ
  obtain ⟨A, _, hA, _, hB, _, _, _, _, _⟩ :=
    DOZZ.equatorGFF_lateral_GMC_decomposition P X M γ hγ hγ₂ hX hM
  apply (dual_source_pareto_cut_increment_tendsto P X hX γ hγ hγ₂ M hM Xc hc
    α₁ α₂ α₃ ξ h c₀ hα₁ hreflect hα₂ hα₃ hh hs hshifted hslack hξ hξ1 B Z hData).congr'
  have hn : Tendsto (‖·‖) (𝓝[≠] (0 : ℂ)) (𝓝 ‖(0 : ℂ)‖) :=
    (continuous_norm.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hn.eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))]
    with z hz0 hz
  have hz1 : z ≠ 1 := by intro he; simp [he] at hz
  have hInt := (dual_source_pareto_cut_increment_error P X hX γ hγ hγ₂ M hM Xc hc
    α₁ α₂ α₃ ξ h p c₀ hα₁ hreflect hα₂ hα₃ hh hp hξ hξ1 B Z hData z hz0 hz1 hz.le).1
  have he := dual_source_fixed_maximum_increment_eq_pareto P X hX γ hγ hγ₂ M hM Xc hc
    α₁ α₂ α₃ ξ h p hα₁ hα₂ hα₃ hh hp hξ hξ1
    (fun ω => (twoSidedReflectionCutMass γ c₀ B Z ω).toReal) (twoSidedReflectionCutMass_aemeasurable P γ c₀ B Z
      (aemeasurable_of_twoSidedConditioned hData.1) hData.2.1.2.2.2.1
        hData.2.1.2.2.2.2.1).ennreal_toReal (ae_of_all _ (fun _ => ENNReal.toReal_nonneg))
    (P.map (fun ω => radialPositiveHalf (A ω))) (radialPositiveHalf_map_isBrownian P A hA hB) z hz0 hz1 hz.le hInt
  rw [he]

/-! The Williams reference-maximum expectation has its normalized source limit. -/

/-- The actual independent Pareto maximum, full reflection mass, retained source mass and
radial restart scale give the required leading coefficient for each fixed radial buffer. -/
theorem dual_source_full_maximum_increment_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (α₁ α₂ α₃ ξ h : ℝ) (hα₁ : α₁ < Q γ) (hreflect : Q γ-α₁ < γ/2)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hh : 0 ≤ h)
    (hs : 2*Q γ+2/γ < α₁+α₂+α₃)
    (hshifted : 2*Q γ-α₁-2/γ < Q γ)
    (hslack : (4/γ)*(Q γ-α₁) < 2+γ*(Q γ-α₁)-γ^2/2) (hξ : 0 < ξ) (hξ1 : ξ < 1)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hData : IsReflectionData P γ α₁ B Z) :
    let ν := Q γ-α₁
    let a := 2*ν/γ
    let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
    let D := fun z : ℂ => ∫ v : Ω × (ℝ × Ω),
      (((dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
        dual_radial_scale γ ν h Xc z v.1*(Real.exp (γ*v.2.1)*(twoSidedReflectionMass γ B Z v.2.2).toReal))^(-p)-
        (dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal ^(-p))
        ∂P.prod ((brownianMaximumReferenceLaw ν).prod P)
    Tendsto (fun z => D z/‖z‖^((4/γ)*ν)) (𝓝[≠] 0)
      (𝓝 ((a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p)*
        (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-2/γ) α₂ α₃ ^(-(p+a)) ∂P).toReal*
        (∫⁻ ω, twoSidedReflectionMass γ B Z ω ^a ∂P).toReal)) := by
  let _ : IsProbabilityMeasure P := hX.1
  let ν := Q γ-α₁
  let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
  have hp : 0 < p := div_pos (by linarith) hγ
  obtain ⟨A, _, hA, _, hB, _, _, _, _, _⟩ :=
    DOZZ.equatorGFF_lateral_GMC_decomposition P X M γ hγ hγ₂ hX hM
  apply (dual_source_pareto_increment_tendsto P X hX γ hγ hγ₂ M hM Xc hc
    α₁ α₂ α₃ ξ h hα₁ hreflect hα₂ hα₃ hh hs hshifted hslack hξ hξ1 B Z hData).congr'
  have hn : Tendsto (‖·‖) (𝓝[≠] (0 : ℂ)) (𝓝 ‖(0 : ℂ)‖) :=
    (continuous_norm.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hn.eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))]
    with z hz0 hz
  have hz1 : z ≠ 1 := by intro he; simp [he] at hz
  have hInt := (dual_source_pareto_increment_error P X hX γ hγ hγ₂ M hM Xc hc
    α₁ α₂ α₃ ξ h p hα₁ hreflect hα₂ hα₃ hh hp hξ hξ1 B Z hData z hz0 hz1 hz.le).1
  have he := dual_source_fixed_maximum_increment_eq_pareto P X hX γ hγ hγ₂ M hM Xc hc
    α₁ α₂ α₃ ξ h p hα₁ hα₂ hα₃ hh hp hξ hξ1
    (fun ω => (twoSidedReflectionMass γ B Z ω).toReal) (twoSidedReflectionMass_aemeasurable_of_lateral P γ B Z
      (aemeasurable_of_twoSidedConditioned hData.1) hData.2.1).ennreal_toReal (ae_of_all _ (fun _ => ENNReal.toReal_nonneg))
    (P.map (fun ω => radialPositiveHalf (A ω))) (radialPositiveHalf_map_isBrownian P A hA hB) z hz0 hz1 hz.le hInt
  rw [he]

/-! The actual Williams random last cut has the full same-witness leading coefficient. -/

/-- The actual independent Pareto maximum, full reflection mass, retained source mass and
radial restart scale give the required leading coefficient for each fixed radial buffer. -/
theorem dual_source_williams_cut_increment_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (α₁ α₂ α₃ ξ h : ℝ) (hα₁ : α₁ < Q γ) (hreflect : Q γ-α₁ < γ/2)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hh : 0 ≤ h)
    (hs : 2*Q γ+2/γ < α₁+α₂+α₃)
    (hshifted : 2*Q γ-α₁-2/γ < Q γ)
    (hslack : (4/γ)*(Q γ-α₁) < 2+γ*(Q γ-α₁)-γ^2/2) (hξ : 0 < ξ) (hξ1 : ξ < 1)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hData : IsReflectionData P γ α₁ B Z) :
    let ν := Q γ-α₁
    let a := 2*ν/γ
    let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
    let D := fun z : ℂ => ∫ v : Ω × (ℝ × Ω),
      (((dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
        dual_radial_scale γ ν h Xc z v.1*(Real.exp (γ*v.2.1)*(twoSidedReflectionCutMass γ v.2.1 B Z v.2.2).toReal))^(-p)-
        (dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal ^(-p))
        ∂P.prod ((brownianMaximumReferenceLaw ν).prod P)
    Tendsto (fun z => D z/‖z‖^((4/γ)*ν)) (𝓝[≠] 0)
      (𝓝 ((a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p)*
        (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-2/γ) α₂ α₃ ^(-(p+a)) ∂P).toReal*
        (∫⁻ ω, twoSidedReflectionMass γ B Z ω ^a ∂P).toReal)) := by
  let _ : IsProbabilityMeasure P := hX.1
  let ν := Q γ-α₁
  let a := 2*ν/γ
  let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
  let κ := (4/γ)*ν
  let R := (brownianMaximumReferenceLaw ν).prod P
  let A := fun z ω => (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
  let b := dual_radial_scale γ ν h Xc
  let E := fun (J : ℝ × Ω → ℝ) (z : ℂ) => ∫ v : Ω × (ℝ × Ω),
    ((A z v.1+b z v.1*(Real.exp (γ*v.2.1)*J v.2))^(-p)-A z v.1^(-p)) ∂P.prod R
  let D := E (fun q => (twoSidedReflectionCutMass γ q.1 B Z q.2).toReal)
  let Dfull := E (fun q => (twoSidedReflectionMass γ B Z q.2).toReal)
  let Dc := fun c => E (fun q => (twoSidedReflectionCutMass γ c B Z q.2).toReal)
  let C := (a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p)*
    (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-2/γ) α₂ α₃ ^(-(p+a)) ∂P).toReal
  let L := C*(∫⁻ ω, twoSidedReflectionMass γ B Z ω^a ∂P).toReal
  let Cc := fun c => C*(∫⁻ ω, twoSidedReflectionCutMass γ c B Z ω^a ∂P).toReal
  let F := fun z => ∫ ω, b z ω*A z ω^(-p-1) ∂P
  let J₁ := ∫ ω, (twoSidedReflectionMass γ B Z ω).toReal ∂P
  let Err := fun c z => p*Real.exp (γ*c)*F z*J₁
  have hp : 0 < p := div_pos (by linarith) hγ
  have ha : 0 < a := div_pos (mul_pos (by norm_num) (sub_pos.mpr hα₁)) hγ
  have ha1 : a < 1 := by
    simp [a, ν, div_lt_one hγ]
    linarith only [hreflect]
  have h4 : 1 < 4/γ^2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hγ)]
    nlinarith only [hγ, hγ₂]
  have hcut (c : ℝ) : Tendsto (fun z => Dc c z/‖z‖^κ) (𝓝[≠] 0) (𝓝 (Cc c)) :=
    dual_source_cut_maximum_increment_tendsto P X hX γ hγ hγ₂ M hM Xc hc
      α₁ α₂ α₃ ξ h c hα₁ hreflect hα₂ hα₃ hh hs hshifted hslack hξ hξ1 B Z hData
  have hCoeff : Tendsto Cc atTop (𝓝 L) :=
    (dual_reflection_cut_moment_tendsto P γ α₁ a hγ hγ₂ B Z hα₁ hData ha (ha1.trans h4)).const_mul C
  have hn : Tendsto (‖·‖) (𝓝[≠] (0 : ℂ)) (𝓝 ‖(0 : ℂ)‖) :=
    (continuous_norm.tendsto 0).mono_left nhdsWithin_le_nhds
  have hF : Tendsto (fun z => F z/‖z‖^κ) (𝓝[≠] 0) (𝓝 0) := by
    have ht := dual_radial_first_order_littleO P X hX γ hγ hγ₂ M hM Xc hc
      α₁ α₂ α₃ ξ (p+1) h κ hh hξ hξ1 (by linarith) hslack
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin, hn.eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))]
      with z hz0 hz
    have he := (dual_radial_scale_real_expectation P X hX γ hγ hγ₂ M hM Xc hc
      ν h 1 α₁ α₂ α₃ ξ (p+1) hh hξ hξ1 (by linarith) z hz0 hz.le).2
    simp only [Real.rpow_one, show -(p+1) = -p-1 by ring] at he
    change _ = _
    simp only [F, A, b, he]
    simp_rw [dual_radial_scale_eq_restart γ ν h Xc z hz0]
    simp only [ν, show -(p+1) = -p-1 by ring]
  have hErr (c : ℝ) : Tendsto (fun z => Err c z/‖z‖^κ) (𝓝[≠] 0) (𝓝 0) := by
    have ht := hF.const_mul (p*Real.exp (γ*c)*J₁)
    simp only [mul_zero] at ht
    apply ht.congr
    intro z
    ring
  apply dual_cut_squeeze_tendsto _ _ (fun z => Dfull z/‖z‖^κ)
    (fun c z => Dc c z/‖z‖^κ) (fun c z => Err c z/‖z‖^κ) Cc L (dual_source_full_maximum_increment_tendsto P X hX γ hγ hγ₂ M hM Xc hc
      α₁ α₂ α₃ ξ h hα₁ hreflect hα₂ hα₃ hh hs hshifted hslack hξ hξ1 B Z hData)
    (fun c => by simpa using (hcut c).add (hErr c)) hCoeff
  intro c
  filter_upwards [self_mem_nhdsWithin, hn.eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))]
    with z hz0 hz
  have hz1 : z ≠ 1 := by intro he; simp [he] at hz
  have hb := dual_source_williams_expectation_sandwich P X hX γ hγ hγ₂ M hM Xc hc
    α₁ α₂ α₃ ξ h p c hα₁ hα₂ hα₃ hh hp hξ hξ1 B Z hData z hz0 hz1 hz.le
  have hden : 0 ≤ ‖z‖^κ := Real.rpow_nonneg (norm_nonneg z) _
  refine ⟨div_le_div_of_nonneg_right hb.1 hden, ?_⟩
  have hu := div_le_div_of_nonneg_right hb.2 hden
  simpa [add_div] using hu

/-! Literal copied inner-kernel comparison on the same removed source plane carrier. -/

end DOZZ.Proofs
