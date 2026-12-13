/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.Reflected.SourceRadialJointLaw
public import DOZZ.FourPoint.ReflectedOuter.GammaHalfReflectedOuterLittleO

public section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set TopologicalSpace Topology
open scoped _root_.ENNReal _root_.NNReal

/-! Exact inverse-moment transport of the actual copied radial inner mass. -/

/-! The actual copied radial inverse-moment difference is the signed Williams expectation. -/

theorem reflected_source_copied_radial_signed_expectation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (N : Ω → Measure ℂ) (hN : Measurable N) (hi : IndepFun (originRadialPath Xc) N P)
    (heq : N =ᵐ[P] (fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))))
    (hfin : ∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤)
    (α₁ α₂ α₃ ξ h : ℝ) (hα₁ : α₁ < Q γ)
    (B : Ω → BrownianPath × BrownianPath)
    (hL : IsLateralGMCOf P γ (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)))
    (hData : IsReflectionData P γ α₁ B (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)))
    (Qν : Measure BrownianPath) (hQν : IsNegativeConditionedBrownianLaw (Q γ-α₁) Qν)
    (z : ℂ) (hz0 : z ≠ 0) (T : ℝ≥0) (hcoord : T = -Real.log ‖z‖+h)
    (hr : 0 < ‖z‖^(1-ξ)) (hz : ‖z‖ < ‖z‖^(1-ξ))
    (hT : Real.exp (-T) ≤ ‖z‖^(1-ξ)) (p : ℝ) (hp : 0 ≤ p)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hz1 : z ≠ 1)
    (hzn : ‖z‖ ≤ 1) (hr1 : ‖z‖^(1-ξ) ≤ 1) :
    (∫⁻ ω : Ω × Ω, (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω.1) z ξ+
      ENNReal.ofReal (‖z‖^(γ^2/2))*(∫⁻ x in {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ < Real.exp (-(T : ℝ))},
        ENNReal.ofReal (‖x‖^(-(γ*α₁)))*
          ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc ω.1) x) ∂N ω.2))^(-p) ∂P.prod P).toReal-
      (∫⁻ ω, gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ^(-p) ∂P).toReal =
    ∫ v : Ω × (ℝ × Ω),
      ((gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
        reflected_radial_scale γ (Q γ-α₁) h Xc z v.1*Real.exp (γ*v.2.1)*
          (twoSidedReflectionCutMass γ v.2.1 B
            (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) v.2.2).toReal)^(-p)-
        (gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal^(-p)
      ∂P.prod ((brownianMaximumReferenceLaw (Q γ-α₁)).prod P) := by
  have reflected_source_copied_radial_inverse_moment :
      (∫⁻ ω : Ω × Ω, (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω.1) z ξ+
          ENNReal.ofReal (‖z‖^(γ^2/2))*(∫⁻ x in {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ < Real.exp (-(T : ℝ))},
            ENNReal.ofReal (‖x‖^(-(γ*α₁)))*
              ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc ω.1) x) ∂N ω.2))^(-p) ∂P.prod P) =
        ∫⁻ v : Ω × (ℝ × Ω), (gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ+
          ENNReal.ofReal (reflected_radial_scale γ (Q γ-α₁) h Xc z v.1)*
            (ENNReal.ofReal (Real.exp (γ*v.2.1))*twoSidedReflectionCutMass γ v.2.1 B
              (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) v.2.2))^(-p)
          ∂P.prod ((brownianMaximumReferenceLaw (Q γ-α₁)).prod P) := by
    let _ : IsProbabilityMeasure P := hX.1
    let ν := Q γ-α₁
    let μ := (brownianMaximumReferenceLaw ν).prod P
    let _ : IsProbabilityMeasure (brownianMaximumReferenceLaw ν) :=
      isProbabilityMeasure_brownianMaximumReferenceLaw (sub_pos.mpr hα₁)
    let Y := fun ω => (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ,
      reflected_radial_scale γ ν h Xc z ω)
    let Z := fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)
    let J := fun v : ℝ × Ω => ENNReal.ofReal (Real.exp (γ*v.1))*twoSidedReflectionCutMass γ v.1 B Z v.2
    let F := fun q : (ℝ≥0∞ × ℝ) × ℝ≥0∞ => (q.1.1,ENNReal.ofReal q.1.2*q.2)
    have hF : Measurable F := (measurable_fst.comp measurable_fst).prodMk
      (((measurable_snd.comp measurable_fst).ennreal_ofReal).mul measurable_snd)
    have ho :=
      (reflected_outerMass_measure_measurable γ α₁ α₂ α₃ ξ z).comp_aemeasurable
        (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ₂ M hM)
    have ht := (hc.2.1 0 (-Real.log ‖z‖+h)).aemeasurable
    have hb : AEMeasurable (reflected_radial_scale γ ν h Xc z) P :=
      ((ht.const_mul γ).sub aemeasurable_const).sub aemeasurable_const |>.exp
    have hY : AEMeasurable Y P := ho.prodMk hb
    have hBm := conditionedPair_aemeasurable P B ν hData.1
    have hJ : AEMeasurable J μ :=
      (((measurable_fst.const_mul γ).exp.ennreal_ofReal).aemeasurable).mul (reflected_williams_variable_cut_aemeasurable P (brownianMaximumReferenceLaw ν)
        γ B Z hBm hL.2.2.2.1 hL.2.2.2.2.1)
    have hpack : AEMeasurable (fun v : Ω × (ℝ × Ω) => (Y v.1,J v.2)) (P.prod μ) :=
      (hY.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving).prodMk
        (hJ.comp_quasiMeasurePreserving measurePreserving_snd.quasiMeasurePreserving)
    have hlaw := reflected_source_copied_radial_joint_law P X hX Xc hc hm hcont γ hγ hγ₂ M hM
      N hN hi heq hfin α₁ α₂ α₃ ξ h hα₁ B hL hData Qν hQν z hz0 T hcoord hr hz hT
    have hmap := reflected_map_two_measures_prod_ae P μ Y J hY hJ
    change _ = ((P.map Y).prod (μ.map J)).map F at hlaw
    rw [← hmap,AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hpack] at hlaw
    let U := {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ < Real.exp (-T)}
    have hU0 : U ⊆ ({0})ᶜ := by
      intro x hx
      simpa only [mem_compl_iff,mem_singleton_iff] using norm_pos_iff.mp hx.1
    have hK : Measurable (fun x : ℂ => ENNReal.ofReal (‖x‖^(-(γ*α₁)))) := by fun_prop
    have hI := reflected_copied_region_mass_aemeasurable P (originRadialPath Xc) N
      (originRadialPath_aemeasurable P X Xc hc hcont) hN hfin γ U ((measurableSet_lt measurable_const measurable_norm).inter
        (measurableSet_lt measurable_norm measurable_const)) hU0 _ hK
    have hactual := (ho.comp_quasiMeasurePreserving
      (measurePreserving_fst (μ := P) (ν := P)).quasiMeasurePreserving).prodMk
      ((measurable_const : Measurable (fun _ : Ω × Ω => ENNReal.ofReal (‖z‖^(γ^2/2)))).aemeasurable.mul hI)
    dsimp only [Function.comp_apply,Pi.mul_apply,U] at hactual
    let G := fun v : ℝ≥0∞ × ℝ≥0∞ => (v.1+v.2)^(-p)
    have hG : Measurable G := by fun_prop
    have hiLeft := lintegral_map' hG.aemeasurable hactual
    have hiRight := lintegral_map' hG.aemeasurable (hF.comp_aemeasurable hpack)
    grind
  let _ : IsProbabilityMeasure P := hX.1
  let ν := Q γ-α₁
  let _ : IsProbabilityMeasure (brownianMaximumReferenceLaw ν) :=
    isProbabilityMeasure_brownianMaximumReferenceLaw (sub_pos.mpr hα₁)
  let μ := (brownianMaximumReferenceLaw ν).prod P
  let A := fun ω => gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ
  let b := reflected_radial_scale γ ν h Xc z
  let Z := fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)
  let J := fun v : ℝ × Ω => ENNReal.ofReal (Real.exp (γ*v.1))*twoSidedReflectionCutMass γ v.1 B Z v.2
  obtain ⟨C,_,hC⟩ := reflected_outerMass_inverse_moment_uniform P X hX γ hγ hγ₂ M hM
    α₁ α₂ α₃ p hp
  have he := (reflected_product_inverse_increment_expectation P μ A b J ((reflected_outerMass_measure_measurable γ α₁ α₂ α₃ ξ z).comp_aemeasurable
    (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ₂ M hM)) ((((hc.2.1 0 (-Real.log ‖z‖+h)).aemeasurable.const_mul γ).sub aemeasurable_const).sub aemeasurable_const |>.exp) ((((measurable_fst.const_mul γ).exp.ennreal_ofReal).aemeasurable).mul (reflected_williams_variable_cut_aemeasurable P (brownianMaximumReferenceLaw ν)
      γ B Z (conditionedPair_aemeasurable P B ν hData.1) hL.2.2.2.1 hL.2.2.2.2.1)) ((reflected_source_outerMass_positive_finite_ae P X hX γ hγ hγ₂ M hM
    α₁ α₂ α₃ ξ hα₁ hα₂ hα₃ z hz0 hz1 hzn hr1).mono fun _ hω => hω.2.ne) (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) (by
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae
      (reflected_reflection_mass_positive_finite_ae P γ α₁ B Z hγ hγ₂ hα₁ hData)] with v hv
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top hv.2.ne (twoSidedReflectionCutMass_le_mass γ _ B Z _))) p hp (lt_of_le_of_lt (hC z ξ hzn hr1) ENNReal.ofReal_lt_top)).2.2
  rw [reflected_source_copied_radial_inverse_moment]
  simpa only [A,b,J,Z,ν,μ,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le,
    mul_assoc] using he

/-! Signed Williams expectation bounds on the supplied source and reflection carriers. -/

/-- The actual source inverse moment and actual reflection cut supply the integrated
Williams sandwich. Its bounded-maximum error is the proved source freezing moment. -/
theorem reflected_source_williams_expectation_squeeze
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (α₁ α₂ α₃ ξ h p : ℝ) (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hh : 0 ≤ h) (hp : 0 < p) (hξ : 0 < ξ) (hξ₁ : ξ < 1)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hData : IsReflectionData P γ α₁ B Z)
    (B₀ : Measure BrownianPath) [SFinite B₀] (hB₀ : IsBrownianReal (fun t p => p t) B₀)
    (H : ℝ≥0) (hH : 0 < H)
    (z : ℂ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz : ‖z‖ ≤ 1) :
    let ν := Q γ-α₁
    let A := fun ω => (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
    let b := reflected_radial_scale γ ν h Xc z
    let R := (brownianMaximumReferenceLaw ν).prod P
    let J := fun v => (twoSidedReflectionMass γ B Z v.2).toReal
    let K := fun v => (twoSidedReflectionCutMass γ H B Z v.2).toReal
    let j := fun v => (twoSidedReflectionCutMass γ v.1 B Z v.2).toReal
    let D := fun S => fun v =>
      (A v.1+b v.1*Real.exp (γ*v.2.1)*S v.2)^(-p)-A v.1^(-p)
    Integrable (D j) (P.prod R) ∧
    (∫ v, D J v ∂P.prod R) ≤ (∫ v, D j v ∂P.prod R) ∧
    (∫ v, D j v ∂P.prod R) ≤ (∫ v, D K v ∂P.prod R)+
      p*Real.exp (γ*H)*
        (∫⁻ ω, ENNReal.ofReal (b ω)*gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+1)) ∂P).toReal*
        (∫⁻ ω, twoSidedReflectionMass γ B Z ω ∂P).toReal := by
  let _ : IsProbabilityMeasure P := hX.1
  let ν := Q γ-α₁
  let μ := brownianMaximumReferenceLaw ν
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_brownianMaximumReferenceLaw (sub_pos.mpr hα₁)
  let R := μ.prod P
  let A := fun ω => (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
  let b := reflected_radial_scale γ ν h Xc z
  obtain ⟨hJm,hKm,hjm,hJi,hcuts⟩ := reflected_williams_real_cut_data P μ γ α₁ hγ hγ₂ hα₁
    B Z hData B₀ hB₀ H hH
  obtain ⟨hAp,-,-⟩ := reflected_source_pareto_weights_integrable P X hX γ hγ hγ₂ M hM
    Xc hc ν h p α₁ α₂ α₃ ξ (sub_pos.mpr hα₁) hh hp hξ hξ₁ hα₁ hα₂ hα₃ z hz0 hz1 hz
  have hInv := (reflected_radial_scale_real_expectation P X hX γ hγ hγ₂ M hM Xc hc
    ν h 0 α₁ α₂ α₃ ξ p hh hξ hξ₁ hp.le z hz0 hz).1
  simp only [Real.rpow_zero,one_mul] at hInv
  have hF := reflected_radial_scale_real_expectation P X hX γ hγ hγ₂ M hM Xc hc
    ν h 1 α₁ α₂ α₃ ξ (p+1) hh hξ hξ₁ (by linarith) z hz0 hz
  have hbnd := reflected_williams_expectation_squeeze P R p γ H hp hγ.le A b
    Prod.fst _ _ _ hAp (ae_of_all P fun _ => (Real.exp_pos _).le) hcuts ((reflected_outerMass_measure_measurable γ α₁ α₂ α₃ ξ z).comp_aemeasurable
      (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ₂ M hM)).ennreal_toReal ((((hc.2.1 0 (-Real.log ‖z‖+h)).aemeasurable.const_mul γ).sub aemeasurable_const).sub aemeasurable_const |>.exp)
      measurable_fst.aemeasurable hJm hKm hjm hInv (by
        simpa [Real.rpow_one,show -(p+1) = -p-1 by ring] using hF.1) hJi
  have heJ : (∫ v : ℝ × Ω, (twoSidedReflectionMass γ B Z v.2).toReal ∂R) =
      (∫⁻ ω, twoSidedReflectionMass γ B Z ω ∂P).toReal := by
    have he := integral_prod_mul (fun _ : ℝ => (1 : ℝ))
      (fun ω => (twoSidedReflectionMass γ B Z ω).toReal) (μ := μ) (ν := P)
    simp only [one_mul,integral_const,probReal_univ,smul_eq_mul] at he
    rw [he]
    simpa only [Real.rpow_one,ENNReal.rpow_one] using
      (reflected_reflection_real_moment P γ α₁ 1 B Z hα₁ hData (by
        rw [lt_div_iff₀ (sq_pos_of_pos hγ)]
        nlinarith only [hγ,hγ₂])).2
  rw [show (∫ ω, b ω*A ω^(-p-1) ∂P) =
      (∫⁻ ω, ENNReal.ofReal (b ω)*gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+1)) ∂P).toReal by
    simpa [Real.rpow_one,show -(p+1) = -p-1 by ring] using hF.2,
    heJ] at hbnd
  exact hbnd

/-! Signed Williams expectation bounds on the supplied source and reflection carriers. -/

/-- The exact Williams/Pareto integral identity holds for the actual retained source
parameters. -/
theorem reflected_source_williams_pareto_integral
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (α₁ α₂ α₃ ξ h p : ℝ) (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hh : 0 ≤ h) (hp : 0 < p) (hξ : 0 < ξ) (hξ₁ : ξ < 1)
    (B₀ : Measure BrownianPath) [SFinite B₀] (hB₀ : IsBrownianReal (fun t p => p t) B₀)
    (S : Ω → ℝ) (hS : ∀ᵐ ω ∂P, 0 ≤ S ω) (hSm : AEMeasurable S P)
    (z : ℂ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz : ‖z‖ ≤ 1) :
    let ν := Q γ-α₁
    let A := fun ω => (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
    let b := reflected_radial_scale γ ν h Xc z
    (∫ v : Ω × (ℝ × Ω),
      (A v.1+b v.1*Real.exp (γ*v.2.1)*S v.2.2)^(-p)-A v.1^(-p)
        ∂P.prod ((brownianMaximumReferenceLaw ν).prod P)) =
    ∫ v : Ω × Ω, (∫ w,
      (A v.1+b v.1*S v.2*w)^(-p)-A v.1^(-p) ∂paretoMeasure 1 (2*ν/γ)) ∂P.prod P := by
  let _ : IsProbabilityMeasure P := hX.1
  let ν := Q γ-α₁
  let _ : IsProbabilityMeasure (brownianMaximumReferenceLaw ν) := isProbabilityMeasure_brownianMaximumReferenceLaw (sub_pos.mpr hα₁)
  obtain ⟨hAp,-,-⟩ := reflected_source_pareto_weights_integrable P X hX γ hγ hγ₂ M hM
    Xc hc ν h p α₁ α₂ α₃ ξ (sub_pos.mpr hα₁) hh hp hξ hξ₁ hα₁ hα₂ hα₃ z hz0 hz1 hz
  have hInv := (reflected_radial_scale_real_expectation P X hX γ hγ hγ₂ M hM Xc hc
    ν h 0 α₁ α₂ α₃ ξ p hh hξ hξ₁ hp.le z hz0 hz).1
  simp only [Real.rpow_zero,one_mul] at hInv
  exact reflected_williams_pareto_integral P P B₀ hB₀ γ ν p hγ (sub_pos.mpr hα₁) hp
    (fun ω => (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal) (reflected_radial_scale γ ν h Xc z) S hAp (ae_of_all P fun _ => (Real.exp_pos _).le) hS ((reflected_outerMass_measure_measurable γ α₁ α₂ α₃ ξ z).comp_aemeasurable
      (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ₂ M hM)).ennreal_toReal ((((hc.2.1 0 (-Real.log ‖z‖+h)).aemeasurable.const_mul γ).sub aemeasurable_const).sub aemeasurable_const |>.exp) hSm hInv

/-! Ordered removal of the maximum cutoff in the actual source Williams expectation. -/

/-- The actual variable-last-cut Williams increment has the reflected source coefficient.
The maximum cutoff is removed after the punctured spatial limit, with no uniform cutoff-error
assumption. -/
theorem reflected_source_williams_increment_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (α₁ α₂ α₃ ξ h : ℝ) (hα₁ : α₁ < Q γ) (hreflect : Q γ-α₁ < γ/2)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hh : 0 ≤ h)
    (hs : 2*Q γ+γ/2 < α₁+α₂+α₃) (hξ : 0 < ξ) (hξ₁ : ξ < 1)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hData : IsReflectionData P γ α₁ B Z)
    (B₀ : Measure BrownianPath) [SFinite B₀] (hB₀ : IsBrownianReal (fun t p => p t) B₀) :
    let ν := Q γ-α₁
    let a := 2*ν/γ
    let p := (α₁+α₂+α₃-γ/2-2*Q γ)/γ
    let W := fun z : ℂ => ∫ v : Ω × (ℝ × Ω),
      ((gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
        reflected_radial_scale γ ν h Xc z v.1*Real.exp (γ*v.2.1)*
          (twoSidedReflectionCutMass γ v.2.1 B Z v.2.2).toReal)^(-p)-
        (gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal^(-p)
          ∂P.prod ((brownianMaximumReferenceLaw ν).prod P)
    Tendsto (fun z => W z/‖z‖^(γ*ν)) (𝓝[≠] 0)
      (𝓝 ((a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p)*
        (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-γ/2) α₂ α₃ ^(-(p+a)) ∂P).toReal*
          reflectionBarR P γ α₁ B Z)) := by
  /- The last-cut moment converges to the literal source reflection moment. -/
  have reflected_cut_moment_tendsto :
      Tendsto (fun H : ℝ =>
        (∫⁻ ω, (twoSidedReflectionCutMass γ H B Z ω) ^ (reflectionExponent γ α₁) ∂P).toReal)
        atTop (nhds (reflectionBarR P γ α₁ B Z)) := by
    have ha := reflected_exponent_mem_Ioo γ α₁ hγ hα₁ hreflect
    have hbulk : 1 < 4 / γ ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos hγ)]
      nlinarith only [hγ, hγ₂]
    obtain ⟨C, -, hb⟩ := DOZZ.reflectionMass_lastCut_bound P γ hγ hγ₂
      _ {reflectionExponent γ α₁} isCompact_singleton isCompact_singleton
      _ (by
        intro ν hνmem
        have he := mem_singleton_iff.mp hνmem
        subst ν
        exact ⟨sub_pos.mpr hα₁, hData.1⟩) Z hData.2.1 (fun _ _ => hData.2.2) (by
        grind)
    have hdiff : Tendsto (fun H : ℝ => reflectionBarR P γ α₁ B Z -
        (∫⁻ ω, (twoSidedReflectionCutMass γ H B Z ω) ^ (reflectionExponent γ α₁) ∂P).toReal)
        atTop (nhds 0) := by
      apply squeeze_zero'
      · filter_upwards [eventually_ge_atTop 0] with H hH
        exact (hb _ (mem_singleton _) _ (mem_singleton _) H hH).1
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with H hH
        exact (hb _ (mem_singleton _) _ (mem_singleton _) H hH).2
      · have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop hγ)
        simpa only [Function.comp_def, id_eq, neg_mul, mul_zero] using hexp.const_mul C
    simpa using (tendsto_const_nhds (x := reflectionBarR P γ α₁ B Z)).sub hdiff
  let _ : IsProbabilityMeasure P := hX.1
  let ν := Q γ-α₁
  let a := 2*ν/γ
  let p := (α₁+α₂+α₃-γ/2-2*Q γ)/γ
  let κ := γ*ν
  let c := a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p
  let Λ := (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-γ/2) α₂ α₃ ^(-(p+a)) ∂P).toReal
  let A := fun z ω => (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
  let b := reflected_radial_scale γ ν h Xc
  let W := fun z : ℂ => ∫ v : Ω × (ℝ × Ω),
    (A z v.1+b z v.1*Real.exp (γ*v.2.1)*
      (twoSidedReflectionCutMass γ v.2.1 B Z v.2.2).toReal)^(-p)-A z v.1^(-p) ∂P.prod ((brownianMaximumReferenceLaw ν).prod P)
  let G := fun z : ℂ => ∫ v : Ω × Ω, (∫ w,
    (A z v.1+b z v.1*(twoSidedReflectionMass γ B Z v.2).toReal*w)^(-p)-A z v.1^(-p)
      ∂paretoMeasure 1 a) ∂P.prod P
  let K := fun H : ℝ => fun z : ℂ => ∫ v : Ω × Ω, (∫ w,
    (A z v.1+b z v.1*(twoSidedReflectionCutMass γ H B Z v.2).toReal*w)^(-p)-A z v.1^(-p)
      ∂paretoMeasure 1 a) ∂P.prod P
  let F := fun z => (∫⁻ ω, ENNReal.ofReal (b z ω)*
    gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-(p+1)) ∂P).toReal
  let J := (∫⁻ ω, twoSidedReflectionMass γ B Z ω ∂P).toReal
  let E := fun H z => p*Real.exp (γ*H)*F z*J
  let Lcut := fun H => c*Λ*(∫⁻ ω, twoSidedReflectionCutMass γ H B Z ω ^a ∂P).toReal
  have hp : 0 < p := div_pos (by linarith) hγ
  have hBm := conditionedPair_aemeasurable P B ν hData.1
  have hJm := (twoSidedReflectionMass_aemeasurable_of_lateral P γ B Z hBm hData.2.1).ennreal_toReal
  have hKm (H : ℝ) := (twoSidedReflectionCutMass_aemeasurable P γ H B Z hBm
    hData.2.1.2.2.2.1 hData.2.1.2.2.2.2.1).ennreal_toReal
  have hsmall : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 ∧ z ≠ 1 ∧ ‖z‖ ≤ 1 := by
    have hn : Tendsto (‖·‖) (𝓝[≠] (0 : ℂ)) (𝓝 ‖(0 : ℂ)‖) :=
      (continuous_norm.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,hn.eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))]
      with z hz hzn
    have hz1 : z ≠ 1 := by intro he; simp [he] at hzn
    exact ⟨hz,hz1,hzn.le⟩
  have hsand (H : ℝ) (hH : 0 < H) : ∀ᶠ z : ℂ in 𝓝[≠] 0,
      G z ≤ W z ∧ W z ≤ K H z+E H z := by
    filter_upwards [hsmall] with z hz
    have hbnd := (reflected_source_williams_expectation_squeeze P X hX γ hγ hγ₂ M hM Xc hc
      α₁ α₂ α₃ ξ h p hα₁ hα₂ hα₃ hh hp hξ hξ₁ B Z hData B₀ hB₀
        (Real.toNNReal H) (by simpa using hH)
        z hz.1 hz.2.1 hz.2.2).2
    have heJ := reflected_source_williams_pareto_integral P X hX γ hγ hγ₂ M hM Xc hc
      α₁ α₂ α₃ ξ h p hα₁ hα₂ hα₃ hh hp hξ hξ₁ B₀ hB₀
        (fun ω => (twoSidedReflectionMass γ B Z ω).toReal)
        (ae_of_all P fun _ => ENNReal.toReal_nonneg) hJm z hz.1 hz.2.1 hz.2.2
    have heK := reflected_source_williams_pareto_integral P X hX γ hγ hγ₂ M hM Xc hc
      α₁ α₂ α₃ ξ h p hα₁ hα₂ hα₃ hh hp hξ hξ₁ B₀ hB₀
        (fun ω => (twoSidedReflectionCutMass γ H B Z ω).toReal)
        (ae_of_all P fun _ => ENNReal.toReal_nonneg) (hKm H) z hz.1 hz.2.1 hz.2.2
    simp only [Real.coe_toNNReal H hH.le] at hbnd
    rw [heJ,heK] at hbnd
    exact hbnd
  have hK (H : ℝ) := reflected_source_pareto_cut_increment_tendsto P X hX γ hγ hγ₂ M hM Xc hc
      α₁ α₂ α₃ ξ h H hα₁ hreflect hα₂ hα₃ hh hs hξ hξ₁ B Z hData
  have hL := (reflected_cut_moment_tendsto).const_mul (c*Λ)
  have hF : Tendsto (fun z => F z/‖z‖^κ) (𝓝[≠] 0) (𝓝 0) :=
    (isComplexLittleOAtZero_ofReal_iff (γ*(Q γ-α₁)) _).mp
      (reflected_first_order_radial_error_littleO P X hX γ hγ hγ₂ M hM Xc hc
        α₁ α₂ α₃ ξ h hh hξ hξ₁ hα₁ hreflect hs)
  have hE (H : ℝ) : Tendsto (fun z => E H z/‖z‖^κ) (𝓝[≠] 0) (𝓝 0) := by
    have ht := hF.const_mul (p*Real.exp (γ*H)*J)
    convert ht using 1
    · grind
    · ring
  apply reflected_ordered_cut_squeeze _ _ _
    (fun H z => K H z/‖z‖^κ) _ _ Lcut
    (reflected_source_pareto_increment_tendsto P X hX γ hγ hγ₂ M hM Xc hc
      α₁ α₂ α₃ ξ h hα₁ hreflect hα₂ hα₃ hh hs hξ hξ₁ B Z hData) (fun H _ => hK H) (fun H _ => hE H) hL
  · filter_upwards [hsand 1 zero_lt_one] with z hz
    bound
  · intro H hH
    filter_upwards [hsand H hH] with z hz
    simpa [add_div] using div_le_div_of_nonneg_right hz.2 (Real.rpow_nonneg (norm_nonneg z) κ)

/-! The actual copied spatial kernel has the integrated radial Williams squeeze. -/

theorem reflected_source_copied_kernel_inverse_squeeze
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (N : Ω → Measure ℂ) (hN : Measurable N) (hi : IndepFun (originRadialPath Xc) N P)
    (heq : N =ᵐ[P] (fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))))
    (hfin : ∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤)
    (α₁ α₂ α₃ ξ p R : ℝ) (hp : 0 < p)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (z : ℂ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hzn : ‖z‖ ≤ 1)
    (hr : 0 < ‖z‖^(1-ξ)) (hz : ‖z‖ < ‖z‖^(1-ξ)) (hr1 : ‖z‖^(1-ξ) ≤ 1)
    (T : ℝ≥0) (hR : 0 ≤ R) (hR1 : R < 1)
    (hT : Real.exp (-T) < 1) (hsep : Real.exp (-T) ≤ R*‖z‖) :
    let η := Real.exp (-(T : ℝ))
    let cLo := (1-R)^(γ^2/2)*(1-η)⁻¹^(-|γ*α₂|)
    let cHi := (1+R)^(γ^2/2)*(1-η)⁻¹^|γ*α₂|
    let D := (∫⁻ ω : Ω × Ω, (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω.1) z ξ+
      ENNReal.ofReal (‖z‖^(γ^2/2))*(∫⁻ x in reflected_innerRegion η,
        ENNReal.ofReal (‖x‖^(-(γ*α₁)))*
          ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc ω.1) x) ∂N ω.2))^(-p) ∂P.prod P).toReal-
      (∫⁻ ω, gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ^(-p) ∂P).toReal
    let E := (reflected_copied_separatedMoment P Xc N γ α₁ α₂ α₃ z η (‖z‖^(1-ξ)) p).toReal-
      (∫⁻ ω, gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ^(-p) ∂P).toReal
    max 1 cHi*D ≤ E ∧ E ≤ min 1 cLo*D := by
  let _ : IsProbabilityMeasure P := hX.1
  let η := Real.exp (-(T : ℝ))
  let U := reflected_innerRegion η
  let A := fun ω => gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ
  let I := fun ω : Ω × Ω => ∫⁻ x in U,
    ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)*
      ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc ω.1) x) ∂N ω.2
  let J := fun ω : Ω × Ω => ENNReal.ofReal (‖z‖^(γ^2/2))*(∫⁻ x in U,
    ENNReal.ofReal (‖x‖^(-(γ*α₁)))*
      ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc ω.1) x) ∂N ω.2)
  let cLo := (1-R)^(γ^2/2)*(1-η)⁻¹^(-|γ*α₂|)
  let cHi := (1+R)^(γ^2/2)*(1-η)⁻¹^|γ*α₂|
  have hA :=
    (reflected_outerMass_measure_measurable γ α₁ α₂ α₃ ξ z).comp_aemeasurable
      (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ₂ M hM)
  have hU : MeasurableSet U := (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)
  have hU0 : U ⊆ ({0})ᶜ := by
    intro x hx
    simpa only [mem_compl_iff,mem_singleton_iff] using norm_pos_iff.mp hx.1
  have hAr := originRadialPath_aemeasurable P X Xc hc hcont
  have hbase : (∫⁻ ω : Ω × Ω, A ω.1^(-p) ∂P.prod P) = ∫⁻ ω, A ω^(-p) ∂P := by
    have hf : AEMeasurable (fun ω => A ω^(-p)) ((P.prod P).map Prod.fst) := by
      simpa using hA.pow_const _
    have he := lintegral_map' hf
      (measurable_fst.aemeasurable : AEMeasurable (Prod.fst : Ω × Ω → Ω) (P.prod P))
    rw [(measurePreserving_fst (μ := P) (ν := P)).map_eq] at he
    exact he.symm
  obtain ⟨C,_,hC⟩ := reflected_outerMass_inverse_moment_uniform P X hX γ hγ hγ₂ M hM α₁ α₂ α₃ p hp.le
  have hAfs : ∀ᵐ ω ∂P, 0 < A ω ∧ A ω ≠ ⊤ :=
    (reflected_source_outerMass_positive_finite_ae P X hX γ hγ hγ₂ M hM
      α₁ α₂ α₃ ξ hα₁ hα₂ hα₃ z hz0 hz1 hzn hr1).mono fun _ hω => ⟨hω.1,hω.2.ne⟩
  have hAf : ∀ᵐ ω : Ω × Ω ∂P.prod P, 0 < A ω.1 ∧ A ω.1 ≠ ⊤ :=
    (measurePreserving_fst (μ := P) (ν := P)).quasiMeasurePreserving.ae hAfs
  have hs := reflected_kernel_inverse_expectation_squeeze (P.prod P) (fun ω : Ω × Ω => A ω.1) J I
    (hA.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving) ((measurable_const : Measurable (fun _ : Ω × Ω => ENNReal.ofReal (‖z‖^(γ^2/2)))).aemeasurable.mul
      (reflected_copied_region_mass_aemeasurable P (originRadialPath Xc) N hAr hN hfin γ U hU hU0 _ (by fun_prop))) (reflected_copied_region_mass_aemeasurable
      P (originRadialPath Xc) N hAr hN hfin γ U hU hU0 _
        (reflected_gammaHalfKernel_measurable γ α₁ α₂ α₃ z).ennreal_ofReal)
    p cLo cHi hp (mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hR1) _)
      (Real.rpow_pos_of_pos (inv_pos.mpr (sub_pos.mpr hT)) _)) (mul_pos (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_pos_of_pos (inv_pos.mpr (sub_pos.mpr hT)) _)) hAf (Filter.Eventually.of_forall fun ω => reflected_reinserted_inner_kernel_mass_squeeze
      γ α₁ α₂ α₃ R z (originRadialPath Xc ω.1) (N ω.2) T hR hR1 (norm_pos_iff.mpr hz0) hT hsep) (hbase ▸ lt_of_le_of_lt (hC z ξ hzn hr1) ENNReal.ofReal_lt_top)
  rw [hbase] at hs
  have he := reflected_copied_separatedMoment_source P X hX Xc hc hcont γ hγ hγ₂ M hM
    N hN hi heq hfin α₁ α₂ α₃ ξ η p z hr hz
  simp_rw [add_comm] at he
  dsimp only
  exact he ▸ hs.2.2

/-! Actual spatial buffer expectations at the reflected freezing rate. -/

/-- For a fixed buffer ratio, the actual buffer first-order expectation has the deleted-disk
freezing rate. All random estimates are supplied by the source GMC. -/
theorem reflected_buffer_weight_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ R : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (hα₁ : α₁ < Q γ) (hR : 0 ≤ R)
    (hreflect : Q γ-α₁ < γ/2) (hs : 2*Q γ+γ/2 < α₁+α₂+α₃)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ (z : ℂ) (ξ : ℝ) (U : Set ℂ),
      MeasurableSet U → U ⊆ Metric.ball 0 (‖z‖^(1-ξ)) →
      (∀ x ∈ U, 0 < ‖x‖ ∧ ‖z‖ ≤ R*‖x‖) →
      0 < ‖z‖^(1-ξ) → ‖z‖^(1-ξ) < ε₀ → ‖z‖ ≤ ‖z‖^(1-ξ)/2 →
      (∫⁻ ω, (∫⁻ x in U, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω)*
        gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^
          (-((α₁+α₂+α₃-γ/2-2*Q γ)/γ+1)) ∂P) ≤
      ENNReal.ofReal (C*(‖z‖^(1-ξ))^
        (γ*(Q γ-α₁)+(α₁+γ/2-Q γ)^2/2)) := by
  let q := (α₁+α₂+α₃-γ/2-2*Q γ)/γ+1
  let c := (1+R)^(γ^2/2)*(1/4)^(-q)
  have hc : 0 < c := by positivity
  obtain ⟨C, ε₀, hC, hε₀, hb⟩ := reflected_deleted_disk_weight_bound
    P X M γ α₁ α₂ α₃ hγ hγ₂ hα₁ hreflect hs hX hM
  refine ⟨c*C, ε₀, mul_pos hc hC, hε₀, ?_⟩
  intro z ξ U hU hball hsep hr hr₀ hz
  let r := ‖z‖^(1-ξ)
  have hpoint : ∀ᵐ ω ∂P,
      (∫⁻ x in U, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω)*
        gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^(-q) ≤
      ENNReal.ofReal c*((∫⁻ x in Metric.ball 0 r,
          ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x) ∂M ω)*
        reflectedRetainedZeroMass γ α₁ α₂ α₃ r (M ω)^(-q)) := by
    filter_upwards [gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ₂ M hM 0,
      gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ₂ M hM 1] with ω h0 h1
    have ht := ennreal_rpow_antitone_of_nonpos
      (reflected_outerMass_relative_comparison γ α₁ α₂ α₃ ξ hγ hγ₂ z _ hr hz h0 h1).1
        (neg_nonpos.mpr (reflected_freezing_margins γ α₁ α₂ α₃ hγ hα₁ hreflect hs).2.1.le)
    rw [ennreal_mul_rpow_of_ne_zero_ne_top _ _ (by norm_num : ENNReal.ofReal (1/4 : ℝ) ≠ 0)
      ENNReal.ofReal_ne_top, ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 1/4)] at ht
    refine le_of_le_of_eq (mul_le_mul' (reflected_buffer_mass_upper γ α₁ α₂ α₃ R r hR z (M ω) U hU hball hsep) ht) ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _)]
    ring
  refine le_trans (lintegral_mono_ae hpoint) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_of_le_of_eq (mul_le_mul' le_rfl (hb r hr hr₀)) ?_
  rw [← ENNReal.ofReal_mul hc.le]; congr 1; ring

/-! The literal intermediate spatial buffer has a negligible first-order expectation. -/

/-! Finiteness of the actual first-order buffer expectation before real conversion. -/

/-! The literal full source and separated inverse moments differ by a proved little-o. -/

theorem reflected_source_buffer_inverse_littleO {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ ξ h : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hreflect : Q γ-α₁ < γ/2) (hs : 2*Q γ+γ/2 < α₁+α₂+α₃)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hnear : γ*(Q γ-α₁) < ξ)
    (hfreeze : γ*(Q γ-α₁) < (1-ξ)*(γ*(Q γ-α₁)+(α₁+γ/2-Q γ)^2/2))
    (hh : 0 ≤ h) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    let p := (α₁+α₂+α₃-γ/2-2*Q γ)/γ
    IsComplexLittleOAtZero (γ*(Q γ-α₁)) (fun z : ℂ =>
      ((gammaHalfMoment P M γ α₁ α₂ α₃ p z-
        (reflected_source_separatedMoment P M γ α₁ α₂ α₃ z (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ)) p).toReal : ℝ) : ℂ)) := by
  let p := (α₁+α₂+α₃-γ/2-2*Q γ)/γ
  let E := fun z => (∫⁻ ω, (∫⁻ x in {x : ℂ | Real.exp (-h)*‖z‖ ≤ ‖x‖ ∧ ‖x‖ < ‖z‖^(1-ξ)},
    ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω)*
      gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ^(-(p+1)) ∂P).toReal
  /- For every fixed inner-buffer depth, the literal intermediate annulus has first-order
expectation little-o of the reflected power, under exactly the freezing slack. -/
  have hE :
      IsComplexLittleOAtZero (γ*(Q γ-α₁)) (fun z =>
        ((∫⁻ ω, (∫⁻ x in {x : ℂ | Real.exp (-h)*‖z‖ ≤ ‖x‖ ∧ ‖x‖ < ‖z‖^(1-ξ)},
          ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω)*
          gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^
            (-((α₁+α₂+α₃-γ/2-2*Q γ)/γ+1)) ∂P).toReal : ℂ)) := by
    let e := γ*(Q γ-α₁)+(α₁+γ/2-Q γ)^2/2
    obtain ⟨C, ε₀, hC, hε₀, hb⟩ := reflected_buffer_weight_bound
      P X M γ α₁ α₂ α₃ _ hγ hγ₂ hα₁ (Real.exp_pos h).le hreflect hs hX hM
    apply reflected_outer_rate_littleO _ ξ e 0 C _ hnear hfreeze
    filter_upwards [reflected_outer_cutoff_geometry ξ ε₀ hξ hξ₁ hε₀,
      self_mem_nhdsWithin] with z hz hz0
    let U : Set ℂ := {x | Real.exp (-h)*‖z‖ ≤ ‖x‖ ∧ ‖x‖ < ‖z‖^(1-ξ)}
    have hsep : ∀ x ∈ U, 0 < ‖x‖ ∧ ‖z‖ ≤ Real.exp h*‖x‖ := by
      intro x hx
      refine ⟨(mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hz0)).trans_le hx.1, ?_⟩
      have hh := mul_le_mul_of_nonneg_left hx.1 (Real.exp_pos h).le
      have he : Real.exp h*Real.exp (-h) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
      simpa only [← mul_assoc,he,one_mul] using hh
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.rpow_nonneg hz.1.le _)),zero_mul,zero_add,U,show γ*(Q γ-α₁)+(α₁+γ/2-Q γ)^2/2 = e from rfl] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb z ξ U ((measurableSet_le measurable_const measurable_norm).inter
        (measurableSet_lt measurable_norm measurable_const)) (by
        intro x hx
        simpa only [Metric.mem_ball,dist_zero_right] using hx.2) hsep hz.1 hz.2.2.2.2 hz.2.2.2.1)
  have hb : ∀ᶠ z : ℂ in 𝓝[≠] 0,
      |gammaHalfMoment P M γ α₁ α₂ α₃ p z-
        (reflected_source_separatedMoment P M γ α₁ α₂ α₃ z (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ)) p).toReal| ≤ p*E z := by
    have reflected_spatial_buffer_first_order_eventually_finite :
        ∀ᶠ z : ℂ in 𝓝[≠] 0,
          (∫⁻ ω, (∫⁻ x in {x : ℂ | Real.exp (-h)*‖z‖ ≤ ‖x‖ ∧ ‖x‖ < ‖z‖^(1-ξ)},
            ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω)*
            gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ ^
              (-((α₁+α₂+α₃-γ/2-2*Q γ)/γ+1)) ∂P) < ⊤ := by
      obtain ⟨C, ε₀, _, hε₀, hb⟩ := reflected_buffer_weight_bound
        P X M γ α₁ α₂ α₃ _ hγ hγ₂ hα₁ (Real.exp_pos h).le hreflect hs hX hM
      filter_upwards [reflected_outer_cutoff_geometry ξ ε₀ hξ hξ₁ hε₀,
        self_mem_nhdsWithin] with z hz hz0
      let U : Set ℂ := {x | Real.exp (-h)*‖z‖ ≤ ‖x‖ ∧ ‖x‖ < ‖z‖^(1-ξ)}
      have hsep : ∀ x ∈ U, 0 < ‖x‖ ∧ ‖z‖ ≤ Real.exp h*‖x‖ := by
        intro x hx
        refine ⟨(mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hz0)).trans_le hx.1, ?_⟩
        have hh := mul_le_mul_of_nonneg_left hx.1 (Real.exp_pos h).le
        have he : Real.exp h*Real.exp (-h) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
        simpa only [← mul_assoc,he,one_mul] using hh
      exact lt_of_le_of_lt (hb z ξ U ((measurableSet_le measurable_const measurable_norm).inter
        (measurableSet_lt measurable_norm measurable_const)) (by
        intro x hx
        simpa only [Metric.mem_ball,dist_zero_right] using hx.2) hsep hz.1 hz.2.2.2.2 hz.2.2.2.1) ENNReal.ofReal_lt_top
    filter_upwards [reflected_outer_cutoff_geometry ξ 1 hξ hξ₁ zero_lt_one,(reflected_spatial_buffer_first_order_eventually_finite),self_mem_nhdsWithin]
      with z hz hfin hz0
    have hr1 := hz.2.2.2.2.le
    have hzr : ‖z‖ < ‖z‖^(1-ξ) := by linarith
    have hzn := hzr.trans_le hr1
    exact reflected_source_buffer_inverse_error P X hX γ hγ hγ₂ M hM α₁ α₂ α₃ ξ
      (Real.exp (-h)*‖z‖) p (div_pos (by linarith) hγ) hα₁ hα₂ hα₃ z hz0 (by intro he; simp [he] at hzn) hzn.le hr1 hzr (mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hz0)) ((mul_le_of_le_one_left (norm_nonneg z) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh))).trans hzr.le) hfin
  unfold IsComplexLittleOAtZero at hE ⊢
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg] at hE
  simp only [Complex.norm_real,Real.norm_eq_abs]
  apply squeeze_zero' (Filter.Eventually.of_forall fun z =>
    div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg z) _))
  · filter_upwards [hb] with z hz
    exact div_le_div_of_nonneg_right hz (Real.rpow_nonneg (norm_nonneg z) _)
  · simpa only [p,E,mul_div_assoc,mul_zero] using hE.const_mul p

/-! The actual error from the full source moment to the copied moment combines the buffer and
decorrelation rates. -/

theorem reflected_source_full_copied_littleO
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (N : Ω → Measure ℂ) (hN : Measurable N)
    (hfin : ∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤)
    (hwhole : ∀ (f : ℂ → ℝ≥0∞), Measurable f →
      ∀ G : TwoSidedPath × ℝ≥0∞ → ℝ≥0∞, Measurable G →
      (∫⁻ ω, G (originRadialPath Xc ω, ∫⁻ x in ({0} : Set ℂ)ᶜ, f x ∂M ω) ∂P) =
      ∫⁻ ω, G (originRadialPath Xc ω.1, ∫⁻ x in ({0})ᶜ,
        f x*ENNReal.ofReal (reflected_global_reinsertionWeight γ
          (originRadialPath Xc ω.1) x) ∂N ω.2) ∂P.prod P)
    (hNa : ∀ ρ : ℝ, 0 < ρ → IsAdmissibleGMCVersion P (originLateralChart ρ)
      originLateralPlaneDensity (originLateralCircleRegularization Xc ρ) γ
      (fun ω => (N ω).restrict (originLateralChart ρ)))
    (α₁ α₂ α₃ ξ h : ℝ) (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hreflect : Q γ-α₁ < γ/2) (hs : 2*Q γ+γ/2 < α₁+α₂+α₃)
    (hξ : 0 < ξ) (hξ1 : ξ < 1) (hnear : γ*(Q γ-α₁) < ξ)
    (hfreeze : γ*(Q γ-α₁) < (1-ξ)*(γ*(Q γ-α₁)+(α₁+γ/2-Q γ)^2/2)) (hh : 0 ≤ h) :
    let p := (α₁+α₂+α₃-γ/2-2*Q γ)/γ
    IsComplexLittleOAtZero (γ*(Q γ-α₁)) (fun z : ℂ =>
      ((gammaHalfMoment P M γ α₁ α₂ α₃ p z-
        (reflected_copied_separatedMoment P Xc N γ α₁ α₂ α₃ z
          (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ)) p).toReal : ℝ) : ℂ)) := by
  /- The signed error between the source and copied moments has rate `|z|^ξ`, uniformly over
nonnegative buffer depths, for one specified actual global carrier. Copied and original moments
are both finite. The only analytic hypotheses on this carrier are its proved full source law and
admissible circle-chart realizations; no decorrelation or limiting bound is assumed. -/
  have reflected_source_decorrelation_error_on_carrier (α₁ α₂ α₃ q ξ κ : ℝ) (hq : 0 < q)
      (hξ : 0 < ξ) (hξ1 : ξ < 1) (hslack : κ < ξ) :
      ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 ≤ h →
        (∀ᶠ z : ℂ in nhdsWithin 0 {z | z ≠ 0},
          let original := reflected_source_separatedMoment P M γ α₁ α₂ α₃ z
            (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ)) q
          let copied := reflected_copied_separatedMoment P Xc N γ α₁ α₂ α₃ z
            (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ)) q
          original ≠ ⊤ ∧ copied ≠ ⊤ ∧
            |original.toReal-copied.toReal| ≤ C*‖z‖^ξ) ∧
        IsComplexLittleOAtZero κ (fun z : ℂ =>
          ((reflected_source_separatedMoment P M γ α₁ α₂ α₃ z
            (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ)) q).toReal -
           (reflected_copied_separatedMoment P Xc N γ α₁ α₂ α₃ z
            (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ)) q).toReal : ℂ)) := by
    obtain ⟨C₀,hC₀,hbound⟩ := reflected_source_separated_moment_error
      P X Xc hX hc hm hcont γ hγ hγ₂ M hM N hN hfin hwhole hNa α₁ α₂ α₃ q hq
    let A := γ^2*3/2*(q^2+q)
    have hA : 0 < A := by positivity
    let C := 2*Real.exp 1*A*C₀
    have hn : Tendsto (‖·‖^ξ)
        (nhdsWithin (0 : ℂ) {z | z ≠ 0}) (𝓝 0) := by
      have ht := ((Real.continuous_rpow_const hξ.le).comp continuous_norm).tendsto (0 : ℂ)
      simpa only [Function.comp_def,norm_zero,Real.zero_rpow hξ.ne'] using
        ht.mono_left nhdsWithin_le_nhds
    refine ⟨C,(by positivity),?_⟩
    intro h hh
    have herr : ∀ᶠ z : ℂ in nhdsWithin 0 {z | z ≠ 0},
        let original := reflected_source_separatedMoment P M γ α₁ α₂ α₃ z
          (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ)) q
        let copied := reflected_copied_separatedMoment P Xc N γ α₁ α₂ α₃ z
          (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ)) q
        original ≠ ⊤ ∧ copied ≠ ⊤ ∧ |original.toReal-copied.toReal| ≤ C*‖z‖^ξ := by
      filter_upwards [reflected_outer_cutoff_geometry ξ 1 hξ hξ1 zero_lt_one,
        hn.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)), (by
          have ht := hn.const_mul A
          rw [mul_zero] at ht
          exact (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hz => hz.le),
        self_mem_nhdsWithin] with z hz hp hsmallz hz0
      have hnz := norm_pos_iff.mpr hz0
      let r := ‖z‖^(1-ξ)
      let s := Real.exp (-h)*‖z‖
      have hs : 0 < s := mul_pos (Real.exp_pos _) hnz
      have he : s/r = Real.exp (-h)*‖z‖^ξ := by
        apply (div_eq_iff hz.1.ne').mpr
        dsimp only [s,r]
        rw [mul_assoc, ← Real.rpow_add hnz, add_sub_cancel, Real.rpow_one]
      have hratio := he ▸ mul_le_of_le_one_left (Real.rpow_nonneg hnz.le _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh))
      obtain ⟨ho,hc,herr⟩ := hbound z ξ s hz.2.2.1 (by linarith) hz.1 hz.2.1 hs (hratio.trans hp.le)
      let t := A*(s/r)
      have ht := mul_le_mul_of_nonneg_left hratio hA.le
      rw [show γ^2*(3*(s/‖z‖^(1-ξ)))/2*(q^2+q) = t by
        ring] at herr
      refine ⟨ho,hc,herr.trans ?_⟩
      refine le_trans (mul_le_mul_of_nonneg_right (reflected_comparison_exponential_error_bound t (mul_nonneg hA.le (div_pos hs hz.1).le) (ht.trans hsmallz)) hC₀.le) ?_
      refine le_of_le_of_eq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) hC₀.le) ?_
      ring
    refine ⟨herr,isComplexLittleOAtZero_of_norm_le_power (C := C) hslack ?_⟩
    filter_upwards [herr] with z hz
    simpa [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hz.2.2
  obtain ⟨_,_,herror⟩ := reflected_source_decorrelation_error_on_carrier
    α₁ α₂ α₃ ((α₁+α₂+α₃-γ/2-2*Q γ)/γ) ξ _ (div_pos (by linarith) hγ) hξ hξ1 hnear
  convert DOZZ.Proofs.IsComplexLittleOAtZero.add (reflected_source_buffer_inverse_littleO P X M γ α₁ α₂ α₃ ξ h
    hγ hγ₂ hα₁ hα₂ hα₃ hreflect hs hξ hξ1 hnear hfreeze hh hX hM) (herror h hh).2 using 1
  funext z
  simp only [Complex.ofReal_sub]
  ring

/-! The actual source Williams expectation squeezes the literal full inverse-moment difference. -/

theorem reflected_source_williams_kernel_squeeze
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (N : Ω → Measure ℂ) (hN : Measurable N) (hi : IndepFun (originRadialPath Xc) N P)
    (heq : N =ᵐ[P] (fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))))
    (hfin : ∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤)
    (α₁ α₂ α₃ ξ h : ℝ) (hα₁ : α₁ < Q γ)
    (B : Ω → BrownianPath × BrownianPath)
    (hL : IsLateralGMCOf P γ (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)))
    (hData : IsReflectionData P γ α₁ B (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)))
    (Qν : Measure BrownianPath) (hQν : IsNegativeConditionedBrownianLaw (Q γ-α₁) Qν)
    (p : ℝ) (hp : 0 < p) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hξ : 0 < ξ) (hξ1 : ξ < 1) (hh : 0 < h) :
    let W := fun z : ℂ => ∫ v : Ω × (ℝ × Ω),
      ((gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
        reflected_radial_scale γ (Q γ-α₁) h Xc z v.1*Real.exp (γ*v.2.1)*
          (twoSidedReflectionCutMass γ v.2.1 B
            (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) v.2.2).toReal)^(-p)-
        (gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal^(-p)
      ∂P.prod ((brownianMaximumReferenceLaw (Q γ-α₁)).prod P)
    let E := fun z : ℂ => gammaHalfMoment P M γ α₁ α₂ α₃ p z-
      (reflected_copied_separatedMoment P Xc N γ α₁ α₂ α₃ z
        (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ)) p).toReal
    ∀ᶠ z : ℂ in 𝓝[≠] 0,
      max 1 ((1+Real.exp (-h))^(γ^2/2)*(1-Real.exp (-h)*‖z‖)⁻¹^|γ*α₂|)*W z+E z ≤
        gammaHalfMoment P M γ α₁ α₂ α₃ p z-gammaHalfOuterMoment P M γ α₁ α₂ α₃ p z ξ ∧
      gammaHalfMoment P M γ α₁ α₂ α₃ p z-gammaHalfOuterMoment P M γ α₁ α₂ α₃ p z ξ ≤
        min 1 ((1-Real.exp (-h))^(γ^2/2)*(1-Real.exp (-h)*‖z‖)⁻¹^(-|γ*α₂|))*W z+E z := by
  let R := Real.exp (-h)
  have hR1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
  filter_upwards [reflected_outer_cutoff_geometry ξ 1 hξ hξ1 zero_lt_one,self_mem_nhdsWithin]
    with z hz hz0
  have hn := norm_pos_iff.mpr hz0
  have hr1 := hz.2.2.2.2.le
  have hzr : ‖z‖ < ‖z‖^(1-ξ) := by linarith
  have hzn := hzr.trans_le hr1
  have hz1 : z ≠ 1 := by intro he; simp [he] at hzn
  let T := Real.toNNReal (-Real.log ‖z‖+h)
  have hcoord := Real.coe_toNNReal _
    (add_nonneg (neg_nonneg.mpr (Real.log_nonpos hn.le hzn.le)) hh.le)
  have hη : Real.exp (-T) = R*‖z‖ := by
    rw [hcoord,neg_add,neg_neg,Real.exp_add,Real.exp_log hn,mul_comm]
  have hk := reflected_source_copied_kernel_inverse_squeeze P X hX Xc hc hcont γ hγ hγ₂ M hM
    N hN hi heq hfin α₁ α₂ α₃ ξ p R hp hα₁ hα₂ hα₃ z hz0 hz1 hzn.le hz.1 hzr hr1 T
    (Real.exp_pos _).le hR1 (hη ▸ (mul_le_of_le_one_left hn.le hR1.le).trans_lt hzn) hη.le
  have hw := reflected_source_copied_radial_signed_expectation P X hX Xc hc hm hcont γ hγ hγ₂ M hM
    N hN hi heq hfin α₁ α₂ α₃ ξ h hα₁ B hL hData Qν hQν z hz0 T hcoord hz.1 hzr (hη ▸ (mul_le_of_le_one_left hn.le hR1.le).trans hzr.le) p hp.le
    hα₂ hα₃ hz1 hzn.le hr1
  dsimp only at hk
  conv at hw => lhs; lhs; change (∫⁻ ω : Ω × Ω, (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω.1) z ξ+
    ENNReal.ofReal (‖z‖^(γ^2/2))*(∫⁻ x in reflected_innerRegion (Real.exp (-T)),
      ENNReal.ofReal (‖x‖^(-(γ*α₁)))*
        ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc ω.1) x) ∂N ω.2))^(-p) ∂P.prod P).toReal
  rw [hw,hη] at hk
  dsimp only [R] at hk
  let C := (reflected_copied_separatedMoment P Xc N γ α₁ α₂ α₃ z
    (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ)) p).toReal
  let O := (∫⁻ ω, gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ^(-p) ∂P).toReal
  let F := gammaHalfMoment P M γ α₁ α₂ α₃ p z
  change max 1 ((1+Real.exp (-h))^(γ^2/2)*(1-Real.exp (-h)*‖z‖)⁻¹^|γ*α₂|)*_+(F-C) ≤ F-O ∧
    F-O ≤ min 1 ((1-Real.exp (-h))^(γ^2/2)*(1-Real.exp (-h)*‖z‖)⁻¹^(-|γ*α₂|))*_+(F-C)
  grind

/-! The literal source reflected increment follows by the ordered Williams/kernel squeeze. -/

theorem reflected_source_inner_increment_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (N : Ω → Measure ℂ) (hN : Measurable N)
    (hi : IndepFun (originRadialPath Xc) N P)
    (heq : N =ᵐ[P] (fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))))
    (hfin : ∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤)
    (hwhole : ∀ (f : ℂ → ℝ≥0∞), Measurable f →
      ∀ G : TwoSidedPath × ℝ≥0∞ → ℝ≥0∞, Measurable G →
      (∫⁻ ω, G (originRadialPath Xc ω, ∫⁻ x in ({0} : Set ℂ)ᶜ, f x ∂M ω) ∂P) =
      ∫⁻ ω, G (originRadialPath Xc ω.1, ∫⁻ x in ({0})ᶜ,
        f x*ENNReal.ofReal (reflected_global_reinsertionWeight γ
          (originRadialPath Xc ω.1) x) ∂N ω.2) ∂P.prod P)
    (hNa : ∀ ρ : ℝ, 0 < ρ → IsAdmissibleGMCVersion P (originLateralChart ρ)
      originLateralPlaneDensity (originLateralCircleRegularization Xc ρ) γ
      (fun ω => (N ω).restrict (originLateralChart ρ)))
    (α₁ α₂ α₃ ξ : ℝ) (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hreflect : Q γ-α₁ < γ/2) (hs : 2*Q γ+γ/2 < α₁+α₂+α₃)
    (hξ : 0 < ξ) (hξ1 : ξ < 1) (hnear : γ*(Q γ-α₁) < ξ)
    (hfreeze : γ*(Q γ-α₁) < (1-ξ)*(γ*(Q γ-α₁)+(α₁+γ/2-Q γ)^2/2))
    (B : Ω → BrownianPath × BrownianPath)
    (hL : IsLateralGMCOf P γ (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)))
    (hData : IsReflectionData P γ α₁ B (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)))
    (B₀ : Measure BrownianPath) [SFinite B₀] (hB₀ : IsBrownianReal (fun t p => p t) B₀) :
    let ν := Q γ-α₁
    let a := 2*ν/γ
    let p := (α₁+α₂+α₃-γ/2-2*Q γ)/γ
    Tendsto (fun z : ℂ =>
      (gammaHalfMoment P M γ α₁ α₂ α₃ p z-gammaHalfOuterMoment P M γ α₁ α₂ α₃ p z ξ)/‖z‖^(γ*ν))
      (𝓝[≠] 0) (𝓝 ((a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p)*
        (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-γ/2) α₂ α₃^(-(p+a)) ∂P).toReal*
          reflectionBarR P γ α₁ B (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)))) := by
  let p := (α₁+α₂+α₃-γ/2-2*Q γ)/γ
  let ν := Q γ-α₁
  let a := 2*ν/γ
  let κ := γ*ν
  let Z := fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)
  let L := (a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p)*
    (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-γ/2) α₂ α₃^(-(p+a)) ∂P).toReal*reflectionBarR P γ α₁ B Z
  let W := fun (h : ℝ) (z : ℂ) => ∫ v : Ω × (ℝ × Ω),
    ((gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
      reflected_radial_scale γ ν h Xc z v.1*Real.exp (γ*v.2.1)*
        (twoSidedReflectionCutMass γ v.2.1 B Z v.2.2).toReal)^(-p)-
      (gammaHalfOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal^(-p)
        ∂P.prod ((brownianMaximumReferenceLaw ν).prod P)
  let E := fun (h : ℝ) (z : ℂ) => gammaHalfMoment P M γ α₁ α₂ α₃ p z-
    (reflected_copied_separatedMoment P Xc N γ α₁ α₂ α₃ z
      (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ)) p).toReal
  let Chi := fun h (z : ℂ) => max 1 ((1+Real.exp (-h))^(γ^2/2)*
    (1-Real.exp (-h)*‖z‖)⁻¹^|γ*α₂|)
  let Clo := fun h (z : ℂ) => min 1 ((1-Real.exp (-h))^(γ^2/2)*
    (1-Real.exp (-h)*‖z‖)⁻¹^(-|γ*α₂|))
  let f := fun z : ℂ => (gammaHalfMoment P M γ α₁ α₂ α₃ p z-
    gammaHalfOuterMoment P M γ α₁ α₂ α₃ p z ξ)/‖z‖^κ
  let g := fun h z => Chi h z*(W h z/‖z‖^κ)+E h z/‖z‖^κ
  let k := fun h z => Clo h z*(W h z/‖z‖^κ)+E h z/‖z‖^κ
  let Llo := fun h => max 1 ((1+Real.exp (-h))^(γ^2/2))*L
  let Lhi := fun h => min 1 ((1-Real.exp (-h))^(γ^2/2))*L
  have hp : 0 < p := div_pos (by linarith) hγ
  have hW (h : ℝ) (hh : 0 < h) :=
    reflected_source_williams_increment_tendsto P X hX γ hγ hγ₂ M hM Xc hc
      α₁ α₂ α₃ ξ h hα₁ hreflect hα₂ hα₃ hh.le hs hξ hξ1 B Z hData B₀ hB₀
  have hE (h : ℝ) (hh : 0 < h) : Tendsto (fun z => E h z/‖z‖^κ) (𝓝[≠] 0) (𝓝 0) :=
    (isComplexLittleOAtZero_ofReal_iff κ (E h)).mp
      (reflected_source_full_copied_littleO P X Xc hX hc hm hcont γ hγ hγ₂ M hM
        N hN hfin hwhole hNa α₁ α₂ α₃ ξ h hα₁ hα₂ hα₃ hreflect hs hξ hξ1 hnear hfreeze hh.le)
  have hg (h : ℝ) (hh : 0 < h) : Tendsto (g h) (𝓝[≠] 0) (𝓝 (Llo h)) := by
    have hc := (reflected_kernel_coefficient_spatial_limits γ α₂ h).1.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
    simpa only [g,Llo,add_zero] using (hc.mul (hW h hh)).add (hE h hh)
  have hk (h : ℝ) (hh : 0 < h) : Tendsto (k h) (𝓝[≠] 0) (𝓝 (Lhi h)) := by
    have hc := (reflected_kernel_coefficient_spatial_limits γ α₂ h).2.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
    simpa only [k,Lhi,add_zero] using (hc.mul (hW h hh)).add (hE h hh)
  have hdepth := reflected_kernel_coefficient_depth_limit γ
  have hLlo : Tendsto Llo atTop (𝓝 L) := by
    simpa using hdepth.fst_nhds.mul_const L
  have hLhi : Tendsto Lhi atTop (𝓝 L) := by
    simpa using hdepth.snd_nhds.mul_const L
  have hbound (h : ℝ) (hh : 0 < h) : ∀ᶠ z : ℂ in 𝓝[≠] 0, g h z ≤ f z ∧ f z ≤ k h z := by
    have hQν := hData.1.1.2
    have hb := reflected_source_williams_kernel_squeeze P X hX Xc hc hm hcont γ hγ hγ₂ M hM
      N hN hi heq hfin α₁ α₂ α₃ ξ h hα₁ B hL hData _ hQν p hp hα₂ hα₃ hξ hξ1 hh
    filter_upwards [hb] with z hz
    have hlo := div_le_div_of_nonneg_right hz.1 (Real.rpow_nonneg (norm_nonneg z) κ)
    have hhi := div_le_div_of_nonneg_right hz.2 (Real.rpow_nonneg (norm_nonneg z) κ)
    exact ⟨by grind,
      by grind⟩
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨H,hHa,hH⟩ := ((hLlo.eventually (lt_mem_nhds ha)).and
      (eventually_gt_atTop 0)).exists
    filter_upwards [(hg H hH).eventually (lt_mem_nhds hHa),hbound H hH] with i hi hb
    exact hi.trans_le hb.1
  · intro b hb
    obtain ⟨H,hHb,hH⟩ := ((hLhi.eventually (gt_mem_nhds hb)).and
      (eventually_gt_atTop 0)).exists
    filter_upwards [(hk H hH).eventually (gt_mem_nhds hHb),hbound H hH] with i hi hu
    bound

/-! A regular circle witness usable by both conditional spatial comparison and Williams' law. -/

/-- One regular source circle witness and its literal lateral measure support the entire
reflection family on the supplied probability space, before choosing the fusion parameter. -/
theorem reflected_regular_source_reflection_family
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) :
    ∃ Xc : Ω → ℂ → ℝ → ℝ, ∃ B : ℝ → Ω → BrownianPath × BrownianPath,
      IsCircleAverage P X Xc ∧
      Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2) ∧
      (∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2)) ∧
      IsSourceLateralProjection P X γ M
        (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) ∧
      IsLateralGMCOf P γ (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) ∧
      ∀ α : ℝ, α < Q γ → IsReflectionData P γ α (B α)
        (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) := by
  /- The supplied field and chaos have one regular circle witness whose literal origin path
and literal projection provide the full lateral GMC interface. -/
  have reflected_source_lateral_witness :
      ∃ Xc : Ω → ℂ → ℝ → ℝ,
        IsCircleAverage P X Xc ∧
        Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2) ∧
        (∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2)) ∧
        IsSourceLateralProjection P X γ M
          (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) ∧
        IsLateralGMCOf P γ (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) := by
    obtain ⟨Xc, hc, hm, hcont, hSource, hfin⟩ :=
      equatorGFF_exists_sourceLateralProjection P X hX γ hγ hγ₂ M hM
    refine ⟨Xc, hc, hm, hcont, hSource, hγ, hγ₂, hX.1, lateralProjectedGMC_aemeasurable P γ (originRadialPath Xc) (originRadialPath_aemeasurable P X Xc hc hcont) M
      (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ₂ M hM) hM.1, hfin, ?_, ?_, ?_, ⟨X,M,hSource⟩⟩
    · exact lateralProjectedGMC_translation_law P X Xc hX hc hm hcont γ hγ hγ₂ M hM
    · exact lateralProjectedGMC_reflection_law P X Xc hX hc hcont γ hγ hγ₂ M hM
    · exact fun a b _ => lateralProjectedGMC_interval_intensity P X Xc hX hc hm hcont γ hγ hγ₂ M hM a b
  obtain ⟨Xc, hc, hm, hcont, hSource, hL⟩ :=
    reflected_source_lateral_witness
  obtain ⟨B,hB⟩ := exists_reflectionData_family P X γ M _ hSource hL
  exact ⟨Xc,B,hc,hm,hcont,hSource,hL,hB⟩

/-! The reflected inner limit `DOZZ.gammaHalf_reflected_inner_limit` follows from the actual source
Williams squeeze. -/

/-- Exact reflected coefficient from the inner cluster, in explicit little-o form. -/
theorem _root_.DOZZ.gammaHalf_reflected_inner_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (X : Ω → Distr)
    (γ μ α₁ α₂ α₃ ξ : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (hμ : 0 < μ)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃)
    (hξ : 0 < ξ) (hξ₂ : ξ < 1)
    (hreflect : Q γ - α₁ < γ / 2)
    (hnear : γ * (Q γ - α₁) < min 1 ξ)
    (hfreeze : γ * (Q γ - α₁) <
      (1 - ξ) * (γ * (Q γ - α₁) + (α₁ + γ / 2 - Q γ) ^ 2 / 2))
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    ∃ B : ℝ → Ω → BrownianPath × BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
        IsReflectionData P γ α₁ (B α₁) Z ∧
        let p := (α₁ + α₂ + α₃ - γ / 2 - 2 * Q γ) / γ
        let κ := γ * (Q γ - α₁)
        ∃ r : ℂ → ℂ,
          (∀ z,
            (((gammaHalfMoment P M γ α₁ α₂ α₃ p z -
                gammaHalfOuterMoment P M γ α₁ α₂ α₃ p z ξ) : ℝ) : ℂ) =
              ((((1 / 2 * μ ^ p * γ * (Real.Gamma p)⁻¹ *
                  reflectionR P γ μ α₁ (B α₁) Z *
                  structureConstant P M γ μ (2 * Q γ - α₁ - γ / 2) α₂ α₃ : ℝ) : ℂ) *
                ((‖z‖ ^ κ : ℝ) : ℂ)) + r z)) ∧
            IsComplexLittleOAtZero κ r := by
  let _ : IsProbabilityMeasure P := hX.1
  obtain ⟨Xc,B,hc,hm,hcont,hSource,hL,hB⟩ := reflected_regular_source_reflection_family
    P X hX γ hγ hγ₂ M hM
  let Z := fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)
  have hData := hB α₁ hα₁
  obtain ⟨N,hN,hi,hfin,heq,hNa,hwhole⟩ := reflected_copied_radial_plane_observable
    P X Xc hX hc hm hcont γ hγ hγ₂ M hM
  let B₀ := P.map (fun ω => radialPositiveHalf (originRadialPath Xc ω))
  have hA := originRadialPath_aemeasurable P X Xc hc hcont
  let p := (α₁+α₂+α₃-γ/2-2*Q γ)/γ
  let κ := γ*(Q γ-α₁)
  let a := 2*(Q γ-α₁)/γ
  let C := 1/2*μ^p*γ*(Real.Gamma p)⁻¹*reflectionR P γ μ α₁ (B α₁) Z*
    structureConstant P M γ μ (2*Q γ-α₁-γ/2) α₂ α₃
  have ht := reflected_source_inner_increment_tendsto P X Xc hX hc hm hcont γ hγ hγ₂ M hM
    N hN hi heq hfin hwhole hNa α₁ α₂ α₃ ξ hα₁ hα₂ hα₃ hreflect hs hξ hξ₂
    (hnear.trans_le (min_le_right 1 ξ)) hfreeze (B α₁) hL hData B₀ (radialPositiveHalf_map_isBrownian
      P (originRadialPath Xc) hA (originRadialPath_isBrownian P X Xc hX hc hcont).1)
  have hcoef : (a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p)*
      (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-γ/2) α₂ α₃^(-(p+a)) ∂P).toReal*
        reflectionBarR P γ α₁ (B α₁) Z = C := by
    trans (a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p)*
      reflectionBarR P γ α₁ (B α₁) Z*
        (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-γ/2) α₂ α₃^(-(p+a)) ∂P).toReal
    · ring
    exact reflected_inner_coefficient_eq P M _ Z γ μ α₁ α₂ α₃ hγ hμ hs
  have hLimit : Tendsto (fun z : ℂ =>
      (gammaHalfMoment P M γ α₁ α₂ α₃ p z-gammaHalfOuterMoment P M γ α₁ α₂ α₃ p z ξ)/‖z‖^κ)
      (𝓝[≠] 0) (𝓝 C) := by
    exact hcoef.symm ▸ ht
  let rReal := fun z : ℂ => gammaHalfMoment P M γ α₁ α₂ α₃ p z-
    gammaHalfOuterMoment P M γ α₁ α₂ α₃ p z ξ-C*‖z‖^κ
  have hrem : Tendsto (fun z => rReal z/‖z‖^κ) (𝓝[≠] 0) (𝓝 0) := by
    have hs0 : Tendsto (fun z : ℂ =>
        (gammaHalfMoment P M γ α₁ α₂ α₃ p z-gammaHalfOuterMoment P M γ α₁ α₂ α₃ p z ξ)/‖z‖^κ-C)
        (𝓝[≠] 0) (𝓝 0) := by simpa using hLimit.sub (tendsto_const_nhds (x := C))
    apply hs0.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp [rReal, sub_div,
      mul_div_cancel_right₀ C (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) κ).ne']
  refine ⟨B,Z,hSource,hData,fun z => rReal z,?_,?_⟩
  · intro z
    simp only [rReal, C, Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  · exact (isComplexLittleOAtZero_ofReal_iff κ rReal).mpr hrem

end DOZZ.Proofs
