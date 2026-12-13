/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Correlations.Tails.LocalizationData
public import DOZZ.ShiftEquations.Reflection.EndpointContinuity

public section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set TopologicalSpace Topology
open scoped _root_.ENNReal _root_.NNReal

/-! Uniform leading Williams tails on the original source reflection family. -/

theorem source_williams_tail_uniform
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (Kz : Set ℂ) (hKz : IsCompact Kz) (hz : ∀ z ∈ Kz, 2 ≤ ‖z‖)
    (Kα : Set ℝ) (hKα : IsCompact Kα) (hα : ∀ α ∈ Kα, γ/2 < α ∧ α < Q γ)
    (B : ℝ → Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hZ : IsLateralGMCOf P γ Z) (hData : ∀ α ∈ Kα, IsReflectionData P γ α (B α) Z)
    (b R η a : ℝ) (hb : 0 ≤ b) (hR : 0 < R) (hRbulk : R < 4/γ^2)
    (hη : 0 < η) (ha : η < a) (r : ℝ → ℝ)
    (hr : ∀ α ∈ Kα, 0 < r α ∧ r α ≤ R)
    (hpr : ∀ α ∈ Kα, reflectionExponent γ α+η < (1-a)*r α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Kz, ∀ α ∈ Kα, ∀ f : ℝ, 0 < f → f ≤ b →
      ∀ x : ℝ, 1 ≤ x →
      |(((brownianMaximumReferenceLaw (Q γ-α)).prod (P.prod P))
        {q | ENNReal.ofReal x <
          (ENNReal.ofReal (f*‖z‖^(-4 : ℝ)*Real.exp (γ*Xc q.2.2 z 0-γ^2*Real.log ‖z‖))*
            twoSidedReflectionCutMass γ q.1 (B α) Z q.2.1)*
              ENNReal.ofReal (Real.exp (γ*q.1))}).toReal -
          oneInsertionTailCoefficient γ α z f (reflectionBarR P γ α (B α) Z)*
            x^(-reflectionExponent γ α)| ≤ C*x^(-reflectionExponent γ α-η) := by
  let : IsProbabilityMeasure P := hX.1
  rcases Kα.eq_empty_or_nonempty with he | hn
  · refine ⟨0,le_rfl,?_⟩
    intro z hzk α hαk
    simp [he,mem_empty_iff_false] at hαk
  obtain ⟨αlo,hαlo,hlo⟩ := hKα.exists_isMinOn hn continuous_id.continuousOn
  obtain ⟨αhi,hαhi,hhi⟩ := hKα.exists_isMaxOn hn continuous_id.continuousOn
  let ν₁ := Q γ-αhi
  let ν₂ := Q γ-αlo
  have hν₁ : 0 < ν₁ := sub_pos.mpr (hα αhi hαhi).2
  have hνrange (α : ℝ) (hαk : α ∈ Kα) : ν₁ ≤ Q γ-α ∧ Q γ-α ≤ ν₂ := by
    have h1 := hlo hαk
    have h2 := hhi hαk
    change αlo ≤ α at h1
    change α ≤ αhi at h2
    constructor <;> dsimp [ν₁,ν₂] <;> linarith only [h1,h2]
  let Kν := (Q γ-·) '' Kα
  let Kp := (reflectionExponent γ) '' Kα
  have hKν : IsCompact Kν := hKα.image (continuous_const.sub continuous_id)
  have hKp : IsCompact Kp := hKα.image (by unfold reflectionExponent; fun_prop)
  let Bs := fun ν => B (Q γ-ν)
  have hBs (ν : ℝ) (hνk : ν ∈ Kν) :
      0 < ν ∧ IsTwoSidedConditionedBrownianProcess P (Bs ν) ν := by
    rcases hνk with ⟨α,hαk,rfl⟩
    refine ⟨sub_pos.mpr (hα α hαk).2,?_⟩
    simpa only [Bs,sub_sub_cancel] using (hData α hαk).1
  have hInd (ν : ℝ) (hνk : ν ∈ Kν) : IndepFun (Bs ν) Z P := by
    rcases hνk with ⟨α,hαk,rfl⟩
    simpa only [Bs,sub_sub_cancel] using (hData α hαk).2.2
  have hpK (p : ℝ) (hpk : p ∈ Kp) : 0 < p ∧ p < 4/γ^2 := by
    rcases hpk with ⟨α,hαk,rfl⟩
    exact residue_critical_order_bounds γ α hγ (hα α hαk).1 (hα α hαk).2
  obtain ⟨D,hD,hgap⟩ := reflectionMass_lastCut_bound P γ hγ hγ2 Kν Kp hKν hKp Bs hBs Z hZ hInd hpK
  obtain ⟨L,hL,hPin⟩ := actual_prefactor_moment_uniform P X Xc hX hc Kz hKz hz γ b R hb hR
  obtain ⟨T,hT,hMass⟩ := prefactored_reflection_moment_uniform P X Xc hX hc
    Kz hKz hz γ b R ν₁ ν₂ hγ hb hR hRbulk hν₁ Z hZ
  let C := L.toReal*D+3*T.toReal
  refine ⟨C,by positivity,?_⟩
  intro z hzk α hαk f hf hfb x hx
  let p := reflectionExponent γ α
  let ν := Q γ-α
  have hν : 0 < ν := sub_pos.mpr (hα α hαk).2
  have hp : 0 < p := (hpK p ⟨α,hαk,rfl⟩).1
  have hrα := (hr α hαk).1
  have hpR : p ≤ R := by
    have ha0 := hη.trans ha
    have hprα := hpr α hαk
    have hrR := (hr α hαk).2
    nlinarith only [hprα,ha0,hη,hrα,hrR]
  let S := fun ω => ENNReal.ofReal (f*‖z‖^(-4 : ℝ)*
    Real.exp (γ*Xc ω z 0-γ^2*Real.log ‖z‖))
  have hpin : Measurable (fun ω => Xc ω z 0) :=
    (hc.1 0).comp (measurable_id.prodMk measurable_const)
  have hS : Measurable S := (((hpin.const_mul γ).sub_const _).exp.const_mul _).ennreal_ofReal
  let J₀ := twoSidedReflectionMass γ (B α) Z
  let Jc₀ := fun c ω => twoSidedReflectionCutMass γ c (B α) Z ω
  let J := fun q : Ω × Ω => S q.2*J₀ q.1
  let Jc := fun c (q : Ω × Ω) => S q.2*Jc₀ c q.1
  let A := fun q : ℝ × (Ω × Ω) => Jc q.1 q.2
  have hB := aemeasurable_of_twoSidedConditioned (hData α hαk).1
  have hJ₀ : AEMeasurable J₀ P := twoSidedReflectionMass_aemeasurable_of_lateral P γ (B α) Z hB hZ
  have hJc₀ (c : ℝ) : AEMeasurable (Jc₀ c) P :=
    twoSidedReflectionCutMass_aemeasurable P γ c (B α) Z hB hZ.2.2.2.1 hZ.2.2.2.2.1
  have hJ : AEMeasurable J (P.prod P) :=
    (hS.aemeasurable.comp_quasiMeasurePreserving measurePreserving_snd.quasiMeasurePreserving).mul
      (hJ₀.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving)
  have hJc (c : ℝ) : AEMeasurable (Jc c) (P.prod P) :=
    (hS.aemeasurable.comp_quasiMeasurePreserving measurePreserving_snd.quasiMeasurePreserving).mul
      ((hJc₀ c).comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving)
  have hJcle (c : ℝ) (q : Ω × Ω) : Jc c q ≤ J q :=
    mul_le_mul' le_rfl (twoSidedReflectionCutMass_le_mass γ c _ Z _)
  have hMom (s : ℝ) (hs : 0 < s) (hsR : s ≤ R) : (∫⁻ q, J q^s ∂P.prod P) ≤ T :=
    hMass z hzk f hf.le hfb ν (hνrange α hαk).1 (hνrange α hαk).2 s hs hsR
      _ (hData α hαk).1 (hData α hαk).2.2
  have hJp : (∫⁻ q, J q^p ∂P.prod P) < ⊤ := (hMom p hp hpR).trans_lt hT
  have hJr : (∫⁻ q, J q^(r α) ∂P.prod P) < ⊤ := (hMom _ hrα (hr α hαk).2).trans_lt hT
  have hupper : ∀ᵐ q ∂(brownianMaximumReferenceLaw ν).prod (P.prod P), A q ≤ J q.2 :=
    ae_of_all _ fun q => hJcle _ _
  have hD₀ := (hData α hαk).1.2.1
  have hDL : HasLaw (fun ω => (B α ω).2) (P.map (fun ω => (B α ω).2)) P := ⟨hD₀.1,rfl⟩
  have hDL' := hDL.comp (measurePreserving_fst (μ := P) (ν := P)).hasLaw
  have hD' : IsNegativeConditionedBrownianProcess (P.prod P) (fun q => (B α q.1).2) ν :=
    ⟨hDL'.aemeasurable,by
      erw [hDL'.map_eq]
      exact hD₀.2⟩
  have hlower (c : ℝ) (_hc : 0 ≤ c) :
      ∀ᵐ q ∂(brownianMaximumReferenceLaw ν).prod (P.prod P), c ≤ q.1 → Jc c q.2 ≤ A q := by
    filter_upwards [source_last_exit_mono_prod_ae (P.prod P) ν c hν _ hD'] with q hq
    intro hcq
    exact mul_le_mul' le_rfl (reflection_cut_mass_le_of_last_exit_le γ c _
      _ Z _ (hq hcq))
  have hGap (c : ℝ) (hc0 : 0 ≤ c) :
      (∫⁻ q, J q^p ∂P.prod P).toReal-(∫⁻ q, Jc c q^p ∂P.prod P).toReal ≤
        (L.toReal*D)*Real.exp (-γ*c) := by
    have hSbound := ENNReal.toReal_mono hL.ne (hPin z hzk f hf.le hfb p hp hpR)
    have hG := (hgap ν ⟨α,hαk,rfl⟩ p ⟨α,hαk,rfl⟩ c hc0).2
    simp only [Bs,ν,sub_sub_cancel] at hG
    exact independent_prefactor_moment_gap P P J₀ _ S hJ₀ (hJc₀ c)
      hS.aemeasurable p L.toReal D γ c hp.le hD hSbound hG
  have hmodel := williams_ennreal_model_tail_bound (P.prod P) A J Jc hJ hJc hJcle
    ν γ η a (r α) (L.toReal*D) T.toReal hν hγ hη ha hrα (hpr α hαk)
    (mul_nonneg ENNReal.toReal_nonneg hD) ENNReal.toReal_nonneg hJp hJr
    (ENNReal.toReal_mono hT.ne (hMom _ hrα (hr α hαk).2)) hupper hlower hGap x hx
  have hCoefficient : (∫⁻ q, J q^p ∂P.prod P).toReal =
      oneInsertionTailCoefficient γ α z f (reflectionBarR P γ α (B α) Z) := by
    have hprod : (∫⁻ q, J q^p ∂P.prod P) =
        (∫⁻ ω, J₀ ω^p ∂P)*(∫⁻ ω, S ω^p ∂P) := by
      simp_rw [J,ENNReal.mul_rpow_of_nonneg _ _ hp.le,mul_comm (S _^p)]
      exact lintegral_prod_mul (hJ₀.pow_const p) (hS.aemeasurable.pow_const p)
    rw [hprod,ENNReal.toReal_mul,actual_prefactor_critical_moment P X Xc hX hc z
      (hz z hzk) γ α f hγ.ne' hf]
    change reflectionBarR P γ α (B α) Z*(‖z‖^(-4*α*(Q γ-α))*f^p) = _
    unfold oneInsertionTailCoefficient
    simp only [Real.rpow_eq_pow]
    ring
  change |(((brownianMaximumReferenceLaw ν).prod (P.prod P))
    {q | ENNReal.ofReal x < A q*ENNReal.ofReal (Real.exp (γ*q.1))}).toReal-
    x^(-p)*(∫⁻ q, J q^p ∂P.prod P).toReal| ≤ (L.toReal*D+3*T.toReal)*x^(-p-η) at hmodel
  grind

/-! The uniform Williams estimate for the actual independently prefactored canonical mass. -/

theorem canonical_leading_tail_uniform
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (Kz : Set ℂ) (hKz : IsCompact Kz) (hz : ∀ z ∈ Kz, 2 ≤ ‖z‖)
    (Kα : Set ℝ) (hKα : IsCompact Kα) (hα : ∀ α ∈ Kα, γ/2 < α ∧ α < Q γ)
    (B : ℝ → Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hZ : IsLateralGMCOf P γ Z) (hData : ∀ α ∈ Kα, IsReflectionData P γ α (B α) Z)
    (b R η a : ℝ) (hb : 0 ≤ b) (hR : 0 < R) (hRbulk : R < 4/γ^2)
    (hη : 0 < η) (ha : η < a) (r : ℝ → ℝ)
    (hr : ∀ α ∈ Kα, 0 < r α ∧ r α ≤ R)
    (hpr : ∀ α ∈ Kα, reflectionExponent γ α+η < (1-a)*r α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Kz, ∀ α ∈ Kα, ∀ f : ℝ, 0 < f → f ≤ b →
      ∀ N : Ω → Measure ℂ, IsGMCOf P (translatedField X Xc z) γ N →
      ∀ x : ℝ, 1 ≤ x →
      |((P.prod P) {q | ENNReal.ofReal x <
          ENNReal.ofReal (f*‖z‖^(-4 : ℝ)*Real.exp (γ*Xc q.2 z 0-γ^2*Real.log ‖z‖))*
            localSingularMass N (fun _ => 1) 0 γ α q.1}).toReal -
          oneInsertionTailCoefficient γ α z f (reflectionBarR P γ α (B α) Z)*
            x^(-reflectionExponent γ α)| ≤ C*x^(-reflectionExponent γ α-η) := by
  let : IsProbabilityMeasure P := hX.1
  obtain ⟨C,hC,hbound⟩ := source_williams_tail_uniform P X Xc hX hc γ hγ hγ2
    Kz hKz hz Kα hKα hα B Z hZ hData b R η a hb hR hRbulk hη ha r hr hpr
  refine ⟨C,hC,?_⟩
  intro z hzk α hαk f hf hfb N hN x hx
  let S : Ω → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (f*‖z‖^(-4 : ℝ)*Real.exp (γ*Xc ω z 0-γ^2*Real.log ‖z‖))
  have hS : Measurable S := ((((((hc.1 0).comp (measurable_id.prodMk measurable_const)).const_mul γ).sub_const _).exp).const_mul _).ennreal_ofReal
  let μ := brownianMaximumReferenceLaw (Q γ-α)
  let : IsProbabilityMeasure μ := isProbabilityMeasure_brownianMaximumReferenceLaw
    (sub_pos.mpr (hα α hαk).2)
  have hLead := (hS.comp measurable_snd).aemeasurable.mul
    ((localSingularMass_aemeasurable P (translatedField X Xc z)
      (translated_field_isEquatorGFF P X Xc hX hc z) γ hγ hγ2 N hN
      (fun _ => 1) measurable_const 0 α).comp_quasiMeasurePreserving (measurePreserving_fst (μ := P) (ν := P)).quasiMeasurePreserving)
  change AEMeasurable (fun q : Ω × Ω => S q.2*localSingularMass N (fun _ => 1) 0 γ α q.1) _ at hLead
  have hTail := congrArg (fun ν : Measure ℝ≥0∞ => ν (Ioi (ENNReal.ofReal x))) (prefactored_canonical_source_williams_law P X Xc hX hc hm hcont
    z γ α hγ hγ2 (hα α hαk).2 N hN (B α) Z (hData α hαk) S hS.aemeasurable)
  rw [Measure.map_apply_of_aemeasurable hLead measurableSet_Ioi,
    Measure.map_apply_of_aemeasurable (prefactored_source_williams_mass_aemeasurable P μ γ (B α) Z
      (aemeasurable_of_twoSidedConditioned (hData α hαk).1)
      (hData α hαk).2.1.2.2.2.1 (hData α hαk).2.1.2.2.2.2.1 S hS.aemeasurable) measurableSet_Ioi] at hTail
  change (P.prod P) {q | ENNReal.ofReal x < S q.2*localSingularMass N (fun _ => 1) 0 γ α q.1} =
    (μ.prod (P.prod P)) {q | ENNReal.ofReal x <
      (S q.2.2*twoSidedReflectionCutMass γ q.1 (B α) Z q.2.1)*
        ENNReal.ofReal (Real.exp (γ*q.1))} at hTail
  rw [hTail]
  bound

/-! The original one-insertion estimate from its localized copied law and bounded remainders. -/

theorem oneInsertion_estimate_uniform
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (M : Ω → Measure ℂ) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hM : IsGMCOf P X γ M)
    (Kz : Set ℂ) (hKz : IsCompact Kz) (hz : ∀ z ∈ Kz, 2 ≤ ‖z‖)
    (Kα : Set ℝ) (hKα : IsCompact Kα) (hα : ∀ α ∈ Kα, γ/2 < α ∧ α < Q γ)
    (Family : ℂ → Set (ℂ → ℝ)) (radius supBound derivBound lowerBound : ℝ)
    (hFamily : UniformPositiveC1Family Kz Family radius supBound derivBound lowerBound)
    (B : ℝ → Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hZ : IsLateralGMCOf P γ Z) (hData : ∀ α ∈ Kα, IsReflectionData P γ α (B α) Z)
    (η : ℝ) (hη : 0 < η) (hceil : ∀ α ∈ Kα, η < oneInsertionErrorCeiling γ α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Kz, ∀ α ∈ Kα, ∀ F ∈ Family z, ∀ x : ℝ, 1 ≤ x →
      |(P {ω | ENNReal.ofReal x < localSingularMass M F z γ α ω}).toReal-
        oneInsertionTailCoefficient γ α z (F z) (reflectionBarR P γ α (B α) Z)*
          x^(-reflectionExponent γ α)| ≤ C*x^(-reflectionExponent γ α-η) := by
  let : IsProbabilityMeasure P := hX.1
  rcases Kα.eq_empty_or_nonempty with he | hn
  · refine ⟨0,le_rfl,?_⟩
    intro z hzk α hαk
    simp [he,mem_empty_iff_false] at hαk
  obtain ⟨a,r,R,g,pH,qH,hηa,ha1,hR,hRbulk,hg,hpq,hcuts⟩ :=
    uniform_oneInsertion_cut_moments γ hγ Kα hKα hn hα η hη hceil
  have ha0 := hη.trans hηa
  obtain ⟨αA,hαA,hAmax⟩ := hKα.exists_isMaxOn hn continuous_abs.continuousOn
  let A := |αA|
  have hA (α : ℝ) (hαk : α ∈ Kα) := (le_abs_self α).trans (hAmax hαk)
  have hAmax (α : ℝ) (hαk : α ∈ Kα) :=
    (show |α-1/γ| ≤ |α|+|1/γ| by
      grind).trans
        (add_le_add (hAmax hαk) le_rfl)
  let ρ := min radius 1/2
  have hρ : 0 < ρ := div_pos (lt_min hFamily.1 zero_lt_one) (by norm_num)
  have hρR : ρ ≤ min radius 1 := by dsimp [ρ]; linarith only [lt_min hFamily.1 zero_lt_one]
  obtain ⟨χ,hχc,hχ,hχs,hχone⟩ := localization_bump ρ hρ
  obtain ⟨E,hE,hLead⟩ := canonical_leading_tail_uniform P X Xc hX hc hm hcont
    γ hγ hγ2 Kz hKz hz Kα hKα hα B Z hZ hData supBound R η a hFamily.2.1 hR hRbulk
    hη hηa r (fun α hαk => ⟨(hcuts α hαk).1,(hcuts α hαk).2.1⟩)
    (fun α hαk => (hcuts α hαk).2.2.1)
  obtain ⟨D₁,hD₁,hOrig⟩ := annular_remainder_moment_uniform P X hX γ hγ hγ2 M hM
    Kz hKz (ρ/4) A supBound R (by positivity) (by grind) hFamily.2.1 hR hRbulk
  obtain ⟨D₂,hD₂,hCopy⟩ := total_copied_remainder_uniform P X Xc hX hc γ hγ hγ2 M hM
    Kz hKz hz Family radius supBound derivBound lowerBound hFamily ρ hρ hρR
    A (A+|1/γ|) g R pH qH hg hR hRbulk hpq
  let C := (2+E)*2^(R+η)+E*2^(R+η)+(1+E)*R*2^(R+1)+(D₁.toReal+D₂.toReal)*4^R
  refine ⟨C,(by positivity),?_⟩
  intro z hzk α hαk F hF x hx
  obtain ⟨N,hN,_⟩ := translated_source_gmc_exists P X Xc hX hc z (hz z hzk)
    γ hγ hγ2 M hM
  obtain ⟨hFm,hFb,hFl,_,_⟩ := hFamily.2.2.2.2 z hzk F hF
  have hFz := hFamily.2.2.2.1.trans_le hFl
  have hFzb := (le_abs_self _).trans (hFb z).2
  have hα0 := (div_pos hγ (by norm_num)).le.trans (hα α hαk).1.le
  have hp :=
    (residue_critical_order_bounds γ α hγ (hα α hαk).1 (hα α hαk).2).1
  obtain ⟨hr,hrR,hpr,hmargin⟩ := hcuts α hαk
  have hpR : reflectionExponent γ α ≤ R := by
    nlinarith only [hpr,hr,hrR,ha0,hη]
  have hOrigMoment :=
    hOrig z hzk α _ hα0 (hA α hαk) hr hrR F
      (fun y => ⟨(hFb y).1,(le_abs_self _).trans (hFb y).2⟩)
  have hCopyMoment := hCopy z hzk F hF N hN α _ hα0 (hA α hαk) (hAmax α hαk) hr hrR (hmargin.trans (min_le_right _ _)) (by
    have hi : reflectionExponent γ α+2/γ^2 = 2/γ*(Q γ-(α-1/γ)) := by
      unfold reflectionExponent
      field_simp
      ring
    exact hi.symm ▸ hmargin.trans (min_le_left _ _))
  obtain ⟨hLaw,hLm,hLcm,hEm,hEcm,hSource,hCopied⟩ :=
    localized_insertion_comparison_data P X Xc hX hc hm γ hγ hγ2 M hM
      Kz Family radius supBound derivBound lowerBound hFamily z hzk (hz z hzk) F hF
      N hN α ρ hα0 hρ hρR χ hχc hχ hχs hχone
  let T := fun t => (P {ω | ENNReal.ofReal t < localSingularMass M F z γ α ω}).toReal
  let L := fun t : ℝ => ((P.prod P) {q | ENNReal.ofReal t < canonicalLeading N Xc (F z) z γ α q}).toReal
  let c := oneInsertionTailCoefficient γ α z (F z) (reflectionBarR P γ α (B α) Z)
  have hc0 : 0 ≤ c := by
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg z) _)
      (Real.rpow_nonneg hFz.le _)) ENNReal.toReal_nonneg
  have hL (t : ℝ) (ht : 1 ≤ t) : |L t-c*t^(-reflectionExponent γ α)| ≤ E*t^(-reflectionExponent γ α-η) :=
    hLead z hzk α hαk _ hFz hFzb N hN t ht
  have hT (t : ℝ) (_ : 1 ≤ t) : 0 ≤ T t ∧ T t ≤ 1 := by
    constructor
    · exact ENNReal.toReal_nonneg
    · exact measureReal_le_one
  have hcc : c ≤ 1+E := by
    have ht := (abs_le.mp (hL 1 le_rfl)).1
    have h1 : L 1 ≤ 1 := by
      exact measureReal_le_one
    simp only [Real.one_rpow,mul_one] at ht
    linarith only [ht,h1]
  have hSand (t : ℝ) (ht : 2 ≤ t) :
      let h := t^(1-a)/4
      L (t+h)-D₂.toReal*h^(-r α) ≤ T t ∧
      T t ≤ L (t-2*h)+(D₁.toReal+D₂.toReal)*h^(-r α) := by
    dsimp only
    have hsize := polynomial_shift_size t a ((by norm_num : (1 : ℝ) ≤ 2).trans ht) ha0.le
    have hs := two_space_localization_tail_sandwich P (P.prod P)
      (localSingularMass M F z γ α) (localizedOriginal M χ F z γ α)
      (originalAnnular M F z γ α (ρ/4))
      (canonicalLeading N Xc (F z) z γ α) (localizedCopy N Xc χ F z γ α)
      (copiedRemainder N Xc F z γ α ρ) hLm hLcm hLaw hSource hCopied t
      (t^(1-a)/4) hsize.1.le (by linarith)
    have h₁ := ennreal_power_tail_le_moment P (originalAnnular M F z γ α (ρ/4))
      hEm (r α) (t^(1-a)/4) hr hsize.1 D₁ hD₁ hOrigMoment
    have h₂ := ennreal_power_tail_le_moment (P.prod P) (copiedRemainder N Xc F z γ α ρ)
      hEcm (r α) (t^(1-a)/4) hr hsize.1 D₂ hD₂ hCopyMoment.2
    constructor
    · linarith
    · linarith
  have he : 1+(1+E) = 2+E := by ring
  simpa [T,c,C,he] using uniform_tail_sandwich_bound T L _ R η a _ R c
    _ E D₁.toReal D₂.toReal hp.le hpR hη hηa.le hrR hpr.le hc0 hcc hE
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    hT hL hSand x hx

/-! One source lateral measure and one reflection family for all charges below the Seiberg bound. -/

/-- The source witness required by the uniform one-insertion theorem can be chosen before
the compact charge set and the admissible error exponent. -/
theorem exists_source_reflection_witness
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
      IsSourceLateralProjection P X γ M Z ∧
        ∀ α : ℝ, α < Q γ → IsReflectionData P γ α (B α) Z := by
  obtain ⟨A, hc, hA, hA0, hBp, hBn, hhalves, hZmeas, hAZ, hZ⟩ :=
    equatorGFF_lateral_GMC_decomposition P X M γ hγ hγ2 hX hM
  let Z := fun ω => lateralProjectedGMC γ (A ω) (M ω)
  have hsource : IsSourceLateralProjection P X γ M Z :=
    ⟨hX, hM, A, hc, hA, hA0, hBp, hBn, hhalves, hZmeas, hAZ,
      ae_of_all P (fun _ => rfl)⟩
  obtain ⟨B, hB⟩ := exists_reflectionData_family P X γ M Z hsource hZ
  exact ⟨B, Z, hsource, hB⟩

/-! The uniform one-insertion tail with one source reflection witness chosen before the error exponent. -/

/-- Uniform one-insertion tail asymptotic [KRV, Lemma 7.1] for nonnegative tail multipliers. One
source representation serves every admissible error exponent, and the constant is chosen after that
exponent. -/
theorem _root_.DOZZ.oneInsertion_tail_uniform
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (Kz : Set ℂ) (hKz : IsCompact Kz) (hz : ∀ z ∈ Kz, 2 ≤ ‖z‖)
    (Kα : Set ℝ) (hKα : IsCompact Kα)
    (hα : ∀ α ∈ Kα, γ / 2 < α ∧ α < Q γ)
    (Family : ℂ → Set (ℂ → ℝ)) (radius supBound derivBound lowerBound : ℝ)
    (hFamily : UniformPositiveC1Family Kz Family radius supBound derivBound lowerBound) :
    ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
      IsSourceLateralProjection P X γ M Z ∧
        (∀ α ∈ Kα, IsReflectionData P γ α (B α) Z) ∧
        ∀ η : ℝ, 0 < η → (∀ α ∈ Kα, η < oneInsertionErrorCeiling γ α) →
          ∃ C : ℝ, 0 ≤ C ∧
            ∀ z ∈ Kz, ∀ α ∈ Kα, ∀ F ∈ Family z, ∀ x : ℝ, 1 ≤ x →
              |(P {ω | ENNReal.ofReal x < localSingularMass M F z γ α ω}).toReal -
                oneInsertionTailCoefficient γ α z (F z) (reflectionBarR P γ α (B α) Z) *
                  Real.rpow x (-reflectionExponent γ α)| ≤
                C * Real.rpow x (-reflectionExponent γ α - η) := by
  obtain ⟨B,Z,hsource,hData⟩ := exists_source_reflection_witness P X M γ hγ hγ2 hX hM
  obtain ⟨Xc,hc,_⟩ := hM.2
  obtain ⟨Y,hY,hmY,hcontY,_⟩ := exists_continuous_circleAverage P X Xc hX hc
  refine ⟨B,Z,hsource,fun α hαk => hData α (hα α hαk).2,?_⟩
  intro η hη hceil
  simpa only [Real.rpow_eq_pow] using oneInsertion_estimate_uniform P X Y hX hY hmY hcontY
    M γ hγ hγ2 hM Kz hKz hz Kα hKα hα Family radius supBound derivBound lowerBound hFamily
    B Z (hData _ (by
      unfold Q
      have hpos : 0 < 2/γ := div_pos (by norm_num) hγ
      linarith only [hpos])).2.1 (fun α hαk => hData α (hα α hαk).2) η hη hceil

end DOZZ.Proofs
