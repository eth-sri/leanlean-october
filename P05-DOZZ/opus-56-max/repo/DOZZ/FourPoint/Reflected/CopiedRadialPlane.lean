module

public import DOZZ.FourPoint.Reflected.IndependentRegroup
import Mathlib.Tactic
public import DOZZ.Brownian.Lateral.CircleRegularization
public import DOZZ.Brownian.Lateral.GlobalIndependence
public import DOZZ.Brownian.Lateral.LocalWickIdentification
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.GMC.Construction.GMCMeasurableVersion
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Correlations.ComplexifyNCharges

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace DOZZ.Proofs

/-- Independent radial reinsertion preserves every measurable radial-path and weighted-mass observable on the full
punctured plane, including extended-real masses. -/
theorem reflected_copied_radial_plane_observable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ} (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (hm : Measurable  fun p : Ω ×  ℂ × ℝ  => Xc p.1 p.2.1 p.2.2 ) (hcont : ∀ᵐ ω ∂P, Continuous  fun p : ℂ × ℝ => Xc ω p.1 p.2 ) {γ : ℝ} (hγ : 0 < γ) (hγ₂ : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) :
    ∃ N : Ω → Measure ℂ,
      Measurable N ∧ IndepFun (originRadialPath Xc) N P ∧
      (∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤) ∧
      N =ᵐ[P] (fun ω => (M ω).withDensity
        (lateralRadialWeight γ (originRadialPath Xc ω))) ∧
      (∀ ρ , 0 < ρ → IsAdmissibleGMCVersion P (originLateralChart ρ)
        originLateralPlaneDensity (originLateralCircleRegularization Xc ρ) γ
         fun ω => (N ω).restrict (originLateralChart ρ) ) ∧
      ∀ f, Measurable f → ∀ G , Measurable G →
       ∫⁻ ω, G (originRadialPath Xc ω, ∫⁻ x in  ({0})ᶜ , f x ∂M ω) ∂P  =
      ∫⁻ ω, G (originRadialPath Xc ω.1, ∫⁻ x in  ({0})ᶜ ,
        f x * ENNReal.ofReal (reflected_global_reinsertionWeight γ
          (originRadialPath Xc ω.1) x) ∂N ω.2) ∂P.prod P := by
  let _ : IsProbabilityMeasure P := hX.1
  obtain ⟨N, hNm, hi, hfin, heq, hNa⟩ := (show ∃ N : Ω → Measure ℂ, Measurable N ∧ IndepFun _ N P ∧ (∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤) ∧ N =ᵐ[P] (fun ω => (M ω).withDensity _) ∧ ∀ ρ : ℝ, 0 < ρ → IsAdmissibleGMCVersion P (originLateralChart ρ) originLateralPlaneDensity (originLateralCircleRegularization Xc ρ) γ (fun ω => (N ω).restrict (originLateralChart ρ)) by
      obtain ⟨N, hN, hi, hfin, heq⟩ := (show ∃ N : Ω → Measure ℂ, Measurable N ∧ IndepFun (originRadialPath Xc) N P ∧ (∀ ω K, IsCompact K → K ⊆ ({0} : Set ℂ)ᶜ → N ω K < ⊤) ∧ N =ᵐ[P] (fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))) by
          let A := originRadialPath Xc
          have hA : AEMeasurable A P := originRadialPath_aemeasurable hc hcont
          obtain ⟨M', hM', hMf, hMeq⟩ := equatorGFF_GMC_measurable_version hX hγ hγ₂ hM
          let MF : Ω → FiniteMeasure ℂ := fun ω => ⟨M' ω, hMf ω⟩
          have hMF : Measurable MF := Measurable.subtype_mk hM'
          let N : Ω → Measure ℂ := fun ω => (M' ω).withDensity
            (lateralRadialWeight γ (hA.mk A ω))
          have harg : Measurable (fun ω  => ((γ, _), _)) :=
            ((measurable_const.prodMk hA.measurable_mk).prodMk hMF)
          have hN : Measurable N := by
            change Measurable ((fun p : (ℝ × TwoSidedPath) × FiniteMeasure ℂ =>
              (p.2 : Measure ℂ).withDensity (lateralRadialWeight p.1.1 p.1.2)) ∘
                fun ω : Ω => ((γ, hA.mk ..), MF ω))
            exact measurable_originRadialRemovedGMC_finite.comp harg
          have heq : N =ᵐ[P] (fun ω => (M ω).withDensity _) := (hMeq.and hA.ae_eq_mk).mono fun ω hω =>
                                                                                       congrArg₂ (fun μ a =>
                                                                                         μ.withDensity (lateralRadialWeight γ a)) hω.1.symm hω.2.symm
          refine Exists.intro N ?_
          apply And.intro hN
          apply And.intro
          · exact (originRadialRemovedGMC_indep hX hc γ hm hcont hγ hγ₂ hM).congr
              (by simp) heq.symm
          · apply And.intro
            · intro ω K hK hK0
              let _ := hMf ω
              let f : ℂ → ℝ := fun x => Real.exp (-γ*((AEMeasurable.mk A hA ω) : TwoSidedPath) (-Real.log ‖x‖)+γ*Q γ*|Real.log ‖x‖|)
              have hc : ContinuousOn f K := by
                intro x hx
                have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (by grind)
                fun_prop
              have hi := ContinuousOn.integrableOn_compact hK hc (μ := ((M' ω) : Measure ℂ))
              have he :  ∫⁻ x in K, lateralRadialWeight γ ((AEMeasurable.mk A hA ω) : TwoSidedPath) x ∂((M' ω) : Measure ℂ)  =
                  ∫⁻ x in K, ENNReal.ofReal (f x) ∂((M' ω) : Measure ℂ) := by
                apply setLIntegral_congr_fun hK.measurableSet
                intro x hx
                have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (by grind)
                simp only [lateralRadialWeight, ite_eq_right hx0]
                rfl
              rw [withDensity_apply _ hK.measurableSet, he,
                ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (Real.exp_pos _).le)]
              simp
            assumption)
      refine ⟨N, hN, hi, hfin, heq, ?_⟩
      intro ρ hρ
      let U := originLateralChart ρ
      have hU  := (isOpen_originLateralChart ρ).measurableSet
      obtain ⟨Nc, hNc, _, hcEq⟩ := exists_originLateralChartGMC_radial_removed_identity P hX hc hm hρ hcont hγ hγ₂ hM
      have hEq : Nc =ᵐ[P]  fun ω => (N ω).restrict U  := by
        filter_upwards [hcEq, heq] with ω hω hNω
        grind
      refine ⟨(measurable_measure_restrict hU).comp hN, ?_, ?_, ?_⟩
      · intro ω
        simp_all
      · intro ω K hK hKU
        rw [Measure.restrict_apply hK.measurableSet]
        apply lt_of_le_of_lt (measure_mono inter_subset_left)
        apply hfin ω K hK
        intro x hx
        have hh : 2*ρ < _ := hKU hx
        apply norm_ne_zero_iff.mp <;> grind
      · intro f hfc hfU
        exact TendstoInMeasure.congr' (by simp)
          (by
            filter_upwards [hEq] with ω hω
            grind) (hNc.2.2.2 f hfc hfU))
  refine ⟨N, hNm, hi, hfin, heq, hNa, ?_⟩
  intro f hf G hG
  let U : Set ℂ := ({0})ᶜ
  let _ : LocallyCompactSpace U := (isClosed_singleton ).isOpen_compl.locallyCompactSpace
  let E := CompactExhaustion.choice U
  let K (n : ℕ) := Subtype.val '' E n
  have hK n : IsCompact (K n) := (E.isCompact n).image continuous_subtype_val
  have hKU n : K n ⊆ (({0} : Set ℂ)ᶜ) := by
    grind
  let NF : Ω → ℕ → FiniteMeasure ℂ := fun ω n =>
    ⟨(N ω).restrict (K n), ⟨by simp_all⟩⟩
  have hNF : Measurable NF := Measurable.of_eval fun n => Measurable.subtype_mk
    ((measurable_measure_restrict (hK n).measurableSet).comp hNm)
  let A := originRadialPath Xc
  have hA := originRadialPath_aemeasurable hc hcont
  let F (p : TwoSidedPath × (ℕ → FiniteMeasure ℂ)) := G (p.1, ⨆ n, ∫⁻ x, f x * ENNReal.ofReal (reflected_global_reinsertionWeight γ p.1 x)
                                                        ∂(p.2 n : Measure ℂ))
  have hF : Measurable F := by
    apply hG.comp
    apply measurable_fst.prodMk
    apply Measurable.iSup
    intro n
    exact (measurable_lintegral_finiteMeasure_parameter
      ((hf.comp measurable_snd).mul (ENNReal.measurable_ofReal.comp
        (reflected_global_reinsertionWeight_measurable γ)))).comp
          (measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd))
  have hmass a ω : F (a, NF ω) =
      G (a, ∫⁻ x in (({0} : Set ℂ)ᶜ), f x * ENNReal.ofReal
        (reflected_global_reinsertionWeight γ a x) ∂N ω) := by
    change G (a, ⨆ n, ∫⁻ x in _, _ * ENNReal.ofReal
      (reflected_global_reinsertionWeight γ a x) ∂_) = _
    rw [← setLIntegral_iUnion_of_directed _ (show Monotone K by
        intro n m hnm
        exact image_mono (E.subset hnm)).directed_le, show (⋃ n, K n) = (({0} : Set ℂ)ᶜ) by
        ext x
        constructor
        · rintro ⟨_, ⟨n, rfl⟩, hx⟩
          grind
        · intro hx
          obtain ⟨n, hn⟩ := E.exists_mem _
          exact mem_iUnion.mpr ⟨n, ⟨⟨x, hx⟩, hn, rfl⟩⟩]
  have hid : ∀ᵐ ω ∂P, G (A ω, ∫⁻ x in (({0} : Set ℂ)ᶜ), f x ∂M ω) = F (A ω, NF ω) := by
    filter_upwards [heq] with ω he
    rw [hmass]
    have hw : Measurable (fun x => ENNReal.ofReal (reflected_global_reinsertionWeight γ (A ω) x)) :=
      ENNReal.measurable_ofReal.comp ((reflected_global_reinsertionWeight_measurable γ).comp
        (measurable_const.prodMk measurable_id))
    have hd := lintegral_withDensity_eq_lintegral_mul ((N ω).restrict ((({0})ᶜ))) hw hf
    simp only [Pi.mul_apply, mul_comm] at hd
    rw [← hd, ← restrict_withDensity (by measurability), he,
      reflected_global_reinsertion_measure,
      Measure.restrict_restrict_of_subset (Subset.refl _)]
  have hAc : AEMeasurable (fun ω : _ => A ω.1) (P.prod P) :=
    hA.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving
  have hNc : AEMeasurable (fun ω : _ => NF ω.2) (P.prod P) :=
    hNF.aemeasurable.comp_quasiMeasurePreserving measurePreserving_snd.quasiMeasurePreserving
  calc
    _ = ∫⁻ p, F p ∂(P.map A).prod (P.map NF) := (lintegral_congr_ae hid).trans (by
          rw [← (indepFun_iff_map_prod_eq_prod_map_map hA hNF.aemeasurable).mp (indep_of_indep_of_le_right hi (show @Measurable Ω _
      (MeasurableSpace.comap ..) inferInstance NF by
              let  := MeasurableSpace.comap N inferInstance
              exact Measurable.of_eval fun n => Measurable.subtype_mk
                ((measurable_measure_restrict (hK n).measurableSet).comp (comap_measurable N))).comap_le)]
          exact (lintegral_map' hF.aemeasurable (hA.prodMk hNF.aemeasurable)).symm)
    _ = ∫⁻ ω , F (A ω.1, NF ω.2) ∂P.prod P := by
      rw [← show (P.prod P).map (fun ω  => (A ω.1, NF ω.2)) =
      (P.map A).prod _ by
          have hi' := (indepFun_iff_map_prod_eq_prod_map_map hAc hNc).mp
            (indepFun_prod₀ hA hNF.aemeasurable)
          have hfst : (P.prod P).map (fun ω  => A ω.1) = P.map A := by
            simpa only [Function.comp_def, Measure.map_fst_prod, measure_univ, one_smul] using (AEMeasurable.map_map_of_aemeasurable
                                                                                        (show AEMeasurable A ((P.prod P).map Prod.fst) by
                                                                                          simpa using hA)
                                                                                        measurable_fst.aemeasurable).symm
          have hsnd : (P.prod P).map (fun ω  => NF ω.2) = P.map NF := by
            simpa only [Function.comp_def, Measure.map_snd_prod, measure_univ, one_smul] using (AEMeasurable.map_map_of_aemeasurable
                                                                                        (show AEMeasurable NF ((P.prod P).map Prod.snd) by
                                                                                          fun_prop)
                                                                                        measurable_snd.aemeasurable).symm
          grind]
      exact lintegral_map' hF.aemeasurable (hAc.prodMk hNc)
    _ = _ := lintegral_congr fun ω => hmass (A ω.1) ω.2

end DOZZ.Proofs
