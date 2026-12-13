/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import DOZZ.Brownian.Lateral.ConcentricInversion
public import DOZZ.Brownian.Lateral.LawUniqueness
public import DOZZ.GMC.Moments.InversionAnnularTestLaw
@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Distributions ENNReal NNReal
namespace DOZZ.Proofs

theorem lateralProjectedGMC_reflection_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) :
    P.map (fun ω => (lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)).map
      (fun s : ℝ => -s)) =
    P.map (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) := by
  classical
  let : IsProbabilityMeasure P := hX.1
  let : IsFiniteMeasure gmcReferenceMeasure := ⟨lt_top_iff_ne_top.mpr gmcReferenceMeasure_univ_ne_top⟩
  let N := fun ω => (M ω).map (fun z : ℂ => z⁻¹)
  have hMm := equatorGFF_GMC_aemeasurable P X hX γ hγ hγ2 M hM
  have hNm : AEMeasurable N P := (Measure.measurable_map _ measurable_inv).comp_aemeasurable hMm
  have hNf : ∀ ω, IsFiniteMeasure (N ω) := fun ω =>
    (FiniteMeasure.map (⟨M ω, hM.1 ω⟩ : FiniteMeasure ℂ) (fun x : ℂ => x⁻¹)).2
  have hzero := gmc_atomless_at_zero_of_isGMCOf P X hX γ hγ hγ2 M hM
  have hNzero : ∀ᵐ ω ∂P, N ω {0} = 0 := hzero.mono fun ω hω => by
    change (M ω).map (fun z : ℂ => z⁻¹) {0} = 0
    rw [Measure.map_apply measurable_inv (measurableSet_singleton 0)]
    simpa only [preimage, mem_singleton_iff, inv_eq_zero, ofPred_eq_eq_singleton] using hω
  have htest : ∀ {k l : ℕ} (s : Fin l → ℝ) (f : Fin k → BoundedContinuousFunction ℂ ℝ),
      P.map (fun ω => (fun i => Xc ω 0 (-s i), fun j => ∫ x, f j x ∂N ω)) =
      P.map (fun ω => (fun i => Xc ω 0 (s i), fun j => ∫ x, f j x ∂M ω)) := by
    intro k l s f
    let q := fun n j => f j * gmcInversionCutoff n
    have hqm n j := finiteMeasure_bcf_integral_aemeasurable P M hMm hM.1 (q n j)
    have hqn n j := finiteMeasure_bcf_integral_aemeasurable P N hNm hNf (q n j)
    refine gmc_limit_joint_test_vector_law (fun ω i => Xc ω 0 (-s i)) (fun ω i => Xc ω 0 (s i))
      (AEMeasurable.of_eval fun _ => (hc.2.1 _ _).aemeasurable)
      (AEMeasurable.of_eval fun _ => (hc.2.1 _ _).aemeasurable)
      (fun n ω j => ∫ x, q n j x ∂N ω) (fun n ω j => ∫ x, q n j x ∂M ω)
      (fun ω j => ∫ x, f j x ∂N ω) (fun ω j => ∫ x, f j x ∂M ω)
      (fun n => AEMeasurable.of_eval (hqn n)) (fun n => AEMeasurable.of_eval (hqm n))
      (AEMeasurable.of_eval fun j => finiteMeasure_bcf_integral_aemeasurable P N hNm hNf (f j))
      (AEMeasurable.of_eval fun j => finiteMeasure_bcf_integral_aemeasurable P M hMm hM.1 (f j))
      (fun n => ?_)
      (fun j => tendstoInMeasure_of_tendsto_ae (fun n => (hqn n j).aestronglyMeasurable)
        (hNzero.mono fun ω hω => by let := hNf ω; exact inversion_cutoff_integral_tendsto (N ω) hω (f j)))
      (fun j => tendstoInMeasure_of_tendsto_ae (fun n => (hqm n j).aestronglyMeasurable)
        (hzero.mono fun ω hω => by let := hM.1 ω; exact inversion_cutoff_integral_tendsto (M ω) hω (f j)))
    let U := {x : ℂ | 1 / (2 * ((n : ℝ) + 2)) < ‖x‖ ∧ ‖x‖ < (n : ℝ) + 3}
    have hUopen : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hU : ∀ x ∈ U, 2 * (1 / (4 * ((n : ℝ) + 2))) ≤ ‖x‖ ∧ ‖x‖ ≤ (n : ℝ) + 3 := fun x hx =>
      ⟨by rw [show 2 * (1 / (4 * ((n : ℝ) + 2))) = 1 / (2 * ((n : ℝ) + 2)) by field_simp; norm_num]; exact hx.1.le, hx.2.le⟩
    obtain ⟨g, hg, Z, N', hgap, hmem, hlim, hZ, hN', hNae⟩ :=
      isGMCOf_inversion_annular_version P X hX γ hγ hγ2 M hM Xc hc U hUopen (by positivity) (by positivity) hU
    obtain ⟨A, hA, _, hAae⟩ := isGMCOf_restrict_admissible_version P X hX γ hγ hγ2 M hM Xc hc U hUopen
    have href : logRegularizationReference U (fun x => normPlus x ^ (-4 : ℝ)) = gmcReferenceMeasure.restrict U := by
      rw [logRegularizationReference_restrict_of_subset univ U _ hUopen.measurableSet (subset_univ _)]
      simp only [logRegularizationReference, Measure.restrict_univ, gmcReferenceMeasure]
    let : IsFiniteMeasure (logRegularizationReference U (fun x => normPlus x ^ (-4 : ℝ))) := by rw [href]; infer_instance
    have hlaw := admissibleLogChaos_limit_joint_vector_law_of_fdd P P U (fun x => normPlus x ^ (-4 : ℝ))
      (min (1 / (4 * ((n : ℝ) + 2)) / 2) 1) 1
      (fun ω ε x => Z ω x (Real.log (1 / ε))) (fun ω ε x => Xc ω x (Real.log (1 / ε)))
      hZ (isCircleAverage_admissible P X hX Xc hc U hUopen) γ N' A hN' hA
      (fun ω i => Xc ω 0 (-s i)) (fun ω i => Xc ω 0 (s i))
      (measurable_pi_iff.mpr fun i => (hc.1 (-s i)).comp (measurable_id.prodMk measurable_const))
      (measurable_pi_iff.mpr fun i => (hc.1 (s i)).comp (measurable_id.prodMk measurable_const))
      (fun ε _ _ m xs => inversionCircle_radial_joint_fdd_law P X Xc hX hc Z g hg hgap hmem hlim s
        fun i => (xs i, Real.log (1 / ε)))
      (q n) (fun j => (gmcInversionCutoff_test_annular n (f j)).1)
      (fun j => (gmcInversionCutoff_test_annular n (f j)).2)
    have heq (μ : Measure ℂ) (j : Fin k) : ∫ x, q n j x ∂μ.restrict U = ∫ x, q n j x ∂μ :=
      integral_restrict_eq_integral_of_zero_on_compl μ U hUopen.measurableSet (q n j)
        (boundedContinuousFunction_eq_zero_off_tsupport_subset (q n j) U (gmcInversionCutoff_test_annular n (f j)).2)
    exact (Measure.map_congr (hNae.mono fun ω hω => Prod.ext rfl (funext fun j => by
      change (∫ x, q n j x ∂N' ω) = ∫ x, q n j x ∂N ω; rw [hω, heq]))).symm.trans
      (hlaw.trans (Measure.map_congr (hAae.mono fun ω hω => Prod.ext rfl (funext fun j => by
        change (∫ x, q n j x ∂A ω) = ∫ x, q n j x ∂M ω; rw [← hω, heq]))))
  let A := originRadialPath Xc
  have hA := originRadialPath_aemeasurable P X Xc hc hcont
  have hAr := originReversedRadialPath_aemeasurable P A hA
  have hfdd : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (s : ι → ℚ) (U : κ → Set ℂ), (∀ j, IsOpen (U j)) →
      P.map (fun ω => (fun i => originReversedRadialPath (A ω) (s i : ℝ), fun j => N ω (U j))) =
      P.map (fun ω => (fun i => A ω (s i : ℝ), fun j => M ω (U j))) := by
    intro ι κ _ _ s U hU
    let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    let eκ : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
    let V := fun ω i => Xc ω 0 (-(s (eι i) : ℝ))
    let V' := fun ω i => Xc ω 0 (s (eι i) : ℝ)
    have hV : AEMeasurable V P := AEMeasurable.of_eval fun _ => (hc.2.1 _ _).aemeasurable
    have hV' : AEMeasurable V' P := AEMeasurable.of_eval fun _ => (hc.2.1 _ _).aemeasurable
    let q := fun n j => gmcOpenApprox (U (eκ j)) (hU (eκ j)) n
    let Am := fun ω (j : Fin (Fintype.card κ)) => (N ω (U (eκ j))).toReal
    let Bm := fun ω (j : Fin (Fintype.card κ)) => (M ω (U (eκ j))).toReal
    have hAm : AEMeasurable Am P := AEMeasurable.of_eval fun j =>
      ((Measure.measurable_coe (hU (eκ j)).measurableSet).comp_aemeasurable hNm).ennreal_toReal
    have hBm : AEMeasurable Bm P := AEMeasurable.of_eval fun j =>
      ((Measure.measurable_coe (hU (eκ j)).measurableSet).comp_aemeasurable hMm).ennreal_toReal
    have hqn n j := finiteMeasure_bcf_integral_aemeasurable P N hNm hNf (q n j)
    have hqm n j := finiteMeasure_bcf_integral_aemeasurable P M hMm hM.1 (q n j)
    have hlaw := gmc_limit_joint_test_vector_law V V' hV hV'
      (fun n ω j => ∫ x, q n j x ∂N ω) (fun n ω j => ∫ x, q n j x ∂M ω) Am Bm
      (fun n => AEMeasurable.of_eval (hqn n)) (fun n => AEMeasurable.of_eval (hqm n)) hAm hBm
      (fun n => htest (fun i => (s (eι i) : ℝ)) (q n))
      (fun j => tendstoInMeasure_of_tendsto_ae (fun n => (hqn n j).aestronglyMeasurable)
        (ae_of_all _ fun ω => by let := hNf ω; exact gmcOpenApprox_integral_tendsto (N ω) (U (eκ j)) (hU (eκ j))))
      (fun j => tendstoInMeasure_of_tendsto_ae (fun n => (hqm n j).aestronglyMeasurable)
        (ae_of_all _ fun ω => by let := hM.1 ω; exact gmcOpenApprox_integral_tendsto (M ω) (U (eκ j)) (hU (eκ j))))
    let post := fun v : (Fin (Fintype.card ι) → ℝ) × (Fin (Fintype.card κ) → ℝ) =>
      (fun i : ι => v.1 (eι.symm i), fun j : κ => ENNReal.ofReal (v.2 (eκ.symm j)))
    have hp : Measurable post := by fun_prop
    have hopen : P.map (fun ω => (fun i => Xc ω 0 (-(s i : ℝ)), fun j => N ω (U j))) =
        P.map (fun ω => (fun i => Xc ω 0 (s i : ℝ), fun j => M ω (U j))) := by
      have heA : post ∘ (fun ω => (V ω, Am ω)) = fun ω => (fun i => Xc ω 0 (-(s i : ℝ)), fun j => N ω (U j)) :=
        funext fun ω => Prod.ext (funext fun i => by simp [post, V]) (funext fun j => by
          simp only [post, Am, Function.comp_apply, Equiv.apply_symm_apply]; let := hNf ω; exact ENNReal.ofReal_toReal (measure_ne_top _ _))
      have heB : post ∘ (fun ω => (V' ω, Bm ω)) = fun ω => (fun i => Xc ω 0 (s i : ℝ), fun j => M ω (U j)) :=
        funext fun ω => Prod.ext (funext fun i => by simp [post, V']) (funext fun j => by
          simp only [post, Bm, Function.comp_apply, Equiv.apply_symm_apply]; let := hM.1 ω; exact ENNReal.ofReal_toReal (measure_ne_top _ _))
      calc _ = (P.map (fun ω => (V ω, Am ω))).map post := by
              rw [AEMeasurable.map_map_of_aemeasurable hp.aemeasurable (hV.prodMk hAm), heA]
        _ = (P.map (fun ω => (V' ω, Bm ω))).map post := congrArg (Measure.map post) hlaw
        _ = _ := by rw [AEMeasurable.map_map_of_aemeasurable hp.aemeasurable (hV'.prodMk hBm), heB]
    exact (Measure.map_congr ((originRadialPath_eval_ae hcont).mono fun ω hω =>
      Prod.ext (funext fun i => hω (-(s i : ℝ))) rfl)).trans
      (hopen.trans (Measure.map_congr ((originRadialPath_eval_ae hcont).mono fun ω hω =>
        Prod.ext (funext fun i => (hω (s i : ℝ)).symm) rfl)))
  let RRO := {U : Set ℂ // IsOpen U}
  let Out := TwoSidedPath × FiniteMeasure ℂ
  let code : Out → (ℚ → ℝ) × (RRO → ℝ≥0∞) := fun q => (radialRationalCode q.1, fun U => (q.2 : Measure ℂ) U.1)
  let outN : Ω → Out := fun ω => (originReversedRadialPath (A ω), FiniteMeasure.map ⟨M ω, hM.1 ω⟩ (fun x : ℂ => x⁻¹))
  let outM : Ω → Out := fun ω => (A ω, ⟨M ω, hM.1 ω⟩)
  let mStd : MeasurableSpace Out := inferInstance
  have honStd : AEMeasurable outN P := hAr.prodMk (@AEMeasurable.subtype_mk Ω (Measure ℂ) _ _ N P hNm _ hNf)
  have homStd : AEMeasurable outM P := hA.prodMk (@AEMeasurable.subtype_mk Ω (Measure ℂ) _ _ M P hMm _ hM.1)
  have hcodeStd : Measurable code := (measurable_radialRationalCode.comp measurable_fst).prodMk
    (measurable_pi_iff.mpr fun U => (Measure.measurable_coe U.2.measurableSet).comp (measurable_subtype_coe.comp measurable_snd))
  let mTarget : MeasurableSpace ((ℚ → ℝ) × (RRO → ℝ≥0∞)) := inferInstance
  let mOut := mTarget.comap code
  let : MeasurableSpace Out := mOut
  have hto : @Measurable Out Out mStd mOut id := by rw [measurable_iff_comap_le, MeasurableSpace.comap_id]; exact hcodeStd.comap_le
  have hon : AEMeasurable outN P := @Measurable.comp_aemeasurable Ω Out Out _ mOut P mStd outN id hto honStd
  have hom : AEMeasurable outM P := @Measurable.comp_aemeasurable Ω Out Out _ mOut P mStd outM id hto homStd
  let Cr := measurableCylinders (fun _ : ℚ => ℝ)
  let Cm := measurableCylinders (fun _ : RRO => ℝ≥0∞)
  let Crect := Set.image2 (· ×ˢ ·) Cr Cm
  have hrectgen : MeasurableSpace.generateFrom Crect = mTarget :=
    generateFrom_eq_prod generateFrom_measurableCylinders generateFrom_measurableCylinders
      ⟨fun _ => univ, fun _ => univ_mem_measurableCylinders _, by ext; simp⟩
      ⟨fun _ => univ, fun _ => univ_mem_measurableCylinders _, by ext; simp⟩
  let Cout := Set.preimage code '' Crect
  have hgen : mOut = MeasurableSpace.generateFrom Cout := by
    dsimp only [mOut, Cout]; rw [← hrectgen, MeasurableSpace.comap_generateFrom]
  have hpi : IsPiSystem Cout := by
    rintro S ⟨S', hS', rfl⟩ T ⟨T', hT', rfl⟩ ⟨q, hq⟩
    exact ⟨S' ∩ T', (isPiSystem_measurableCylinders.prod isPiSystem_measurableCylinders) S' hS' T' hT' ⟨code q, hq⟩, (Set.preimage_inter).symm⟩
  have hcode : Measurable code := Measurable.of_comap_le le_rfl
  have hOpenGen : (inferInstance : MeasurableSpace ℂ) = MeasurableSpace.generateFrom {S : Set ℂ | IsOpen S} :=
    BorelSpace.measurable_eq.trans (borel_eq_generateFrom_of_subbasis
      (TopologicalSpace.generateFrom_setOfPred_isOpen (inferInstance : TopologicalSpace ℂ)).symm)
  have hforgetM : Measurable (fun q : Out => (q.2 : Measure ℂ)) := by
    let : ∀ q : Out, IsFiniteMeasure (q.2 : Measure ℂ) := fun q => q.2.2
    exact Measurable.measure_of_isPiSystem hOpenGen isPiSystem_isOpen
      (fun S hS => by simpa only [Function.comp_apply, code] using (measurable_pi_iff.mp (measurable_snd.comp hcode)) ⟨S, hS⟩)
      (by simpa only [Function.comp_apply, code] using (measurable_pi_iff.mp (measurable_snd.comp hcode)) ⟨univ, isOpen_univ⟩)
  have hforgetA : Measurable (fun q : Out => q.1) := by
    simpa only [radialPathFromRationalCode_code] using measurable_radialPathFromRationalCode.comp (measurable_fst.comp hcode)
  have hforget : @Measurable Out Out mOut mStd id := hforgetA.prodMk hforgetM.subtype_mk
  have hLaw : P.map outN = P.map outM := by
    refine MeasureTheory.ext_of_generate_finite Cout hgen hpi (fun S hS => ?_) (by
      simp only [Measure.map_apply_of_aemeasurable hon MeasurableSet.univ,
        Measure.map_apply_of_aemeasurable hom MeasurableSet.univ, preimage_univ])
    rcases hS with ⟨_, ⟨Ar, hAr', Am, hAm', rfl⟩, rfl⟩
    rcases (mem_measurableCylinders Ar).mp hAr' with ⟨sr, Br, hBr, rfl⟩
    rcases (mem_measurableCylinders Am).mp hAm' with ⟨sm, Bm, hBm, rfl⟩
    have hn : AEMeasurable (fun ω => (fun i : sr => originReversedRadialPath (A ω) (i.1 : ℝ), fun j : sm => N ω j.1.1)) P :=
      (AEMeasurable.of_eval fun i => (ContinuousMap.measurable_eval _).comp_aemeasurable hAr).prodMk
        (AEMeasurable.of_eval fun j => (Measure.measurable_coe j.1.2.measurableSet).comp_aemeasurable hNm)
    have hm : AEMeasurable (fun ω => (fun i : sr => A ω (i.1 : ℝ), fun j : sm => M ω j.1.1)) P :=
      (AEMeasurable.of_eval fun i => (ContinuousMap.measurable_eval _).comp_aemeasurable hA).prodMk
        (AEMeasurable.of_eval fun j => (Measure.measurable_coe j.1.2.measurableSet).comp_aemeasurable hMm)
    have hp := congrArg (fun μ => μ (Br ×ˢ Bm)) (hfdd sr sm (fun i => i.1) (fun j => j.1.1) (fun j => j.1.2))
    rw [Measure.map_apply_of_aemeasurable hn (hBr.prod hBm), Measure.map_apply_of_aemeasurable hm (hBr.prod hBm)] at hp
    have hs : MeasurableSet (code ⁻¹' (cylinder sr Br ×ˢ cylinder sm Bm)) := hcode (by
      rw [← hrectgen]
      exact MeasurableSpace.measurableSet_generateFrom (Set.mem_image2_of_mem
        (cylinder_mem_measurableCylinders (α := fun _ : ℚ => ℝ) sr Br hBr)
        (cylinder_mem_measurableCylinders (α := fun _ : RRO => ℝ≥0∞) sm Bm hBm)))
    rw [Measure.map_apply_of_aemeasurable hon hs, Measure.map_apply_of_aemeasurable hom hs]; exact hp
  have hj : @Measure.map Ω Out _ mStd outN P = @Measure.map Ω Out _ mStd outM P := by
    have h := congrArg (@Measure.map Out Out mOut mStd id) hLaw
    rw [@AEMeasurable.map_map_of_aemeasurable Ω Out Out _ mOut mStd P id outN (@Measurable.aemeasurable Out Out mOut mStd id _ hforget) hon,
      @AEMeasurable.map_map_of_aemeasurable Ω Out Out _ mOut mStd P id outM (@Measurable.aemeasurable Out Out mOut mStd id _ hforget) hom] at h
    simpa only [Function.comp_def, id] using h
  let T : Out → Measure ℝ := fun q => lateralProjectedGMC γ q.1 (q.2 : Measure ℂ)
  have hT : @Measurable Out (Measure ℝ) mStd inferInstance T :=
    measurable_lateralProjectedGMC_finite.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have h := (@AEMeasurable.map_map_of_aemeasurable Ω Out (Measure ℝ) _ mStd _ P T outN hT.aemeasurable honStd).symm.trans
    ((congrArg (Measure.map T) hj).trans
      (@AEMeasurable.map_map_of_aemeasurable Ω Out (Measure ℝ) _ mStd _ P T outM hT.aemeasurable homStd))
  change P.map (fun ω => lateralProjectedGMC γ (originReversedRadialPath (originRadialPath Xc ω))
    ((M ω).map (fun x : ℂ => x⁻¹))) = P.map (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) at h
  simpa only [lateralProjectedGMC_reversed_inversion] using h

theorem equatorGFF_lateral_GMC_decomposition
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    ∃ A : Ω → TwoSidedPath,
      (∃ Xc : Ω → ℂ → ℝ → ℝ, IsCircleAverage P X Xc ∧
        ∀ s : ℝ, ∀ᵐ ω ∂P, A ω s = Xc ω 0 s) ∧
      AEMeasurable A P ∧ (∀ᵐ ω ∂P, A ω 0 = 0) ∧
        ProbabilityTheory.IsBrownianReal (fun t ω => A ω (t : ℝ)) P ∧
        ProbabilityTheory.IsBrownianReal (fun t ω => A ω (-(t : ℝ))) P ∧
        IndepFun (fun ω => fun t : ℝ≥0 => A ω (t : ℝ))
          (fun ω => fun t : ℝ≥0 => A ω (-(t : ℝ))) P ∧
        AEMeasurable (fun ω => lateralProjectedGMC γ (A ω) (M ω)) P ∧
        IndepFun (fun ω => A ω) (fun ω => lateralProjectedGMC γ (A ω) (M ω)) P ∧
        IsLateralGMCOf P γ (fun ω =>
          lateralProjectedGMC γ (A ω) (M ω)) := by
  obtain ⟨Xc, hc, hm, hcont, hSource, hfin⟩ :=
    equatorGFF_exists_sourceLateralProjection P X hX γ hγ hγ2 M hM
  let A := originRadialPath Xc
  have hA := originRadialPath_aemeasurable P X Xc hc hcont
  have hB := originRadialPath_isBrownian P X Xc hX hc hcont
  have hZ := lateralProjectedGMC_aemeasurable P γ A hA M
    (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ2 M hM) hM.1
  exact ⟨A, ⟨Xc, hc, fun s => (originRadialPath_eval_ae hcont).mono fun ω hω => hω s⟩,
    hA, originRadialPath_zero_ae P X Xc hc hcont, hB.1, hB.2,
    originRadialPath_halves_indep P X Xc hX hc hcont, hZ,
    lateralProjectedGMC_indep P X Xc hX hc hm hcont γ hγ hγ2 M hM,
    ⟨hγ, hγ2, hX.1, hZ, hfin,
      fun t => lateralProjectedGMC_translation_law P X Xc hX hc hm hcont γ hγ hγ2 M hM t,
      lateralProjectedGMC_reflection_law P X Xc hX hc hcont γ hγ hγ2 M hM,
      fun a b _ => lateralProjectedGMC_interval_intensity P X Xc hX hc hm hcont γ hγ hγ2 M hM a b,
      ⟨X, M, hSource⟩⟩⟩

end DOZZ.Proofs
