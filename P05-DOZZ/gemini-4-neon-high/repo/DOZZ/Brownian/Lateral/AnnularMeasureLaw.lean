/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import DOZZ.Brownian.Lateral.DilationLaw
public import DOZZ.GMC.Moments.InversionMeasureLaw
public import DOZZ.Brownian.LateralLocalFiniteness
@[expose] public section
open Filter MeasureTheory Set
open scoped Topology Distributions ENNReal
namespace DOZZ.Proofs

theorem finiteMeasure_bcf_integral_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Measure ℂ) (hM : AEMeasurable M P)
    (hfin : ∀ ω, IsFiniteMeasure (M ω)) (f : BoundedContinuousFunction ℂ ℝ) :
    AEMeasurable (fun ω => ∫ x, f x ∂M ω) P := by
  let : ∀ ω, IsFiniteMeasure (M ω) := hfin
  have hp := (Measure.measurable_lintegral
    (BoundedContinuousFunction.measurable_coe_ennreal_comp f.nnrealPart)).comp_aemeasurable hM
  have hn := (Measure.measurable_lintegral
    (BoundedContinuousFunction.measurable_coe_ennreal_comp (-f).nnrealPart)).comp_aemeasurable hM
  simpa only [BoundedContinuousFunction.integral_eq_integral_nnrealPart_sub,
    BoundedContinuousFunction.toReal_lintegral_coe_eq_integral, Function.comp_def, Pi.sub_apply] using
    hp.ennreal_toReal.sub hn.ennreal_toReal

theorem lateralProjectedGMC_translation_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (t : ℝ) :
    P.map (fun ω => (lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)).map
      (fun s : ℝ => s + t)) =
    P.map (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) := by
  classical
  let : IsProbabilityMeasure P := hX.1
  let F := fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))
  let c := Real.exp (-t)
  have hcpos : 0 < c := Real.exp_pos _
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hcpos.ne'
  have hs : Measurable (fun x : ℂ => (c : ℂ) * x) := by fun_prop
  have hr : Measurable (fun x : ℂ => -Real.log ‖x‖) := by fun_prop
  have hF := originRadialRemovedGMC_aemeasurable P γ _
    (originRadialPath_aemeasurable P X Xc hc hcont) M
    (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ2 M hM) hM.1
  let N := fun ω => (F ω).map (fun x : ℂ => (c : ℂ) * x)
  have hN : AEMeasurable N P := (Measure.measurable_map _ hs).comp_aemeasurable hF
  have hFfin : ∀ ω K, IsCompact K → (0 : ℂ) ∉ K → F ω K < ⊤ := fun ω K hK hzero => by
    let : IsFiniteMeasure (M ω) := hM.1 ω
    have hrc : ContinuousOn (fun x : ℂ => -Real.log ‖x‖) K :=
      (continuous_norm.continuousOn.log fun x hx => norm_ne_zero_iff.mpr fun h => hzero (h ▸ hx)).neg
    obtain ⟨a, ha⟩ := (hK.image_of_continuousOn hrc).bddBelow
    obtain ⟨b, hb⟩ := (hK.image_of_continuousOn hrc).bddAbove
    calc F ω K ≤ F ω ((fun x : ℂ => -Real.log ‖x‖) ⁻¹' Icc a b) :=
          measure_mono fun x hx => ⟨ha ⟨x, hx, rfl⟩, hb ⟨x, hx, rfl⟩⟩
      _ = lateralProjectedGMC γ (originRadialPath Xc ω) (M ω) (Icc a b) :=
          (Measure.map_apply hr measurableSet_Icc).symm
      _ < ⊤ := lateralProjectedGMC_Icc_ne_top γ _ (M ω) a b
  have hFzero : ∀ ω, F ω {0} = 0 := fun ω => originRadialRemovedGMC_origin γ _ _
  have hNlf : ∀ ω, N ω {0} = 0 ∧ ∀ K, IsCompact K → (0 : ℂ) ∉ K → N ω K < ⊤ := fun ω => by
    refine ⟨?_, fun K hK hz => ?_⟩
    · rw [Measure.map_apply hs (measurableSet_singleton 0)]
      simpa only [preimage, mem_singleton_iff, mul_eq_zero, hc0, false_or, ofPred_eq_eq_singleton] using hFzero ω
    · rw [Measure.map_apply hs hK.measurableSet]
      exact hFfin ω _ ((Homeomorph.mulLeft₀ (c : ℂ) hc0).isCompact_preimage.mpr hK)
        (by simpa only [mem_preimage, mul_zero] using hz)
  have hrest_eq : ∀ (μ : Measure ℂ) (K : Set ℂ), MeasurableSet K → ∀ (f : ℂ → ℝ),
      (∀ x, x ∉ K → f x = 0) → ∫ x, f x ∂μ.restrict K = ∫ x, f x ∂μ := fun μ K hK f hf => by
    rw [← integral_indicator hK]
    exact integral_congr_ae (ae_of_all _ fun x => by by_cases hx : x ∈ K <;> simp [hx, hf])
  have htsupp : ∀ (U : Set ℂ) (hU : IsOpen U) (n : ℕ),
      tsupport (gmcOpenApprox U hU n : ℂ → ℝ) ⊆ closure U := fun U hU n =>
    closure_mono fun x hx => by
      by_contra h
      exact hx (by
        have hu : U ≠ univ := fun hu => h (hu ▸ mem_univ x)
        simp [gmcOpenApprox, hu, Metric.infDist_zero_of_mem (show x ∈ Uᶜ from h)])
  have htest_meas : ∀ (G : Ω → Measure ℂ), AEMeasurable G P →
      (∀ ω K, IsCompact K → (0 : ℂ) ∉ K → G ω K < ⊤) →
      ∀ (f : BoundedContinuousFunction ℂ ℝ), HasCompactSupport (f : ℂ → ℝ) →
      (0 : ℂ) ∉ tsupport (f : ℂ → ℝ) → AEMeasurable (fun ω => ∫ x, f x ∂G ω) P :=
    fun G hG hGf f hfc hz => by
      let K := tsupport (f : ℂ → ℝ)
      have hK : MeasurableSet K := (isClosed_tsupport _).measurableSet
      have hGr : AEMeasurable (fun ω => (G ω).restrict K) P :=
        (measurable_measure_restrict K hK).comp_aemeasurable hG
      have he ω : (∫ x, f x ∂(G ω).restrict K) = ∫ x, f x ∂G ω :=
        hrest_eq _ K hK f fun x hx => image_eq_zero_of_notMem_tsupport hx
      simpa only [he] using finiteMeasure_bcf_integral_aemeasurable P _ hGr
        (fun ω => ⟨by rw [Measure.restrict_apply_univ]; exact hGf ω K hfc hz⟩) f
  have hopen_lim : ∀ (μ : Measure ℂ) (U : Set ℂ) (hU : IsOpen U), μ (closure U) < ⊤ →
      Tendsto (fun n => ∫ x, gmcOpenApprox U hU n x ∂μ) atTop (𝓝 (μ U).toReal) :=
    fun μ U hU hfin => by
      let : IsFiniteMeasure (μ.restrict (closure U)) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
      have he n := hrest_eq μ (closure U) isClosed_closure.measurableSet (gmcOpenApprox U hU n)
        fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (htsupp U hU n h)
      have hmass : μ.restrict (closure U) U = μ U := by
        rw [Measure.restrict_apply hU.measurableSet, inter_eq_left.mpr subset_closure]
      simpa only [he, hmass] using gmcOpenApprox_integral_tendsto (μ.restrict (closure U)) U hU
  have htest : ∀ {m : ℕ} (f : Fin m → BoundedContinuousFunction ℂ ℝ),
      (∀ j, HasCompactSupport (f j : ℂ → ℝ)) → (∀ j, (0 : ℂ) ∉ tsupport (f j : ℂ → ℝ)) →
      P.map (fun ω j => ∫ x, f j x ∂N ω) = P.map (fun ω j => ∫ x, f j x ∂F ω) := by
    intro m f hfc hfzero
    have he ω j : (∫ x, f j x ∂N ω) = ∫ x, f j (c * x) ∂F ω :=
      integral_map hs.aemeasurable (f j).continuous.aestronglyMeasurable
    simp_rw [he]
    let e := Homeomorph.mulLeft₀ (c : ℂ) hc0
    let T := ⋃ j, tsupport (f j : ℂ → ℝ)
    have hT : IsCompact T := isCompact_iUnion hfc
    have hTzero : (0 : ℂ) ∉ T := fun h => by obtain ⟨j, hj⟩ := mem_iUnion.mp h; exact hfzero j hj
    let K := e ⁻¹' T
    have hK : IsCompact K := e.isCompact_preimage.mpr hT
    have hKzero : (0 : ℂ) ∉ K := by simpa only [K, mem_preimage, e, Homeomorph.coe_mulLeft₀, mul_zero] using hTzero
    obtain ⟨ρ, hρ, hKU⟩ : ∃ ρ : ℝ, 0 < ρ ∧ K ⊆ originLateralChart ρ := by
      by_cases hn : K.Nonempty
      · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hn continuous_norm.continuousOn
        have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr fun h => hKzero (h ▸ hx)
        exact ⟨‖x‖ / 4, by positivity, fun y hy => by
          have := (isMinOn_iff.mp hmin) y hy; change 2 * (‖x‖ / 4) < ‖y‖; linarith⟩
      · exact ⟨1, zero_lt_one, (not_nonempty_iff_eq_empty.mp hn) ▸ empty_subset _⟩
    have hgU j : tsupport (fun x : ℂ => f j (c * x)) ⊆ originLateralChart ρ :=
      ((tsupport_comp_subset_preimage (f j : ℂ → ℝ) e.continuous).trans
        (preimage_mono (subset_iUnion (fun j => tsupport (f j : ℂ → ℝ)) j))).trans hKU
    have hfV j : tsupport (f j : ℂ → ℝ) ⊆ originLateralChart (c * ρ) := fun x hx => by
      have hpre : e.symm x ∈ K := by
        change e (e.symm x) ∈ T; rw [e.apply_symm_apply]; exact mem_iUnion.mpr ⟨j, hx⟩
      have h := (originLateralChart_dilation_mem ρ c hcpos (e.symm x)).mpr (hKU hpre)
      change e (e.symm x) ∈ originLateralChart (c * ρ) at h
      simpa only [e.apply_symm_apply] using h
    exact (originRadialRemovedGMC_dilation_test_vector_law P X Xc hX hc hm hcont
      ρ c γ hρ hcpos hγ hγ2 M hM K hK hKU f hfc hfV
      (fun j x hx => image_eq_zero_of_notMem_tsupport fun h =>
        hx (show e x ∈ T from mem_iUnion.mpr ⟨j, h⟩))
      (fun j => (hfc j).comp_homeomorph e) hgU).symm
  have hfdd : ∀ (ι : Type) [Fintype ι] (U : ι → Set ℂ),
      (∀ j, IsOpen (U j) ∧ IsCompact (closure (U j)) ∧ (0 : ℂ) ∉ closure (U j)) →
      P.map (fun ω j => N ω (U j)) = P.map (fun ω j => F ω (U j)) := by
    intro ι _ U hU
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    let q := fun n j => gmcOpenApprox (U (e j)) (hU (e j)).1 n
    have hqc n j : HasCompactSupport (q n j : ℂ → ℝ) :=
      (hU (e j)).2.1.of_isClosed_subset (isClosed_tsupport _) (htsupp _ _ n)
    have hqz n j : (0 : ℂ) ∉ tsupport (q n j : ℂ → ℝ) := fun h => (hU (e j)).2.2 (htsupp _ _ n h)
    let A := fun ω (j : Fin (Fintype.card ι)) => (N ω (U (e j))).toReal
    let B := fun ω (j : Fin (Fintype.card ι)) => (F ω (U (e j))).toReal
    have hA : AEMeasurable A P := AEMeasurable.of_eval fun j =>
      ((Measure.measurable_coe (hU (e j)).1.measurableSet).comp_aemeasurable hN).ennreal_toReal
    have hB : AEMeasurable B P := AEMeasurable.of_eval fun j =>
      ((Measure.measurable_coe (hU (e j)).1.measurableSet).comp_aemeasurable hF).ennreal_toReal
    have hqn n j := htest_meas N hN (fun ω => (hNlf ω).2) (q n j) (hqc n j) (hqz n j)
    have hqf n j := htest_meas F hF hFfin (q n j) (hqc n j) (hqz n j)
    have hlaw : P.map A = P.map B :=
      gmc_limit_test_vector_law (fun n ω j => ∫ x, q n j x ∂N ω) (fun n ω j => ∫ x, q n j x ∂F ω) A B
        (fun n => AEMeasurable.of_eval (hqn n)) (fun n => AEMeasurable.of_eval (hqf n)) hA hB
        (fun n => htest (q n) (hqc n) (hqz n))
        (fun j => tendstoInMeasure_of_tendsto_ae (fun n => (hqn n j).aestronglyMeasurable)
          (ae_of_all _ fun ω => hopen_lim _ _ (hU (e j)).1 ((hNlf ω).2 _ (hU (e j)).2.1 (hU (e j)).2.2)))
        (fun j => tendstoInMeasure_of_tendsto_ae (fun n => (hqf n j).aestronglyMeasurable)
          (ae_of_all _ fun ω => hopen_lim _ _ (hU (e j)).1 (hFfin ω _ (hU (e j)).2.1 (hU (e j)).2.2)))
    let post := fun v : Fin (Fintype.card ι) → ℝ => fun j : ι => ENNReal.ofReal (v (e.symm j))
    have hp : Measurable post := by fun_prop
    have heq : ∀ (G : Ω → Measure ℂ), (∀ ω K, IsCompact K → (0 : ℂ) ∉ K → G ω K < ⊤) →
        post ∘ (fun ω j => (G ω (U (e j))).toReal) = fun ω j => G ω (U j) := fun G hGf =>
      funext fun ω => funext fun j => by
        simp only [post, Function.comp_apply, Equiv.apply_symm_apply]
        exact ENNReal.ofReal_toReal (lt_of_le_of_lt (measure_mono subset_closure)
          (hGf ω _ (hU j).2.1 (hU j).2.2)).ne
    calc P.map (fun ω j => N ω (U j)) = (P.map A).map post := by
          rw [AEMeasurable.map_map_of_aemeasurable hp.aemeasurable hA, heq N (fun ω => (hNlf ω).2)]
      _ = (P.map B).map post := congrArg (Measure.map post) hlaw
      _ = P.map (fun ω j => F ω (U j)) := by
          rw [AEMeasurable.map_map_of_aemeasurable hp.aemeasurable hB, heq F hFfin]
  have hmap : P.map N = P.map F := by
    let Ann := fun n : ℕ => {x : ℂ | 1 / ((n : ℝ) + 2) < ‖x‖ ∧ ‖x‖ < (n : ℝ) + 2}
    have hAnnOpen : ∀ n, IsOpen (Ann n) := fun n =>
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hAnnCl : ∀ n, IsCompact (closure (Ann n)) ∧ (0 : ℂ) ∉ closure (Ann n) := fun n => by
      have hs' : closure (Ann n) ⊆ {x : ℂ | 1 / ((n : ℝ) + 2) ≤ ‖x‖ ∧ ‖x‖ ≤ (n : ℝ) + 2} :=
        closure_minimal (fun _ hx => ⟨hx.1.le, hx.2.le⟩)
          ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      exact ⟨(isCompact_closedBall (0 : ℂ) ((n : ℝ) + 2)).of_isClosed_subset isClosed_closure
          fun x hx => by simpa only [Metric.mem_closedBall, dist_zero_right] using (hs' hx).2,
        fun h => not_le_of_gt (by positivity : 0 < 1 / ((n : ℝ) + 2))
          (by simpa only [norm_zero] using (hs' h).1)⟩
    have hAnnMono : Monotone Ann := fun n k hnk x hx => by
      have hnk' : (n : ℝ) + 2 ≤ (k : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hnk 2
      exact ⟨lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hnk') hx.1, hx.2.trans_le hnk'⟩
    have hAnnExh : (⋃ n, Ann n) = ({0} : Set ℂ)ᶜ := by
      ext x; constructor
      · intro hx; obtain ⟨n, hn⟩ := mem_iUnion.mp hx
        simpa only [mem_compl_iff, mem_singleton_iff] using norm_pos_iff.mp (lt_trans (by positivity) hn.1)
      · intro hx; have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        obtain ⟨n, hn⟩ := exists_nat_gt (max ‖x‖ (1 / ‖x‖))
        refine mem_iUnion.mpr ⟨n, (div_lt_iff₀ (by positivity)).mpr ?_,
          (le_max_left _ _).trans_lt hn |>.trans (by linarith)⟩
        have ht : 1 / ‖x‖ < (n : ℝ) + 2 := (le_max_right _ _).trans_lt hn |>.trans (by linarith)
        simpa only [one_mul, mul_comm] using (div_lt_iff₀ hxpos).mp ht
    let LAO := {U : Set ℂ // IsOpen U ∧ IsCompact (closure U) ∧ (0 : ℂ) ∉ closure U}
    let LFM := {μ : Measure ℂ // μ {0} = 0 ∧ ∀ K : Set ℂ, IsCompact K → (0 : ℂ) ∉ K → μ K < ⊤}
    let code : LFM → LAO → ℝ≥0∞ := fun μ U => μ.1 U.1
    let C := measurableCylinders (fun _ : LAO => ℝ≥0∞)
    let mOut : MeasurableSpace LFM := MeasurableSpace.pi.comap code
    let : MeasurableSpace LFM := mOut
    let outN : Ω → LFM := fun ω => ⟨N ω, hNlf ω⟩
    let outF : Ω → LFM := fun ω => ⟨F ω, hFzero ω, hFfin ω⟩
    let Cout := Set.preimage code '' C
    have hgen : mOut = MeasurableSpace.generateFrom Cout := by
      dsimp [mOut, Cout, C]; rw [← generateFrom_measurableCylinders, MeasurableSpace.comap_generateFrom]
    have hpi : IsPiSystem Cout := by
      rintro A ⟨A', hA', rfl⟩ B ⟨B', hB', rfl⟩ ⟨q, hq⟩
      exact ⟨A' ∩ B', isPiSystem_measurableCylinders A' hA' B' hB' ⟨code q, hq⟩, (Set.preimage_inter).symm⟩
    have hcode : Measurable code := Measurable.of_comap_le le_rfl
    have hto : @Measurable LFM LFM Subtype.instMeasurableSpace mOut id := by
      rw [measurable_iff_comap_le, MeasurableSpace.comap_id]
      let : MeasurableSpace LFM := Subtype.instMeasurableSpace
      exact (measurable_pi_iff.mpr fun U =>
        (Measure.measurable_coe U.2.1.measurableSet).comp measurable_subtype_coe).comap_le
    have hon : AEMeasurable outN P := @Measurable.comp_aemeasurable Ω LFM LFM _ mOut P
      Subtype.instMeasurableSpace outN id hto (@AEMeasurable.subtype_mk Ω (Measure ℂ) _ _ N P hN _ hNlf)
    have hof : AEMeasurable outF P := @Measurable.comp_aemeasurable Ω LFM LFM _ mOut P
      Subtype.instMeasurableSpace outF id hto
      (@AEMeasurable.subtype_mk Ω (Measure ℂ) _ _ F P hF _ fun ω => ⟨hFzero ω, hFfin ω⟩)
    have hOpenGen : (inferInstance : MeasurableSpace ℂ) = MeasurableSpace.generateFrom {s : Set ℂ | IsOpen s} :=
      BorelSpace.measurable_eq.trans (borel_eq_generateFrom_of_subbasis
        (TopologicalSpace.generateFrom_setOfPred_isOpen (inferInstance : TopologicalSpace ℂ)).symm)
    have hrestrict (n : ℕ) : Measurable (fun q : LFM => q.1.restrict (Ann n)) := by
      let : ∀ q : LFM, IsFiniteMeasure (q.1.restrict (Ann n)) := fun q => ⟨by
        rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono subset_closure) (q.2.2 _ (hAnnCl n).1 (hAnnCl n).2)⟩
      refine Measurable.measure_of_isPiSystem hOpenGen isPiSystem_isOpen (fun S hS => ?_) ?_
      · change IsOpen S at hS
        have hcs : closure (S ∩ Ann n) ⊆ closure (Ann n) := closure_mono inter_subset_right
        simpa only [code, Measure.restrict_apply hS.measurableSet] using
          (measurable_pi_iff.mp hcode) ⟨S ∩ Ann n, hS.inter (hAnnOpen n),
            (hAnnCl n).1.of_isClosed_subset isClosed_closure hcs, fun h => (hAnnCl n).2 (hcs h)⟩
      · simpa only [code, Measure.restrict_apply_univ] using
          (measurable_pi_iff.mp hcode) ⟨Ann n, hAnnOpen n, hAnnCl n⟩
    have hforget : Measurable (fun q : LFM => q.1) :=
      Measure.measurable_of_measurable_coe _ fun S hS => by
        have heq : (fun q : LFM => q.1 S) = fun q => ⨆ n, q.1.restrict (Ann n) S := funext fun q => by
          have hsupp : q.1.restrict (⋃ n, Ann n) = q.1 := by
            rw [hAnnExh]
            exact Measure.restrict_eq_self_of_ae_mem (by
              rw [ae_iff]; simpa only [not_not, mem_compl_iff, ofPred_mem_eq] using q.2.1)
          rw [← Measure.restrict_iUnion_apply_eq_iSup hAnnMono.directed_le hS, hsupp]
        rw [heq]
        exact Measurable.iSup fun n => (Measure.measurable_coe hS).comp (hrestrict n)
    have hLaw : P.map outN = P.map outF := by
      refine MeasureTheory.ext_of_generate_finite Cout hgen hpi (fun S hS => ?_) (by
        simp only [Measure.map_apply_of_aemeasurable hon MeasurableSet.univ,
          Measure.map_apply_of_aemeasurable hof MeasurableSet.univ, preimage_univ])
      rcases hS with ⟨A, hA, rfl⟩
      rcases (mem_measurableCylinders A).1 hA with ⟨s, As, hAs, rfl⟩
      have hvn : AEMeasurable (fun ω (j : s) => N ω j.1.1) P :=
        AEMeasurable.of_eval fun j => (Measure.measurable_coe j.1.2.1.measurableSet).comp_aemeasurable hN
      have hvf : AEMeasurable (fun ω (j : s) => F ω j.1.1) P :=
        AEMeasurable.of_eval fun j => (Measure.measurable_coe j.1.2.1.measurableSet).comp_aemeasurable hF
      have hp := congrArg (fun μ => μ As) (hfdd s (fun j => j.1.1) (fun j => j.1.2))
      rw [Measure.map_apply_of_aemeasurable hvn hAs, Measure.map_apply_of_aemeasurable hvf hAs] at hp
      have hs' : MeasurableSet (code ⁻¹' cylinder s As) := hcode (by
        rw [← generateFrom_measurableCylinders]
        exact MeasurableSpace.measurableSet_generateFrom
          (cylinder_mem_measurableCylinders (α := fun _ : LAO => ℝ≥0∞) s As hAs))
      rw [Measure.map_apply_of_aemeasurable hon hs', Measure.map_apply_of_aemeasurable hof hs']
      exact hp
    simpa only [AEMeasurable.map_map_of_aemeasurable hforget.aemeasurable hon,
      AEMeasurable.map_map_of_aemeasurable hforget.aemeasurable hof, Function.comp_def] using
      congrArg (Measure.map fun q : LFM => q.1) hLaw
  have hproj := Measure.measurable_map _ hr
  have h := congrArg (Measure.map fun ν : Measure ℂ => ν.map fun x : ℂ => -Real.log ‖x‖) hmap
  rw [AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable hN,
    AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable hF] at h
  have he ω : (N ω).map (fun x : ℂ => -Real.log ‖x‖) =
      (lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)).map (fun s : ℝ => s + t) := by
    rw [logRadiusProjection_dilation (F ω) (hFzero ω) c hcpos]
    change (lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)).map _ = _
    exact congrArg (Measure.map · _) (funext fun s => by simp only [c, Real.log_exp, sub_neg_eq_add])
  change P.map (fun ω => (N ω).map fun x : ℂ => -Real.log ‖x‖) =
    P.map (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)) at h
  simpa only [he] using h

end DOZZ.Proofs
