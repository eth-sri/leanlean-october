/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.Reflected.GlobalLateralCarrier
public import DOZZ.FourPoint.TaylorIntermediate

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-! Every local circle chart belongs to the same genuine global lateral carrier. -/

/-! Exact radial reinsertion on the full punctured plane. -/

/-- The unclamped radial Wick factor, with zero prescribed at the excluded origin. -/
def reflected_global_reinsertionWeight (γ : ℝ) (A : TwoSidedPath) (x : ℂ) : ℝ :=
  if ‖x‖ = 0 then 0 else Real.exp (γ*A (-Real.log ‖x‖)-γ*Q γ*|Real.log ‖x‖|)

theorem reflected_global_reinsertionWeight_measurable (γ : ℝ) :
    Measurable (fun p : TwoSidedPath × ℂ => reflected_global_reinsertionWeight γ p.1 p.2) := by
  have hl : Measurable (fun p : TwoSidedPath × ℂ => Real.log ‖p.2‖) :=
    Real.measurable_log.comp (measurable_norm.comp measurable_snd)
  exact Measurable.ite (measurableSet_eq_fun (measurable_norm.comp measurable_snd) measurable_const)
    measurable_const (Real.measurable_exp.comp ((measurable_const.mul (continuous_eval.measurable.comp (measurable_fst.prodMk hl.neg))).sub
      (measurable_const.mul (continuous_abs.measurable.comp hl))))

/-- Reinsertion cancels the exact removal density, as a samplewise measure identity. -/
theorem reflected_global_reinsertion_measure (γ : ℝ) (A : TwoSidedPath) (μ : Measure ℂ) :
    (μ.withDensity (lateralRadialWeight γ A)).withDensity
      (fun x => ENNReal.ofReal (reflected_global_reinsertionWeight γ A x)) =
      μ.restrict ({0})ᶜ := by
  have hL : Measurable (lateralRadialWeight γ A) := by
    change Measurable ((fun p =>
      lateralRadialWeight p.1.1 p.1.2 p.2) ∘ fun x => ((γ, A), x))
    exact measurable_lateralRadialWeight.comp (measurable_const.prodMk measurable_id)
  have hW : Measurable (fun x => ENNReal.ofReal (reflected_global_reinsertionWeight γ A x)) :=
    ((reflected_global_reinsertionWeight_measurable γ).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [← withDensity_mul μ hL hW]
  have he : (fun x => lateralRadialWeight γ A x *
      ENNReal.ofReal (reflected_global_reinsertionWeight γ A x)) =
      (({0} : Set ℂ)ᶜ).indicator (fun _ => 1) := by
    funext x
    by_cases hx : x = 0
    · simp [hx, lateralRadialWeight, reflected_global_reinsertionWeight]
    · have hn := norm_ne_zero_iff.mpr hx
      rw [lateralRadialWeight, reflected_global_reinsertionWeight, ite_eq_right hn,
        ite_eq_right hn, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      conv_lhs => arg 1; arg 1; equals 0 => ring
      rw [Real.exp_zero, ENNReal.ofReal_one, indicator_of_mem (hx)]
  change μ.withDensity (fun x => lateralRadialWeight γ A x *
    ENNReal.ofReal (reflected_global_reinsertionWeight γ A x)) = _
  exact he ▸ withDensity_indicator_one (measurableSet_singleton 0).compl

/-! # The actual limiting punctured-plane chaos with an independent radial copy -/

/-- Independent radial reinsertion preserves every measurable radial-path and weighted-mass observable on the full
punctured plane, including extended-real masses. -/
theorem reflected_copied_radial_plane_observable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) :
    ∃ N : Ω → Measure ℂ,
      Measurable N ∧ IndepFun (originRadialPath Xc) N P ∧
      (∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤) ∧
      N =ᵐ[P] (fun ω => (M ω).withDensity
        (lateralRadialWeight γ (originRadialPath Xc ω))) ∧
      (∀ ρ : ℝ, 0 < ρ → IsAdmissibleGMCVersion P (originLateralChart ρ)
        originLateralPlaneDensity (originLateralCircleRegularization Xc ρ) γ
        (fun ω => (N ω).restrict (originLateralChart ρ))) ∧
      ∀ (f : ℂ → ℝ≥0∞), Measurable f → ∀ G : TwoSidedPath × ℝ≥0∞ → ℝ≥0∞, Measurable G →
      (∫⁻ ω, G (originRadialPath Xc ω, ∫⁻ x in (({0} : Set ℂ)ᶜ), f x ∂M ω) ∂P) =
      ∫⁻ ω, G (originRadialPath Xc ω.1, ∫⁻ x in (({0})ᶜ),
        f x * ENNReal.ofReal (reflected_global_reinsertionWeight γ
          (originRadialPath Xc ω.1) x) ∂N ω.2) ∂P.prod P := by
  /- The full punctured-plane lateral measure supplies all local admissible versions
simultaneously; chart radii may therefore tend to zero without changing the underlying carrier. -/
  have reflected_global_lateral_admissible :
      ∃ N : Ω → Measure ℂ, Measurable N ∧
        IndepFun (originRadialPath Xc) N P ∧
        (∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤) ∧
        N =ᵐ[P] (fun ω => (M ω).withDensity
          (lateralRadialWeight γ (originRadialPath Xc ω))) ∧
        ∀ ρ : ℝ, 0 < ρ → IsAdmissibleGMCVersion P (originLateralChart ρ)
          originLateralPlaneDensity (originLateralCircleRegularization Xc ρ) γ
          (fun ω => (N ω).restrict (originLateralChart ρ)) := by
    obtain ⟨N, hN, hi, hfin, heq⟩ := reflected_global_lateral_carrier
      P X Xc hX hc hm hcont γ hγ hγ₂ M hM
    refine ⟨N, hN, hi, hfin, heq, ?_⟩
    intro ρ hρ
    let U := originLateralChart ρ
    have hU := (isOpen_originLateralChart ρ).measurableSet
    obtain ⟨Nc, hNc, _, hcEq⟩ := exists_originLateralChartGMC_radial_removed_identity
      P X Xc hX hc hm hcont ρ γ hρ hγ hγ₂ M hM
    have hEq : Nc =ᵐ[P] (fun ω => (N ω).restrict U) := by
      filter_upwards [hcEq, heq] with ω hω hNω
      rw [hω, hNω]
    refine ⟨(measurable_measure_restrict U hU).comp hN, ?_, ?_, ?_⟩
    · intro ω
      rw [Measure.restrict_apply hU.compl, compl_inter_self, measure_empty]
    · intro ω K hK hKU
      rw [Measure.restrict_apply hK.measurableSet]
      apply lt_of_le_of_lt (measure_mono inter_subset_left)
      apply hfin ω K hK
      intro x hx
      have hh : 2*ρ < ‖x‖ := hKU hx
      have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (by linarith))
      exact hx0
    · intro f hfc hfU
      exact TendstoInMeasure.congr' (Eventually.of_forall fun _ => ae_of_all P fun _ => rfl)
        (by
          filter_upwards [hEq] with ω hω
          rw [hω]) (hNc.2.2.2 f hfc hfU)
  let _ : IsProbabilityMeasure P := hX.1
  obtain ⟨N, hNm, hi, hfin, heq, hNa⟩ := reflected_global_lateral_admissible
  refine ⟨N, hNm, hi, hfin, heq, hNa, ?_⟩
  intro f hf G hG
  let U : Set ℂ := ({0})ᶜ
  have hU : IsOpen U := (isClosed_singleton).isOpen_compl
  let _ : LocallyCompactSpace U := hU.locallyCompactSpace
  let E := CompactExhaustion.choice U
  let K : ℕ → Set ℂ := fun n => Subtype.val '' E n
  have hK (n : ℕ) : IsCompact (K n) := (E.isCompact n).image continuous_subtype_val
  have hKU (n : ℕ) : K n ⊆ (({0})ᶜ) := by
    rintro x ⟨y, _, rfl⟩
    exact y.property
  have hKm : Monotone K := by
    intro n m hnm
    exact image_mono (E.subset hnm)
  have hKe : (⋃ n, K n) = (({0})ᶜ) := by
    ext x
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, hx⟩
      exact hKU n hx
    · intro hx
      obtain ⟨n, hn⟩ := E.exists_mem ⟨x, hx⟩
      exact mem_iUnion.mpr ⟨n, ⟨⟨x, hx⟩, hn, rfl⟩⟩
  let NF : Ω → ℕ → FiniteMeasure ℂ := fun ω n =>
    ⟨(N ω).restrict (K n), ⟨by simpa only [Measure.restrict_apply_univ] using
      (hfin ω _ (hK n) (hKU n))⟩⟩
  have hNF : Measurable NF := Measurable.of_eval fun n => Measurable.subtype_mk
    ((measurable_measure_restrict (K n) (hK n).measurableSet).comp hNm)
  let A := originRadialPath Xc
  have hA := originRadialPath_aemeasurable P X Xc hc hcont
  have hNFc : @Measurable Ω (ℕ → FiniteMeasure ℂ)
      (MeasurableSpace.comap N inferInstance) inferInstance NF := by
    let : MeasurableSpace Ω := MeasurableSpace.comap N inferInstance
    exact Measurable.of_eval fun n => Measurable.subtype_mk
      ((measurable_measure_restrict _ (hK n).measurableSet).comp (comap_measurable N))
  have hAN : IndepFun A NF P :=
    indep_of_indep_of_le_right hi hNFc.comap_le
  let F : TwoSidedPath × (ℕ → FiniteMeasure ℂ) → ℝ≥0∞ := fun p =>
    G (p.1, ⨆ n, ∫⁻ x, f x * ENNReal.ofReal (reflected_global_reinsertionWeight γ p.1 x)
      ∂p.2 n)
  have hF : Measurable F := by
    apply hG.comp
    apply measurable_fst.prodMk
    apply Measurable.iSup
    intro n
    exact (measurable_lintegral_finiteMeasure_parameter
      ((hf.comp measurable_snd).mul (ENNReal.measurable_ofReal.comp
        (reflected_global_reinsertionWeight_measurable γ)))).comp
          (measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd))
  have hmass (a : TwoSidedPath) (ω : Ω) : F (a, NF ω) =
      G (a, ∫⁻ x in (({0})ᶜ), f x * ENNReal.ofReal
        (reflected_global_reinsertionWeight γ a x) ∂N ω) := by
    change G (a, ⨆ n, ∫⁻ x in K n, f x * ENNReal.ofReal
      (reflected_global_reinsertionWeight γ a x) ∂N ω) = _
    rw [← setLIntegral_iUnion_of_directed _ hKm.directed_le, hKe]
  have hid : ∀ᵐ ω ∂P, G (A ω, ∫⁻ x in (({0})ᶜ), f x ∂M ω) = F (A ω, NF ω) := by
    filter_upwards [heq] with ω he
    rw [hmass]
    have hw : Measurable (fun x => ENNReal.ofReal (reflected_global_reinsertionWeight γ (A ω) x)) :=
      ENNReal.measurable_ofReal.comp ((reflected_global_reinsertionWeight_measurable γ).comp
        (measurable_const.prodMk measurable_id))
    have hd := lintegral_withDensity_eq_lintegral_mul ((N ω).restrict ((({0} : Set ℂ)ᶜ))) hw hf
    simp only [Pi.mul_apply, mul_comm] at hd
    rw [← hd, ← restrict_withDensity ((isClosed_singleton (x := 0)).isOpen_compl).measurableSet, he,
      reflected_global_reinsertion_measure,
      Measure.restrict_restrict_of_subset (Subset.refl _)]
  have hAc : AEMeasurable (fun ω : Ω × Ω => A ω.1) (P.prod P) :=
    hA.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving
  have hNc : AEMeasurable (fun ω : Ω × Ω => NF ω.2) (P.prod P) :=
    hNF.aemeasurable.comp_quasiMeasurePreserving measurePreserving_snd.quasiMeasurePreserving
  have hjc : (P.prod P).map (fun ω : Ω × Ω => (A ω.1, NF ω.2)) =
      (P.map A).prod (P.map NF) := by
    have hi' := (indepFun_iff_map_prod_eq_prod_map_map hAc hNc).mp
      (indepFun_prod₀ hA hNF.aemeasurable)
    exact hi'.trans (by conv_lhs => arg 1; equals P.map A =>
                          have h := AEMeasurable.map_map_of_aemeasurable
                            (show AEMeasurable A ((P.prod P).map Prod.fst) by
                              simpa using hA)
                            measurable_fst.aemeasurable
                          simpa only [Function.comp_def, Measure.map_fst_prod, measure_univ, one_smul] using h.symm
                        rw [show (P.prod P).map (fun ω : Ω × Ω => NF ω.2) = P.map NF by
                          have h := AEMeasurable.map_map_of_aemeasurable
                            (show AEMeasurable NF ((P.prod P).map Prod.snd) by
                              fun_prop)
                            measurable_snd.aemeasurable
                          simpa only [Function.comp_def, Measure.map_snd_prod, measure_univ, one_smul] using h.symm])
  trans ∫⁻ p, F p ∂(P.map A).prod (P.map NF)
  · refine Eq.trans (lintegral_congr_ae hid) ?_
    exact ((indepFun_iff_map_prod_eq_prod_map_map hA hNF.aemeasurable).mp hAN).symm ▸ (lintegral_map' hF.aemeasurable (hA.prodMk hNF.aemeasurable)).symm
  refine Eq.trans ?_ (lintegral_congr fun ω => hmass (A ω.1) _)
  exact hjc.symm ▸ lintegral_map' hF.aemeasurable (hAc.prodMk hNc)

/-! Limiting compact comparisons expressed on the single global lateral carrier. -/

/-- A compact chart test uses the true unclamped radial factor against the global measure. -/
theorem reflected_global_radial_test_integral (ρ γ : ℝ) (hρ : 0 < ρ)
    (a : TwoSidedPath) (f : BoundedContinuousFunction ℂ ℝ)
    (hfU : tsupport f ⊆ originLateralChart ρ) (μ : Measure ℂ) :
    (∫ x, f x*originRadialReinsertionWeight ρ γ a x ∂μ.restrict (originLateralChart ρ)) =
      ∫ x, f x*reflected_global_reinsertionWeight γ a x ∂μ := by
  have hz (x : ℂ) (hx : x ∉ originLateralChart ρ) :=
    image_eq_zero_of_notMem_tsupport (fun hs => hx (hfU hs))
  conv_lhs => equals ∫ x, f x*originRadialReinsertionWeight ρ γ a x ∂μ =>
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [hz x hx, zero_mul]
  apply integral_congr_ae
  exact ae_of_all μ fun x => by
    dsimp only
    by_cases hx : x ∈ originLateralChart ρ
    · rw [reflected_global_reinsertionWeight,
        ite_eq_right (ne_of_gt (lt_trans (by linarith) hx)),
        originRadialReinsertionWeight_chart_eq ρ γ hρ a x hx]
    · rw [hz x hx, zero_mul, zero_mul]

/-! Full punctured-plane moments conditioned on the actual radial-path law. -/

/-- Full weighted mass expectations on the independent source copies are the iterated
expectations over the actual radial-path law and the same global lateral carrier. -/
theorem reflected_global_mass_iterated
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Ω → TwoSidedPath) (hA : AEMeasurable A P)
    (γ : ℝ) (N : Ω → Measure ℂ) (hN : Measurable N)
    (hfin : ∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤)
    (f : ℂ → ℝ≥0∞) (hf : Measurable f) (q : ℝ) :
    (∫⁻ ω : Ω × Ω, (∫⁻ x in ({0} : Set ℂ)ᶜ,
      f x*ENNReal.ofReal (reflected_global_reinsertionWeight γ (A ω.1) x) ∂N ω.2)^q ∂P.prod P) =
    ∫⁻ a, ∫⁻ ω, (∫⁻ x in ({0} : Set ℂ)ᶜ,
      f x*ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂N ω)^q ∂P ∂P.map A := by
  have hF :=
    (reflected_chart_parameter_mass_measurable ({0} : Set ℂ)ᶜ
      (isClosed_singleton (x := (0 : ℂ))).isOpen_compl N hN hfin
      (fun p => f p.2*ENNReal.ofReal (reflected_global_reinsertionWeight γ p.1 p.2))
      ((hf.comp measurable_snd).mul
        (reflected_global_reinsertionWeight_measurable γ).ennreal_ofReal)).pow_const q
  exact (lintegral_prod _ (hF.comp_aemeasurable ((hA.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving).prodMk
    measurable_snd.aemeasurable))).trans (lintegral_map' (hF.lintegral_prod_right').aemeasurable hA).symm

/-! Genuine compact test cutoffs exhausting an open spatial region. -/

/-- The cutoffs equal one eventually at every point of the open region and vanish outside it.
No boundary regularity or measure-dependent choice is needed. -/
theorem reflected_open_compact_cutoffs (U : Set ℂ) (hU : IsOpen U)
    (D : Set ℂ) (hD : IsCompact D) (hDU : D ⊆ U) :
    ∃ f : ℕ → BoundedContinuousFunction ℂ ℝ,
      (∀ n, EqOn (f n) 1 D) ∧
      (∀ n, IsCompact (tsupport (f n))) ∧
      (∀ n, tsupport (f n) ⊆ U) ∧
      (∀ n x, f n x ∈ Icc 0 1) ∧
      (∀ x ∈ U, ∀ᶠ n in atTop, f n x = 1) ∧
      (∀ n x, x ∉ U → f n x = 0) := by
  let _ : LocallyCompactSpace U := hU.locallyCompactSpace
  let E := CompactExhaustion.choice U
  let K : ℕ → Set ℂ := fun n => Subtype.val '' E n
  have hK (n : ℕ) := (E.isCompact n).image continuous_subtype_val
  have hex (n : ℕ) := exists_continuousMap_one_of_isCompact_subset_isOpen ((hK n).union hD) hU
    (union_subset (by
      rintro x ⟨y, _, rfl⟩
      exact y.property) hDU)
  choose g hgK hgc hgU hgb using hex
  refine ⟨(fun n =>
    BoundedContinuousFunction.mkOfBound (g n) 1 (fun x y => by
      rw [Real.dist_eq]
      grind)), fun n x hx => hgK n (Or.inr hx), hgc, hgU, hgb, ?_, ?_⟩
  · intro x hx
    obtain ⟨n, hn⟩ := E.exists_mem ⟨x, hx⟩
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hgK m (Or.inl ⟨⟨x, hx⟩, E.subset hm hn, rfl⟩)
  · intro n x hx
    exact image_eq_zero_of_notMem_tsupport (fun hs => hx (hgU n hs))

/-- A continuous weight on the open region becomes an actual bounded compact test after cutting
it off there, even when the original weight is singular on the boundary. -/
theorem reflected_compact_weighted_test (U : Set ℂ) (hU : IsOpen U)
    (f : BoundedContinuousFunction ℂ ℝ) (hf : IsCompact (tsupport f))
    (hfU : tsupport f ⊆ U) (w : ℂ → ℝ) (hw : ContinuousOn w U) :
    ∃ g : BoundedContinuousFunction ℂ ℝ, (∀ x, g x = f x*w x) ∧
      tsupport g ⊆ tsupport f := by
  have hs : tsupport (fun x => f x*w x) ⊆ tsupport f :=
    tsupport_mul_subset_left
  have hc := continuous_of_tsupport fun x hx =>
    (f.continuous.continuousAt).mul (hw.continuousAt (hU.mem_nhds (hfU (hs hx))))
  have hcomp : HasCompactSupport (fun x => f x*w x) :=
    hf.of_isClosed_subset (isClosed_tsupport _) hs
  let g : BoundedContinuousFunction ℂ ℝ :=
    ⟨⟨fun x => f x*w x, hc⟩, Metric.isBounded_range_iff.mp (hcomp.isCompact_range hc).isBounded⟩
  exact ⟨g, fun _ => rfl, hs⟩

/-- Spatial cutoff removal for a nonnegative weighted mass, including infinite masses, uses
Fatou and the pointwise upper bound. The compact tests are independent of the measure and need
no boundary-null assumption. -/
theorem reflected_open_weighted_mass_approximation (U : Set ℂ) (hU : IsOpen U)
    (D : Set ℂ) (hD : IsCompact D) (hDU : D ⊆ U)
    (w : ℂ → ℝ) (hw : ContinuousOn w U) (_hwm : Measurable w) (hwn : ∀ x, 0 ≤ w x) :
    ∃ g : ℕ → BoundedContinuousFunction ℂ ℝ,
      (∀ n, EqOn (g n) w D) ∧
      (∀ n, IsCompact (tsupport (g n))) ∧
      (∀ n, tsupport (g n) ⊆ U) ∧
      (∀ n x, 0 ≤ g n x) ∧
      ∀ μ : Measure ℂ, Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (g n x) ∂μ) atTop
          (𝓝 (∫⁻ x in U, ENNReal.ofReal (w x) ∂μ)) := by
  obtain ⟨f, hfD, hfc, hfU, hfb, hfone, hfzero⟩ :=
    reflected_open_compact_cutoffs U hU D hD hDU
  choose g hg hgs using fun n => reflected_compact_weighted_test U hU _
    (hfc n) (hfU n) w hw
  refine ⟨g, (fun n x hx => by rw [hg, hfD n hx]; exact one_mul _), fun n => (hfc n).of_isClosed_subset (isClosed_tsupport _) (hgs n),
    fun n => (hgs n).trans (hfU n), ?_, ?_⟩
  · intro n x
    exact hg n x ▸ mul_nonneg (hfb n x).1 (hwn x)
  · intro μ
    rw [← lintegral_indicator hU.measurableSet _]
    have hb (n : ℕ) (x : ℂ) : ENNReal.ofReal (g n x) ≤
        U.indicator (fun x => ENNReal.ofReal (w x)) x := by
      rw [hg n x]
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx, ENNReal.ofReal_mul (hfb n x).1]
        exact le_trans (mul_le_mul' (show ENNReal.ofReal (f n x) ≤ 1 by
          simpa using ENNReal.ofReal_le_ofReal (hfb n x).2) le_rfl) (one_mul _).le
      · simp only [hfzero n x hx, zero_mul, ENNReal.ofReal_zero, indicator_of_notMem hx,
          le_refl]
    have hp (x : ℂ) : Tendsto (fun n => ENNReal.ofReal (g n x)) atTop
        (𝓝 (U.indicator (fun x => ENNReal.ofReal (w x)) x)) := by
      by_cases hx : x ∈ U
      · refine (tendsto_const_nhds : Tendsto (fun _ : ℕ =>
          U.indicator (fun x => ENNReal.ofReal (w x)) x) atTop
          (𝓝 (U.indicator (fun x => ENNReal.ofReal (w x)) x))).congr' ?_
        filter_upwards [hfone x hx] with n hn
        rw [hg, hn, one_mul, indicator_of_mem hx]
      · have hz : ∀ n, ENNReal.ofReal (g n x) = 0 := by
          intro n
          rw [hg, hfzero n x hx, zero_mul, ENNReal.ofReal_zero]
        simp only [hz, indicator_of_notMem hx]
        exact tendsto_const_nhds
    refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
    · exact lintegral_congr (fun x => (hp x).liminf_eq.symm) ▸ lintegral_liminf_le (fun n => (g n).continuous.measurable.ennreal_ofReal)
    · exact limsup_le_of_le (h := Eventually.of_forall fun n => lintegral_mono (hb n))

/-! Compact real tests equal the actual nonnegative global lateral masses. -/

theorem reflected_global_reinsertionWeight_nonneg (γ : ℝ) (a : TwoSidedPath) (x : ℂ) :
    0 ≤ reflected_global_reinsertionWeight γ a x := by
  unfold reflected_global_reinsertionWeight
  positivity

theorem reflected_global_reinsertionWeight_continuousOn (γ : ℝ) (a : TwoSidedPath) :
    ContinuousOn (reflected_global_reinsertionWeight γ a) ({0})ᶜ := by
  intro x hx
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (by exact hx)
  have hl : ContinuousAt (Real.log ‖·‖) x :=
    continuous_norm.continuousAt.log hx0
  have hc : ContinuousAt (fun x => Real.exp
      (γ*a (-Real.log ‖x‖)-γ*Q γ*|Real.log ‖x‖|)) x :=
    ((continuousAt_const.mul (a.continuous.continuousAt.comp hl.neg)).sub
      (continuousAt_const.mul hl.abs)).rexp
  apply hc.continuousWithinAt.congr
  · intro y hy
    have hy0 := norm_ne_zero_iff.mpr hy
    simp only [reflected_global_reinsertionWeight, ite_eq_right hy0]
  · simp only [reflected_global_reinsertionWeight, ite_eq_right hx0]

/-- A nonnegative compact real radial test is exactly the extended-real lateral mass. -/
theorem reflected_global_compact_test_ofReal (γ : ℝ) (a : TwoSidedPath)
    (μ : Measure ℂ) (K : Set ℂ) (hK : IsCompact K) (hK0 : K ⊆ ({0})ᶜ)
    (hμ : μ K < ⊤) (f : BoundedContinuousFunction ℂ ℝ) (hf : ∀ x, 0 ≤ f x)
    (hfK : tsupport f ⊆ K) :
    ENNReal.ofReal (∫ x, f x*reflected_global_reinsertionWeight γ a x ∂μ) =
      ∫⁻ x in K, ENNReal.ofReal (f x)*
        ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂μ := by
  obtain ⟨g, hg, hgs⟩ := reflected_compact_weighted_test _
    (isClosed_singleton).isOpen_compl f
    (hK.of_isClosed_subset (isClosed_tsupport _) hfK) (hfK.trans hK0)
    _
    (reflected_global_reinsertionWeight_continuousOn γ a)
  /- A nonnegative compact test has its ordinary real integral and its extended-real mass
identified under only local finiteness on its support. -/
  have he : ENNReal.ofReal (∫ x, g x ∂μ) = ∫⁻ x in K, ENNReal.ofReal (g x) ∂μ := by
    let _ : IsFiniteMeasure (μ.restrict K) :=
      ⟨by simpa using hμ⟩
    have he : (∫ x, g x ∂μ.restrict K) = ∫ x, g x ∂μ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      exact image_eq_zero_of_notMem_tsupport (fun h => hx ((hgs.trans hfK) h))
    exact he.symm ▸ ofReal_integral_eq_lintegral_ofReal (g.integrable (μ := μ.restrict K)) (ae_of_all _ (fun x => hg x ▸ mul_nonneg (hf x) (reflected_global_reinsertionWeight_nonneg γ a x)))
  simp_rw [hg] at he
  exact he.trans (lintegral_congr fun x => ENNReal.ofReal_mul (hf x))

/-! Joint mass codes identify the copied spatial observable under product-law regrouping. -/

def reflectedReinsertedRegionMassCode (γ : ℝ) (U : Set ℂ) (K : ℂ → ℝ≥0∞)
    (p : TwoSidedPath × Measure ℂ) : ℝ≥0∞ :=
  reflectedPuncturedMassCode (fun q : TwoSidedPath × ℂ => U.indicator
    (fun x => K x*ENNReal.ofReal (reflected_global_reinsertionWeight γ q.1 x)) q.2) p

theorem reflected_reinsertedRegionMassCode_measurable (γ : ℝ) (U : Set ℂ) (hU : MeasurableSet U)
    (K : ℂ → ℝ≥0∞) (hK : Measurable K) : Measurable (reflectedReinsertedRegionMassCode γ U K) := by
  apply reflected_puncturedMassCode_measurable
  exact Measurable.ite (hU.preimage measurable_snd)
    ((hK.comp measurable_snd).mul (reflected_global_reinsertionWeight_measurable γ).ennreal_ofReal) measurable_const

theorem reflected_reinsertedRegionMassCode_eq (γ : ℝ) (U : Set ℂ) (hU : MeasurableSet U)
    (hU0 : U ⊆ ({0})ᶜ) (K : ℂ → ℝ≥0∞) (a : TwoSidedPath) (μ : Measure ℂ)
    (hfin : ∀ K, IsCompact K → K ⊆ ({0})ᶜ → μ K < ⊤) :
    reflectedReinsertedRegionMassCode γ U K (a,μ) =
      ∫⁻ x in U, K x*ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂μ := by
  rw [reflectedReinsertedRegionMassCode,reflected_puncturedMassCode_eq _ _ _ hfin]
  dsimp only [Prod.fst,Prod.snd]
  rw [setLIntegral_indicator hU,inter_eq_left.mpr hU0]

/-- Exact removal and reinsertion recover any measurable regional mass away from the origin. -/
theorem reflected_reinserted_region_eq (γ : ℝ) (a : TwoSidedPath) (μ : Measure ℂ)
    (U : Set ℂ) (hU : MeasurableSet U) (hU0 : U ⊆ ({0})ᶜ)
    (K : ℂ → ℝ≥0∞) (hK : Measurable K) :
    (∫⁻ x in U, K x*ENNReal.ofReal (reflected_global_reinsertionWeight γ a x)
      ∂μ.withDensity (lateralRadialWeight γ a)) = ∫⁻ x in U, K x ∂μ := by
  have hW : Measurable (fun x : ℂ => ENNReal.ofReal (reflected_global_reinsertionWeight γ a x)) :=
    ((reflected_global_reinsertionWeight_measurable γ).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [show (fun x : ℂ => K x*ENNReal.ofReal (reflected_global_reinsertionWeight γ a x)) =
    (fun x => ENNReal.ofReal (reflected_global_reinsertionWeight γ a x)*K x) from
      funext fun _ => mul_comm _ _]
  have hw := setLIntegral_withDensity_eq_setLIntegral_mul
    (μ.withDensity (lateralRadialWeight γ a)) hW hK hU
  simp only [Pi.mul_apply] at hw
  rw [← hw,reflected_global_reinsertion_measure,Measure.restrict_restrict hU,
    inter_eq_left.mpr hU0]

/-! The inner kernel squeeze before taking expectations on the copied carrier. -/

theorem reflected_reinserted_inner_kernel_mass_squeeze
    (γ α₁ α₂ α₃ R : ℝ) (z : ℂ) (A : TwoSidedPath) (N : Measure ℂ) (T : ℝ≥0)
    (hR : 0 ≤ R) (hR₁ : R < 1) (hz : 0 < ‖z‖)
    (hT : Real.exp (-T) < 1) (hsep : Real.exp (-T) ≤ R*‖z‖) :
    let η := Real.exp (-T)
    let J := ∫⁻ x in {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ < η},
      ENNReal.ofReal (‖x‖^(-(γ*α₁)))*ENNReal.ofReal (reflected_global_reinsertionWeight γ A x) ∂N
    let I := ∫⁻ x in {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ < η},
      ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)*
        ENNReal.ofReal (reflected_global_reinsertionWeight γ A x) ∂N
    ENNReal.ofReal ((1-R)^(γ^2/2)*(1-η)⁻¹^(-|γ*α₂|))*
      (ENNReal.ofReal (‖z‖^(γ^2/2))*J) ≤ I ∧
    I ≤ ENNReal.ofReal ((1+R)^(γ^2/2)*(1-η)⁻¹^|γ*α₂|)*
      (ENNReal.ofReal (‖z‖^(γ^2/2))*J) := by
  dsimp only
  let E := {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ < Real.exp (-T)}
  have hE : MeasurableSet E := (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)
  have hb (x : ℂ) (hx : x ∈ E) := reflected_inner_kernel_squeeze γ α₁ α₂ α₃ R
    _ z x hR hR₁ (Real.exp_pos _).le hT hz hx.1
    (hx.2.le.trans hsep) hx.2.le
  constructor
  · rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hE] with x hx
    simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ (1-R)^(γ^2/2)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (1-Real.exp (-(T : ℝ)))⁻¹^(-|γ*α₂|)),
      ENNReal.ofReal_mul,
      ENNReal.ofReal_mul (Real.rpow_nonneg hz.le (γ^2/2)),mul_assoc] using
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (hb x hx).1) (ENNReal.ofReal (reflected_global_reinsertionWeight γ A x))
  · rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hE] with x hx
    simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ (1+R)^(γ^2/2)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (1-Real.exp (-(T : ℝ)))⁻¹^|γ*α₂|),
      ENNReal.ofReal_mul,
      ENNReal.ofReal_mul (Real.rpow_nonneg hz.le (γ^2/2)),mul_assoc] using
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (hb x hx).2) (ENNReal.ofReal (reflected_global_reinsertionWeight γ A x))

/-! Compact spatial tests for the literal reflected kernel. -/

/-- The integration-point kernel is continuous away from its two singular roots; its moving
insertion has a nonnegative exponent and does not need to be excluded. -/
theorem reflected_spatial_kernel_continuousOn (γ α₁ α₂ α₃ : ℝ) (z : ℂ) :
    ContinuousOn (gammaHalfKernel γ α₁ α₂ α₃ z) ({0, 1})ᶜ := by
  intro x hx
  have hx0 : x ≠ 0 := fun h => hx (by simp [h])
  have hx1 : x ≠ 1 := fun h => hx (by simp [h])
  have h0 := norm_pos_iff.mpr hx0
  have h1 := norm_pos_iff.mpr (sub_ne_zero.mpr hx1)
  have hplus : Continuous normPlus := by unfold normPlus; fun_prop
  have hpp : 0 < normPlus x := by unfold normPlus; positivity
  exact (((((continuous_id.sub continuous_const).norm.continuousAt).rpow_const
    (Or.inr (by positivity))).mul (hplus.continuousAt.rpow_const (Or.inl hpp.ne'))).div
    ((continuous_norm.continuousAt.rpow_const (Or.inl h0.ne')).mul (((continuous_id.sub continuous_const).norm.continuousAt).rpow_const (Or.inl h1.ne'))) (mul_ne_zero (Real.rpow_pos_of_pos h0 _).ne'
      (Real.rpow_pos_of_pos h1 _).ne')).continuousWithinAt

/-! # Finiteness of the supplied limiting Coulomb mass

A small positive moment exists when every finite and infinite charge is below
`Q`. No total-charge condition is needed for almost-sure mass finiteness.
-/

/-- Small positive GMC moments imply finiteness for every subcritical root configuration. -/
theorem reflected_coulombMass_ae_finite {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    {N : ℕ} (z : Fin N → ℂ) (hz : Function.Injective z) (α : Fin N → ℝ) (αinf : ℝ)
    (hα : ∀ k, α k < Q γ) (hαinf : αinf < Q γ) :
    ∀ᵐ ω ∂P, coulombMass γ (M ω) α z αinf < ⊤ := by
  have h4 : 0 < 4 / γ ^ 2 := by positivity
  have hi : 0 < 2 / γ * (Q γ - αinf) :=
    mul_pos (div_pos (by norm_num) hγ) (sub_pos.mpr hαinf)
  have hk : ∀ k, 0 < 2 / γ * (Q γ - α k) := fun k =>
    mul_pos (div_pos (by norm_num) hγ) (sub_pos.mpr (hα k))
  have e1 : ∀ᶠ t in nhdsWithin 0 (Ioi 0), t ∈ Ioo 0 (4 / γ ^ 2) := Ioo_mem_nhdsGT h4
  have e2 : ∀ᶠ t in nhdsWithin 0 (Ioi 0), t ∈ Ioo 0 (2 / γ * (Q γ - αinf)) :=
    Ioo_mem_nhdsGT hi
  obtain ⟨t, ht⟩ := (e1.and (e2.and (eventually_all.mpr fun k => Ioo_mem_nhdsGT (hk k)))).exists
  have hmoment := coulombMass_moment_lt_top_of_pos P X hX γ hγ hγ₂ M hM
    z hz α αinf t ht.1.1 ht.1.2 (fun k => (ht.2.2 k).2) ht.2.1.2
  have hm := gmc_coulombMass_aemeasurable P X hX γ hγ hγ₂ M hM α z αinf
  filter_upwards [ae_lt_top' (hm.pow_const t) hmoment.ne] with ω hω
  by_contra hn
  rw [not_lt_top_iff.mp hn, ENNReal.top_rpow_of_pos ht.1.1] at hω
  exact lt_irrefl _ hω

/-- The literal rho mass is almost surely finite whenever its three charges are below `Q`. -/
theorem reflected_rho_ae_finite {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) :
    ∀ᵐ ω ∂P, rho γ (M ω) α₁ α₂ α₃ < ⊤ := by
  filter_upwards [reflected_coulombMass_ae_finite P X hX γ hγ hγ₂ M hM
    ![0, 1] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all) ![α₁, α₂] α₃ (by
      intro k
      fin_cases k
      · exact hα₁
      · exact hα₂) hα₃,
    gmc_rho_eq_coulombMass_ae P X hX γ hγ hγ₂ M hM α₁ α₂ α₃] with ω hf he
  exact he ▸ hf

end DOZZ.Proofs
