/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.Reflected.FirstOrderFreezing
public import DOZZ.FourPoint.Reflected.WilliamsParetoIntegral

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-! Deterministic restart and Williams' law for the actual source lateral projection. -/

/-- Restarting an actual continuous inward Brownian half preserves its full path law. -/
theorem reflected_restarted_radial_path_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (A : Ω → TwoSidedPath)
    (hA : AEMeasurable A P) (hB : IsBrownianReal (fun t ω => A ω t) P)
    (T : ℝ≥0) :
    P.map (fun ω => brownianShiftPath T (radialPositiveHalf (A ω))) =
      P.map (fun ω => radialPositiveHalf (A ω)) := by
  have he := (AEMeasurable.map_map_of_aemeasurable (continuous_brownianShiftPath.measurable.comp (measurable_const.prodMk measurable_id)).aemeasurable (continuous_radialPositiveHalf.measurable.comp_aemeasurable hA)).symm.trans
    (brownianPath_deterministic_shift_map _
      (radialPositiveHalf_map_isBrownian P A hA hB) T)
  assumption

/-! Full stopped-past independence at the deterministic radial restart. -/

/-- The entire continuous future increment path is independent of the entire stopped past. -/
theorem reflected_brownian_future_indep_stopped_past
    (P : Measure BrownianPath) (hB : IsBrownianReal (fun t p => p t) P) (T : ℝ≥0) :
    IndepFun (brownianShiftPath T) (stopBrownianPath · T) P := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (ℝ≥0)
  let _ := hSc.to_subtype
  let E : BrownianPath → (S → ℝ) := fun p t => p t.1
  have hmE : Measurable E := Measurable.of_eval fun t => ContinuousMap.measurable_eval _
  have hEmb : MeasurableEmbedding E := hmE.measurableEmbedding (by
    intro p q hpq
    apply ContinuousMap.ext
    exact congrFun (hSd.denseRange_val.equalizer p.continuous q.continuous hpq))
  let r : (Iic T → ℝ) → (S → ℝ) := fun p t => p ⟨min t.1 T, min_le_right _ _⟩
  have hr : Measurable r := Measurable.of_eval fun t => measurable_pi_apply _
  let e : (ℝ≥0 → ℝ) → (S → ℝ) := fun p t => p t.1
  have he : Measurable e := Measurable.of_eval fun t => measurable_pi_apply _
  have hi := (hB.indepFun_shift T).comp he hr
  change IndepFun (E ∘ brownianShiftPath T) (E ∘ (stopBrownianPath · T)) P at hi
  rw [IndepFun_iff_Indep, ← MeasurableSpace.comap_comp,
    ← MeasurableSpace.comap_comp, hEmb.comap_eq] at hi
  exact (IndepFun_iff_Indep _ _ P).mpr hi

/-- The restarted inward path is independent of both the complete exterior half and the
stopped inward half, together with any actual lateral input independent of the full path. -/
theorem reflected_radial_future_indep_full_past_lateral
    {Ω ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace ζ]
    (P : Measure Ω) (A : Ω → TwoSidedPath) (hA : AEMeasurable A P)
    (hB : IsBrownianReal (fun t ω => A ω t) P)
    (hhalves : IndepFun (fun ω => fun t : ℝ≥0 => A ω t)
      (fun ω => fun t : ℝ≥0 => A ω (-t)) P)
    (N : Ω → ζ) (hN : AEMeasurable N P) (hi : IndepFun A N P) (T : ℝ≥0) :
    IndepFun (fun ω => brownianShiftPath T (radialPositiveHalf (A ω)))
      (fun ω => ((stopBrownianPath (radialPositiveHalf (A ω)) T,
        radialNegativeHalf (A ω)), N ω)) P := by
  /- Pulling the canonical stopped-past law back along the actual radial path retains it. -/
  have reflected_radial_future_indep_stopped_past :
      IndepFun (fun ω => brownianShiftPath T (radialPositiveHalf (A ω)))
        (fun ω => stopBrownianPath (radialPositiveHalf (A ω)) T) P := by
    let _ : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
    let D := fun ω => radialPositiveHalf (A ω)
    have hD : AEMeasurable D P := continuous_radialPositiveHalf.measurable.comp_aemeasurable hA
    have hs : Measurable (brownianShiftPath T) :=
      continuous_brownianShiftPath.measurable.comp (measurable_const.prodMk measurable_id)
    have hp : Measurable (stopBrownianPath · T) :=
      continuous_stopBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)
    have hi := (indepFun_iff_map_prod_eq_prod_map_map hs.aemeasurable hp.aemeasurable).mp
      (reflected_brownian_future_indep_stopped_past (P.map D) (radialPositiveHalf_map_isBrownian P A hA hB) T)
    rw [AEMeasurable.map_map_of_aemeasurable (hs.prodMk hp).aemeasurable hD, AEMeasurable.map_map_of_aemeasurable hs.aemeasurable hD, AEMeasurable.map_map_of_aemeasurable hp.aemeasurable hD] at hi
    exact (indepFun_iff_map_prod_eq_prod_map_map
      (hs.comp_aemeasurable hD) (hp.comp_aemeasurable hD)).mpr hi
  let _ : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let F : TwoSidedPath → BrownianPath := fun a => brownianShiftPath T (radialPositiveHalf a)
  let H : TwoSidedPath → BrownianPath := fun a => stopBrownianPath (radialPositiveHalf a) T
  have hF : Measurable F := continuous_brownianShiftPath.measurable.comp
    (measurable_const.prodMk continuous_radialPositiveHalf.measurable)
  have hH : Measurable H := continuous_stopBrownianPath.measurable.comp
    (measurable_const.prodMk continuous_radialPositiveHalf.measurable)
  have hminus := continuous_radialNegativeHalf.measurable.comp_aemeasurable hA
  have hfull := reflected_independence_regroup P
    (fun ω => F (A ω)) (fun ω => H (A ω)) (fun ω => radialNegativeHalf (A ω))
    (hF.comp_aemeasurable hA) (hH.comp_aemeasurable hA) hminus (reflected_radial_future_indep_stopped_past) (by
      exact (radialHalves_indepFun P A hhalves).comp₀ (continuous_radialPositiveHalf.measurable.comp_aemeasurable hA) hminus ((continuous_brownianShiftPath.measurable.comp
          (measurable_const.prodMk measurable_id)).prodMk
        (continuous_stopBrownianPath.measurable.comp (measurable_const.prodMk measurable_id))).aemeasurable
        measurable_id.aemeasurable)
  exact reflected_independence_regroup P (fun ω => F (A ω))
    (fun ω => (H (A ω), radialNegativeHalf (A ω))) N
    (hF.comp_aemeasurable hA)
    ((hH.comp_aemeasurable hA).prodMk hminus) hN hfull (hi.comp₀ hA hN (hF.prodMk (hH.prodMk continuous_radialNegativeHalf.measurable)).aemeasurable
      measurable_id.aemeasurable)

/-! The Williams inner copy retains its joint law with the actual outer past. -/

/-- A measurable code for the inward exponential mass on all measure-valued inputs. -/
def reflectedInwardPolarMassCode (γ ν : ℝ)
    (p : BrownianPath × Measure ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, ∫⁻ t, (if 0 < t then ENNReal.ofReal
    (Real.exp (γ * (p.1 (Real.toNNReal t) - ν * t))) else 0)
      ∂(finiteRestrictionOnSet (translationShell n) p.2 : Measure ℝ)

/-- The measurable code agrees with the literal polar integral on every locally finite input. -/
theorem reflected_inwardPolarMassCode_eq (γ ν : ℝ) (D : BrownianPath) (Z : Measure ℝ)
    (hfin : ∀ a b : ℝ, Z (Icc a b) < ⊤) :
    reflectedInwardPolarMassCode γ ν (D,Z) =
      ∫⁻ t, (if 0 < t then ENNReal.ofReal
        (Real.exp (γ * (D (Real.toNNReal t) - ν * t))) else 0) ∂Z := by
  have hshell (n : ℕ) :=
    lt_of_le_of_lt (measure_mono (translationShell_subset_window n)) (hfin _ _)
  exact (lintegral_eq_tsum_finiteRestrictionOnSet_translationShell _ Z hshell).symm

/-- The polar mass is jointly measurable in the continuous Brownian path and lateral measure. -/
theorem reflected_measurable_inwardPolarMassCode (γ ν : ℝ) :
    Measurable (reflectedInwardPolarMassCode γ ν) := by
  apply Measurable.tsum
  intro n
  exact (measurable_lintegral_finiteMeasure_parameter (Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    (((continuous_eval.measurable.comp (measurable_fst.prodMk
      (continuous_real_toNNReal.measurable.comp measurable_snd))).sub (measurable_snd.const_mul ν)).const_mul γ).exp.ennreal_ofReal measurable_const)).comp
    (measurable_fst.prodMk
      ((measurable_finiteRestrictionOnSet _ (measurableSet_translationShell n)).comp measurable_snd))

/-! Replacing only the independent inner lateral copy preserves the correlated outer past. -/

/-- A change of lateral version with identical measure law leaves the copied polar observable
and its entire outer-past mark unchanged. -/
theorem reflected_copied_polar_law_congr
    {Ω ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace ζ]
    (P : Measure Ω) [IsProbabilityMeasure P] (γ ν : ℝ)
    (Y : Ω → ζ) (D : Ω → BrownianPath) (Z Z' : Ω → Measure ℝ)
    (hY : AEMeasurable Y P) (hD : AEMeasurable D P)
    (hZ : AEMeasurable Z P) (hZ' : AEMeasurable Z' P)
    (hfin : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Icc a b) < ⊤)
    (hfin' : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z' ω (Icc a b) < ⊤)
    (hlaw : P.map Z' = P.map Z) :
    (P.prod P).map (fun ω => (Y ω.1, ∫⁻ t,
      (if 0 < t then ENNReal.ofReal (Real.exp
        (γ*(D ω.1 (Real.toNNReal t)-ν*t))) else 0) ∂Z' ω.2)) =
    (P.prod P).map (fun ω => (Y ω.1, ∫⁻ t,
      (if 0 < t then ENNReal.ofReal (Real.exp
        (γ*(D ω.1 (Real.toNNReal t)-ν*t))) else 0) ∂Z ω.2)) := by
  let H : (ζ × BrownianPath) × Measure ℝ → ζ × ℝ≥0∞ := fun p => (p.1.1, reflectedInwardPolarMassCode γ ν (p.1.2,p.2))
  have hF := reflected_measurable_inwardPolarMassCode γ ν
  have hH : Measurable H := (measurable_fst.comp measurable_fst).prodMk
    (hF.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hp (W : Ω → Measure ℝ) (hW : AEMeasurable W P)
      (hf : ∀ᵐ ω ∂P, ∀ a b : ℝ, W ω (Icc a b) < ⊤) :
      (P.prod P).map (fun ω => (Y ω.1, ∫⁻ t,
        (if 0 < t then ENNReal.ofReal (Real.exp
          (γ*(D ω.1 (Real.toNNReal t)-ν*t))) else 0) ∂W ω.2)) =
      ((P.map (fun ω => (Y ω,D ω))).prod (P.map W)).map H := by
    have hpack :=
      ((hY.prodMk hD).comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving).prodMk
        (hW.comp_quasiMeasurePreserving measurePreserving_snd.quasiMeasurePreserving)
    have he : (fun ω : Ω × Ω => (Y ω.1, ∫⁻ t,
        (if 0 < t then ENNReal.ofReal (Real.exp
          (γ*(D ω.1 (Real.toNNReal t)-ν*t))) else 0) ∂W ω.2)) =ᵐ[P.prod P]
        fun ω => H ((Y ω.1,D ω.1),W ω.2) := by
      filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hf] with ω hω
      exact Prod.ext rfl (reflected_inwardPolarMassCode_eq γ ν _ _ hω).symm
    rw [Measure.map_congr he]
    erw [← AEMeasurable.map_map_of_aemeasurable hH.aemeasurable hpack,
      reflected_map_prod_ae P (fun ω => (Y ω,D ω)) W (hY.prodMk hD) hW]
  rw [hp Z' hZ' hfin', hp Z hZ hfin, hlaw]

/-- Deterministic translation of the independent inner lateral copy leaves the Williams law
and its correlated outer-past mark unchanged. -/
theorem reflected_copied_translated_williams_joint_law
    {Ω ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace ζ]
    (P : Measure Ω) (D : Ω → BrownianPath) (hD : AEMeasurable D P)
    (hB : IsBrownianReal (fun t p => p t) (P.map D))
    (γ : ℝ) (Z : Ω → Measure ℝ) (hZ : IsLateralGMCOf P γ Z)
    (hDZ : IndepFun D Z P) (Y : Ω → ζ) (hY : AEMeasurable Y P)
    (hYD : IndepFun Y D P) (ν : ℝ) (hν : 0 < ν)
    (Qν : Measure BrownianPath) (hQν : IsNegativeConditionedBrownianLaw ν Qν) (T : ℝ≥0) :
    (P.prod P).map (fun ω => (Y ω.1, ∫⁻ t,
      (if 0 < t then ENNReal.ofReal (Real.exp
        (γ * (D ω.1 (Real.toNNReal t) - ν * t))) else 0) ∂(Z ω.2).map (· - (T : ℝ)))) =
      (P.map Y).prod
        ((((((brownianMaximumReferenceLaw ν).prod Qν).map
          (fun v => (v.1, negativeConditionedLastExitSegment v.1 v.2))).prod Qν).prod
            (P.map Z)).map (williamsMassFunctional γ)) := by
  /- The independent inner lateral copy has Williams' exact law jointly with any actual outer
past independent of the restarted Brownian path. No independence of the source lateral
measure from that outer past is required. -/
  have reflected_copied_williams_joint_law :
      (P.prod P).map (fun ω => (Y ω.1, ∫⁻ t,
        (if 0 < t then ENNReal.ofReal (Real.exp
          (γ * (D ω.1 (Real.toNNReal t) - ν * t))) else 0) ∂Z ω.2)) =
        (P.map Y).prod
          ((((((brownianMaximumReferenceLaw ν).prod Qν).map
            (fun v => (v.1, negativeConditionedLastExitSegment v.1 v.2))).prod Qν).prod
              (P.map Z)).map (williamsMassFunctional γ)) := by
    let _ : IsProbabilityMeasure P := hZ.2.2.1
    have hZm := hZ.2.2.2.1
    let F := reflectedInwardPolarMassCode γ ν
    have hF := reflected_measurable_inwardPolarMassCode γ ν
    have he : (fun ω : Ω × Ω => (Y ω.1, ∫⁻ t,
        (if 0 < t then ENNReal.ofReal (Real.exp (γ * (D ω.1 (Real.toNNReal t)-ν*t))) else 0)
          ∂Z ω.2)) =ᵐ[P.prod P] (fun ω : Ω × Ω => (Y ω.1, F (D ω.1,Z ω.2))) := by
      filter_upwards [(measurePreserving_snd.quasiMeasurePreserving.ae hZ.2.2.2.2.1)] with ω hω
      exact Prod.ext rfl (reflected_inwardPolarMassCode_eq γ ν _ _ hω).symm
    rw [Measure.map_congr he]
    have hm := AEMeasurable.map_map_of_aemeasurable
      (measurable_id.prodMap hF).aemeasurable ((hY.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving).prodMk
        ((hD.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving).prodMk
          (hZm.comp_quasiMeasurePreserving measurePreserving_snd.quasiMeasurePreserving)))
    change ((P.prod P).map (fun ω : Ω × Ω => (Y ω.1,(D ω.1,Z ω.2)))).map
      (Prod.map id F) = (P.prod P).map (fun ω : Ω × Ω => (Y ω.1,F (D ω.1,Z ω.2))) at hm
    rw [← hm, reflected_copied_triple_law P Y D Z hY hD hZm hYD,
      ← Measure.map_prod_map _ _ measurable_id hF, Measure.map_id,
      ← (indepFun_iff_map_prod_eq_prod_map_map hD hZm).mp hDZ,
      AEMeasurable.map_map_of_aemeasurable hF.aemeasurable (hD.prodMk hZm)]
    simp [Function.comp_def,
      Measure.map_congr (hZ.2.2.2.2.1.mono fun ω hω => reflected_inwardPolarMassCode_eq γ ν (D ω) (Z ω) hω)]
    rw [williams_polar_mass_law P D hD hB γ Z hZ hDZ ν hν Qν hQν]
  let _ : IsProbabilityMeasure P := hZ.2.2.1
  let ZT := fun ω => (Z ω).map (fun s => s - (T : ℝ))
  have ht := lateralGMC_random_translation P γ Z hZ D hD hDZ
    (fun _ => -(T : ℝ)) measurable_const
  have hZT : AEMeasurable ZT P := by measurability
  have hlaw : P.map ZT = P.map Z := by grind
  refine (reflected_copied_polar_law_congr P γ ν Y D Z ZT hY hD hZ.2.2.2.1 hZT
    hZ.2.2.2.2.1 ?_ hlaw).trans
      (reflected_copied_williams_joint_law)
  filter_upwards [hZ.2.2.2.2.1] with ω hω a b
  have he : (· - (T : ℝ)) ⁻¹' Icc a b = Icc (a+T) (b+T) := by
    ext s
    simp only [mem_preimage, mem_Icc, le_sub_iff_add_le, sub_le_iff_le_add]
  simp [ZT,
    Measure.map_apply (show Measurable (fun s : ℝ => s - (T : ℝ)) from measurable_id.sub_const _) measurableSet_Icc,
    he]
  exact hω _ _

/-! Measurability of the literal translated inner polar mass. -/

theorem reflected_translated_polar_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Ω → BrownianPath) (hD : AEMeasurable D P) (Z : Ω → Measure ℝ)
    (hZ : AEMeasurable Z P) (hfin : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Icc a b) < ⊤)
    (γ ν T : ℝ) : AEMeasurable (fun ω => ∫⁻ t,
      (if 0 < t then ENNReal.ofReal (Real.exp (γ*(D ω.1 (Real.toNNReal t)-ν*t))) else 0)
        ∂(Z ω.2).map (·-T)) (P.prod P) := by
  let W := fun ω => locallyFiniteTranslation (-T,Z ω)
  have he : W =ᵐ[P] (fun ω => (Z ω).map (·-T)) := by
    filter_upwards [hfin] with ω hω
    simpa only [sub_eq_add_neg] using locallyFiniteTranslation_eq_map _ _
      (fun n => hω _ n)
  have hWf : ∀ᵐ ω ∂P, ∀ a b : ℝ, W ω (Icc a b) < ⊤ := by
    filter_upwards [he,hfin] with ω hω hf a b
    rw [hω,Measure.map_apply (show Measurable (fun s : ℝ => s-T) from measurable_id.sub_const T) measurableSet_Icc]
    simpa using hf _ _
  apply ((reflected_measurable_inwardPolarMassCode γ ν).comp_aemeasurable
    ((hD.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving).prodMk
      ((measurable_locallyFiniteTranslation.comp_aemeasurable
        (aemeasurable_const.prodMk hZ)).comp_quasiMeasurePreserving measurePreserving_snd.quasiMeasurePreserving))).congr
  filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae he,
    measurePreserving_snd.quasiMeasurePreserving.ae hWf] with ω heω hfω
  dsimp only [Function.comp_apply]
  rw [reflected_inwardPolarMassCode_eq γ ν _ _ hfω,heω]

/-! Exact polar identification of the actual inner radial comparison mass. -/

/-- The actual radial singular mass on the inner punctured disk is the literal lateral
exponential integral. This identity does not assume any independence or chaos law. -/
theorem reflected_inner_radial_polar (γ α : ℝ) (A : TwoSidedPath)
    (M : Measure ℂ) (T : ℝ≥0) :
    (∫⁻ x in {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ < Real.exp (-T)},
      ENNReal.ofReal (‖x‖ ^ (-(γ * α))) ∂M) =
      ∫⁻ s in Ioi T, ENNReal.ofReal
        (Real.exp (γ * (A s - (Q γ - α) * s))) ∂lateralProjectedGMC γ A M := by
  let f : ℝ → ℝ≥0∞ := fun s => if T < s then
    ENNReal.ofReal (Real.exp (γ * α * s)) else 0
  have hi := lateralProjectedGMC_reinsert_lintegral γ A M f (Measurable.ite
    (measurableSet_lt measurable_const measurable_id)
    ((measurable_id.const_mul (γ * α)).exp).ennreal_ofReal measurable_const)
  have hright : (∫⁻ x, if x = 0 then 0 else f (-Real.log ‖x‖) ∂M) =
      ∫⁻ x in {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ < Real.exp (-T)},
        ENNReal.ofReal (‖x‖ ^ (-(γ * α))) ∂M := by
    have hE : MeasurableSet {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ < Real.exp (-T)} :=
      (measurableSet_lt measurable_const measurable_norm).inter
        (measurableSet_lt measurable_norm measurable_const)
    rw [← lintegral_indicator hE]
    apply lintegral_congr
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have hxp := norm_pos_iff.mpr hx
      have he : T < -Real.log ‖x‖ ↔ ‖x‖ < Real.exp (-T) := by
        rw [← Real.log_lt_iff_lt_exp hxp]
        constructor <;> intro hh <;> linarith
      by_cases hs : T < -Real.log ‖x‖
      · rw [indicator_of_mem (show x ∈ {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ < Real.exp (-(T : ℝ))}
          from ⟨hxp, he.mp hs⟩)]
        simp only [hx, ite_false, f, ite_eq_left hs, Real.rpow_def_of_pos hxp]
        congr 2
        ring
      · rw [indicator_of_notMem (show x ∉ {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ < Real.exp (-T)}
          from fun hh => hs (he.mpr hh.2))]
        grind
  refine hright.symm.trans (hi.symm.trans ?_)
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro s
  by_cases hs : T < s
  · rw [indicator_of_mem (show s ∈ Ioi (T : ℝ) from hs)]
    simp [f, ite_eq_left hs, lateralForwardWeight, abs_of_nonneg (T.coe_nonneg.trans hs.le),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  · simp [f, ite_eq_right hs, mul_zero, indicator_of_notMem (show s ∉ Ioi (T : ℝ) from hs)]

/-- Deterministic radial restart extracts the exact scalar prefactor and translates the actual
lateral measure. The equality is samplewise and retains extended-real integrals. -/
theorem reflected_inner_polar_restart (γ ν : ℝ) (A : TwoSidedPath)
    (Z : Measure ℝ) (T : ℝ≥0) :
    (∫⁻ s in Ioi T, ENNReal.ofReal (Real.exp (γ * (A s - ν * s))) ∂Z) =
      ENNReal.ofReal (Real.exp (γ * (A T - ν * T))) *
        ∫⁻ u, (if 0 < u then ENNReal.ofReal (Real.exp
          (γ * (brownianShiftPath T (radialPositiveHalf A) (Real.toNNReal u) - ν * u))) else 0)
            ∂Z.map (· - (T : ℝ)) := by
  let D := brownianShiftPath T (radialPositiveHalf A)
  let f : ℝ → ℝ≥0∞ := fun u => if 0 < u then ENNReal.ofReal
    (Real.exp (γ * (D (Real.toNNReal u) - ν * u))) else 0
  have hf : Measurable f := Measurable.ite
    (measurableSet_lt measurable_const measurable_id)
    (((D.continuous.measurable.comp measurable_real_toNNReal).sub
      (measurable_id.const_mul ν)).const_mul γ).exp.ennreal_ofReal measurable_const
  rw [lintegral_map hf (show Measurable (· - (T : ℝ)) from
      measurable_id.sub_const _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro s
  by_cases hs : T < s
  · rw [indicator_of_mem (show s ∈ Ioi (T : ℝ) from hs)]
    have hu := sub_pos.mpr hs
    have hval : D (Real.toNNReal (s - T)) = A s - A T := by
      change A (T + Real.toNNReal (s - T)) - A T = _
      conv_lhs => arg 1; arg 2; equals s =>
        rw [Real.coe_toNNReal _ hu.le]
        ring
    simp [f, ite_eq_left hu, hval, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  · rw [indicator_of_notMem (show s ∉ Ioi (T : ℝ) from hs)]
    grind

/-! The actual source parameters supply both moment inputs of the signed Pareto estimate. -/

/-- The source retained mass and actual restart scale supply both integrable Pareto weights;
positive finite mass is proved from source moments rather than assumed. -/
theorem reflected_source_pareto_weights_integrable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (ν h p α₁ α₂ α₃ ξ : ℝ) (hν : 0 < ν) (hh : 0 ≤ h) (hp : 0 < p)
    (hξ : 0 < ξ) (hξ1 : ξ < 1)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (z : ℂ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz : ‖z‖ ≤ 1) :
    let A := fun ω => (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
    let b := reflected_radial_scale γ ν h Xc z
    let a := 2*ν/γ
    (∀ᵐ ω ∂P, 0 < A ω) ∧
      Integrable (fun ω => A ω^(-p)*(b ω/A ω)^a) P ∧
      Integrable (fun ω => A ω^(-p)*(b ω/A ω)) P := by
  let A := fun ω => (gammaHalfOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal
  let a := 2*ν/γ
  have hpos :=
    (reflected_source_outerMass_positive_finite_ae P X hX γ hγ hγ₂ M hM
      α₁ α₂ α₃ ξ hα₁ hα₂ hα₃ z hz0 hz1 hz (by
        simpa using Real.rpow_le_rpow (norm_nonneg z) hz (sub_nonneg.mpr hξ1.le))).mono
        fun ω hω => ENNReal.toReal_pos hω.1.ne' hω.2.ne
  have hβ (ω : Ω) : 0 ≤ reflected_radial_scale γ ν h Xc z ω := (Real.exp_pos _).le
  have h0 := (reflected_radial_scale_real_expectation P X hX γ hγ hγ₂ M hM Xc hc
    ν h a α₁ α₂ α₃ ξ (p+a) hh hξ hξ1 (add_pos hp (div_pos (mul_pos (by norm_num) hν) hγ)).le z hz0 hz).1
  have h1 := (reflected_radial_scale_real_expectation P X hX γ hγ hγ₂ M hM Xc hc
    ν h 1 α₁ α₂ α₃ ξ (p+1) hh hξ hξ1 (by linarith) z hz0 hz).1
  have he0 : -(p+a) = -p-a := by ring
  have he1 : -(p+1) = -p-1 := by ring
  simp only [he0] at h0
  simp only [he1,Real.rpow_one] at h1
  refine ⟨hpos, h0.congr ?_, h1.congr ?_⟩
  · filter_upwards [hpos] with ω hω
    exact (reflected_pareto_parameter_weights p a _ _ hω (hβ ω)).1.symm
  · filter_upwards [hpos] with ω hω
    exact (reflected_pareto_parameter_weights p a _ _ hω (hβ ω)).2.symm

/-! Signed expectations of extended-real inverse-mass increments. -/

theorem reflected_ennreal_inverse_increment_expectation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (A T : Ω → ℝ≥0∞)
    (hA : AEMeasurable A P) (hT : AEMeasurable T P) (p : ℝ) (hp : 0 ≤ p)
    (hfin : (∫⁻ ω, A ω^(-p) ∂P) < ⊤) :
    (∫⁻ ω, (A ω+T ω)^(-p) ∂P) < ⊤ ∧
    Integrable (fun ω => ((A ω+T ω)^(-p)).toReal-(A ω^(-p)).toReal) P ∧
    (∫⁻ ω, (A ω+T ω)^(-p) ∂P).toReal-(∫⁻ ω, A ω^(-p) ∂P).toReal =
      ∫ ω, ((A ω+T ω)^(-p)).toReal-(A ω^(-p)).toReal ∂P := by
  have hsum := lt_of_le_of_lt
    (lintegral_mono (fun ω => ennreal_rpow_antitone_of_nonpos
      (le_add_of_nonneg_right (show 0 ≤ T ω from bot_le)) (neg_nonpos.mpr hp))) hfin
  have hmA := hA.pow_const (-p)
  have hmS : AEMeasurable (fun ω => (A ω+T ω)^(-p)) P := (hA.add hT).pow_const _
  have hiA := integrable_toReal_of_lintegral_ne_top hmA hfin.ne
  have hiS := integrable_toReal_of_lintegral_ne_top hmS hsum.ne
  refine ⟨hsum,hiS.sub hiA,?_⟩
  rw [integral_sub hiS hiA,integral_toReal hmS (ae_lt_top' hmS hsum.ne),
    integral_toReal hmA (ae_lt_top' hmA hfin.ne)]

/-! Kernel coefficient bounds remain valid for infinite added masses. -/

theorem reflected_ennreal_inverse_increment_scaled (p c : ℝ) (A J : ℝ≥0∞)
    (hp : 0 < p) (hc : 0 < c) (hA : 0 < A) (hAf : A ≠ ⊤) :
    max 1 c*(((A+J)^(-p)).toReal-(A^(-p)).toReal) ≤
      ((A+ENNReal.ofReal c*J)^(-p)).toReal-(A^(-p)).toReal ∧
    ((A+ENNReal.ofReal c*J)^(-p)).toReal-(A^(-p)).toReal ≤
      min 1 c*(((A+J)^(-p)).toReal-(A^(-p)).toReal) := by
  by_cases hJ : J = ⊤
  · simp only [hJ,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne',add_top,ENNReal.top_rpow_of_neg (neg_neg_of_pos hp),
      ENNReal.toReal_zero,zero_sub]
    have hmax : 1 ≤ max 1 c := le_max_left _ _
    have hmin : min 1 c ≤ 1 := min_le_left _ _
    constructor <;> nlinarith only [hmax,hmin,(ENNReal.toReal_nonneg (a := A^(-p)))]
  · simp only [← ENNReal.toReal_rpow,ENNReal.toReal_add hAf hJ,
      ENNReal.toReal_add hAf (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ),ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le]
    by_cases hc1 : c ≤ 1
    · simpa only [max_eq_left hc1,min_eq_right hc1,one_mul] using
        reflected_inverse_increment_scale_small p A.toReal J.toReal c hp.le (ENNReal.toReal_pos hA.ne' hAf) ENNReal.toReal_nonneg hc.le hc1
    · have h1c := le_of_lt (lt_of_not_ge hc1)
      simpa only [max_eq_right h1c,min_eq_left h1c,one_mul] using
        reflected_inverse_increment_scale_large p A.toReal J.toReal c hp.le (ENNReal.toReal_pos hA.ne' hAf) ENNReal.toReal_nonneg h1c

theorem reflected_ennreal_kernel_increment_squeeze (p cLo cHi : ℝ) (A J I : ℝ≥0∞)
    (hp : 0 < p) (hcLo : 0 < cLo) (hcHi : 0 < cHi) (hA : 0 < A) (hAf : A ≠ ⊤)
    (hlo : ENNReal.ofReal cLo*J ≤ I) (hhi : I ≤ ENNReal.ofReal cHi*J) :
    max 1 cHi*(((A+J)^(-p)).toReal-(A^(-p)).toReal) ≤
      ((A+I)^(-p)).toReal-(A^(-p)).toReal ∧
    ((A+I)^(-p)).toReal-(A^(-p)).toReal ≤
      min 1 cLo*(((A+J)^(-p)).toReal-(A^(-p)).toReal) := by
  have hbound (K : ℝ≥0∞) := ne_top_of_le_ne_top (by finiteness)
    (ennreal_rpow_antitone_of_nonpos (le_add_of_nonneg_right (show 0 ≤ K from bot_le))
      (neg_nonpos.mpr hp.le))
  refine ⟨(reflected_ennreal_inverse_increment_scaled p cHi A J hp hcHi hA hAf).1.trans (sub_le_sub_right (ENNReal.toReal_mono (hbound I)
    (ennreal_rpow_antitone_of_nonpos (add_le_add_right hhi A) (neg_nonpos.mpr hp.le))) _),?_⟩
  exact (sub_le_sub_right (ENNReal.toReal_mono (hbound _)
    (ennreal_rpow_antitone_of_nonpos (add_le_add_right hlo A) (neg_nonpos.mpr hp.le))) _).trans (reflected_ennreal_inverse_increment_scaled p cLo A J hp hcLo hA hAf).2

/-! Integrating the literal kernel bounds needs only the retained inverse moment. -/

theorem reflected_kernel_inverse_expectation_squeeze
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (A J I : Ω → ℝ≥0∞)
    (hA : AEMeasurable A P) (hJ : AEMeasurable J P) (hI : AEMeasurable I P)
    (p cLo cHi : ℝ) (hp : 0 < p) (hcLo : 0 < cLo) (hcHi : 0 < cHi)
    (hAf : ∀ᵐ ω ∂P, 0 < A ω ∧ A ω ≠ ⊤)
    (hsand : ∀ᵐ ω ∂P, ENNReal.ofReal cLo*J ω ≤ I ω ∧ I ω ≤ ENNReal.ofReal cHi*J ω)
    (hfin : (∫⁻ ω, A ω^(-p) ∂P) < ⊤) :
    let D := (∫⁻ ω, (A ω+J ω)^(-p) ∂P).toReal-(∫⁻ ω, A ω^(-p) ∂P).toReal
    let E := (∫⁻ ω, (A ω+I ω)^(-p) ∂P).toReal-(∫⁻ ω, A ω^(-p) ∂P).toReal
    (∫⁻ ω, (A ω+I ω)^(-p) ∂P) < ⊤ ∧
    (∫⁻ ω, (A ω+J ω)^(-p) ∂P) < ⊤ ∧
    max 1 cHi*D ≤ E ∧ E ≤ min 1 cLo*D := by
  have hi := reflected_ennreal_inverse_increment_expectation P A I hA hI p hp.le hfin
  have hj := reflected_ennreal_inverse_increment_expectation P A J hA hJ p hp.le hfin
  have hpoint : ∀ᵐ ω ∂P,
      max 1 cHi*(((A ω+J ω)^(-p)).toReal-(A ω^(-p)).toReal) ≤
        ((A ω+I ω)^(-p)).toReal-(A ω^(-p)).toReal ∧
      ((A ω+I ω)^(-p)).toReal-(A ω^(-p)).toReal ≤
        min 1 cLo*(((A ω+J ω)^(-p)).toReal-(A ω^(-p)).toReal) := by
    filter_upwards [hAf,hsand] with ω hω hs
    exact reflected_ennreal_kernel_increment_squeeze p cLo cHi _ _ _
      hp hcLo hcHi hω.1 hω.2 hs.1 hs.2
  have hlo := integral_mono_ae (hj.2.1.const_mul _) hi.2.1
    (hpoint.mono fun _ hω => hω.1)
  have hhi := integral_mono_ae hi.2.1 (hj.2.1.const_mul _)
    (hpoint.mono fun _ hω => hω.2)
  rw [integral_const_mul,← hj.2.2,← hi.2.2] at hlo
  rw [integral_const_mul,← hj.2.2,← hi.2.2] at hhi
  exact ⟨hi.1,hj.1,hlo,hhi⟩

/-! A finite added mass converts extended-real inverse moments to signed real increments. -/

theorem reflected_product_inverse_increment_expectation
    {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (P : Measure Ω) (R : Measure Λ) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (A : Ω → ℝ≥0∞) (b : Ω → ℝ) (T : Λ → ℝ≥0∞)
    (hA : AEMeasurable A P) (hb : AEMeasurable b P) (hT : AEMeasurable T R)
    (hAf : ∀ᵐ ω ∂P, A ω ≠ ⊤) (hbf : ∀ᵐ ω ∂P, 0 ≤ b ω)
    (hTf : ∀ᵐ ω ∂R, T ω ≠ ⊤) (p : ℝ) (hp : 0 ≤ p)
    (hfin : (∫⁻ ω, A ω^(-p) ∂P) < ⊤) :
    let D := fun v => ((A v.1).toReal+b v.1*(T v.2).toReal)^(-p)-(A v.1).toReal^(-p)
    (∫⁻ v : Ω × Λ, (A v.1+ENNReal.ofReal (b v.1)*T v.2)^(-p) ∂P.prod R) < ⊤ ∧
    Integrable D (P.prod R) ∧
    (∫⁻ v : Ω × Λ, (A v.1+ENNReal.ofReal (b v.1)*T v.2)^(-p) ∂P.prod R).toReal-
      (∫⁻ ω, A ω^(-p) ∂P).toReal = ∫ v, D v ∂P.prod R := by
  have hbase : (∫⁻ v : Ω × Λ, A v.1^(-p) ∂P.prod R) = ∫⁻ ω, A ω^(-p) ∂P := by
    have he := lintegral_map' (by
      simpa using hA.pow_const (-p))
      (measurable_fst.aemeasurable : AEMeasurable (Prod.fst : Ω × Λ → Ω) (P.prod R))
    rw [(measurePreserving_fst (μ := P) (ν := R)).map_eq] at he
    exact he.symm
  have h := reflected_ennreal_inverse_increment_expectation (P.prod R)
    (fun v : Ω × Λ => A v.1) (fun v => ENNReal.ofReal (b v.1)*T v.2) (hA.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving) ((hb.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving).ennreal_ofReal.mul (hT.comp_quasiMeasurePreserving measurePreserving_snd.quasiMeasurePreserving)) p hp
    (hbase.symm ▸ hfin)
  have he : (fun v : Ω × Λ => ((A v.1+ENNReal.ofReal (b v.1)*T v.2)^(-p)).toReal-
      (A v.1^(-p)).toReal) =ᵐ[P.prod R]
      fun v => ((A v.1).toReal+b v.1*(T v.2).toReal)^(-p)-(A v.1).toReal^(-p) := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hAf,
      measurePreserving_fst.quasiMeasurePreserving.ae hbf,
      measurePreserving_snd.quasiMeasurePreserving.ae hTf] with v hAv hbv hTv
    simp only [← ENNReal.toReal_rpow,
      ENNReal.toReal_add hAv (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hTv),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal hbv]
  refine ⟨h.1,h.2.1.congr he,?_⟩
  rw [← hbase,h.2.2]
  exact integral_congr_ae he

/-! The actual signed decorrelation error is negligible at the reflected fusion power. -/

/-- The multiplicative Kahane error has a linear bound when its exponent is at most one. -/
theorem reflected_comparison_exponential_error_bound (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (Real.exp t-1)*Real.exp t ≤ 2*Real.exp 1*t := by
  have hh := mul_le_mul ((le_abs_self _).trans (by
    simpa only [abs_of_nonneg ht] using Real.abs_exp_sub_one_le
      (show |t| ≤ 1 by rwa [abs_of_nonneg ht]))) (Real.exp_monotone ht1)
    (Real.exp_nonneg t) (mul_nonneg (by norm_num) ht)
  linarith

/-! The retained exterior radial weight is a measurable function of the complete stopped past. -/

/-- Reinsertion written in terms of the two path halves, without a continuity condition at
zero; this makes it a measurable observable on the whole stopped-past carrier. -/
def reflectedPastPlaneWeight (γ : ℝ) (p : BrownianPath × BrownianPath) (x : ℂ) : ℝ :=
  if ‖x‖ = 0 then 0 else Real.exp (γ*(if 0 ≤ -Real.log ‖x‖ then p.1 (Real.toNNReal (-Real.log ‖x‖))
    else p.2 (Real.toNNReal (Real.log ‖x‖)))-γ*Q γ*|Real.log ‖x‖|)

theorem reflected_pastPlaneWeight_measurable (γ : ℝ) :
    Measurable (fun p : (BrownianPath × BrownianPath) × ℂ => reflectedPastPlaneWeight γ p.1 p.2) := by
  classical
  have hl : Measurable (fun p : (BrownianPath × BrownianPath) × ℂ => Real.log ‖p.2‖) :=
    Real.measurable_log.comp (measurable_norm.comp measurable_snd)
  exact Measurable.ite (measurableSet_eq_fun (measurable_norm.comp measurable_snd) measurable_const)
    measurable_const (((Measurable.ite (measurableSet_le (measurable_const) hl.neg) (continuous_eval.measurable.comp
      (measurable_fst.fst.prodMk (continuous_real_toNNReal.measurable.comp hl.neg))) (continuous_eval.measurable.comp
      (measurable_fst.snd.prodMk (continuous_real_toNNReal.measurable.comp hl)))).const_mul γ).sub
      ((continuous_abs.measurable.comp hl).const_mul _)).exp

/-- Before the restart time, the stopped positive half and the complete negative half retain
exactly the full radial reinsertion weight. -/
theorem reflected_pastPlaneWeight_eq (γ : ℝ) (a : TwoSidedPath) (T : ℝ≥0) (x : ℂ)
    (hx : -Real.log ‖x‖ ≤ T) :
    reflectedPastPlaneWeight γ (stopBrownianPath (radialPositiveHalf a) T,radialNegativeHalf a) x =
      reflected_global_reinsertionWeight γ a x := by
  by_cases hx0 : ‖x‖ = 0
  · simp only [reflectedPastPlaneWeight,reflected_global_reinsertionWeight,ite_eq_left hx0]
  rw [reflectedPastPlaneWeight,reflected_global_reinsertionWeight,ite_eq_right hx0,ite_eq_right hx0]
  congr 3
  by_cases hl : 0 ≤ -Real.log ‖x‖
  · rw [ite_eq_left hl]
    change a (min (Real.toNNReal (-Real.log ‖x‖)) T) = _
    rw [Real.coe_toNNReal _ hl,min_eq_left hx]
  · rw [ite_eq_right hl]
    change a (-Real.toNNReal (Real.log ‖x‖)) = _
    rw [Real.coe_toNNReal _ (le_of_lt (neg_neg_iff_pos.mp (lt_of_not_ge hl)))]

end DOZZ.Proofs
