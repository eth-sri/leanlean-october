module

public import NearlyMinimax.ExponentialOrthantTail

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory Set
set_option backward.isDefEq.respectTransparency false

namespace NearlyMinimax

section
/-! Actual logarithmic scale-domain complement bound for the integrated
cardinal interpolation matrix. -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

section
variable (e : κ ≃ ι) {b A : ℝ}
include e

theorem log_scale_tail_reindex {s : κ → ℝ} :
    logScaleTail b A ((MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e) s) = logScaleTail b A s := by
  have hs := e.sum_comp (fun j : ι => Real.log (1 + ((MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e) s) j))
  have hp := e.prod_comp (fun j : ι => (1 + ((MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e) s) j) ^ (-b - 1 : ℝ))
  simp only [MeasurableEquiv.piCongrLeft_apply_apply] at hs hp
  unfold logScaleTail
  simp [*]

theorem log_scale_tail_integral_reindex :
    (∫ t : ι → ℝ in Ici 0, logScaleTail b A t) =
      ∫ s : κ → ℝ in Ici 0, logScaleTail b A s := by
  rw [← exponential_orthant_measure_eq_restrict, ← exponential_orthant_measure_eq_restrict]
  unfold exponentialOrthantMeasure
  rw [← (measurePreserving_piCongrLeft (fun _ : ι => volume.restrict (Ici (0 : ℝ))) e).integral_comp']
  simp_rw [log_scale_tail_reindex]

end

theorem log_scale_tail_integrable_of_card {m : ℕ} (hcard : Fintype.card ι = m + 1)
    {b : ℝ} (hb : 0 < b) (A : ℝ) :
    IntegrableOn (logScaleTail b A : (ι → ℝ) → ℝ) (Ici 0) := by
  let e := (Fintype.equivFinOfCardEq hcard).symm
  rw [IntegrableOn, ← exponential_orthant_measure_eq_restrict]
  apply ((measurePreserving_piCongrLeft (fun _ : ι => volume.restrict (Ici (0 : ℝ))) e).integrable_comp_emb (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e).measurableEmbedding).mp
  have he : (logScaleTail b A) ∘ (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e) =
      (logScaleTail b A : (Fin (m + 1) → ℝ) → ℝ) := by
    funext s
    exact log_scale_tail_reindex e
  rw [he]
  have h : IntegrableOn (logScaleTail b A : (Fin (m + 1) → ℝ) → ℝ) (Ici 0) := by
    apply (integrableOn_exponential_scale_change_iff).mpr
    have h := finite_orthant_tail_integrable (m := m) hb A
    rw [exponential_orthant_measure_eq_restrict] at h
    have he : (fun s : Fin (m + 1) → ℝ => (∏ j, Real.exp (s j)) *
        logScaleTail b A (exponentialScaleMap s)) = finiteOrthantTail b A := by
      funext s
      exact log_scale_tail_change_pointwise b A
    rw [he]
    exact h
  rw [IntegrableOn, ← exponential_orthant_measure_eq_restrict] at h
  exact h

variable {n : ℕ} (hn : 2 ≤ n) (i : Fin n) {m : ℕ} (hcard : Fintype.card ι = m + 1)
  {b T A : ℝ} (hb : (1 / 2 : ℝ) ≤ b) (hA : 0 ≤ A)

def strictLogScaleTail (b A : ℝ) (t : ι → ℝ) : ℝ :=
  ({t : ι → ℝ | A < ∑ j, Real.log (1 + t j)}).indicator (logScaleTail b A) t

include hcard

theorem strict_log_scale_tail_integrable_of_card
    (hb : 0 < b) (A : ℝ) :
    IntegrableOn (strictLogScaleTail b A : (ι → ℝ) → ℝ) (Ici 0) := (log_scale_tail_integrable_of_card hcard hb A).indicator
    (measurableSet_lt measurable_const (Finset.measurable_sum _ fun j _ =>
      Real.measurable_log.comp (measurable_const.add (measurable_pi_apply j))))

include hb hA

theorem strict_log_scale_tail_integral_le :
    (∫ t : ι → ℝ in Ici 0, strictLogScaleTail b A t) ≤
      8 ^ (m + 1) * Real.exp (-(b * A)) * (1 + A) ^ m := by
  have hbpos : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have hnonneg : ∀ᵐ t : ι → ℝ ∂volume.restrict (Ici 0), 0 ≤ logScaleTail b A t := by
    filter_upwards [ae_restrict_mem (measurableSet_Ici : MeasurableSet (Ici (0 : ι → ℝ)))] with t ht
    unfold logScaleTail
    split_ifs
    · apply Finset.prod_nonneg
      intro j _
      have htj : (0 : ℝ) ≤ t j := ht j
      exact Real.rpow_nonneg (by linarith) _
    order
  apply le_trans (integral_mono_ae (strict_log_scale_tail_integrable_of_card hcard hbpos A)
    (log_scale_tail_integrable_of_card hcard hbpos A) (by
      filter_upwards [hnonneg] with t ht
      unfold strictLogScaleTail
      by_cases hh : t ∈ {t : ι → ℝ | A < ∑ j, Real.log (1 + t j)}
      · simp only [Set.indicator_of_mem hh, le_refl]
      simp [*]))
  rw [log_scale_tail_integral_reindex (Fintype.equivFinOfCardEq hcard).symm]
  exact finite_log_scale_tail_integral_uniform hb hA

omit hcard hb hA

theorem spatial_scale_index_card : Fintype.card (SpatialScaleIndex i) = n - 1 := by
  simp

theorem spatial_scale_complement_integral_eq (b T : ℝ) :
    (∫ t : SpatialScaleVector i in Ici 0 \ spatialScaleDomain i T,
      ∏ j, (1 + t j) ^ (-b - 1 : ℝ)) =
      ∫ t : SpatialScaleVector i in Ici 0, strictLogScaleTail b (2 * Real.log T) t := by
  change (∫ t : SpatialScaleVector i in Ici 0 \ spatialScaleDomain i T,
    ∏ j, (1 + t j) ^ (-b - 1 : ℝ)) =
      ∫ t : SpatialScaleVector i in Ici 0,
        ({t : SpatialScaleVector i | 2 * Real.log T < ∑ j, Real.log (1 + t j)}).indicator
          (logScaleTail b (2 * Real.log T)) t
  have hm : MeasurableSet {t : SpatialScaleVector i | 2 * Real.log T < ∑ j, Real.log (1 + t j)} :=
    measurableSet_lt measurable_const
      (Finset.measurable_sum _ fun j _ => Real.measurable_log.comp
        (measurable_const.add (measurable_pi_apply j)))
  rw [integral_indicator hm, Measure.restrict_restrict hm]
  have hs : {t : SpatialScaleVector i | 2 * Real.log T < ∑ j, Real.log (1 + t j)} ∩ Ici 0 =
      Ici 0 \ spatialScaleDomain i T := by
    ext t
    constructor
    · rintro ⟨hlog, ht⟩
      change 2 * Real.log T < ∑ j, Real.log (1 + t j) at hlog
      refine ⟨ht, ?_⟩
      intro hD
      have he : spatialScaleLogSum t = ∑ j, Real.log (1 + t j) := by
        unfold spatialScaleLogSum
        apply Finset.sum_congr rfl
        intro j _
        have htj : (0 : ℝ) ≤ t j := ht j
        simp [*]
      rw [← he] at hlog
      exact (not_lt_of_ge hD.2) hlog
    · rintro ⟨ht, hD⟩
      refine ⟨?_, ht⟩
      by_contra h
      apply hD
      refine ⟨ht, ?_⟩
      change spatialScaleLogSum t ≤ 2 * Real.log T
      unfold spatialScaleLogSum
      have hh : ∑ j, Real.log (1 + t j) ≤ 2 * Real.log T := le_of_not_gt h
      convert hh using 1
      apply Finset.sum_congr rfl
      intro j _
      have htj : (0 : ℝ) ≤ t j := ht j
      simp [*]
  rw [hs]
  apply setIntegral_congr_fun (measurableSet_Ici.diff (spatial_scale_domain_isClosed i T).measurableSet)
  intro t ht
  have hlog : 2 * Real.log T < ∑ j, Real.log (1 + t j) := by
    grind
  exact (if_pos hlog.le).symm

include hn

theorem spatial_scale_complement_power_integrable
    (hb : 0 < b) (T : ℝ) :
    IntegrableOn (fun t : SpatialScaleVector i => ∏ j, (1 + t j) ^ (-b - 1 : ℝ))
      (Ici 0 \ spatialScaleDomain i T) := by
  have hcard : Fintype.card (SpatialScaleIndex i) = (n - 2) + 1 := by
    simp [*]
  apply ((strict_log_scale_tail_integrable_of_card hcard hb (2 * Real.log T)).mono_set
    (Set.diff_subset : Ici (0 : SpatialScaleVector i) \ spatialScaleDomain i T ⊆ Ici 0)).congr_fun _ (measurableSet_Ici.diff (spatial_scale_domain_isClosed i T).measurableSet)
  intro t ht
  have he : spatialScaleLogSum t = ∑ j, Real.log (1 + t j) := by
    unfold spatialScaleLogSum
    apply Finset.sum_congr rfl
    intro j _
    have htj : (0 : ℝ) ≤ t j := ht.1 j
    simp [*]
  have hlog : 2 * Real.log T < ∑ j, Real.log (1 + t j) := by
    by_contra hh
    apply ht.2
    refine ⟨ht.1, ?_⟩
    grind
  unfold strictLogScaleTail logScaleTail
  have hm : t ∈ {t : SpatialScaleVector i | 2 * Real.log T < ∑ j, Real.log (1 + t j)} := hlog
  rw [Set.indicator_of_mem hm, ite_eq_left hlog.le]

include hb

/-- The scale-domain complement estimate used by the actual cardinal
interpolation defect. The logarithmic power is one less than the number of
scales, exactly as required in the paper's interpolation bound. -/
theorem spatial_scale_complement_power_integral_le
    (hT : 1 ≤ T) :
    (∫ t : SpatialScaleVector i in Ici 0 \ spatialScaleDomain i T,
      ∏ j, (1 + t j) ^ (-b - 1 : ℝ)) ≤
      16 ^ (n - 1) * T ^ (-2 * b : ℝ) * (1 + Real.log T) ^ (n - 2) := by
  have hcard : Fintype.card (SpatialScaleIndex i) = (n - 2) + 1 := by
    rw [spatial_scale_index_card]
    omega
  have hlogT := Real.log_nonneg hT
  rw [spatial_scale_complement_integral_eq]
  have h := strict_log_scale_tail_integral_le hcard hb (by linarith : 0 ≤ 2 * Real.log T)
  have he : Real.exp (-(b * (2 * Real.log T))) = T ^ (-2 * b : ℝ) := by
    rw [Real.rpow_def_of_pos (lt_of_lt_of_le (by norm_num) hT)]
    congr 1
    ring
  rw [he] at h
  have hconst : (8 : ℝ) ^ (n - 2 + 1) * 2 ^ (n - 2) ≤ 16 ^ (n - 1) := by
    have hn' : n - 2 + 1 = n - 1 := by omega
    rw [hn']
    apply LE.le.trans_eq (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : n - 2 ≤ n - 1)) (by positivity))
    rw [← mul_pow]; norm_num
  have hh := mul_le_mul_of_nonneg_left (by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + 2 * Real.log T)
      (by linarith : 1 + 2 * Real.log T ≤ 2 * (1 + Real.log T)) (n - 2)
    simpa only [mul_pow] using hh)
    (by positivity : 0 ≤ (8 : ℝ) ^ (n - 2 + 1) * T ^ (-2 * b : ℝ))
  have hc := mul_le_mul_of_nonneg_right hconst
    (by positivity : 0 ≤ T ^ (-2 * b : ℝ) * (1 + Real.log T) ^ (n - 2))
  linarith
end

/-! Actual volume of the compact logarithmic scale cutoff. -/

section
variable {d n : ℕ} (hn : 2 ≤ n) (i : Fin n) (T : ℝ) {m : ℕ} {ι κ : Type*} [Fintype ι]
  [Fintype κ] (e : κ ≃ ι) {q : ℕ} (A : ℝ)

def finiteOrthantCutoff (s : Fin q → ℝ) : ℝ :=
  if ∑ j, s j ≤ A then Real.exp (∑ j, s j) else 0

def orthantSumCutoff (z : ℝ × (ι → ℝ)) : ℝ :=
  if z.1 + ∑ j, z.2 j ≤ A then Real.exp (z.1 + ∑ j, z.2 j) else 0

theorem finite_orthant_cutoff_integrable {A : ℝ} (hA : 0 ≤ A) :
    Integrable (finiteOrthantCutoff A : (Fin q → ℝ) → ℝ) (exponentialOrthantMeasure (Fin q)) := by
  have hm : Measurable (finiteOrthantCutoff A : (Fin q → ℝ) → ℝ) := by
    unfold finiteOrthantCutoff
    exact Measurable.ite (measurableSet_le (Finset.measurable_sum _ fun j _ => measurable_pi_apply j) measurable_const)
      (Real.measurable_exp.comp (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)) measurable_const
  apply (orthant_cube_indicator_integrable A (Real.exp A)).mono' hm.aestronglyMeasurable
  rw [exponential_orthant_measure_eq_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ici : MeasurableSet (Ici (0 : Fin q → ℝ)))] with s hs
  unfold finiteOrthantCutoff
  by_cases hsum : ∑ j, s j ≤ A
  · rw [ite_eq_left hsum, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    have hcube : s ∈ Icc (0 : Fin q → ℝ) (fun _ => A) := by
      refine ⟨hs, ?_⟩
      intro j
      exact (Finset.single_le_sum (fun l _ => hs l) (Finset.mem_univ j)).trans hsum
    simp [*]
  · rw [ite_eq_right hsum, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => Real.exp_nonneg _) _

theorem orthant_cutoff_split_integral :
    (∫ s : Fin (m + 1) → ℝ, finiteOrthantCutoff A s ∂exponentialOrthantMeasure (Fin (m + 1))) =
      ∫ z : ℝ × (Fin m → ℝ), orthantSumCutoff A z
      ∂((volume.restrict (Ici (0 : ℝ))).prod (exponentialOrthantMeasure (Fin m))) := by
  unfold exponentialOrthantMeasure
  rw [← ((measurePreserving_piFinSuccAbove
    (fun _ : Fin (m + 1) => volume.restrict (Ici (0 : ℝ))) 0).symm).integral_comp']
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      finiteOrthantCutoff, orthantSumCutoff, Fin.sum_univ_succ, Fin.insertNth_zero,
      Equiv.coe_fn_mk, Fin.cons_succ, Fin.zero_succAbove, cast_eq, Fin.cons_zero]

theorem orthant_cutoff_pair_integrable {A : ℝ} (hA : 0 ≤ A) :
    Integrable (orthantSumCutoff A : (ℝ × (Fin m → ℝ)) → ℝ)
      ((volume.restrict (Ici (0 : ℝ))).prod (exponentialOrthantMeasure (Fin m))) := by
  have h := ((measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) => volume.restrict (Ici (0 : ℝ))) 0).symm.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm.measurableEmbedding).mpr
    (finite_orthant_cutoff_integrable (q := m + 1) hA)
  convert h using 1
  · funext z
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      finiteOrthantCutoff, orthantSumCutoff, Fin.sum_univ_succ, Fin.insertNth_zero,
      Equiv.coe_fn_mk, Fin.cons_succ, Fin.zero_succAbove, cast_eq, Fin.cons_zero]
  rfl

theorem orthant_cutoff_scalar_integral (S : ℝ) :
    (∫ v : ℝ in Ici 0, if v + S ≤ A then Real.exp (v + S) else 0) =
      if S ≤ A then Real.exp A - Real.exp S else 0 := by
  have he : (fun v : ℝ => if v + S ≤ A then Real.exp (v + S) else 0) =
      (Iic (A - S)).indicator (fun v : ℝ => Real.exp (v + S)) := by
    funext v
    have hh : v + S ≤ A ↔ v ≤ A - S := by constructor <;> intro h <;> linarith
    simp only [Set.indicator, mem_Iic, hh]
  rw [he, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have hs : Iic (A - S) ∩ Ici (0 : ℝ) = Icc 0 (A - S) := by ext v; simp only [mem_inter_iff, mem_Iic, mem_Ici, mem_Icc]; tauto
  rw [hs]
  by_cases h : S ≤ A
  · rw [ite_eq_left h]
    have hf : (fun v : ℝ => Real.exp (v + S)) = fun v => Real.exp S * Real.exp v := by
      funext v
      rw [Real.exp_add]
      ring
    rw [hf, integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
      (by linarith), integral_exp,
        Real.exp_zero, mul_sub, ← Real.exp_add, mul_one, show S + (A - S) = A by ring]
  simp [*]

def logScaleCutoff (t : ι → ℝ) : ℝ :=
  if ∑ j, Real.log (1 + t j) ≤ A then 1 else 0

theorem finite_log_scale_cutoff_integral :
    (∫ t : Fin q → ℝ in Ici 0, logScaleCutoff A t) =
      ∫ s : Fin q → ℝ, finiteOrthantCutoff A s ∂exponentialOrthantMeasure (Fin q) := by
  rw [integral_exponential_scale_change, exponential_orthant_measure_eq_restrict]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun s => show (∏ j, Real.exp (s j)) * logScaleCutoff A (exponentialScaleMap s) =
    if ∑ j, s j ≤ A then Real.exp (∑ j, s j) else 0 by
    classical
    have he : ∀ j : (Fin q), 1 + exponentialScaleMap s j = Real.exp (s j) := by
      intro j
      unfold exponentialScaleMap
      ring
    unfold logScaleCutoff
    simp_rw [he, Real.log_exp]
    split_ifs
    · rw [mul_one, ← Real.exp_sum]
    ring

include e in
theorem log_scale_cutoff_integral_reindex :
    (∫ t : ι → ℝ in Ici 0, logScaleCutoff A t) =
      ∫ s : κ → ℝ in Ici 0, logScaleCutoff A s := by
  classical
  rw [← exponential_orthant_measure_eq_restrict, ← exponential_orthant_measure_eq_restrict]
  unfold exponentialOrthantMeasure
  rw [← (measurePreserving_piCongrLeft (fun _ : ι => volume.restrict (Ici (0 : ℝ))) e).integral_comp']
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun s => by
    have hs := e.sum_comp (fun j : ι => Real.log (1 + ((MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e) s) j))
    simp only [MeasurableEquiv.piCongrLeft_apply_apply] at hs
    unfold logScaleCutoff
    simp [*]

theorem log_scale_cutoff_integral_le_of_card
    {m : ℕ} (hcard : Fintype.card ι = m + 1) {A : ℝ} (hA : 0 ≤ A) :
    (∫ t : ι → ℝ in Ici 0, logScaleCutoff A t) ≤ Real.exp A * A ^ m := by
  rw [log_scale_cutoff_integral_reindex (Fintype.equivFinOfCardEq hcard).symm,
    finite_log_scale_cutoff_integral,
      orthant_cutoff_split_integral, integral_prod_symm _ (orthant_cutoff_pair_integrable hA)]
  have hdom : (fun s : Fin m → ℝ => ∫ v : ℝ in Ici 0, orthantSumCutoff A (v, s)) ≤ᵐ[
      exponentialOrthantMeasure (Fin m)]
      (Icc (0 : Fin m → ℝ) (fun _ => A)).indicator (fun _ => Real.exp A) := by
    rw [exponential_orthant_measure_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ici : MeasurableSet (Ici (0 : Fin m → ℝ)))] with s hs
    change (∫ v : ℝ in Ici 0, if v + ∑ j, s j ≤ A then Real.exp (v + ∑ j, s j) else 0) ≤ _
    rw [orthant_cutoff_scalar_integral]
    by_cases hcube : s ∈ Icc (0 : Fin m → ℝ) (fun _ => A)
    · rw [Set.indicator_of_mem hcube]
      split_ifs
      · linarith [Real.exp_nonneg (∑ j, s j)]
      positivity
    · have hsum : ¬ ∑ j, s j ≤ A := by
        intro hsum
        apply hcube
        refine ⟨hs, ?_⟩
        intro j
        exact (Finset.single_le_sum (fun l _ => hs l) (Finset.mem_univ j)).trans hsum
      simp [*]
  have h := integral_mono_ae (orthant_cutoff_pair_integrable hA).integral_prod_right
    (orthant_cube_indicator_integrable A (Real.exp A)) hdom
  rw [orthant_cube_indicator_integral hA] at h
  simpa only [Fintype.card_fin, mul_comm] using h

theorem spatial_scale_domain_original :
    spatialScaleDomain i T = Ici 0 ∩
      {t : SpatialScaleVector i | ∑ j, Real.log (1 + t j) ≤ 2 * Real.log T} := by
  ext t
  have he (ht : t ∈ Ici (0 : SpatialScaleVector i)) :
      spatialScaleLogSum t = ∑ j, Real.log (1 + t j) := by
    unfold spatialScaleLogSum
    apply Finset.sum_congr rfl
    intro j _
    have htj : (0 : ℝ) ≤ t j := ht j
    simp [*]
  constructor
  · rintro ⟨ht, hlog⟩
    grind
  · rintro ⟨ht, hlog⟩
    refine ⟨ht, ?_⟩
    grind

theorem spatial_scale_domain_volume_eq_cutoff :
    (volume : Measure (SpatialScaleVector i)).real (spatialScaleDomain i T) =
      ∫ t : SpatialScaleVector i in Ici 0, logScaleCutoff (2 * Real.log T) t := by
  have hm : MeasurableSet {t : SpatialScaleVector i | ∑ j, Real.log (1 + t j) ≤ 2 * Real.log T} :=
    measurableSet_le
      (Finset.measurable_sum _ fun j _ => Real.measurable_log.comp
        (measurable_const.add (measurable_pi_apply j))) measurable_const
  have he : (logScaleCutoff (2 * Real.log T) : SpatialScaleVector i → ℝ) =
      {t : SpatialScaleVector i | ∑ j, Real.log (1 + t j) ≤ 2 * Real.log T}.indicator (fun _ => 1) := by
    funext t
    simp only [logScaleCutoff, Set.indicator, mem_setOf_eq]
  rw [he, integral_indicator hm, Measure.restrict_restrict hm]
  have hs : {t : SpatialScaleVector i | ∑ j, Real.log (1 + t j) ≤ 2 * Real.log T} ∩ Ici 0 =
      spatialScaleDomain i T := by rw [spatial_scale_domain_original, Set.inter_comm]
  simp [*]

include hn

theorem spatial_scale_domain_volume_le_uniform {T : ℝ} (hT : 1 ≤ T) :
    (volume : Measure (SpatialScaleVector i)).real (spatialScaleDomain i T) ≤
      2 ^ (n - 1) * T ^ 2 * (1 + Real.log T) ^ (n - 2) := by
  have hlog := Real.log_nonneg hT
  have hh := mul_le_mul (pow_le_pow_left₀ hlog (by linarith : Real.log T ≤ 1 + Real.log T) (n - 2)) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : n - 2 ≤ n - 1)) (by positivity : 0 ≤ (2 : ℝ) ^ (n - 2))
    (by positivity : 0 ≤ (1 + Real.log T) ^ (n - 2))
  have hhh := mul_le_mul_of_nonneg_right hh (sq_nonneg T)
  calc
    _ ≤ _ := show (volume : Measure (SpatialScaleVector i)).real (spatialScaleDomain i T) ≤
      T ^ 2 * (2 * Real.log T) ^ (n - 2) by
      have hcard : Fintype.card (SpatialScaleIndex i) = (n - 2) + 1 := by
        rw [spatial_scale_index_card]
        omega
      rw [spatial_scale_domain_volume_eq_cutoff]
      have h := log_scale_cutoff_integral_le_of_card hcard
        (by linarith [Real.log_nonneg hT] : 0 ≤ 2 * Real.log T)
      have he : Real.exp (2 * Real.log T) = T ^ 2 := by
        simpa only [Nat.cast_ofNat, Real.exp_log (lt_of_lt_of_le (by norm_num) hT)] using Real.exp_nat_mul (Real.log T) 2
      grind
    _ ≤ _ := by rw [mul_pow]; linarith

/-! Actual spatial interpolation bias: genuine patch integrals of the
integrated cardinal-weight defect, using Gaussian decay and scale tails. -/

def anchoredPatchConfiguration (x : Covariate d)
    (Y : SpatialScaleIndex i → Covariate d) : Fin n → Covariate d :=
  fun j => if h : j ≠ i then Y ⟨j, h⟩ else x

def spatialPatchDesignMeasure (d : ℕ) :
    Measure (SpatialScaleIndex i → Covariate d) :=
  Measure.pi (fun _ : SpatialScaleIndex i => volume.restrict (spatialPatchBox d))

end

instance spatialPatchCube_finite (d : ℕ) :
    IsFiniteMeasure ((volume : Measure (Covariate d)).restrict (spatialPatchBox d)) := by
  apply isFiniteMeasure_restrict.mpr
  exact isCompact_Icc.measure_ne_top

instance spatialPatchDesignMeasure_finite {n : ℕ} (i : Fin n) (d : ℕ) :
    IsFiniteMeasure (spatialPatchDesignMeasure i d) := by
  unfold spatialPatchDesignMeasure
  infer_instance

section
variable {d n : ℕ} {i : Fin n} (lam : ℝ) (x : Covariate d) (t : SpatialScaleVector i)
  (Y : SpatialScaleIndex i → Covariate d)

def anchoredCardinalScaleWeight : ℝ :=
  spatialCardinalWeight lam (spatialScaleExtend i t) (anchoredPatchConfiguration i x Y) i

theorem anchored_configuration_same : anchoredPatchConfiguration i x Y i = x := by
  simp [anchoredPatchConfiguration]

theorem anchored_configuration_other
    {j : SpatialScaleIndex i} :
    anchoredPatchConfiguration i x Y j.val = Y j := by
  simp [anchoredPatchConfiguration, j.property]

theorem anchored_cardinal_scale_product :
    anchoredCardinalScaleWeight lam x t Y =
      ∏ j, spatialUnaryWeight lam (t j) x (Y j) := by
  unfold anchoredCardinalScaleWeight
  rw [spatial_cardinal_weight_scale_product]
  simp_rw [anchored_configuration_same, anchored_configuration_other]

end

section
variable {d n : ℕ} (hd : 0 < d) (hn : 2 ≤ n) (i : Fin n) {lam : ℝ} (hlam : 0 ≤ lam)
  (T : ℝ) (x : Covariate d) (hx : x ∈ spatialPatchBox d)
  (Y : SpatialScaleIndex i → Covariate d)
include hlam

/-- Actual joint integrability, derived from the exact Gamma-normalized scale
weights and the finite patch measure. -/
theorem anchored_cardinal_scale_joint_integrable :
    Integrable (fun z : SpatialScaleVector i × (SpatialScaleIndex i → Covariate d) =>
      anchoredCardinalScaleWeight lam x z.1 z.2)
      ((volume.restrict (Ici 0)).prod (spatialPatchDesignMeasure i d)) := by
  have hc :
      Continuous (fun z : SpatialScaleVector i × (SpatialScaleIndex i → Covariate d) =>
        anchoredCardinalScaleWeight lam x z.1 z.2) := by
    simp_rw [anchored_cardinal_scale_product]
    unfold spatialUnaryWeight spatialSquaredDistance
    fun_prop
  apply (integrable_prod_iff' hc.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall (fun Y => spatial_cardinal_weight_orthant_integrable i hlam (anchoredPatchConfiguration i x Y)), ?_⟩
  exact (integrable_const (1 : ℝ)).mono'
    hc.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    (Filter.Eventually.of_forall fun Y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      have he : (fun t => ‖anchoredCardinalScaleWeight lam x t Y‖) =ᵐ[volume.restrict (Ici 0)]
          (fun t => anchoredCardinalScaleWeight lam x t Y) := by
        filter_upwards [spatial_cardinal_weight_orthant_nonnegative i (anchoredPatchConfiguration i x Y)] with t
          ht
        have hnn : 0 ≤ anchoredCardinalScaleWeight lam x t Y := ht
        simp [*]
      rw [integral_congr_ae he]
      exact spatial_cardinal_weight_orthant_integral_le_one i hlam)

/-- The tail restriction preserves genuine joint integrability. -/
theorem anchored_cardinal_tail_joint_integrable :
    Integrable (fun z : SpatialScaleVector i × (SpatialScaleIndex i → Covariate d) =>
      anchoredCardinalScaleWeight lam x z.1 z.2)
      ((volume.restrict (Ici 0 \ spatialScaleDomain i T)).prod (spatialPatchDesignMeasure i d)) := (anchored_cardinal_scale_joint_integrable i hlam x).mono_measure
    (Measure.prod_mono (Measure.restrict_mono_set _ Set.diff_subset) le_rfl)

omit hlam

theorem anchored_cardinal_spatial_integral_product (lam : ℝ)
    (x : Covariate d) (t : SpatialScaleVector i) :
    (∫ Y, anchoredCardinalScaleWeight lam x t Y ∂spatialPatchDesignMeasure i d) =
      ∏ j : SpatialScaleIndex i, ∫ y in spatialPatchBox d, spatialUnaryWeight lam (t j) x y := by
  simp_rw [anchored_cardinal_scale_product]
  unfold spatialPatchDesignMeasure
  exact integral_fintype_prod_eq_prod
    (fun (j : SpatialScaleIndex i) (y : Covariate d) => spatialUnaryWeight lam (t j) x y)

include hd hx

include hn

/-- The actual spatial-and-scale complement integral, with all Fubini
exchanges justified by previously derived joint integrability. -/
theorem anchored_cardinal_tail_spatial_integral_bound
    {T : ℝ} (hT : 1 ≤ T) :
    (∫ Y, (∫ t : SpatialScaleVector i in Ici 0 \ spatialScaleDomain i T,
      anchoredCardinalScaleWeight (spatialInterpolationLambda d) x t Y)
      ∂spatialPatchDesignMeasure i d) ≤
      (16 * spatialUnaryIntegralConstant d) ^ (n - 1) *
        T ^ (-(d : ℝ)) * (1 + Real.log T) ^ (n - 2) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam : 0 ≤ spatialInterpolationLambda d := by unfold spatialInterpolationLambda; positivity
  have hjoint := anchored_cardinal_tail_joint_integrable i hlam T x
  rw [(integral_prod_symm _ hjoint).symm.trans (integral_prod _ hjoint)]
  have hdom : (fun t : SpatialScaleVector i =>
      ∫ Y, anchoredCardinalScaleWeight (spatialInterpolationLambda d) x t Y ∂spatialPatchDesignMeasure i d) ≤ᵐ[
        volume.restrict (Ici 0 \ spatialScaleDomain i T)]
      (fun t => (spatialUnaryIntegralConstant d) ^ Fintype.card (SpatialScaleIndex i) *
        ∏ j, (1 + t j) ^ (-(d : ℝ) / 2 - 1)) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ici.diff (spatial_scale_domain_isClosed i T).measurableSet)] with t ht
    rw [anchored_cardinal_spatial_integral_product]
    have h : (∏ j : SpatialScaleIndex i, ∫ y in spatialPatchBox d,
        spatialUnaryWeight (spatialInterpolationLambda d) (t j) x y) ≤
        ∏ j : SpatialScaleIndex i, spatialUnaryIntegralConstant d * (1 + t j) ^ (-(d : ℝ) / 2 - 1) := by
      apply Finset.prod_le_prod₀
      · intro j _
        apply integral_nonneg
        intro y
        have htj : (0 : ℝ) ≤ t j := ht.1 j
        unfold spatialUnaryWeight
        positivity
      · intro j _
        exact spatial_unary_patch_integral_decay hd (ht.1 j) hx
    simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] using h
  have hneg : -(d : ℝ) / 2 = -((d : ℝ) / 2) := by ring
  rw [hneg] at hdom
  have h := integral_mono_ae hjoint.integral_prod_left
    ((spatial_scale_complement_power_integrable hn i
      (by positivity : (0 : ℝ) < (d : ℝ) / 2) T).const_mul
        ((spatialUnaryIntegralConstant d) ^ Fintype.card (SpatialScaleIndex i))) hdom
  rw [integral_const_mul, spatial_scale_index_card] at h
  have hh := mul_le_mul_of_nonneg_left
    (spatial_scale_complement_power_integral_le hn i
      (by linarith : (1 / 2 : ℝ) ≤ (d : ℝ) / 2) hT)
    (by unfold spatialUnaryIntegralConstant; positivity :
      0 ≤ (spatialUnaryIntegralConstant d) ^ Fintype.card (SpatialScaleIndex i))
  have he : -2 * ((d : ℝ) / 2) = -(d : ℝ) := by ring
  rw [spatial_scale_index_card, he] at hh
  apply le_trans h
  simpa only [mul_pow, mul_assoc, mul_comm, mul_left_comm] using hh

def anchoredCardinalDefect (lam T : ℝ) (x : Covariate d)
    (Y : SpatialScaleIndex i → Covariate d) : ℝ :=
  1 - integratedCardinalWeight lam T (anchoredPatchConfiguration i x Y) i

omit hd hn hx
include hlam

theorem anchored_cardinal_defect_mem_unit :
    anchoredCardinalDefect i lam T x Y ∈ Icc (0 : ℝ) 1 := by
  have h := integrated_cardinal_weight_mem_unit i T hlam (anchoredPatchConfiguration i x Y)
  unfold anchoredCardinalDefect
  grind

omit hlam
include hd

/-- The true integrated cardinal defect equals the complementary scale
integral almost everywhere under the actual Lebesgue patch design. -/
theorem anchored_cardinal_defect_ae_eq_tail
    (hlam : 0 < lam) (T : ℝ) (x : Covariate d) :
    (fun Y => anchoredCardinalDefect i lam T x Y) =ᵐ[spatialPatchDesignMeasure i d]
      (fun Y => ∫ t : SpatialScaleVector i in Ici 0 \ spatialScaleDomain i T,
        anchoredCardinalScaleWeight lam x t Y) := by
  filter_upwards [(show ∀ᵐ Y ∂spatialPatchDesignMeasure i d, ∀ j : SpatialScaleIndex i, Y j ≠ x by
      letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      apply ae_all_iff.mpr
      intro j
      exact Measure.ae_eval_ne (fun _ : SpatialScaleIndex i => volume.restrict (spatialPatchBox d)) j x)] with Y hY
  have hU : ∀ j, j ≠ i → anchoredPatchConfiguration i x Y i ≠ anchoredPatchConfiguration i x Y j := by
    intro j hj
    rw [anchored_configuration_same]
    have he : anchoredPatchConfiguration i x Y j = Y ⟨j, hj⟩ := by
      simp [anchoredPatchConfiguration, hj]
    grind
  change
    1 - integratedCardinalWeight lam T (anchoredPatchConfiguration i x Y) i =
      ∫ t, spatialCardinalWeight lam (spatialScaleExtend i t) (anchoredPatchConfiguration i x Y) i
        ∂volume.restrict ((Ici (0 : SpatialScaleVector i)) \ spatialScaleDomain i T)
  let U := anchoredPatchConfiguration i x Y
  have hdom := (spatial_scale_domain_isClosed i T).measurableSet
  have h := integral_add_compl hdom (spatial_cardinal_weight_orthant_integrable i hlam.le U)
  have hright : (volume.restrict (Ici (0 : SpatialScaleVector i))).restrict (spatialScaleDomain i T)ᶜ =
      volume.restrict ((Ici (0 : SpatialScaleVector i)) \ spatialScaleDomain i T) := by
    rw [Measure.restrict_restrict hdom.compl]
    congr 1
    grind
  rw [Measure.restrict_restrict_of_subset (fun _ ht => ht.1), hright, spatial_cardinal_weight_orthant_integral_eq_one hlam hU] at h
  change integratedCardinalWeight lam T U i + _ = 1 at h
  linarith

theorem anchored_cardinal_defect_integrable
    (hlam : 0 < lam) (T : ℝ) (x : Covariate d) :
    Integrable (anchoredCardinalDefect i lam T x) (spatialPatchDesignMeasure i d) := by
  exact (anchored_cardinal_tail_joint_integrable i hlam.le T x).integral_prod_right.congr (anchored_cardinal_defect_ae_eq_tail hd i hlam T x).symm

theorem anchored_cardinal_defect_square_integrable
    (hlam : 0 < lam) {T : ℝ} {x : Covariate d} :
    Integrable (fun Y => anchoredCardinalDefect i lam T x Y ^ 2) (spatialPatchDesignMeasure i d) := by
  have h := anchored_cardinal_defect_integrable hd i hlam T x
  refine h.mono' ?_ (Filter.Eventually.of_forall fun Y => by
    have hr := anchored_cardinal_defect_mem_unit i hlam.le T x Y
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hr.1, hr.2])
  fun_prop

include hn hx

end

/-! Weighted Cauchy--Schwarz for actual cardinal scale measures. The
pointwise domination is squared to include all collision configurations. -/

/-- A genuine integral inequality from pointwise squared domination;
no conclusion about an interpolation kernel is assumed. -/
theorem integral_square_le_weight_mass_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {h w g : α → ℝ} (hh : Integrable h μ)
    (hw : Integrable w μ) (hg : Integrable g μ)
    (hwn : ∀ᵐ x ∂μ, 0 ≤ w x) (hgn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hdom : ∀ᵐ x ∂μ, (h x) ^ 2 ≤ w x * g x) :
    (∫ x, h x ∂μ) ^ 2 ≤ (∫ x, w x ∂μ) * (∫ x, g x ∂μ) := by
  have hew : (fun x => Real.sqrt (w x) ^ 2) =ᵐ[μ] w := by
    filter_upwards [hwn] with x hx
    exact Real.sq_sqrt hx
  have heg : (fun x => Real.sqrt (g x) ^ 2) =ᵐ[μ] g := by
    filter_upwards [hgn] with x hx
    exact Real.sq_sqrt hx
  have hwL :=
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hw.aestronglyMeasurable)).mpr (hw.congr hew.symm)
  have hgL :=
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hg.aestronglyMeasurable)).mpr (hg.congr heg.symm)
  have hprod := memLp_one_iff_integrable.mp (hwL.fun_mul hgL)
  have hpoint : (fun x => |h x|) ≤ᵐ[μ] (fun x => Real.sqrt (w x) * Real.sqrt (g x)) := by
    filter_upwards [hwn, hgn, hdom] with x hx hy hz
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    simpa only [sq_abs, mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy] using hz
  have hcs := integral_cauchy_schwarz hwL hgL
  rw [integral_congr_ae hew, integral_congr_ae heg] at hcs
  have hbound : |∫ x, h x ∂μ| ≤ Real.sqrt (∫ x, w x ∂μ) * Real.sqrt (∫ x, g x ∂μ) := by
    refine le_trans ?_ <| le_trans (integral_mono_ae hh.abs hprod hpoint) <| le_trans (le_abs_self _) hcs
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm h
  simpa only [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg_of_ae hwn), Real.sq_sqrt (integral_nonneg_of_ae hgn)] using (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr hbound

end NearlyMinimax
