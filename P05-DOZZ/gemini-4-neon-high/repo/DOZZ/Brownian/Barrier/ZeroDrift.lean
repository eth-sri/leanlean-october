/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import DOZZ.Brownian.Barrier.FirstPassage
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal ENNReal Topology
namespace DOZZ.Proofs

/-- Pack a sample path into `BrownianPath`, using the zero path off the continuous samples. -/
noncomputable def brownianContinuousPath {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (ω : Ω) : BrownianPath := ContinuousMap.mkD (fun t => B t ω) 0

/-- The packed continuous path agrees at every time on one common almost-everywhere event. -/
theorem brownianContinuousPath_eval_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ t, brownianContinuousPath B ω t = B t ω :=
  hB.cont.mono fun _ hω _ => ContinuousMap.mkD_apply_of_continuous hω

/-- No pointwise measurability premise is needed to push an arbitrary Brownian motion onto paths. -/
theorem aemeasurable_brownianContinuousPath {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    AEMeasurable (brownianContinuousPath B) P := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (ℝ≥0)
  let _ := hDc.to_subtype
  let E : BrownianPath → (D → ℝ) := fun p t => p t.1
  have hE := (Measurable.of_eval fun t : D => ContinuousMap.measurable_eval t.1 : Measurable E).measurableEmbedding
    fun p q hpq => ContinuousMap.ext (congrFun (hDd.denseRange_val.equalizer p.continuous q.continuous hpq))
  exact hE.aemeasurable_comp_iff.mp (AEMeasurable.of_eval fun t : D =>
    (hB.hasLaw_eval t.1).aemeasurable.congr ((brownianContinuousPath_eval_ae hB).mono fun _ hω => (hω t.1).symm))

/-- The actual continuous-path pushforward of an arbitrary Brownian motion is Brownian. -/
theorem brownianContinuousPath_isBrownian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    IsBrownianReal (fun t p => p t) (P.map (brownianContinuousPath B)) := by
  have hm := aemeasurable_brownianContinuousPath hB
  refine ⟨⟨fun I => ?_⟩, ae_of_all _ fun p => p.continuous⟩
  have houter : Measurable (fun p : BrownianPath => I.restrict fun t => p t) :=
    (Finset.measurable_restrict I).comp (Measurable.of_eval fun t => ContinuousMap.measurable_eval t)
  refine ⟨houter.aemeasurable, ?_⟩
  have he : (fun ω => I.restrict fun t => brownianContinuousPath B ω t) =ᵐ[P] fun ω => I.restrict fun t => B t ω :=
    (brownianContinuousPath_eval_ae hB).mono fun _ hω => funext fun t => hω t.1
  simpa only [Function.comp_def] using
    (AEMeasurable.map_map_of_aemeasurable (μ := P) houter.aemeasurable hm).trans
      ((Measure.map_congr he).trans (hB.hasLaw I).map_eq)

/-- The running-maximum reflection principle on an arbitrary sample space. -/
theorem brownian_runningMaximum_reflection {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (β : ℝ) (hβ : 0 < β) (T : ℝ≥0) (hT : T ≠ 0) :
    P {ω | ∃ u ≤ T, β ≤ B u ω} = 2 * P {ω | β < B T ω} := by
  have hm := aemeasurable_brownianContinuousPath hB
  have hcross : P {ω | ∃ u ≤ T, β ≤ B u ω} = (P.map (brownianContinuousPath B)) {p | ∃ u ≤ T, β ≤ p u} := by
    rw [Measure.map_apply_of_aemeasurable hm
      ((brownianRawFiltration _ fun t => ContinuousMap.measurable_eval t).le T _ (measurableSet_brownianPath_crossing T β))]
    exact measure_congr ((brownianContinuousPath_eval_ae hB).mono fun _ hω => propext (by simp only [mem_ofPred_eq, mem_preimage, hω]))
  have hterm : (P.map (brownianContinuousPath B)) {p | β < p T} = P {ω | β < B T ω} := by
    rw [Measure.map_apply_of_aemeasurable hm (measurableSet_lt measurable_const (ContinuousMap.measurable_eval T))]
    exact measure_congr ((brownianContinuousPath_eval_ae hB).mono fun _ hω => propext (by simp only [mem_ofPred_eq, mem_preimage, hω]))
  rw [hcross, brownianPath_runningMaximum_reflection _ (brownianContinuousPath_isBrownian hB) β hβ T hT, hterm]

private theorem brownianPath_strict_runningMaximum_reflection (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (β : ℝ) (hβ : 0 < β) (T : ℝ≥0) (hT : T ≠ 0) :
    P {p | ∃ u ≤ T, β < p u} = 2 * P {p | β < p T} := by
  let b : ℕ → ℝ := fun n => β + 1 / ((n : ℝ) + 1)
  have hb : Antitone b := antitone_const.add fun n m hnm =>
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
  have hcross : {p : BrownianPath | ∃ u ≤ T, β < p u} = ⋃ n, {p | ∃ u ≤ T, b n ≤ p u} := by
    ext p; simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun ⟨u, hu, hβu⟩ => ?_, fun ⟨n, u, hu, hn⟩ => ⟨u, hu, by have : 0 < 1 / ((n : ℝ) + 1) := (by positivity); dsimp [b] at hn; linarith⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hβu)
    exact ⟨n, u, hu, by dsimp [b]; linarith⟩
  have htail : {p : BrownianPath | β < p T} = ⋃ n, {p | b n < p T} := by
    ext p; simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun h => ?_, fun ⟨n, hn⟩ => by have : 0 < 1 / ((n : ℝ) + 1) := (by positivity); dsimp [b] at hn; linarith⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
    exact ⟨n, by dsimp [b]; linarith⟩
  rw [hcross, (show Monotone (fun n => {p : BrownianPath | ∃ u ≤ T, b n ≤ p u}) from fun _ _ h _ ⟨u, hu, h'⟩ => ⟨u, hu, (hb h).trans h'⟩).measure_iUnion,
    htail, (show Monotone (fun n => {p : BrownianPath | b n < p T}) from fun _ _ h _ h' => (hb h).trans_lt h').measure_iUnion, ENNReal.mul_iSup]
  exact iSup_congr fun n => brownianPath_runningMaximum_reflection P hB (b n) (by dsimp [b]; positivity) T hT

/-- The barrier probability equals the probability that the terminal normal lies in a symmetric interval. -/
theorem brownianPath_barrier_probability_interval (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (β : ℝ) (hβ : 0 < β) (T : ℝ≥0) (hT : T ≠ 0) :
    P {p | ∀ u : ℝ≥0, u ≤ T → p u ≤ β} = P {p | p T ∈ Icc (-β) β} := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hc : {p : BrownianPath | p T ∈ Icc (-β) β} = ({p | p T < -β} ∪ {p | β < p T})ᶜ := by
    ext p; simp only [mem_ofPred_eq, mem_Icc, mem_compl_iff, mem_union, not_or, not_lt]
  have hd : Disjoint {p : BrownianPath | p T < -β} {p | β < p T} :=
    disjoint_left.mpr fun p hl hu => by change p T < -β at hl; change β < p T at hu; linarith
  have hsym : P {p | p T < -β} = P {p | β < p T} := by
    have he := Measure.map_apply (μ := P) measurable_neg
      (measurableSet_lt (ContinuousMap.measurable_eval T) (measurable_const (a := -β)))
    rw [brownianPath_neg_map P hB] at he
    simpa only [preimage, mem_ofPred_eq, ContinuousMap.neg_apply, neg_lt_neg_iff] using he
  have he : {p : BrownianPath | ∀ u : ℝ≥0, u ≤ T → p u ≤ β} = {p : BrownianPath | ∃ u ≤ T, β < p u}ᶜ := by
    ext p; simp only [mem_ofPred_eq, mem_compl_iff, not_exists, not_and, not_lt]
  rw [hc, measure_compl ((measurableSet_lt (ContinuousMap.measurable_eval T) measurable_const).union
      (measurableSet_lt measurable_const (ContinuousMap.measurable_eval T))) (measure_ne_top _ _),
    measure_univ, measure_union hd (measurableSet_lt measurable_const (ContinuousMap.measurable_eval T)),
    hsym, ← two_mul, he, measure_compl ((brownianRawFiltration _ fun t => ContinuousMap.measurable_eval t).le T _
      (measurableSet_brownianPath_strict_crossing T β)) (measure_ne_top _ _),
    measure_univ, brownianPath_strict_runningMaximum_reflection P hB β hβ T hT]

/-- The normalization from the two half-normal integrals equals the coefficient of
`DOZZ.brownian_zeroDrift_barrier_bound`. -/
theorem brownian_gaussian_normalization :
    2 * (Real.sqrt (2 * Real.pi))⁻¹ = Real.sqrt (2 / Real.pi) := by
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- The normal interval probability in the integral normalization of
`DOZZ.brownian_zeroDrift_barrier_bound`. -/
theorem gaussianReal_barrier_integral (T : ℝ≥0) (hT : T ≠ 0) (β : ℝ) (hβ : 0 ≤ β) :
    gaussianReal 0 T (Icc (-β) β) =
      ENNReal.ofReal (Real.sqrt (2 / Real.pi) *
        ∫ x in Icc (0 : ℝ) (β / Real.sqrt T), Real.exp (-x ^ 2 / 2)) := by
  have hs := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT))
  have hv : (NNReal.mk ((Real.sqrt (T : ℝ)) ^ 2) (sq_nonneg _) : ℝ≥0) = T :=
    NNReal.eq_iff.mpr (Real.sq_sqrt T.coe_nonneg)
  have he := gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt (T : ℝ))
  simp only [mul_zero, mul_one, hv] at he
  have hsc : gaussianReal 0 T (Icc (-β) β) = gaussianReal 0 1 (Icc (-(β / Real.sqrt T)) (β / Real.sqrt T)) := by
    rw [← he, Measure.map_apply (show Measurable (fun x : ℝ => Real.sqrt (T : ℝ) * x) from measurable_const.mul measurable_id) measurableSet_Icc]
    congr 1; ext x; simp only [mem_preimage, mem_Icc]
    rw [mul_comm (Real.sqrt (T : ℝ)) x, ← div_le_iff₀ hs, ← le_div_iff₀ hs, neg_div]
  let a := β / Real.sqrt T
  have ha : 0 ≤ a := div_nonneg hβ (Real.sqrt_nonneg _)
  let f := fun x => Real.exp (-x ^ 2 / 2)
  have hf : Continuous f := by fun_prop
  have hi : (∫ x in Icc (-a) a, f x) = 2 * ∫ x in Icc (0 : ℝ) a, f x := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -a ≤ a),
      ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-a) 0) (hf.intervalIntegrable 0 a),
      show (∫ x in (-a)..0, f x) = ∫ x in (0 : ℝ)..a, f x by
        simpa only [f, neg_sq, neg_zero] using (intervalIntegral.integral_comp_neg (f := f) (a := (0 : ℝ)) (b := a)).symm,
      two_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha]
  rw [hsc, gaussianReal_apply_eq_integral 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
    show gaussianPDFReal 0 1 = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * f x from
      funext fun x => by simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, f],
    integral_const_mul, hi]
  congr 1; rw [← mul_assoc, mul_comm _ 2, brownian_gaussian_normalization]

/-- The running maximum has no positive atom; the closed and open reflection tails agree. -/
theorem brownianPath_runningMaximum_atom_zero (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (β : ℝ) (hβ : 0 < β) (T : ℝ≥0) (hT : T ≠ 0) :
    P {p | (⨆ u : Iic T, p u) = β} = 0 := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let M : BrownianPath → ℝ := fun p => ⨆ u : Iic T, p u
  have hm : Measurable M :=
    (measurable_brownianPath_runningMaximum T).mono ((brownianRawFiltration _ fun t => ContinuousMap.measurable_eval t).le T) le_rfl
  have hge : {p : BrownianPath | β ≤ M p} = {p | ∃ u ≤ T, β ≤ p u} := Set.ext fun p =>
    ⟨fun h => let ⟨u, hu⟩ := brownianPath_runningMaximum_attained p T; ⟨u.1, u.2, hu ▸ h⟩,
     fun ⟨u, hu, h⟩ => h.trans (le_ciSup (brownianPath_Iic_bddAbove p T) ⟨u, hu⟩)⟩
  have hgt : {p : BrownianPath | β < M p} = {p | ∃ u ≤ T, β < p u} :=
    Set.ext fun p => brownianPath_runningMaximum_gt_iff p T β
  rw [show {p : BrownianPath | M p = β} = {p | β ≤ M p} \ {p | β < M p} from
      Set.ext fun p => by simp only [Set.mem_sdiff, mem_ofPred_eq, not_lt]; exact ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩,
    measure_sdiff (show {p : BrownianPath | β < M p} ⊆ {p | β ≤ M p} from fun _ h => le_of_lt (show β < M _ from h))
      (measurableSet_lt measurable_const hm).nullMeasurableSet (measure_ne_top _ _),
    hge, hgt, brownianPath_runningMaximum_reflection P hB β hβ T hT,
    brownianPath_strict_runningMaximum_reflection P hB β hβ T hT, tsub_self]

/-- Proof of `DOZZ.brownian_zeroDrift_barrier_bound`. -/
theorem brownian_zeroDrift_barrier_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (hB : ProbabilityTheory.IsBrownianReal B P) (β t : ℝ) (hβ : 0 < β) (ht : 0 < t) :
    P {ω | ∀ u : ℝ≥0, (u : ℝ) ≤ t → B u ω ≤ β} =
        ENNReal.ofReal (Real.sqrt (2 / Real.pi) *
          ∫ u in Set.Icc (0 : ℝ) (β / Real.sqrt t), Real.exp (-u ^ 2 / 2)) ∧
      P {ω | ∀ u : ℝ≥0, (u : ℝ) ≤ t → B u ω ≤ β} ≤
        ENNReal.ofReal (Real.sqrt (2 / Real.pi) * β / Real.sqrt t) := by
  let T : ℝ≥0 := ⟨t, ht.le⟩
  have hT : T ≠ 0 := fun he => ht.ne' (congrArg (fun x : ℝ≥0 => (x : ℝ)) he)
  have he : P {ω | ∀ u : ℝ≥0, (u : ℝ) ≤ t → B u ω ≤ β} =
      ENNReal.ofReal (Real.sqrt (2 / Real.pi) * ∫ x in Icc (0 : ℝ) (β / Real.sqrt t), Real.exp (-x ^ 2 / 2)) := by
    have hcross : P {ω | ∀ u : ℝ≥0, u ≤ T → B u ω ≤ β} = (P.map (brownianContinuousPath B)) {p | ∀ u : ℝ≥0, u ≤ T → p u ≤ β} := by
      rw [Measure.map_apply_of_aemeasurable (aemeasurable_brownianContinuousPath hB)
        ((brownianRawFiltration _ fun t => ContinuousMap.measurable_eval t).le T _ (measurableSet_brownianPath_barrier T β))]
      exact measure_congr ((brownianContinuousPath_eval_ae hB).mono fun _ hω => propext (by simp only [mem_ofPred_eq, mem_preimage, hω]))
    rw [show {ω | ∀ u : ℝ≥0, (u : ℝ) ≤ t → B u ω ≤ β} = {ω | ∀ u : ℝ≥0, u ≤ T → B u ω ≤ β} from rfl,
      hcross, brownianPath_barrier_probability_interval _ (brownianContinuousPath_isBrownian hB) β hβ T hT]
    exact (((brownianContinuousPath_isBrownian hB).hasLaw_eval T).measure_eq measurableSet_Icc).trans
      (gaussianReal_barrier_integral T hT β hβ.le)
  refine ⟨he, ?_⟩
  rw [he]; apply ENNReal.ofReal_le_ofReal
  have hle : (∫ x in Icc (0 : ℝ) (β / Real.sqrt t), Real.exp (-x ^ 2 / 2)) ≤ β / Real.sqrt t :=
    (setIntegral_mono_on (by fun_prop : Continuous fun x : ℝ => Real.exp (-x ^ 2 / 2)).integrableOn_Icc
      (integrableOn_const (measure_Icc_lt_top (μ := volume)).ne) measurableSet_Icc fun x _ =>
        Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by norm_num))).trans_eq
      (by simp [div_nonneg hβ.le (Real.sqrt_nonneg _)])
  calc _ ≤ Real.sqrt (2 / Real.pi) * (β / Real.sqrt t) := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
    _ = _ := by ring

end DOZZ.Proofs
