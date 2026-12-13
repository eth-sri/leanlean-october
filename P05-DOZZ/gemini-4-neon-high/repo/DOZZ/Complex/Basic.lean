/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Complex.Defs
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.Meromorphic.IsolatedZeros
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Elementary complex analysis -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace DOZZ.Proofs

theorem isOpen_complexPolydisc {N : ℕ} (a : Fin N → ℂ) (R : Fin N → ℝ) :
    IsOpen (complexPolydisc a R) := by
  rw [show complexPolydisc a R = ⋂ i, {z : Fin N → ℂ | ‖z i - a i‖ < R i} by ext z; simp [complexPolydisc]]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt ((continuous_apply i).sub continuous_const).norm continuous_const

theorem mem_complexPolydisc_center {N : ℕ} (a : Fin N → ℂ) (R : Fin N → ℝ)
    (hR : ∀ i, 0 < R i) : a ∈ complexPolydisc a R := by
  simpa [complexPolydisc] using hR

theorem differentiableOn_integral_polydisc {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} (P : Measure Ω) (a : Fin N → ℂ) (R : Fin N → ℝ)
    (hR : ∀ i, 0 < R i) (F : (Fin N → ℂ) → Ω → ℂ)
    (F' : (Fin N → ℂ) → Ω → ((Fin N → ℂ) →L[ℂ] ℂ)) (bound : Ω → ℝ)
    (hF : ∀ z ∈ complexPolydisc a R, AEStronglyMeasurable (F z) P)
    (hF' : ∀ z ∈ complexPolydisc a R, AEStronglyMeasurable (F' z) P)
    (hbase : Integrable (F a) P) (hbound : Integrable bound P)
    (hdom : ∀ᵐ ω ∂P, ∀ z ∈ complexPolydisc a R, ‖F' z ω‖ ≤ bound ω)
    (hderiv : ∀ᵐ ω ∂P, ∀ z ∈ complexPolydisc a R,
      HasFDerivAt (fun w => F w ω) (F' z ω) z) :
    DifferentiableOn ℂ (fun z => ∫ ω, F z ω ∂P) (complexPolydisc a R) ∧
      ∀ z ∈ complexPolydisc a R,
        Integrable (F z) P ∧ Integrable (F' z) P ∧
        HasFDerivAt (fun w => ∫ ω, F w ω ∂P) (∫ ω, F' z ω ∂P) z := by
  have ha := mem_complexPolydisc_center a R hR
  have hconv : Convex ℝ (complexPolydisc a R) := by
    rw [show complexPolydisc a R = Set.pi Set.univ (fun i => Metric.ball (a i) (R i)) by
      ext z; simp [complexPolydisc, Metric.mem_ball, dist_eq_norm]]
    exact convex_pi fun i _ => convex_ball (a i) (R i)
  have hres : ∀ z ∈ complexPolydisc a R, Integrable (F z) P ∧ Integrable (F' z) P ∧
      HasFDerivAt (fun w => ∫ ω, F w ω ∂P) (∫ ω, F' z ω ∂P) z := fun z hz => by
    have hdiff : Integrable (fun ω => F z ω - F a ω) P :=
      (hbound.norm.mul_const ‖z - a‖).mono' ((hF z hz).sub hbase.aestronglyMeasurable) <| by
        filter_upwards [hdom, hderiv] with ω hb hd
        exact (Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun w hw => (hd w hw).hasFDerivWithinAt) hb hconv ha hz).trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
    have hint : Integrable (F z) P := by convert hdiff.add hbase using 1; ext ω; exact (sub_add_cancel _ _).symm
    have hderint : Integrable (F' z) P := hbound.norm.mono' (hF' z hz) <| by
      filter_upwards [hdom] with ω hb; exact (hb z hz).trans (le_abs_self _)
    have hnhds := (isOpen_complexPolydisc a R).mem_nhds hz
    exact ⟨hint, hderint, hasFDerivAt_integral_of_dominated_of_fderiv_le hnhds
      (Filter.eventually_of_mem hnhds fun w hw => hF w hw) hint (hF' z hz) hdom hbound hderiv⟩
  exact ⟨fun z hz => (hres z hz).2.2.differentiableAt.differentiableWithinAt, hres⟩

theorem exists_meromorphicOn_strip_gluing {ι : Type*}
    (h : ℝ) (_hh : 0 < h) (U : ι → Set ℂ) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = horizontalStrip h) (f : ι → ℂ → ℂ)
    (hf : ∀ i, MeromorphicOn (f i) (U i))
    (hcompat : ∀ i j z, z ∈ U i → z ∈ U j → f i =ᶠ[𝓝[≠] z] f j) :
    ∃ F : ℂ → ℂ, MeromorphicOn F (horizontalStrip h) ∧
      (∀ i z, z ∈ U i → F =ᶠ[𝓝[≠] z] f i) ∧
      (∀ G : ℂ → ℂ, MeromorphicOn G (horizontalStrip h) →
        (∀ i z, z ∈ U i → G =ᶠ[𝓝[≠] z] f i) →
        ∀ z ∈ horizontalStrip h, F =ᶠ[𝓝[≠] z] G) := by
  classical
  let F : ℂ → ℂ := fun z => if hz : z ∈ ⋃ i, U i then
    toMeromorphicNFOn (f (Classical.choose (mem_iUnion.1 hz))) (U (Classical.choose (mem_iUnion.1 hz))) z else 0
  have hpiece : ∀ i z, z ∈ U i → F =ᶠ[𝓝[≠] z] f i := fun i z hz => by
    have hloc : F =ᶠ[𝓝 z] toMeromorphicNFOn (f i) (U i) :=
      Filter.eventually_of_mem ((hU i).mem_nhds hz) fun w hw => by
        have hwu : w ∈ ⋃ j, U j := mem_iUnion.2 ⟨i, hw⟩
        simp only [F, dite_eq_left hwu]
        set j := Classical.choose (mem_iUnion.1 hwu)
        have hj : w ∈ U j := Classical.choose_spec (mem_iUnion.1 hwu)
        have hne := ((hf j).toMeromorphicNFOn_eq_self_on_nhdsNE hj).trans
          ((hcompat j i w hj hw).trans ((hf i).toMeromorphicNFOn_eq_self_on_nhdsNE hw).symm)
        exact (((meromorphicNFOn_toMeromorphicNFOn (f j) (U j) hj).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
          (meromorphicNFOn_toMeromorphicNFOn (f i) (U i) hw)).1 hne).eq_of_nhds
    exact (hloc.filter_mono nhdsWithin_le_nhds).trans ((hf i).toMeromorphicNFOn_eq_self_on_nhdsNE hz)
  refine ⟨F, hcover ▸ fun z hz => ?_, hpiece, fun G _ hG z hz => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    exact (MeromorphicAt.meromorphicAt_congr (hpiece i z hi)).2 (hf i z hi)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.symm ▸ hz)
    exact (hpiece i z hi).trans (hG i z hi).symm

theorem isOpen_horizontalStrip (h : ℝ) : IsOpen (horizontalStrip h) :=
  isOpen_lt Complex.continuous_im.abs continuous_const

theorem convex_horizontalStrip (h : ℝ) : Convex ℝ (horizontalStrip h) := by
  rw [show horizontalStrip h = Complex.imCLM ⁻¹' Ioo (-h) h by ext z; simp [horizontalStrip, abs_lt]]
  exact (convex_Ioo (-h) h).linear_preimage Complex.imCLM.toLinearMap

theorem meromorphicOn_strip_constant_of_dense_periods
    (h : ℝ) (hh : 0 < h) (f : ℂ → ℂ) (hf : MeromorphicOn f (horizontalStrip h))
    (T₁ T₂ : ℝ) (_hT₁ : 0 < T₁) (_hT₂ : 0 < T₂)
    (hirr : ∀ q : ℚ, T₁ / T₂ ≠ (q : ℝ))
    (hp₁ : ∀ z ∈ horizontalStrip h, (fun w => f (w + (T₁ : ℂ))) =ᶠ[𝓝[≠] z] f)
    (hp₂ : ∀ z ∈ horizontalStrip h, (fun w => f (w + (T₂ : ℂ))) =ᶠ[𝓝[≠] z] f) :
    ∃! c : ℂ, ∀ z ∈ horizontalStrip h, f =ᶠ[𝓝[≠] z] (fun _ => c) := by
  let g := toMeromorphicNFOn f (horizontalStrip h)
  have hn : MeromorphicNFOn g (horizontalStrip h) := meromorphicNFOn_toMeromorphicNFOn f (horizontalStrip h)
  have hper : ∀ t : ℝ, (∀ z ∈ horizontalStrip h, (fun w => f (w + (t : ℂ))) =ᶠ[𝓝[≠] z] f) →
      ∀ z ∈ horizontalStrip h, g (z + (t : ℂ)) = g z := fun t hp z hz => by
    have hsh : z + (t : ℂ) ∈ horizontalStrip h := by simpa [horizontalStrip] using hz
    have htr : Tendsto (fun w : ℂ => w + (t : ℂ)) (𝓝[≠] z) (𝓝[≠] (z + (t : ℂ))) := by
      change Filter.map (Homeomorph.addRight (t : ℂ)) (𝓝[≠] z) ≤ _
      rw [Homeomorph.map_punctured_nhds_eq]; exact le_rfl
    have hne : (fun w => g (w + (t : ℂ))) =ᶠ[𝓝[≠] z] g :=
      ((hf.toMeromorphicNFOn_eq_self_on_nhdsNE hsh).comp_tendsto htr).trans
        ((hp z hz).trans (hf.toMeromorphicNFOn_eq_self_on_nhdsNE hz).symm)
    exact ((((hn hsh).comp_analyticAt (g := fun w => w + (t : ℂ)) (by fun_prop)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      (hn hz)).1 hne).eq_of_nhds
  let P : AddSubgroup ℝ :=
    { carrier := {t | ∀ z ∈ horizontalStrip h, g (z + (t : ℂ)) = g z}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb z hz => by
        rw [Complex.ofReal_add, ← add_assoc, hb _ (by simpa [horizontalStrip] using hz), ha z hz]
      neg_mem' := fun {a} ha z hz => by
        simpa using (ha (z + ((-a : ℝ) : ℂ)) (by simpa [horizontalStrip] using hz)).symm }
  have hdense : Dense (P : Set ℝ) :=
    (dense_addSubgroupClosure_pair_iff.2 fun ⟨q, hq⟩ => hirr q hq.symm).mono
      ((AddSubgroup.closure_le _).2 (by simpa [pair_subset_iff, P] using And.intro (hper T₁ hp₁) (hper T₂ hp₂)))
  have hder : ∀ z ∈ horizontalStrip h, HasDerivAt g 0 z := fun z hz => by
    have hfreq : ∃ᶠ w in 𝓝[≠] z, g w = g z := by
      rw [Filter.frequently_iff]; intro V hV
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hV
      obtain ⟨t, ht, ht0, htε⟩ := hdense.exists_mem_open isOpen_Ioo (show (Ioo (0 : ℝ) ε).Nonempty from ⟨ε / 2, by linarith, by linarith⟩)
      exact ⟨z + (t : ℂ), hball ⟨by simpa [Metric.mem_ball, dist_eq_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0] using htε,
        by simp only [mem_compl_iff, mem_singleton_iff, add_eq_left]; exact_mod_cast ht0.ne'⟩, ht z hz⟩
    have hloc : g =ᶠ[𝓝 z] (fun _ => g z) :=
      ((hn hz).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds analyticAt_const.meromorphicNFAt).1
        (((hn hz).meromorphicAt.frequently_eq_iff_eventuallyEq analyticAt_const.meromorphicAt).1 hfreq)
    exact hloc.hasDerivAt_iff.2 (hasDerivAt_const z (g z))
  have hopen := isOpen_horizontalStrip h
  have hzero : (0 : ℂ) ∈ horizontalStrip h := by simpa [horizontalStrip] using hh
  have hconst : ∀ z ∈ horizontalStrip h, f =ᶠ[𝓝[≠] z] (fun _ => g 0) := fun z hz =>
    (hf.toMeromorphicNFOn_eq_self_on_nhdsNE hz).symm.trans
      ((Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw =>
        hopen.is_const_of_deriv_eq_zero (convex_horizontalStrip h).isPreconnected
          (fun u hu => (hder u hu).differentiableAt.differentiableWithinAt)
          (fun u hu => (hder u hu).deriv) hw hzero).filter_mono nhdsWithin_le_nhds)
  exact ⟨g 0, hconst, fun c hc => ((hc 0 hzero).symm.trans (hconst 0 hzero)).exists.choose_spec⟩

theorem meromorphic_twoTailRational (c₁ c₂ β₁ β₂ : ℝ) :
    Meromorphic (twoTailRational c₁ c₂ β₁ β₂) := fun _ => by unfold twoTailRational; fun_prop

theorem tendsto_twoTailRational_first (c₁ c₂ β₁ β₂ : ℝ) (hβ : β₁ ≠ β₂)
    (r : ℂ → ℂ) (hr : ContinuousAt r (β₁ : ℂ)) :
    Tendsto (fun s => (s - (β₁ : ℂ)) * (twoTailRational c₁ c₂ β₁ β₂ s + r s))
      (𝓝[≠] (β₁ : ℂ)) (𝓝 (-(β₁ * c₁ : ℝ) : ℂ)) := by
  have hne : (β₂ : ℂ) - (β₁ : ℂ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hβ.symm)
  have hcont : ContinuousAt (fun s : ℂ => -(c₁ : ℂ) * s + (s - (β₁ : ℂ)) * ((c₂ : ℂ) * s / ((β₂ : ℂ) - s) + r s)) (β₁ : ℂ) :=
    (continuousAt_const.mul continuousAt_id).add ((continuousAt_id.sub continuousAt_const).mul
      (((continuousAt_const.mul continuousAt_id).div (continuousAt_const.sub continuousAt_id) hne).add hr))
  have ht : Tendsto (fun s : ℂ => -(c₁ : ℂ) * s + (s - (β₁ : ℂ)) * ((c₂ : ℂ) * s / ((β₂ : ℂ) - s) + r s))
      (𝓝[≠] (β₁ : ℂ)) (𝓝 (-(β₁ * c₁ : ℝ) : ℂ)) := by
    rw [show (-(β₁ * c₁ : ℝ) : ℂ) = -(c₁ : ℂ) * (β₁ : ℂ) by push_cast; ring]
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ (β₁ : ℂ))
  have hps : (β₁ : ℂ) - s ≠ 0 := sub_ne_zero.2 hs.symm
  unfold twoTailRational; field_simp [hps]; ring

theorem tendsto_twoTailRational_second (c₁ c₂ β₁ β₂ : ℝ) (hβ : β₁ ≠ β₂)
    (r : ℂ → ℂ) (hr : ContinuousAt r (β₂ : ℂ)) :
    Tendsto (fun s => (s - (β₂ : ℂ)) * (twoTailRational c₁ c₂ β₁ β₂ s + r s))
      (𝓝[≠] (β₂ : ℂ)) (𝓝 (-(β₂ * c₂ : ℝ) : ℂ)) := by
  convert tendsto_twoTailRational_first c₂ c₁ β₂ β₁ hβ.symm r hr using 1
  funext s; unfold twoTailRational; ring

theorem measurable_realUpperTail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY : AEMeasurable Y P) :
    Measurable (realUpperTail P Y hY) :=
  (show Antitone (fun t => P {ω | t < Y ω}) from fun _ _ hst => measure_mono fun _ hy => hst.trans_lt hy).measurable.ennreal_toReal

theorem realUpperTail_bounds {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY : AEMeasurable Y P) (t : ℝ) :
    0 ≤ realUpperTail P Y hY t ∧ realUpperTail P Y hY t ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩

theorem integral_rpow_eq_tail_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY : AEMeasurable Y P)
    (hpos : ∀ᵐ ω ∂P, 0 ≤ Y ω) (p : ℝ) (hp : 0 < p)
    (htail : IntegrableOn (fun t => realUpperTail P Y hY t * t ^ (p - 1)) (Ioi 0)) :
    Integrable (fun ω => Y ω ^ p) P ∧
      (∫ ω, Y ω ^ p ∂P) = p * ∫ t in Ioi 0, realUpperTail P Y hY t * t ^ (p - 1) := by
  have hynn : 0 ≤ᵐ[P] (fun ω => Y ω ^ p) := hpos.mono fun ω hω => Real.rpow_nonneg hω p
  have hym : AEStronglyMeasurable (fun ω => Y ω ^ p) P := (hY.pow_const p).aestronglyMeasurable
  have htnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun t => realUpperTail P Y hY t * t ^ (p - 1)) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ht.le _)
  have hlayer := lintegral_rpow_eq_lintegral_meas_lt_mul P hpos hY hp
  have heq : (∫⁻ t in Ioi (0 : ℝ), P {ω | t < Y ω} * ENNReal.ofReal (t ^ (p - 1))) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (realUpperTail P Y hY t * t ^ (p - 1)) :=
    lintegral_congr fun t => by unfold realUpperTail; rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top P _)]
  rw [heq] at hlayer
  refine ⟨⟨hym, (hasFiniteIntegral_iff_ofReal hynn).2 (hlayer ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((hasFiniteIntegral_iff_ofReal htnn).1 htail.hasFiniteIntegral))⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hynn hym, hlayer, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le,
    ← integral_eq_lintegral_of_nonneg_ae htnn htail.aestronglyMeasurable]

theorem realMoment_tail_error {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY : AEMeasurable Y P)
    (hpos : ∀ᵐ ω ∂P, 0 ≤ Y ω) (c β η C p : ℝ)
    (hp : 0 < p) (hpβ : p < β) (hη : 0 < η) (_hC : 0 ≤ C)
    (htail : ∀ t : ℝ, 1 ≤ t → |realUpperTail P Y hY t - c * t ^ (-β)| ≤ C * t ^ (-β - η)) :
    Integrable (fun ω => Y ω ^ p) P ∧
      |(∫ ω, Y ω ^ p ∂P) - c * p / (β - p)| ≤ 1 + C * p / (β + η - p) := by
  let T := fun t => realUpperTail P Y hY t * t ^ (p - 1)
  let E := fun t => (realUpperTail P Y hY t - c * t ^ (-β)) * t ^ (p - 1)
  let M := fun t : ℝ => c * t ^ (p - 1 - β)
  have hmT : Measurable T := (measurable_realUpperTail P Y hY).mul (measurable_id.pow_const _)
  have hmE : Measurable E := ((measurable_realUpperTail P Y hY).sub ((measurable_id.pow_const _).const_mul c)).mul (measurable_id.pow_const _)
  have hlowPow : IntegrableOn (fun t : ℝ => t ^ (p - 1)) (Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith)
  have hlowDom : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), ‖T t‖ ≤ t ^ (p - 1) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    have hb := realUpperTail_bounds P Y hY t
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb.1 (Real.rpow_nonneg ht.1.le _))]
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht.1.le _) hb.2
  have hlow : IntegrableOn T (Ioc 0 1) := hlowPow.mono' hmT.aestronglyMeasurable.restrict hlowDom
  have hEPow : IntegrableOn (fun t : ℝ => C * t ^ (p - 1 - β - η)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul C
  have hEDom : ∀ᵐ t ∂volume.restrict (Ioi (1 : ℝ)), ‖E t‖ ≤ C * t ^ (p - 1 - β - η) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [show ‖E t‖ = |realUpperTail P Y hY t - c * t ^ (-β)| * t ^ (p - 1) by
      simp only [E, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]]
    calc _ ≤ (C * t ^ (-β - η)) * t ^ (p - 1) := mul_le_mul_of_nonneg_right (htail t ht.le) (Real.rpow_nonneg ht0.le _)
      _ = C * t ^ (p - 1 - β - η) := by rw [mul_assoc, ← Real.rpow_add ht0]; congr 2; ring
  have hE : IntegrableOn E (Ioi 1) := hEPow.mono' hmE.aestronglyMeasurable.restrict hEDom
  have hM : IntegrableOn M (Ioi 1) := (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul c
  have hdecomp : EqOn (fun t => E t + M t) T (Ioi 1) := fun t ht => by
    have ht0 : 0 < t := zero_lt_one.trans ht
    dsimp only [E, M, T]
    rw [sub_mul, mul_assoc, ← Real.rpow_add ht0, show -β + (p - 1) = p - 1 - β by ring]; ring
  have hhigh : IntegrableOn T (Ioi 1) := (hE.add hM).congr_fun hdecomp measurableSet_Ioi
  have hwhole : IntegrableOn T (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]; exact ⟨hlow, hhigh⟩
  obtain ⟨hint, hmoment⟩ := integral_rpow_eq_tail_of_integrable P Y hY hpos p hp hwhole
  have hpowLow : (∫ t : ℝ in Ioc 0 1, t ^ (p - 1)) = 1 / p := by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith))]
    simp [Real.zero_rpow hp.ne', sub_add_cancel]
  have hMint : (∫ t in Ioi 1, M t) = c / (β - p) := by
    simp only [M, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : p - 1 - β < -1) zero_lt_one,
      Real.one_rpow, show p - 1 - β + 1 = -(β - p) by ring]; field_simp
  have hEbound : |∫ t in Ioi 1, E t| ≤ C / (β + η - p) := by
    have hb := norm_integral_le_of_norm_le hEPow hEDom
    simp only [Real.norm_eq_abs, integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith : p - 1 - β - η < -1) zero_lt_one,
      Real.one_rpow, show p - 1 - β - η + 1 = -(β + η - p) by ring, div_neg, neg_div, neg_neg, mul_one_div] at hb
    exact hb
  have hlowBound : |∫ t in Ioc 0 1, T t| ≤ 1 / p := by
    simpa only [Real.norm_eq_abs, hpowLow] using norm_integral_le_of_norm_le hlowPow hlowDom
  have hsplit : (∫ t in Ioi 0, T t) = (∫ t in Ioc 0 1, T t) + (∫ t in Ioi 1, E t) + c / (β - p) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hlow hhigh,
      ← setIntegral_congr_fun measurableSet_Ioi hdecomp, integral_add hE hM, hMint]; ring
  refine ⟨hint, ?_⟩
  rw [hmoment, hsplit, show p * ((∫ t in Ioc 0 1, T t) + (∫ t in Ioi 1, E t) + c / (β - p)) - c * p / (β - p) =
    p * ((∫ t in Ioc 0 1, T t) + (∫ t in Ioi 1, E t)) by ring, abs_mul, abs_of_pos hp]
  calc p * |(∫ t in Ioc 0 1, T t) + (∫ t in Ioi 1, E t)|
      ≤ p * (1 / p + C / (β + η - p)) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hlowBound hEbound)) hp.le
    _ = 1 + C * p / (β + η - p) := by rw [mul_add, mul_one_div_cancel hp.ne']; ring

theorem complexMoment_uniform_tail_bridge {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℝ → Ω → ℝ)
    (c : ℝ → ℝ) (c₀ β η γ d₀ C : ℝ)
    (hβ : 0 < β) (hη : 0 < η) (hγ : 0 < γ) (hd₀ : 0 < d₀) (hC : 0 ≤ C)
    (hY : ∀ d : ℝ, 0 < d → d < d₀ → AEMeasurable (Y d) P)
    (hpos : ∀ d : ℝ, 0 < d → d < d₀ → ∀ᵐ ω ∂P, 0 ≤ Y d ω)
    (hc : Tendsto c (𝓝[>] 0) (𝓝 c₀))
    (htail : ∀ (d : ℝ) (hd : 0 < d) (hd' : d < d₀) (t : ℝ), 1 ≤ t →
      |realUpperTail P (Y d) (hY d hd hd') t - c d * t ^ (-β)| ≤ C * t ^ (-β - η)) :
    (∀ d : ℝ, 0 < d → d < min d₀ (γ * β) →
      Integrable (fun ω => (Y d ω : ℂ) ^ ((β - d / γ : ℝ) : ℂ)) P) ∧
    Tendsto (fun d : ℝ => (d : ℂ) *
      (∫ ω, (Y d ω : ℂ) ^ ((β - d / γ : ℝ) : ℂ) ∂P))
      (𝓝[>] 0) (𝓝 ((γ * β * c₀ : ℝ) : ℂ)) := by
  let p : ℝ → ℝ := fun d => β - d / γ
  let m : ℝ → ℝ := fun d => ∫ ω, Y d ω ^ p d ∂P
  have hexp : ∀ d, 0 < d → d < min d₀ (γ * β) → 0 < p d ∧ p d < β := fun d hd hd' => by
    have : d / γ < β := (div_lt_iff₀ hγ).2 (by simpa [mul_comm] using (lt_min_iff.1 hd').2)
    have := div_pos hd hγ; dsimp [p]; constructor <;> linarith
  have hmom : ∀ d, 0 < d → d < min d₀ (γ * β) →
      Integrable (fun ω => Y d ω ^ p d) P ∧ |m d - c d * p d / (β - p d)| ≤ 1 + C * p d / (β + η - p d) :=
    fun d hd hd' => realMoment_tail_error P (Y d) (hY d hd (lt_min_iff.1 hd').1) (hpos d hd (lt_min_iff.1 hd').1)
      (c d) β η C (p d) (hexp d hd hd').1 (hexp d hd hd').2 hη hC (htail d hd (lt_min_iff.1 hd').1)
  have hcpow : ∀ d, 0 < d → d < d₀ → (fun ω => (Y d ω : ℂ) ^ ((p d : ℝ) : ℂ)) =ᵐ[P] (fun ω => ((Y d ω ^ p d : ℝ) : ℂ)) :=
    fun d hd hd' => (hpos d hd hd').mono fun ω hω => (Complex.ofReal_cpow hω (p d)).symm
  have hnear : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d < min d₀ (γ * β) := by
    filter_upwards [self_mem_nhdsWithin,
      (Filter.eventually_of_mem (Iio_mem_nhds (lt_min hd₀ (mul_pos hγ hβ))) fun _ h => h).filter_mono nhdsWithin_le_nhds]
      with d h1 h2 using ⟨h1, h2⟩
  have hdlim : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 (0 : ℝ)) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hplim : Tendsto p (𝓝[>] 0) (𝓝 β) := by simpa [p] using tendsto_const_nhds.sub (hdlim.div_const γ)
  have herrBound : ∀ᶠ d : ℝ in 𝓝[>] 0, ‖d * m d - γ * p d * c d‖ ≤ d * (1 + C * β / η) := by
    filter_upwards [hnear] with d ⟨hd1, hd2⟩
    have ⟨hp1, hp2⟩ := hexp d hd1 hd2
    have hrat : p d / (β + η - p d) ≤ β / η :=
      (div_le_div_of_nonneg_left hp1.le hη (by linarith)).trans (div_le_div_of_nonneg_right hp2.le hη.le)
    rw [show d * m d - γ * p d * c d = d * (m d - c d * p d / (β - p d)) by
      dsimp only [p]; field_simp [hd1.ne', hγ.ne']; ring,
      Real.norm_eq_abs, abs_mul, abs_of_pos hd1]
    exact mul_le_mul_of_nonneg_left ((hmom d hd1 hd2).2.trans
      (add_le_add le_rfl (by simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hrat hC))) hd1.le
  have herr : Tendsto (fun d => d * m d - γ * p d * c d) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
    squeeze_zero_norm' herrBound (by simpa using hdlim.mul_const (1 + C * β / η))
  have hreal : Tendsto (fun d => d * m d) (𝓝[>] 0) (𝓝 (γ * β * c₀)) := by
    simpa only [sub_add_cancel, zero_add] using herr.add (((tendsto_const_nhds (x := γ)).mul hplim).mul hc)
  refine ⟨fun d hd hd' => (Complex.ofRealCLM.integrable_comp (hmom d hd hd').1).congr (hcpow d hd (lt_min_iff.1 hd').1).symm, ?_⟩
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).congr' ?_
  filter_upwards [hnear] with d ⟨hd1, hd2⟩
  rw [integral_congr_ae (hcpow d hd1 (lt_min_iff.1 hd2).1), integral_complex_ofReal]
  exact Complex.ofReal_mul d (m d)

end DOZZ.Proofs
