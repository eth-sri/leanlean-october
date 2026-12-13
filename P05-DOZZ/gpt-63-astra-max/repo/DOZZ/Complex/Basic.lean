/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Definitions
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory Set Topology
open scoped ENNReal

/-!
# Elementary complex analysis

The dominated-integral theorem propagates integrability from the center by the
mean value inequality on the real-convex polydisc. Meromorphic normal forms
supply gluing and the dense-period identity while retaining the punctured-germ
formulation. Quantitative real layer cake supplies the uniform-family boundary
limit, and rational residue lemmas support the Mellin transform arguments.
-/

/-- The finite-coordinate polydisc is open, including in dimension zero. -/
theorem isOpen_complexPolydisc {N : ℕ} (a : Fin N → ℂ) (R : Fin N → ℝ) :
    IsOpen (complexPolydisc a R) := by
  have heq : complexPolydisc a R = ⋂ i, {z : Fin N → ℂ | ‖z i - a i‖ < R i} := by
    ext z
    simp [complexPolydisc]
  exact heq ▸ isOpen_iInter_of_finite fun i =>
    isOpen_lt ((continuous_apply i).sub continuous_const).norm continuous_const

/-- Positive radii put the center in the polydisc. -/
theorem mem_complexPolydisc_center {N : ℕ} (a : Fin N → ℂ) (R : Fin N → ℝ)
    (hR : ∀ i, 0 < R i) : a ∈ complexPolydisc a R := by
  simpa [complexPolydisc] using hR

/-- Proof of `DOZZ.differentiableOn_integral_polydisc`: dominated differentiation on a polydisc. -/
theorem differentiableOn_integral_polydisc {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} (P : Measure Ω) (a : Fin N → ℂ) (R : Fin N → ℝ)
    (hR : ∀ i, 0 < R i) (F : (Fin N → ℂ) → Ω → ℂ)
    (F' : (Fin N → ℂ) → Ω → ((Fin N → ℂ) →L[ℂ] ℂ)) (bound : Ω → ℝ)
    (hF : ∀ z ∈ complexPolydisc a R, AEStronglyMeasurable (F z) P)
    (hF' : ∀ z ∈ complexPolydisc a R, AEStronglyMeasurable (F' z) P)
    (hbase : Integrable (F a) P) (hbound : Integrable bound P)
    (hdom : ∀ᵐ ω ∂P, ∀ z ∈ complexPolydisc a R, ‖F' z ω‖ ≤ bound ω)
    (hderiv : ∀ᵐ ω ∂P, ∀ z ∈ complexPolydisc a R,
      HasFDerivAt (F · ω) (F' z ω) z) :
    DifferentiableOn ℂ (fun z => ∫ ω, F z ω ∂P) (complexPolydisc a R) ∧
      ∀ z ∈ complexPolydisc a R,
        Integrable (F z) P ∧ Integrable (F' z) P ∧
        HasFDerivAt (fun w => ∫ ω, F w ω ∂P) (∫ ω, F' z ω ∂P) z := by
  have hint : ∀ z ∈ complexPolydisc a R, Integrable (F z) P := by
    intro z hz
    have hdiff : Integrable (fun ω => F z ω - F a ω) P := by
      /- Coordinate balls are real-convex, so their finite product is real-convex. -/
      have convex_complexPolydisc : Convex ℝ (complexPolydisc a R) := by
        have h : complexPolydisc a R = Set.pi Set.univ (fun i => Metric.ball (a i) (R i)) := by
          ext z
          simp [complexPolydisc, Metric.mem_ball, dist_eq_norm]
        exact h ▸ convex_pi fun i _ => convex_ball _ _
      apply (hbound.norm.mul_const ‖z - a‖).mono' ((hF z hz).sub hbase.aestronglyMeasurable)
      filter_upwards [hdom, hderiv] with ω hb hd
      exact (Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun w hw => (hd w hw).hasFDerivWithinAt) hb
        (convex_complexPolydisc) (mem_complexPolydisc_center a R hR) hz).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
    convert hdiff.add hbase using 1
    ext ω
    exact (sub_add_cancel _ _).symm
  have hresult : ∀ z ∈ complexPolydisc a R,
      Integrable (F z) P ∧ Integrable (F' z) P ∧
      HasFDerivAt (fun w => ∫ ω, F w ω ∂P) (∫ ω, F' z ω ∂P) z := by
    intro z hz
    have hnhds := (isOpen_complexPolydisc a R).mem_nhds hz
    exact ⟨hint z hz, (by
      apply hbound.norm.mono' (hF' z hz)
      filter_upwards [hdom] with ω hb
      exact (hb z hz).trans (le_abs_self _)),
      hasFDerivAt_integral_of_dominated_of_fderiv_le hnhds
        (Filter.eventually_of_mem hnhds fun w hw => hF w hw) (hint z hz) (hF' z hz) hdom hbound hderiv⟩
  exact ⟨fun z hz => (hresult z hz).2.2.differentiableAt.differentiableWithinAt, hresult⟩

/-- Proof of `DOZZ.exists_meromorphicOn_strip_gluing`: strip gluing, including uniqueness at the
level of germs. -/
theorem exists_meromorphicOn_strip_gluing {ι : Type*}
    (h : ℝ) (hh : 0 < h) (U : ι → Set ℂ) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = horizontalStrip h) (f : ι → ℂ → ℂ)
    (hf : ∀ i, MeromorphicOn (f i) (U i))
    (hcompat : ∀ i j z, z ∈ U i → z ∈ U j → f i =ᶠ[𝓝[≠] z] f j) :
    ∃ F : ℂ → ℂ, MeromorphicOn F (horizontalStrip h) ∧
      (∀ i z, z ∈ U i → F =ᶠ[𝓝[≠] z] f i) ∧
      (∀ G : ℂ → ℂ, MeromorphicOn G (horizontalStrip h) →
        (∀ i z, z ∈ U i → G =ᶠ[𝓝[≠] z] f i) →
        ∀ z ∈ horizontalStrip h, F =ᶠ[𝓝[≠] z] G) := by
  /- A normalized representative can be selected without assuming a nonempty index type.

On the union we choose an index containing the point; on its complement the
value is immaterial. Compatibility makes this choice locally equal to every
normalized piece, which proves meromorphicity and the required germ equality. -/
  have exists_meromorphicOn_iUnion_gluing :
      ∃ F : ℂ → ℂ, MeromorphicOn F (⋃ i, U i) ∧
        (∀ i z, z ∈ U i → F =ᶠ[𝓝[≠] z] f i) := by
    classical
    let index (z : ℂ) (hz : z ∈ ⋃ i, U i) : ι := Classical.choose (mem_iUnion.mp hz)
    have hindex (z : ℂ) (hz : z ∈ ⋃ i, U i) :=
      Classical.choose_spec (mem_iUnion.mp hz)
    let F : ℂ → ℂ := fun z => if hz : z ∈ ⋃ i, U i then
      toMeromorphicNFOn (f (index z hz)) (U (index z hz)) z else 0
    have heq (i : ι) (z : ℂ) (hz : z ∈ U i) :
        F z = toMeromorphicNFOn (f i) (U i) z := by
      /- Compatible meromorphic germs have equal normalized values on an overlap. -/
      have normalized_eq_of_compatible_germs (i j : ι) (z : ℂ) (hi : z ∈ U i) (hj : z ∈ U j) :
          toMeromorphicNFOn (f i) (U i) z = toMeromorphicNFOn (f j) (U j) z := (((meromorphicNFOn_toMeromorphicNFOn (f i) (U i) hi).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (meromorphicNFOn_toMeromorphicNFOn (f j) (U j) hj)).mp (((hf i).toMeromorphicNFOn_eq_self_on_nhdsNE hi).trans
        ((hcompat i j z hi hj).trans
          ((hf j).toMeromorphicNFOn_eq_self_on_nhdsNE hj).symm))).eq_of_nhds
      have hzu := mem_iUnion.mpr ⟨i, hz⟩
      simp only [F, dite_eq_left hzu]
      exact normalized_eq_of_compatible_germs _ i z (hindex z hzu) hz
    have hlocal (i : ι) (z : ℂ) (hz : z ∈ U i) :
        F =ᶠ[𝓝 z] toMeromorphicNFOn (f i) (U i) :=
      Filter.eventually_of_mem ((hU i).mem_nhds hz) (heq i)
    have hpiece (i : ι) (z : ℂ) (hz : z ∈ U i) : F =ᶠ[𝓝[≠] z] f i :=
      ((hlocal i z hz).filter_mono nhdsWithin_le_nhds).trans
        ((hf i).toMeromorphicNFOn_eq_self_on_nhdsNE hz)
    refine ⟨F, ?_, hpiece⟩
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    exact (MeromorphicAt.meromorphicAt_congr (hpiece i z hi)).mpr (hf i z hi)
  have _positive_width := hh
  obtain ⟨F, hF, hpiece⟩ := exists_meromorphicOn_iUnion_gluing
  refine ⟨F, hcover ▸ hF, hpiece, ?_⟩
  intro G _ hG z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm ▸ hz)
  exact (hpiece i z hi).trans (hG i z hi).symm

/-- Real translations preserve the strip, in both directions. -/
@[simp] theorem add_real_mem_horizontalStrip (h : ℝ) (z : ℂ) (t : ℝ) :
    z + t ∈ horizontalStrip h ↔ z ∈ horizontalStrip h := by
  simp [horizontalStrip]

/-- The strip is open. -/
theorem isOpen_horizontalStrip (h : ℝ) : IsOpen (horizontalStrip h) :=
  isOpen_lt Complex.continuous_im.abs continuous_const

/-- The strip is convex over the reals. -/
theorem convex_horizontalStrip (h : ℝ) : Convex ℝ (horizontalStrip h) := by
  have heq : horizontalStrip h = Complex.imCLM ⁻¹' Ioo (-h) h := by
    ext z
    simp [horizontalStrip, abs_lt]
  exact heq ▸ (convex_Ioo _ h).linear_preimage Complex.imCLM.toLinearMap

/-- Germ periods become value periods after normalization.

Normal form, rather than continuity of a possibly polar representative, supplies
the implication from punctured equality to equality at the center.
-/
theorem normalized_period_on_strip (h : ℝ) (f : ℂ → ℂ)
    (hf : MeromorphicOn f (horizontalStrip h)) (t : ℝ)
    (hp : ∀ z ∈ horizontalStrip h,
      (fun w => f (w + t)) =ᶠ[𝓝[≠] z] f) :
    ∀ z ∈ horizontalStrip h,
      toMeromorphicNFOn f (horizontalStrip h) (z + (t : ℂ)) =
        toMeromorphicNFOn f (horizontalStrip h) z := by
  intro z hz
  let g := toMeromorphicNFOn f (horizontalStrip h)
  have hshift :=
    (add_real_mem_horizontalStrip h z t).mpr hz
  have hn := meromorphicNFOn_toMeromorphicNFOn f (horizontalStrip h)
  exact ((((hn hshift).comp_analyticAt (g := (· + (t : ℂ))) (by fun_prop)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hn hz)).mp (((hf.toMeromorphicNFOn_eq_self_on_nhdsNE hshift).comp_tendsto (by
    change Filter.map (Homeomorph.addRight (t : ℂ)) (𝓝[≠] z) ≤ _
    rw [Homeomorph.map_punctured_nhds_eq]
    exact le_rfl)).trans
    ((hp z hz).trans (hf.toMeromorphicNFOn_eq_self_on_nhdsNE hz).symm))).eq_of_nhds

/-- The real value periods on a strip form an additive subgroup. -/
def stripPeriodSubgroup (h : ℝ) (g : ℂ → ℂ) : AddSubgroup ℝ where
  carrier := {t | ∀ z ∈ horizontalStrip h, g (z + (t : ℂ)) = g z}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb z hz
    calc
      g (z + ((a + b : ℝ) : ℂ)) = g ((z + (a : ℂ)) + (b : ℂ)) := by
        rw [Complex.ofReal_add, add_assoc]
      _ = g (z + (a : ℂ)) := hb _ ((add_real_mem_horizontalStrip h z a).mpr hz)
      _ = g z := ha z hz
  neg_mem' := by
    intro a ha z hz
    have hz' := (add_real_mem_horizontalStrip h z (-a)).mpr hz
    have heq := ha (z + ((-a : ℝ) : ℂ)) hz'
    simpa using heq.symm

/-- Dense real periods give equal values arbitrarily close to each point.

Only positive periods in an arbitrarily small interval are used, so every
witness differs from the center. No continuity assumption is needed here.
-/
theorem frequently_eq_of_dense_stripPeriods (h : ℝ) (g : ℂ → ℂ)
    (hdense : Dense (stripPeriodSubgroup h g : Set ℝ))
    (z : ℂ) (hz : z ∈ horizontalStrip h) :
    ∃ᶠ w in 𝓝[≠] z, g w = g z := by
  rw [Filter.frequently_iff]
  intro V hV
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hV
  obtain ⟨t, ht, htpos, htlt⟩ := hdense.exists_mem_open isOpen_Ioo
    (show (Ioo 0 ε).Nonempty from ⟨ε / 2, by constructor <;> linarith⟩)
  refine ⟨z + t, hball ⟨?_, ?_⟩, ht z hz⟩
  · simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos]
    exact htlt
  · simp only [mem_compl_iff, mem_singleton_iff, add_eq_left]
    exact_mod_cast htpos.ne'

/-- Proof of `DOZZ.meromorphicOn_strip_constant_of_dense_periods`: the dense-period identity, with
uniqueness of the constant germ. -/
theorem meromorphicOn_strip_constant_of_dense_periods
    (h : ℝ) (hh : 0 < h) (f : ℂ → ℂ) (hf : MeromorphicOn f (horizontalStrip h))
    (T₁ T₂ : ℝ) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hirr : ∀ q : ℚ, T₁ / T₂ ≠ q)
    (hp₁ : ∀ z ∈ horizontalStrip h,
      (fun w => f (w + T₁)) =ᶠ[𝓝[≠] z] f)
    (hp₂ : ∀ z ∈ horizontalStrip h,
      (fun w => f (w + T₂)) =ᶠ[𝓝[≠] z] f) :
    ∃! c : ℂ, ∀ z ∈ horizontalStrip h, f =ᶠ[𝓝[≠] z] (fun _ => c) := by
  have _positive_periods := And.intro hT₁ hT₂
  let g := toMeromorphicNFOn f (horizontalStrip h)
  have hn : MeromorphicNFOn g (horizontalStrip h) :=
    meromorphicNFOn_toMeromorphicNFOn f _
  have h₁ : T₁ ∈ stripPeriodSubgroup h g := normalized_period_on_strip h f hf T₁ hp₁
  have h₂ : T₂ ∈ stripPeriodSubgroup h g := normalized_period_on_strip h f hf T₂ hp₂
  have hirr' : Irrational (T₁ / T₂) := by
    rintro ⟨q, hq⟩
    exact hirr q hq.symm
  have hdense : Dense (stripPeriodSubgroup h g : Set ℝ) :=
    (dense_addSubgroupClosure_pair_iff.mpr hirr').mono
      ((AddSubgroup.closure_le _).mpr (by simpa [pair_subset_iff, SetLike.mem_coe] using And.intro h₁ h₂))
  /- A meromorphic function in normal form with dense value periods is locally constant.

The isolated-zero principle applied to `g - g z` rules out poles at the same
time that it proves constancy. In particular, no regular-point selection or
separate argument about polar orders is necessary. -/
  have hlocal : ∀ z ∈ horizontalStrip h, g =ᶠ[𝓝 z] (fun _ => g z) := by
    intro z hz
    exact ((hn hz).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      analyticAt_const.meromorphicNFAt).mp (((hn hz).meromorphicAt.frequently_eq_iff_eventuallyEq analyticAt_const.meromorphicAt).mp
        (frequently_eq_of_dense_stripPeriods h g hdense z hz))
  have hder : ∀ z ∈ horizontalStrip h, HasDerivAt g 0 z := fun z hz =>
    (hlocal z hz).hasDerivAt_iff.mpr (hasDerivAt_const z _)
  have hopen := isOpen_horizontalStrip h
  have hconn := (convex_horizontalStrip h).isPreconnected
  /- Positive strip width puts the origin in its interior. -/
  have hzero : 0 ∈ horizontalStrip h := by simpa [horizontalStrip] using hh
  have hconstant : ∀ z ∈ horizontalStrip h, f =ᶠ[𝓝[≠] z] (fun _ => g 0) := by
    intro z hz
    exact (hf.toMeromorphicNFOn_eq_self_on_nhdsNE hz).symm.trans
      ((Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw => (fun z hz =>
        hopen.is_const_of_deriv_eq_zero hconn
          (fun w hw => (hder w hw).differentiableAt.differentiableWithinAt)
          (fun w hw => (hder w hw).deriv) hz hzero) w hw).filter_mono nhdsWithin_le_nhds)
  refine ⟨g 0, hconstant, ?_⟩
  intro c hc
  have he := (hc 0 hzero).symm.trans (hconstant 0 hzero)
  obtain ⟨w, hw⟩ := he.exists
  exact hw

/-- The rational subtraction is meromorphic on the entire plane.

Its totalized values at the poles are irrelevant to meromorphicity. Neither
nonzero coefficients nor a strict ordering of the two poles is needed here.
-/
theorem meromorphic_twoTailRational (c₁ c₂ β₁ β₂ : ℝ) :
    Meromorphic (twoTailRational c₁ c₂ β₁ β₂) := by
  intro z
  unfold twoTailRational
  fun_prop

/-- A holomorphic remainder does not affect the residue of a distinct simple pole.

Continuity at the pole suffices for this supporting lemma. The Mellin transform theorems
still require the construction and holomorphy of their remainders from the
probabilistic hypotheses.
-/
theorem tendsto_pole_product (p q c d : ℂ) (hpq : p ≠ q)
    (r : ℂ → ℂ) (hr : ContinuousAt r p) :
    Tendsto (fun s => (s - p) * (c * s / (p - s) + d * s / (q - s) + r s))
      (𝓝[≠] p) (𝓝 (-c * p)) := by
  /- Clearing just the pole being tested gives an expression continuous there.

The other denominator stays nonzero. Keeping the equality on the punctured
neighborhood avoids claiming equality of totalized functions at the pole. -/
  have pole_product_eventuallyEq :
      (fun s => (s - p) * (c * s / (p - s) + d * s / (q - s) + r s))
          =ᶠ[𝓝[≠] p]
        (fun s => -c * s + (s - p) * (d * s / (q - s) + r s)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsp : s ≠ p := hs
    field_simp; ring
  have hother : ContinuousAt (fun s => d * s / (q - s) + r s) p :=
    ((continuousAt_const.mul continuousAt_id).div
      (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hpq.symm)).add hr
  have hcont : ContinuousAt
      (fun s => -c * s + (s - p) * (d * s / (q - s) + r s)) p :=
    (continuousAt_const.mul continuousAt_id).add
      ((continuousAt_id.sub continuousAt_const).mul hother)
  have ht : Tendsto
      (fun s => -c * s + (s - p) * (d * s / (q - s) + r s))
      (𝓝[≠] p) (𝓝 (-c * p)) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact ht.congr' (pole_product_eventuallyEq).symm

/-- The first rational residue, provided the remainder is continuous there. -/
theorem tendsto_twoTailRational_first (c₁ c₂ β₁ β₂ : ℝ) (hβ : β₁ ≠ β₂)
    (r : ℂ → ℂ) (hr : ContinuousAt r (β₁ : ℂ)) :
    Tendsto (fun s => (s - (β₁ : ℂ)) * (twoTailRational c₁ c₂ β₁ β₂ s + r s))
      (𝓝[≠] (β₁ : ℂ)) (𝓝 (-(β₁ * c₁ : ℝ) : ℂ)) := by
  have hid : (-(β₁ * c₁ : ℝ) : ℂ) = -c₁ * β₁ := by
    push_cast
    ring
  exact hid ▸ (tendsto_pole_product _ (β₂ : ℂ) (c₁ : ℂ) (c₂ : ℂ) (by exact_mod_cast hβ) r hr)

/-- The upper tail is measurable as a real function of the threshold. -/
theorem measurable_realUpperTail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY : AEMeasurable Y P) :
    Measurable (realUpperTail P Y hY) := (show Antitone (P {ω | · < Y ω}) from
    fun _ _ hst => measure_mono fun _ hy => hst.trans_lt hy).measurable.ennreal_toReal

/-- The tail is nonnegative and at most one. -/
theorem realUpperTail_bounds {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY : AEMeasurable Y P) (t : ℝ) :
    0 ≤ realUpperTail P Y hY t ∧ realUpperTail P Y hY t ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩

/-- Positive-order layer cake, with integrability deduced from the weighted tail.

This bridges Mathlib's nonnegative extended integral to an ordinary integral.
It requires only a.e. measurability of the random variable. Integrability is
proved before the ordinary integral is used.
-/
theorem integral_rpow_eq_tail_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY : AEMeasurable Y P)
    (hpos : ∀ᵐ ω ∂P, 0 ≤ Y ω) (p : ℝ) (hp : 0 < p)
    (htail : IntegrableOn (fun t => realUpperTail P Y hY t * t ^ (p - 1)) (Ioi 0)) :
    Integrable (fun ω => Y ω ^ p) P ∧
      (∫ ω, Y ω ^ p ∂P) = p * ∫ t in Ioi 0, realUpperTail P Y hY t * t ^ (p - 1) := by
  have hynn := hpos.mono fun ω hω => Real.rpow_nonneg hω p
  have hym :=
    (hY.pow_const p).aestronglyMeasurable
  have htnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun t => realUpperTail P Y hY t * t ^ (p - 1)) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ht.le _)
  have hlayer := lintegral_rpow_eq_lintegral_meas_lt_mul P hpos hY hp
  conv at hlayer => rhs; rhs; equals ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (realUpperTail P Y hY t * t ^ (p - 1)) =>
    apply lintegral_congr
    intro t
    unfold realUpperTail
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top P _)]
  refine ⟨(by
    refine ⟨hym, (hasFiniteIntegral_iff_ofReal hynn).mpr ?_⟩
    exact hlayer ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((hasFiniteIntegral_iff_ofReal htnn).mp htail.hasFiniteIntegral)), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hynn hym, hlayer, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp.le,
    ← integral_eq_lintegral_of_nonneg_ae htnn htail.aestronglyMeasurable]

/-- A strict power tail gives a finite moment and a quantitative subtraction error.

The bounded-mass contribution costs at most one. The error on `(1, ∞)`
costs `C * p / (β + η - p)`. This bound is uniform in the distribution and
its tail coefficient, which is the input needed for the family bridge.
-/
theorem realMoment_tail_error {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY : AEMeasurable Y P)
    (hpos : ∀ᵐ ω ∂P, 0 ≤ Y ω) (c β η C p : ℝ)
    (hp : 0 < p) (hpβ : p < β) (hη : 0 < η) (_hC : 0 ≤ C)
    (htail : ∀ t : ℝ, 1 ≤ t →
      |realUpperTail P Y hY t - c * t ^ (-β)| ≤ C * t ^ (-β - η)) :
    Integrable (fun ω => Y ω ^ p) P ∧
      |(∫ ω, Y ω ^ p ∂P) - c * p / (β - p)| ≤ 1 + C * p / (β + η - p) := by
  let T := fun t => realUpperTail P Y hY t * t ^ (p - 1)
  let E := fun t => (realUpperTail P Y hY t - c * t ^ (-β)) * t ^ (p - 1)
  let M := (c * · ^ (p - 1 - β))
  have hmT : Measurable T :=
    (measurable_realUpperTail P Y hY).mul (measurable_id.pow_const _)
  have hmE : Measurable E :=
    ((measurable_realUpperTail P Y hY).sub
      ((measurable_id.pow_const _).const_mul c)).mul (measurable_id.pow_const _)
  have hlowPow : IntegrableOn (fun t : ℝ => t ^ (p - 1)) (Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
  have hlowDom : ∀ᵐ t ∂volume.restrict (Ioc 0 1), ‖T t‖ ≤ t ^ (p - 1) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    have hb := realUpperTail_bounds P Y hY t
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb.1 (Real.rpow_nonneg ht.1.le _))]
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht.1.le _) hb.2
  have hlow : IntegrableOn T (Ioc 0 1) := hlowPow.mono' hmT.aestronglyMeasurable.restrict hlowDom
  have hEPow :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : p - 1 - β - η < -1) zero_lt_one).const_mul C
  have hEDom : ∀ᵐ t ∂volume.restrict (Ioi 1), ‖E t‖ ≤ C * t ^ (p - 1 - β - η) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    refine le_of_eq_of_le (b := |realUpperTail P Y hY t - c * t ^ (-β)| * t ^ (p - 1)) ?_ ?_
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
    refine le_of_le_of_eq (b := (C * t ^ (-β - η)) * t ^ (p - 1)) ?_ ?_
    · exact mul_le_mul_of_nonneg_right (htail t ht.le) (Real.rpow_nonneg ht0.le _)
    rw [mul_assoc, ← Real.rpow_add ht0]
    congr 2
    ring
  have hE : IntegrableOn E (Ioi 1) := hEPow.mono' hmE.aestronglyMeasurable.restrict hEDom
  have hM : IntegrableOn M (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul c
  have hdecomp : EqOn (fun t => E t + M t) T (Ioi 1) := by
    intro t ht
    dsimp [E, M, T]
    rw [sub_mul, mul_assoc]
    conv_lhs => lhs; rhs; rhs; equals t ^ (p - 1 - β) =>
      rw [← Real.rpow_add (zero_lt_one.trans ht)]
      congr 1
      ring
    ring
  have hhigh : IntegrableOn T (Ioi 1) :=
    (hE.add hM).congr_fun hdecomp measurableSet_Ioi
  obtain ⟨hint, hmoment⟩ := integral_rpow_eq_tail_of_integrable P Y hY hpos p hp (by
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 from zero_le_one), integrableOn_union]
    exact ⟨hlow, hhigh⟩)
  have hpowLow : (∫ t : ℝ in Ioc 0 1, t ^ (p - 1)) = 1 / p := by
    simp [← intervalIntegral.integral_of_le (show 0 ≤ 1 from zero_le_one),
      integral_rpow (Or.inl (by linarith : -1 < p - 1)), Real.zero_rpow hp.ne', sub_add_cancel]
  have hpowHigh (a : ℝ) (ha : a < -1) :
      (∫ t : ℝ in Ioi 1, t ^ a) = -1 / (a + 1) := by
    simpa using integral_Ioi_rpow_of_lt ha zero_lt_one
  have hsplit : (∫ t in Ioi 0, T t) =
      (∫ t in Ioc 0 1, T t) + (∫ t in Ioi 1, E t) + c / (β - p) := by
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 from zero_le_one),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hlow hhigh,
      ← setIntegral_congr_fun measurableSet_Ioi hdecomp, integral_add hE hM]
    conv_lhs => rhs; rhs; equals c / (β - p) =>
      rw [integral_const_mul, hpowHigh _ (by linarith)]
      have heq : p - 1 - β + 1 = -(β - p) := by ring
      rw [heq]
      field_simp
    ring
  refine ⟨hint, ?_⟩
  refine le_of_eq_of_le (b := p * |(∫ t in Ioc 0 1, T t) + (∫ t in Ioi 1, E t)|) ?_ ?_
  · rw [hmoment, hsplit]
    conv_lhs => arg 1; equals p * ((∫ t in Ioc 0 1, T t) + (∫ t in Ioi 1, E t)) => ring
    rw [abs_mul, abs_of_pos hp]
  refine le_of_le_of_eq (b := p * (1 / p + C / (β + η - p))) ?_ ?_
  · refine le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) hp.le) (mul_le_mul_of_nonneg_left (add_le_add (by
      simpa [Real.norm_eq_abs, hpowLow] using norm_integral_le_of_norm_le hlowPow hlowDom) ?_) hp.le)
    have hb := norm_integral_le_of_norm_le hEPow hEDom
    rw [Real.norm_eq_abs, integral_const_mul, hpowHigh _ (by linarith)] at hb
    conv at hb => rhs; rhs; rhs; equals -(β + η - p) => ring
    have halg : C * (-1 / -(β + η - p)) = C / (β + η - p) := by
      grind
    rwa [halg] at hb
  grind

/-- Exact uniform-family bridge; the proof first controls real moments uniformly. -/
theorem _root_.DOZZ.complexMoment_uniform_tail_bridge {Ω : Type*} [MeasurableSpace Ω]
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
      (𝓝[>] 0) (𝓝 (γ * β * c₀ : ℝ)) := by
  let p : ℝ → ℝ := (β - · / γ)
  let m : ℝ → ℝ := fun d => ∫ ω, Y d ω ^ p d ∂P
  have hmin : 0 < min d₀ (γ * β) := lt_min hd₀ (mul_pos hγ hβ)
  have hexp (d : ℝ) (hd : 0 < d) (hd' : d < min d₀ (γ * β)) :
      0 < p d ∧ p d < β := by
    have hdiv : d / γ < β := (div_lt_iff₀ hγ).mpr (by grind)
    have hdivpos := div_pos hd hγ
    dsimp [p]
    constructor <;> linarith
  have hmoment (d : ℝ) (hd : 0 < d) (hd' : d < min d₀ (γ * β)) :
      Integrable (Y d · ^ p d) P ∧
      |m d - c d * p d / (β - p d)| ≤ 1 + C * p d / (β + η - p d) := by
    have hd₀' := (lt_min_iff.mp hd').1
    exact realMoment_tail_error P (Y d) (hY d hd hd₀') (hpos d hd hd₀')
      (c d) β η C (p d) (hexp d hd hd').1 (hexp d hd hd').2 hη hC (htail d hd hd₀')
  have hcpow (d : ℝ) (hd : 0 < d) (hd' : d < d₀) :
      (fun ω => (Y d ω : ℂ) ^ ((p d : ℝ) : ℂ)) =ᵐ[P]
        (fun ω => ((Y d ω ^ p d : ℝ) : ℂ)) :=
    (hpos d hd hd').mono fun ω hω => (Complex.ofReal_cpow hω _).symm
  have hnear : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d < min d₀ (γ * β) := by
    filter_upwards [self_mem_nhdsWithin,
      (Filter.eventually_of_mem (Iio_mem_nhds hmin) fun d hd => hd).filter_mono nhdsWithin_le_nhds]
      with d hd hd' using ⟨hd, hd'⟩
  have herrBound : ∀ᶠ d : ℝ in 𝓝[>] 0,
      ‖d * m d - γ * p d * c d‖ ≤ d * (1 + C * β / η) := by
    filter_upwards [hnear] with d hd
    have hpd := hexp d hd.1 hd.2
    have hrat : p d / (β + η - p d) ≤ β / η :=
      (div_le_div_of_nonneg_left hpd.1.le hη (by linarith)).trans
        (div_le_div_of_nonneg_right hpd.2.le hη.le)
    conv_lhs => rhs; equals d * (m d - c d * p d / (β - p d)) =>
      dsimp only [p]
      field_simp [hd.1.ne', hγ.ne']
      ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hd.1]
    refine le_trans (mul_le_mul_of_nonneg_left (hmoment d hd.1 hd.2).2 hd.1.le) ?_
    bound
  have hdlim : Tendsto id (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hplim : Tendsto p (𝓝[>] 0) (𝓝 β) := by
    simpa using tendsto_const_nhds.sub (hdlim.div_const γ)
  have hmain : Tendsto (fun d => γ * p d * c d) (𝓝[>] 0) (𝓝 (γ * β * c₀)) :=
    (tendsto_const_nhds.mul hplim).mul hc
  have hreal : Tendsto (fun d => d * m d) (𝓝[>] 0) (𝓝 (γ * β * c₀)) := by
    simpa using (squeeze_zero_norm' herrBound (by simpa using hdlim.mul_const (1 + C * β / η))).add hmain
  refine ⟨?_, ?_⟩
  · intro d hd hd'
    exact (Complex.ofRealCLM.integrable_comp (hmoment d hd hd').1).congr
      (hcpow d hd (lt_min_iff.mp hd').1).symm
  · have hcomplex := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    apply hcomplex.congr'
    filter_upwards [hnear] with d hd
    rw [integral_congr_ae (hcpow d hd.1 (lt_min_iff.mp hd.2).1), integral_complex_ofReal]
    exact Complex.ofReal_mul d _

/-!
# Identity from real boxes

Scalar identity on each coordinate enlarges a real box to a complex
polydisc. Scalar identity on complex lines then propagates neighborhood
equality across an open preconnected domain. This argument does not assume
a several-variable power series theorem.
-/

/-- Equal values on a real interval accumulate at its real center. -/
theorem frequently_eq_of_real_interval (a R : ℝ) (hR : 0 < R) (f g : ℂ → ℂ)
    (heq : ∀ x : ℝ, |x - a| < R → f x = g x) :
    ∃ᶠ z in 𝓝[≠] a, f z = g z := by
  rw [Filter.frequently_iff]
  intro V hV
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hV
  let δ := min ε R / 2
  have hδ : 0 < δ := half_pos (lt_min hε hR)
  have hδε : δ < ε := (half_lt_self (lt_min hε hR)).trans_le (min_le_left _ _)
  have hδR : δ < R := (half_lt_self (lt_min hε hR)).trans_le (min_le_right _ _)
  refine ⟨(a + δ : ℝ), hball ⟨?_, ?_⟩, heq _ ?_⟩
  · simpa only [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub,
      add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ] using hδε
  · simpa using hδ.ne'
  · grind

/-- Scalar holomorphic identity from the real diameter of a disk. -/
theorem eqOn_ball_of_real_interval (a R : ℝ) (hR : 0 < R) (f g : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball a R))
    (hg : DifferentiableOn ℂ g (Metric.ball a R))
    (heq : ∀ x : ℝ, |x - a| < R → f x = g x) :
    EqOn f g (Metric.ball a R) :=
  (hf.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd Metric.isOpen_ball) (convex_ball _ _).isPreconnected
    (Metric.mem_ball_self hR) (frequently_eq_of_real_interval a R hR f g heq)

/-- Coordinates in `S` are complex; the other coordinates stay real. -/
def mixedCoordinates {N : ℕ} (S : Finset (Fin N)) (z : Fin N → ℂ) (x : Fin N → ℝ) :
    Fin N → ℂ := fun i => if i ∈ S then z i else (x i : ℂ)

/-- Complexifying an additional index is a complex update. -/
theorem mixedCoordinates_insert {N : ℕ} (S : Finset (Fin N)) (z : Fin N → ℂ)
    (x : Fin N → ℝ) (i : Fin N) :
    mixedCoordinates (insert i S) z x = Function.update (mixedCoordinates S z x) i (z i) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [mixedCoordinates]
  · simp [mixedCoordinates, hj]

/-- A mixture of points in a centered real box and its complex polydisc stays inside. -/
theorem mixedCoordinates_mem_polydisc {N : ℕ} (S : Finset (Fin N))
    (a : Fin N → ℝ) (R : Fin N → ℝ) (z : Fin N → ℂ)
    (hz : z ∈ complexPolydisc (fun i => a i) R) (x : Fin N → ℝ)
    (hx : ∀ i, |x i - a i| < R i) :
    mixedCoordinates S z x ∈ complexPolydisc (fun i => a i) R := by
  intro i
  by_cases hi : i ∈ S
  · simpa [mixedCoordinates, hi] using hz i
  · simpa [mixedCoordinates, hi, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] using hx i

/-- A coordinate update stays in the polydisc when its value stays in the coordinate disk. -/
theorem update_mem_polydisc {N : ℕ} (a : Fin N → ℂ) (R : Fin N → ℝ)
    (z : Fin N → ℂ) (hz : z ∈ complexPolydisc a R) (i : Fin N) (w : ℂ)
    (hw : w ∈ Metric.ball (a i) (R i)) : Function.update z i w ∈ complexPolydisc a R := by
  intro j
  by_cases hj : j = i
  · subst j
    simpa [Function.update_self, Metric.mem_ball, dist_eq_norm] using hw
  · simpa [Function.update_of_ne hj] using hz j

/-- Scalar identity, one coordinate at a time, fills a real-centered polydisc.

The induction is over a finite set of already complexified coordinates. At
its empty stage the hypothesis supplies equality. At an insertion stage,
the old equality gives equality on the real diameter of the new coordinate
disk; scalar identity gives equality on the whole disk. The final stage is
all coordinates, including the empty family in dimension zero.
-/
theorem eqOn_polydisc_of_real_box {N : ℕ} (a : Fin N → ℝ) (R : Fin N → ℝ)
    (hR : ∀ i, 0 < R i) (f g : (Fin N → ℂ) → ℂ)
    (hf : DifferentiableOn ℂ f (complexPolydisc (fun i => a i) R))
    (hg : DifferentiableOn ℂ g (complexPolydisc (fun i => a i) R))
    (heq : ∀ x : Fin N → ℝ, (∀ i, |x i - a i| < R i) →
      f (fun i => x i) = g (fun i => x i)) :
    EqOn f g (complexPolydisc (fun i => a i) R) := by
  classical
  intro z hz
  have hmix : ∀ S : Finset (Fin N), ∀ x : Fin N → ℝ,
      (∀ i, |x i - a i| < R i) →
      f (mixedCoordinates S z x) = g (mixedCoordinates S z x) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        assumption
    | @insert i S hi hS =>
        intro x hx
        let y := mixedCoordinates S z x
        have hmap :=
          update_mem_polydisc _ R y (mixedCoordinates_mem_polydisc S a R z hz x hx) i
        have hupdate : DifferentiableOn ℂ (Function.update y i)
            (Metric.ball (a i) (R i)) :=
          fun w _ => (hasFDerivAt_update y w).differentiableAt.differentiableWithinAt
        have hfl := hf.comp hupdate hmap
        have hgl := hg.comp hupdate hmap
        rw [mixedCoordinates_insert]
        refine eqOn_ball_of_real_interval (a i) (R i) (hR i)
          (f ∘ Function.update y i) (g ∘ Function.update y i) hfl hgl ?_
          (show z i ∈ Metric.ball (a i : ℂ) (R i) by
            simpa [Metric.mem_ball, dist_eq_norm] using hz i)
        intro w hw
        have hid := hS (Function.update x i w) (by
          intro j
          by_cases hj : j = i
          · subst j
            simpa using hw
          · simpa [Function.update_of_ne hj] using hx j)
        rw [show mixedCoordinates S z (Function.update x i w) =
            Function.update (mixedCoordinates S z x) i w by
            funext j
            by_cases hj : j = i
            · subst j
              simp [mixedCoordinates, hi]
            · simp [mixedCoordinates, hj]] at hid
        exact hid
  have hall : mixedCoordinates Finset.univ z a = z := by
    funext i
    simp only [mixedCoordinates, Finset.mem_univ, ite_true]
  simpa [hall] using hmix Finset.univ a (by simpa using hR)

/-- The open polydisc is contained in the product of its closed coordinate disks. -/
theorem complexPolydisc_subset_closed_pi {N : ℕ} (a : Fin N → ℂ) (R : Fin N → ℝ) :
    complexPolydisc a R ⊆ Set.pi Set.univ (fun i => Metric.closedBall (a i) (R i)) := by
  intro z hz i _
  simpa [Metric.mem_closedBall, dist_eq_norm] using (hz i).le

/-- Closed coordinate disks with strictly smaller radii fit in a norm ball. -/
theorem closed_pi_subset_ball {N : ℕ} (a : Fin N → ℂ) (R : Fin N → ℝ)
    (ε : ℝ) (hε : 0 < ε) (hR : ∀ i, R i < ε) :
    Set.pi Set.univ (fun i => Metric.closedBall (a i) (R i)) ⊆ Metric.ball a ε := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hε]
  intro i
  have hnorm := hz i (mem_univ i)
  simp [Metric.mem_closedBall, dist_eq_norm] at hnorm
  exact hnorm.trans_lt (hR i)

/-- The product of closed coordinate disks is compact in the finite product topology. -/
theorem isCompact_closed_pi {N : ℕ} (a : Fin N → ℂ) (R : Fin N → ℝ) :
    IsCompact (Set.pi Set.univ (fun i => Metric.closedBall (a i) (R i))) :=
  isCompact_univ_pi fun i => isCompact_closedBall (a i) _

/-- An open neighborhood contains a compact closed polydisc and its open interior.

The closed contour must lie in the domain before applying Cauchy integration.
The half-radius choice retains a strict margin at every coordinate. It also
avoids choosing a minimum over coordinates, so it applies in dimension zero.
-/
theorem exists_closed_polydisc_subset_open {N : ℕ} (U : Set (Fin N → ℂ))
    (hU : IsOpen U) (a : Fin N → ℂ) (ha : a ∈ U) :
    ∃ R : Fin N → ℝ, (∀ i, 0 < R i) ∧
      Set.pi Set.univ (fun i => Metric.closedBall (a i) (R i)) ⊆ U ∧
      complexPolydisc a R ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds ha)
  let R : Fin N → ℝ := fun _ => ε / 2
  have hclosed :=
    (closed_pi_subset_ball a R ε hε (fun _ => half_lt_self hε)).trans hball
  exact ⟨R, (fun _ => half_pos hε), hclosed, (complexPolydisc_subset_closed_pi a R).trans hclosed⟩

end DOZZ.Proofs
