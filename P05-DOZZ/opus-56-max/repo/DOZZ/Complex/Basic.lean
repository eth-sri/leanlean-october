module

public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.Meromorphic.IsolatedZeros
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace DOZZ.Proofs

variable {Ω : Type*} (h : ℝ) {N : ℕ} [MeasurableSpace Ω] (hh : 0 < h) {P : Measure Ω} {f : ℂ → ℂ}
  (a : Fin N → ℂ) [IsProbabilityMeasure P] (hf : MeromorphicOn f (horizontalStrip h)) {Y : Ω → ℝ}
  {η : ℝ} (hpos : ∀ᵐ ω ∂P, 0 ≤ Y ω) {R : Fin N → ℝ} (hY : AEMeasurable Y P) (hR : ∀ i, 0 < R i)
  (t : ℝ) {p : ℝ} {r : ℂ → ℂ} (hη : 0 < η) (hp : 0 < p)

/-- The finite-coordinate polydisc is open, including in dimension zero. -/
theorem isOpen_complexPolydisc :
    IsOpen (complexPolydisc a R) := by
  rw [show complexPolydisc a R = ⋂ i, {z  | ‖z i - a i‖ < R i} by
      ext z
      simp [complexPolydisc]]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (by fun_prop) continuous_const

include hR

/-- Positive radii put the center in the polydisc. -/
theorem mem_complexPolydisc_center : a ∈ complexPolydisc a R := by
  simpa [complexPolydisc] using hR

omit [IsProbabilityMeasure P] in
/-- Proof of `DOZZ.differentiableOn_integral_polydisc`: dominated differentiation on a polydisc. -/
theorem differentiableOn_integral_polydisc {F : (Fin N → ℂ) → Ω → ℂ} (F' : (Fin N → ℂ) → Ω → ((Fin N → ℂ) →L[ℂ] ℂ)) {bound : Ω → ℝ} (hF : ∀ z ∈ complexPolydisc a R, AEStronglyMeasurable (F z) P) (hF' : ∀ z ∈ complexPolydisc a R, AEStronglyMeasurable (F' z) P) (hbase : Integrable (F a) P) (hbound : Integrable bound P) (hdom : ∀ᵐ ω ∂P, ∀ z ∈ complexPolydisc a R, ‖F' z ω‖ ≤ bound ω) (hderiv : ∀ᵐ ω ∂P, ∀ z ∈ complexPolydisc a R,
      HasFDerivAt (fun w => F w ω) (F' z ω) z) :
    DifferentiableOn ℂ (fun z => ∫ ω, F z ω ∂P) (complexPolydisc a R) ∧
      ∀ z ∈ complexPolydisc a R,
        Integrable (F z) P ∧ Integrable (F' z) P ∧
        HasFDerivAt (fun w => ∫ ω, F w ω ∂P) (∫ ω, F' z ω ∂P) z := by
  have hint : ∀ z ∈ complexPolydisc a R, Integrable (F z) P := by
    intro z hz
    convert (show Integrable (fun ω => F .. - F a ω) P by
        apply (hbound.norm.mul_const _).mono' (by fun_prop)
        filter_upwards [hdom, hderiv] with ω hb hd
        exact (Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun w hw => (hd w hw).hasFDerivWithinAt) hb
          (by
            rw [show complexPolydisc a R = Set.pi Set.univ  fun i => Metric.ball (a i) (R i)  by
                ext z
                simp [complexPolydisc, dist_eq_norm]]
            grind [convex_pi, convex_ball]) (mem_complexPolydisc_center a hR) hz).trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))).add hbase using 1
    ext ω
    simp
  have hresult : ∀ z ∈ complexPolydisc a R,
      Integrable (F z) P ∧ Integrable (F' z) P ∧
      HasFDerivAt (fun w => ∫ ω, F w ω ∂P) (∫ ω, F' z ω ∂P) z := by
    intro z hz
    have hnhds := (isOpen_complexPolydisc  a).mem_nhds hz
    exact ⟨by fun_prop, by
        apply hbound.norm.mono' (by fun_prop)
        filter_upwards [hdom] with ω hb
        exact (hb z hz).trans (le_abs_self _),
      hasFDerivAt_integral_of_dominated_of_fderiv_le hnhds
        (Filter.eventually_of_mem hnhds hF) (by fun_prop) (by fun_prop) hdom hbound hderiv⟩
  exact ⟨fun z hz => (hresult z hz).2.2.differentiableAt.differentiableWithinAt, hresult⟩

omit hR

include hh in
/-- Proof of `DOZZ.exists_meromorphicOn_strip_gluing`: strip gluing, including uniqueness at the
level of germs. -/
theorem exists_meromorphicOn_strip_gluing {ι : Type*} {U : ι → Set ℂ} (hU : ∀ i, IsOpen (U i)) (hcover :  ⋃ i, U i  = horizontalStrip h) (f : ι → ℂ → ℂ) (hf : ∀ i, MeromorphicOn (f i) (U i)) (hcompat : ∀ i j z, z ∈ U i → z ∈ U j → f i =ᶠ[𝓝[≠] z] f j) :
    ∃ F , MeromorphicOn F (horizontalStrip h) ∧
      (∀ i z, z ∈ U i → F =ᶠ[𝓝[≠] z] f i) ∧
       ∀ G , MeromorphicOn G (horizontalStrip h) →
        (∀ i z, z ∈ U i → G =ᶠ[𝓝[≠] z] f i) →
        ∀ z ∈ horizontalStrip h, F =ᶠ[𝓝[≠] z] G  := by
  obtain ⟨F, hF, hpiece⟩ :=  show ∃ F : ℂ → ℂ, MeromorphicOn F (⋃ i, U i) ∧  ∀ i z, z ∈ U i → F =ᶠ[𝓝[≠] z] f i  by
      classical
      let index (z : ℂ) (hz : z ∈ ⋃ i, U i)  := Classical.choose (mem_iUnion.mp hz)
      have hindex (z : ℂ) (hz : z ∈ ⋃ i, U i)  :=
        Classical.choose_spec (mem_iUnion.mp hz)
      let F (z : ℂ) := if hz : z ∈ ⋃ i, U i then
toMeromorphicNFOn (f (index z hz)) (U (index z hz)) z else 0
      have heq i z (hz : z ∈ U i) :
          F z = toMeromorphicNFOn (f i) (U i) z := by
        have hzu  := mem_iUnion.mpr ⟨i, hz⟩
        simp only [F, dite_eq_left hzu]
        have hi :=  hindex z hzu 
        exact (((meromorphicNFOn_toMeromorphicNFOn _ _ hi).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (meromorphicNFOn_toMeromorphicNFOn _ _ hz)).mp (((hf _).toMeromorphicNFOn_eq_self_on_nhdsNE hi).trans
                                                             ((hcompat _ i z hi hz).trans
                                                               ((hf i).toMeromorphicNFOn_eq_self_on_nhdsNE hz).symm))).eq_of_nhds
      have hlocal i z hz :
          F =ᶠ[𝓝 z] toMeromorphicNFOn _ _ :=
        Filter.eventually_of_mem ((hU i).mem_nhds hz) fun w => heq i w
      have hpiece i z hz  :=
        ((hlocal i z hz).filter_mono nhdsWithin_le_nhds).trans
          ((hf i).toMeromorphicNFOn_eq_self_on_nhdsNE hz)
      refine ⟨F, ?_, hpiece⟩
      intro z hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact (MeromorphicAt.meromorphicAt_congr (hpiece i z hi)).mpr (hf i z hi) 
  refine ⟨F, hcover ▸ hF, hpiece, ?_⟩
  intro G _ hG z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm ▸ hz)
  exact (hpiece i z hi).trans (hG i z hi).symm

/-- Real translations preserve the strip, in both directions. -/
@[simp] theorem add_real_mem_horizontalStrip (z : ℂ) :
    z + t ∈ horizontalStrip h ↔ z ∈ horizontalStrip h := by
  simp [horizontalStrip]

/-- The strip is open. -/
theorem isOpen_horizontalStrip : IsOpen (horizontalStrip h) :=
  isOpen_lt Complex.continuous_im.abs continuous_const

/-- The strip is convex over the reals. -/
theorem convex_horizontalStrip : Convex ℝ (horizontalStrip h) := by
  rw [show horizontalStrip h = Complex.imCLM ⁻¹' Ioo (-h) h by
      ext z
      simp [horizontalStrip, abs_lt]]
  exact (convex_Ioo _ h).linear_preimage Complex.imCLM.toLinearMap

include hf in
/-- Germ periods become value periods after normalization.

Normal form, rather than continuity of a possibly polar representative, supplies
the implication from punctured equality to equality at the center.
-/
theorem normalized_period_on_strip (hp : ∀ z ∈ horizontalStrip h,
      (fun w => f (w + t)) =ᶠ[𝓝[≠] z] f) :
    ∀ z ∈ horizontalStrip h,
      toMeromorphicNFOn f (horizontalStrip h) (z + t) =
        toMeromorphicNFOn f (horizontalStrip h) z := by
  intro z hz
  have hshift  :=
    (add_real_mem_horizontalStrip h t z).mpr hz
  have hn := meromorphicNFOn_toMeromorphicNFOn f (horizontalStrip h)
  exact ((((hn hshift).comp_analyticAt (g := fun w => w + (t : ℂ)) (by fun_prop)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hn hz)).mp (((hf.toMeromorphicNFOn_eq_self_on_nhdsNE hshift).comp_tendsto (by
                                                                                                                                           change Filter.map (Homeomorph.addRight (t : ℂ)) (𝓝[≠] z) ≤ _
                                                                                                                                           simp)).trans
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
      _ = g (z + (a : ℂ)) := hb _ ((add_real_mem_horizontalStrip h a z).mpr hz)
      _ = g z := ha z hz
  neg_mem' := by
    intro a ha z hz
    have hz' := (add_real_mem_horizontalStrip h (-a) z).mpr hz
    have heq := ha (z + ((-a : ℝ) : ℂ)) hz'
    simpa using heq.symm

/-- A meromorphic function in normal form with dense value periods is locally constant.

The isolated-zero principle applied to `g - g z` rules out poles at the same
time that it proves constancy. In particular, no regular-point selection or
separate argument about polar orders is necessary.
-/
theorem locally_constant_of_dense_stripPeriods {g : ℂ → ℂ} (hg : MeromorphicNFOn g (horizontalStrip h)) (hdense : Dense (stripPeriodSubgroup h g : Set ℝ)) :
    ∀ z ∈ horizontalStrip h, g =ᶠ[𝓝 z] (fun _ => g z) := by
  intro z hz
  exact ((hg hz).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    analyticAt_const.meromorphicNFAt).mp (((hg hz).meromorphicAt.frequently_eq_iff_eventuallyEq analyticAt_const.meromorphicAt).mp
                                            (by
      rw [Filter.frequently_iff]
      intro V hV
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hV
      obtain ⟨t, ht, htpos, htlt⟩ := hdense.exists_mem_open isOpen_Ioo
        (show (Ioo (0 : ℝ) ε).Nonempty from ⟨ε / 2, by grind⟩)
      refine ⟨z + t, hball ⟨?_, ?_⟩, ht z hz⟩
      · simp_all [abs_of_pos htpos]
      · simp only [mem_compl_iff, mem_singleton_iff, add_eq_left]
        exact_mod_cast htpos.ne'))

include hh hf in
/-- Proof of `DOZZ.meromorphicOn_strip_constant_of_dense_periods`: the dense-period identity, with
uniqueness of the constant germ. -/
theorem meromorphicOn_strip_constant_of_dense_periods {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hirr : ∀ q : ℚ, T₁ / T₂ ≠ (q : ℝ)) (hp₁ : ∀ z ∈ horizontalStrip h,
      (fun w => f (w + (T₁ : ℂ))) =ᶠ[𝓝[≠] z] f) (hp₂ : ∀ z ∈ horizontalStrip h,
      (fun w => f (w + (T₂ : ℂ))) =ᶠ[𝓝[≠] z] f) :
    ∃! c : ℂ, ∀ z ∈ horizontalStrip h, f =ᶠ[𝓝[≠] z] (fun _ => c) := by
  let g := toMeromorphicNFOn f (horizontalStrip h)
  have h₁ : T₁ ∈ stripPeriodSubgroup h g := normalized_period_on_strip h hf T₁ hp₁
  have h₂ : T₂ ∈ stripPeriodSubgroup h g := normalized_period_on_strip h hf T₂ hp₂
  have hirr' : Irrational (T₁ / T₂) := by
    rintro ⟨q, hq⟩
    grind
  have hder : ∀ z _, HasDerivAt g 0 z := fun z hz =>
    (locally_constant_of_dense_stripPeriods h (meromorphicNFOn_toMeromorphicNFOn ..) ((dense_addSubgroupClosure_pair_iff.mpr hirr').mono
                                                                                                             ((AddSubgroup.closure_le _).mpr (by grind [SetLike.mem_coe]))) z hz).hasDerivAt_iff.mpr (hasDerivAt_const ..)
  have hopen := isOpen_horizontalStrip h
  have hzero : (0 : ℂ) ∈ horizontalStrip h := by simpa [horizontalStrip] using hh
  have hconstant : ∀ z _, f =ᶠ[𝓝[≠] z]  _  := fun z hz => (hf.toMeromorphicNFOn_eq_self_on_nhdsNE hz).symm.trans
                                                                                   ((Filter.eventually_of_mem (hopen.mem_nhds hz) fun w => (fun z hz =>
                                                                                             hopen.is_const_of_deriv_eq_zero (convex_horizontalStrip h).isPreconnected
                                                                                               (fun w hw => (hder w hw).differentiableAt.differentiableWithinAt)
                                                                                               (fun w hw => (hder w hw).deriv) hz hzero) w).filter_mono nhdsWithin_le_nhds)
  refine ⟨g 0, hconstant, ?_⟩
  intro c hc
  have he := (hc 0 hzero).symm.trans (hconstant 0 hzero)
  simp_all

/-- A holomorphic remainder does not affect the residue of a distinct simple pole.

Continuity at the pole suffices for this supporting lemma. The Mellin transform theorems
still require the construction and holomorphy of their remainders from the
probabilistic hypotheses.
-/
theorem tendsto_pole_product {p : ℂ} (q c d : ℂ) (hpq : p ≠ q) (hr : ContinuousAt r p) :
    Tendsto (fun s => (s - p) * (c * s / (p - s) + d * s / (q - s) + r s))
      (𝓝[≠] p) (𝓝 (-c * p)) := by
  have hother : ContinuousAt (fun s => d * s / (q - s) + _) p :=
    ((continuousAt_const.mul continuousAt_id).div
      (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hpq.symm)).add hr
  have hcont : ContinuousAt
      (fun s => -c * s + (s - p) * (_ + _)) p :=
    (continuousAt_const.mul continuousAt_id).add
      (by fun_prop)
  have ht : Tendsto
      (fun s => -c * s + (s - p) * (d * s / (q - s) + r s))
      (𝓝[≠] p) (𝓝 (-c * p)) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact ht.congr' (show (fun s => (s - p) * (c * s / (p - s) + d * s / (q - s) + r s)) =ᶠ[𝓝[≠] p]  fun s => -c * s + (s - p) * (d * s / (q - s) + r s)  by
      filter_upwards [self_mem_nhdsWithin] with s hs
      grind).symm

/-- The first rational residue, provided the remainder is continuous there. -/
theorem tendsto_twoTailRational_first (c₁ c₂ : ℝ) {β₁ β₂ : ℝ} (hβ : β₁ ≠ β₂) (hr : ContinuousAt r β₁) :
    Tendsto (fun s => (s - β₁) * (twoTailRational c₁ c₂ β₁ β₂ s + r s))
      (𝓝[≠] β₁) (𝓝 (-(β₁ * c₁ : ℝ) : ℂ)) := by
  have ht := tendsto_pole_product β₂ c₁ c₂ (by exact_mod_cast hβ) hr
  rw [show (-(β₁ * c₁ : ℝ) : ℂ) = -(c₁ : ℂ) * (β₁ : ℂ) by
      push_cast
      ring]
  assumption

/-- The upper tail is measurable as a real function of the threshold. -/
theorem measurable_realUpperTail :
    Measurable (realUpperTail P Y hY) := (show Antitone  fun t => P {ω | t < Y ω}  from
                                     fun _ _ hst => measure_mono fun _ hy => hst.trans_lt hy).measurable.ennreal_toReal

/-- The tail is nonnegative and at most one. -/
theorem realUpperTail_bounds {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY : AEMeasurable Y P) (t : ℝ) :
    0 ≤ realUpperTail P Y hY t ∧ realUpperTail P Y hY t ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩

include hpos hp

/-- Positive-order layer cake, with integrability deduced from the weighted tail.

This bridges Mathlib's nonnegative extended integral to an ordinary integral.
It requires only a.e. measurability of the random variable. Integrability is
proved before the ordinary integral is used.
-/
theorem integral_rpow_eq_tail_of_integrable (htail : IntegrableOn (fun t => realUpperTail P Y hY t * t ^ (p - 1)) (Ioi 0)) :
    Integrable (fun ω => Y ω ^ p) P ∧
       ∫ ω, Y ω ^ p ∂P  = p * ∫ t in Ioi 0, realUpperTail P Y hY t * t ^ (p - 1) := by
  have hynn  := hpos.mono fun ω hω => Real.rpow_nonneg hω p
  have hym  :=
    (hY.pow_const p).aestronglyMeasurable
  have htnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
       fun t => realUpperTail P Y hY t * t ^ (p - 1)  := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ht.le _)
  have hlayer := lintegral_rpow_eq_lintegral_meas_lt_mul P hpos hY hp
  rw [show  ∫⁻ t in Ioi _, P _ * ENNReal.ofReal _  =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (realUpperTail P Y hY t * t ^ (p - 1)) by
      simp [realUpperTail]] at hlayer
  refine ⟨by
      refine ⟨hym, (hasFiniteIntegral_iff_ofReal hynn).mpr ?_⟩
      rw [hlayer]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((hasFiniteIntegral_iff_ofReal htnn).mp htail.hasFiniteIntegral), ?_⟩
  simp [integral_eq_lintegral_of_nonneg_ae hynn hym, hlayer, ENNReal.toReal_ofReal hp.le, ← integral_eq_lintegral_of_nonneg_ae htnn htail.aestronglyMeasurable]

include hη

/-- A strict power tail gives a finite moment and a quantitative subtraction error.

The bounded-mass contribution costs at most one. The error on `(1, ∞)`
costs `C * p / (β + η - p)`. This bound is uniform in the distribution and
its tail coefficient, which is the input needed for the family bridge.
-/
theorem realMoment_tail_error (c : ℝ) {β C : ℝ} (hpβ : p < β) (_hC : 0 ≤ C) (htail : ∀ t , 1 ≤ t →
      |realUpperTail P Y hY t - c * t ^ (-β)| ≤ C * t ^ (-β - η)) :
    Integrable (fun ω => Y ω ^ p) P ∧
      |(∫ ω, Y ω ^ p ∂P) - c * p / (β - p)| ≤ 1 + C * p / (β + η - p) := by
  let T t := realUpperTail P Y hY t * t ^ (p - 1)
  let E t := (realUpperTail P Y hY t - c * t ^ (-β)) * t ^ (p - 1)
  let M := fun t : ℝ => c * t ^ (p - 1 - β)
  have hmE : Measurable E :=
    ((measurable_realUpperTail hY).sub
      (by fun_prop)).mul (measurable_id.pow_const _)
  have hlowPow : IntegrableOn (fun t : ℝ => t ^ (p - 1)) (Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
  have hlowDom : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), ‖T t‖ ≤ t ^ (p - 1) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    have hb := realUpperTail_bounds P Y hY t
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb.1 (Real.rpow_nonneg ht.1.le _))]
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht.1.le _) hb.2
  have hlow : IntegrableOn T _ := hlowPow.mono' ((measurable_realUpperTail hY).mul (measurable_id.pow_const _)).aestronglyMeasurable.restrict hlowDom
  have hEPow : IntegrableOn (fun t : ℝ => C * t ^ (p - 1 - β - η)) _ :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul C
  have hEDom : ∀ᵐ t ∂volume.restrict (Ioi (1 : ℝ)), ‖E t‖ ≤ C * t ^ (p - 1 - β - η) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    exact (Eq.trans_le (by
dsimp only [E]
rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
abs_of_nonneg (Real.rpow_nonneg ht0.le _)]) (mul_le_mul_of_nonneg_right (htail t ht.le) (Real.rpow_nonneg ht0.le _))).trans_eq (by
            rw [mul_assoc, ← Real.rpow_add ht0]
            ring_nf)
  have hE : IntegrableOn E _ := hEPow.mono' hmE.aestronglyMeasurable.restrict hEDom
  have hM : IntegrableOn M _ :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul c
  have hdecomp : EqOn (fun t => E t + M t) T (Ioi 1) := by
    intro t ht
    have hpow : t ^ (-β) * t ^ (p - 1) = t ^ (p - 1 - β) := by
      rw [← Real.rpow_add (zero_lt_one.trans ht : 0 < t)]
      ring_nf
    grind
  have hhigh : IntegrableOn T _ :=
    (hE.add hM).congr_fun hdecomp measurableSet_Ioi
  have hwhole : IntegrableOn T (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one), integrableOn_union]
    grind
  obtain ⟨hint, hmoment⟩ := integral_rpow_eq_tail_of_integrable hpos hY hp hwhole
  have hpowHigh (a : ℝ) (ha : a < -1) :
      (∫ t : ℝ in Ioi 1, t ^ a) = -1 / (a + 1) := by
    simpa using integral_Ioi_rpow_of_lt ha zero_lt_one
  have hMint : (∫ t in Ioi 1, M t) = c / (β - p) := by
    rw [integral_const_mul, hpowHigh _ (by linarith)]
    grind
  have hEbound : |∫ t in Ioi 1, E t| ≤ C / (β + η - p) := by
    have hb := norm_integral_le_of_norm_le hEPow hEDom
    rw [Real.norm_eq_abs, integral_const_mul, hpowHigh _ (by linarith)] at hb
    grind
  have hlowBound : |∫ t in Ioc 0 1, T t| ≤ 1 / p := by
    simpa only [Real.norm_eq_abs, show (∫ t  in Ioc 0 1, t ^ (p - 1)) = 1 / p by
        rw [← intervalIntegral.integral_of_le (by positivity),
          integral_rpow (Or.inl (by linarith : -1 < p - 1))]
        simp [Real.zero_rpow hp.ne']] using norm_integral_le_of_norm_le hlowPow hlowDom
  exact ⟨hint, (Eq.trans_le (by
        rw [hmoment, show (∫ t in Ioi 0, T t) =
      (∫ t in Ioc 0 1, T t) + (∫ t in Ioi 1, E t) + c / (β - p) by
            rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one),
              setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hlow hhigh, ← setIntegral_congr_fun measurableSet_Ioi hdecomp, integral_add hE hM, hMint]
            ring]
        have halg : p * (((∫ t in Ioc 0 1, T t) + (∫ t in Ioi 1, E t)) +
        c / (β - p)) - c * p / (β - p) =
        p * ((∫ t in Ioc 0 1, T t) + (∫ t in Ioi 1, E t)) := by ring
        grind) ((mul_le_mul_of_nonneg_left (abs_add_le _ _) hp.le).trans (mul_le_mul_of_nonneg_left (add_le_add hlowBound hEbound) hp.le))).trans_eq (by field_simp)⟩

omit hpos hp

/-- Exact uniform-family bridge; the proof first controls real moments uniformly. -/
theorem complexMoment_uniform_tail_bridge {Y : ℝ → Ω → ℝ} {c : ℝ → ℝ} {c₀ β γ d₀ C : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hd₀ : 0 < d₀) (hC : 0 ≤ C) (hY : ∀ d , 0 < d → d < d₀ → AEMeasurable (Y d) P) (hpos : ∀ d , 0 < d → d < d₀ → ∀ᵐ ω ∂P, 0 ≤ Y d ω) (hc : Tendsto c (𝓝[>] 0) (𝓝 c₀)) (htail : ∀ d hd hd' t, 1 ≤ t →
      |realUpperTail P (Y d) (hY d hd hd') t - c d * t ^ (-β)| ≤ C * t ^ (-β - η)) :
    (∀ d , 0 < d → d < min d₀ (γ * β) →
      Integrable (fun ω => (Y d ω : ℂ) ^ ((β - d / γ : ℝ) : ℂ)) P) ∧
    Tendsto (fun d  => d *
       ∫ ω, (Y d ω : ℂ) ^ ((β - d / γ : ℝ) : ℂ) ∂P )
      (𝓝[>] 0) (𝓝 (γ * β * c₀ : ℝ)) := by
  let p (d : ℝ) := β - d / γ
  let m (d : ℝ) := ∫ ω, Y d ω ^ p d ∂P
  have hexp d (hd : 0 < d) (hd' : d < min d₀ (γ * β)) :
      0 < p d ∧ p d < β := by
    have hdiv : d / γ < β := (div_lt_iff₀ hγ).mpr (by grind)
    have hdivpos := div_pos hd hγ
    grind
  have hmoment d (hd : 0 < d) (hd' : d < min d₀ (γ * β)) :
      Integrable (fun ω => Y d ω ^ p d) P ∧
      |m d - c d * p d / (β - p d)| ≤ 1 + C * p d / (β + η - p d) := by
    have hd₀' := (lt_min_iff.mp hd').1
    apply realMoment_tail_error <;> grind
  have hcpow d hd hd' :
      _ =ᵐ[P]
         fun ω => ((_ ^ p d : ℝ) : ℂ)  :=
    (hpos d hd hd').mono fun ω hω => (Complex.ofReal_cpow hω _).symm
  have hnear : ∀ᶠ d  in 𝓝[>] 0, 0 < d ∧ d < min d₀ (γ * β) := by
    filter_upwards [self_mem_nhdsWithin,
      (Filter.eventually_of_mem (Iio_mem_nhds (lt_min hd₀ (mul_pos hγ hβ))) fun d hd => hd).filter_mono nhdsWithin_le_nhds]
      with d hd hd' using ⟨hd, hd'⟩
  have herrBound : ∀ᶠ d  in 𝓝[>] 0,
      ‖d * m d - γ * p d * c d‖ ≤ d * (1 + C * β / η) := by
    filter_upwards [hnear] with d hd
    have hpd := hexp d hd.1 hd.2
    have hrat : _ / (β + η - p d) ≤ β / η :=
      (div_le_div_of_nonneg_left hpd.1.le hη (by linarith)).trans
        (div_le_div_of_nonneg_right hpd.2.le hη.le)
    rw [show d * m d - γ * p d * c d =
        d * (m d - c d * p d / (β - p d)) by
        dsimp only [p]
        field_simp [hd.1.ne']
        ring, Real.norm_eq_abs, abs_mul, abs_of_pos hd.1]
    exact (mul_le_mul_of_nonneg_left (hmoment d hd.1 hd.2).2 hd.1.le).trans (by
            apply mul_le_mul_of_nonneg_left _ hd.1.le
            exact add_le_add le_rfl (by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hrat hC))
  have hdlim : Tendsto (fun d : ℝ => d) (𝓝[>] 0) _ :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have herr  :=
    squeeze_zero_norm' herrBound (by simpa using hdlim.mul_const (1 + C * β / η))
  have hmain : Tendsto (fun d => γ * p d * _) _ _ :=
    (tendsto_const_nhds.mul (by exact tendsto_const_nhds.sub (hdlim.div_const γ))).mul hc
  refine ⟨?_, ?_⟩
  · intro d hd hd'
    exact (Complex.ofRealCLM.integrable_comp (hmoment d hd hd').1).congr
      (hcpow d hd (lt_min_iff.mp hd').1).symm
  · apply (Complex.continuous_ofReal.continuousAt.tendsto.comp (by simpa using herr.add hmain)).congr'
    filter_upwards [hnear] with d hd
    rw [integral_congr_ae (hcpow d hd.1 (lt_min_iff.mp hd.2).1), integral_complex_ofReal]
    apply Complex.ofReal_mul <;> assumption

end DOZZ.Proofs
