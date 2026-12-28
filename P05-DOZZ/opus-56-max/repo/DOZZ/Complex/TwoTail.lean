module

public import DOZZ.Complex.Charge
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Probability.Moments.ComplexMGF
import DOZZ.Complex.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import DOZZ.Complex.Identity
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.FourPoint.GammaHalfMoment

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Complex Asymptotics ProbabilityTheory
open scoped Real

namespace DOZZ.Proofs

variable {T : ℝ → ℝ} {Ω : Type*} {g : ℝ → ℂ} [MeasurableSpace Ω]
  (hg : AEStronglyMeasurable g volume) {P : Measure Ω} (hT : Measurable T) (β c₁ : ℝ) {Y : Ω → ℝ}
  {C : ℝ} (hb : ∀ t, 0 ≤ T t ∧ T t ≤ 1) (hY : AEMeasurable Y P) (hpos : ∀ᵐ ω ∂P, 0 < Y ω)
  (hC : 0 ≤ C) (hbound : ∀ t, ‖g t‖ ≤ C)

include hg hC in
/-- A measurable globally bounded kernel is locally integrable. -/
theorem locallyIntegrableOn_of_bound (hb : ∀ t, ‖g t‖ ≤ C) :
    LocallyIntegrableOn g (Ioi 0) := by
  apply (locallyIntegrableOn_const (c := C) (s := Ioi 0)).mono hg
  exact Eventually.of_forall fun t => (hb t).trans_eq (Real.norm_of_nonneg hC).symm

/-- Vanishing below one gives every power bound at the lower endpoint. -/
theorem isBigO_at_zero_of_eq_zero (hg : ∀ t, t ≤ 1 → g t = 0) (b : ℝ) :
    g =O[𝓝[>] 0]  fun t  => t ^ (-b)  := by
  apply IsBigO.of_bound 0
  filter_upwards [ (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
    nhdsWithin_le_nhds ] with t ht
  simp [hg t ht.le]

/-- Vanishing above one gives every power bound at the upper endpoint. -/
theorem isBigO_at_top_of_eq_zero (hg : ∀ t, 1 < t → g t = 0) (a : ℝ) :
    g =O[atTop]  fun t  => t ^ (-a)  := by
  apply IsBigO.of_bound 0
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  simp_all

/-- A power bound above one supplies the corresponding upper Mellin endpoint. -/
theorem isBigO_at_top_of_power_bound (hb : ∀ t, 1 ≤ t → ‖g t‖ ≤ C * t ^ (-β)) :
    g =O[atTop]  fun t  => t ^ (-β)  := by
  apply IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  exact (hb t ht).trans_eq (by grind [Real.norm_of_nonneg, Real.rpow_nonneg])

include hg hC hbound

/-- Upper-tail Mellin convergence and holomorphy on the entire left half-plane. -/
theorem mellin_upper_kernel (hzero : ∀ t, t ≤ 1 → g t = 0) (hpower : ∀ t, 1 ≤ t → ‖g t‖ ≤ C * t ^ (-β)) :
    (∀ s , s.re < β → MellinConvergent g s) ∧
      DifferentiableOn ℂ (mellin g) {s | s.re < β} := by
  have hloc := locallyIntegrableOn_of_bound hg hC hbound
  have htop := isBigO_at_top_of_power_bound β hpower
  constructor
  · intro s hs
    exact mellinConvergent_of_isBigO_rpow hloc htop hs
      (isBigO_at_zero_of_eq_zero hzero (s.re - 1)) (by linarith)
  · intro s hs
    exact (mellin_differentiableAt_of_isBigO_rpow hloc htop hs
      (isBigO_at_zero_of_eq_zero hzero (s.re - 1)) (by linarith)).differentiableWithinAt

/-- A globally bounded lower kernel has lower endpoint zero. -/
theorem mellin_bounded_lower_kernel (hzero : ∀ t, 1 < t → g t = 0) :
    (∀ s , 0 < s.re → MellinConvergent g s) ∧
      DifferentiableOn ℂ (mellin g) {s | 0 < s.re} := by
  apply  show ∀ (hpower : g =O[𝓝[>] 0]  fun t  => t ^ (-(0 : ℝ)) ), (∀ s : ℂ, (0 : ℝ) < s.re → MellinConvergent g s) ∧ DifferentiableOn ℂ .. by
      intro hpower
      have hloc := locallyIntegrableOn_of_bound hg hC hbound
      constructor
      · intro s hs
        exact mellinConvergent_of_isBigO_rpow hloc
          (isBigO_at_top_of_eq_zero hzero (s.re + 1)) (by linarith) hpower hs
      · intro s hs
        exact (mellin_differentiableAt_of_isBigO_rpow hloc
          (isBigO_at_top_of_eq_zero hzero (s.re + 1)) (by linarith) hpower hs).differentiableWithinAt 
  apply IsBigO.of_bound C
  simp_all

omit hg hC hbound

include hY hpos in
/-- Ordinary complex moments of a positive variable on any open real exponent domain. -/
theorem complexMoments_of_positive_real_powers {S : Set ℝ} (hS : IsOpen S) (hmom : ∀ p ∈ S, Integrable (fun ω => Y ω ^ p) P) :
    (∀ s : ℂ, s.re ∈ S → Integrable (fun ω => (Y ω : ℂ) ^ s) P) ∧
      DifferentiableOn ℂ (fun s : ℂ => ∫ ω, (Y ω : ℂ) ^ s ∂P) {s | s.re ∈ S} := by
  have hsub : S ⊆ interior (integrableExpSet (fun ω => Real.log (Y ω)) P) := by
      rw [hS.subset_interior_iff]
      intro p hp
      apply (hmom p hp).congr
      filter_upwards [hpos] with ω hω
      grind [Real.rpow_def_of_pos]
  constructor
  · intro s hs
    apply (integrable_cexp_mul_of_re_mem_integrableExpSet hY.log (interior_subset (hsub hs))).congr
    filter_upwards [hpos] with ω hω
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hω.ne'), ← ofReal_log hω.le, mul_comm]
  · exact (differentiableOn_complexMGF.mono fun s hs => hsub hs).congr
      fun s _ => (by
        apply integral_congr_ae
        filter_upwards [hpos] with ω hω
        rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hω.ne'), ← ofReal_log hω.le, mul_comm])

/-- The part of a real tail below one. -/
def lowerTailKernel (T : ℝ → ℝ) : ℝ → ℂ :=
  (Ioc 0 1).indicator (fun t => (T t : ℂ))

/-- The upper-tail error after subtracting the two leading powers. -/
def upperTailErrorKernel (T : ℝ → ℝ) (c₁ c₂ β₁ β₂ : ℝ) : ℝ → ℂ :=
  (Ioi 1).indicator (fun t => ((T t - c₁ * t ^ (-β₁) - c₂ * t ^ (-β₂) : ℝ) : ℂ))

/-- The leading upper-tail power kernel. -/
def upperTailPowerKernel (c β : ℝ) : ℝ → ℂ :=
  (Ioi 1).indicator (fun t => ((c * t ^ (-β) : ℝ) : ℂ))

include hT in
/-- The lower-tail kernel is measurable. -/
theorem measurable_lowerTailKernel :
    Measurable (lowerTailKernel T) :=
  (Complex.continuous_ofReal.measurable.comp hT).indicator measurableSet_Ioc

/-- A probability tail bounds the lower-tail kernel by one. -/
theorem norm_lowerTailKernel_le (T : ℝ → ℝ) (hT : ∀ t, 0 ≤ T t ∧ T t ≤ 1) (t : ℝ) :
    ‖lowerTailKernel T t‖ ≤ 1 := by
  by_cases ht : t ∈ Ioc (0 : ℝ) 1
  · simp_all [lowerTailKernel, Real.norm_of_nonneg (hT t).1]
  simp [lowerTailKernel, indicator_of_notMem ht]

include hT hb in
/-- The lower-tail transform converges and is holomorphic for positive real part. -/
theorem mellin_lowerTailKernel :
    (∀ s , 0 < s.re → MellinConvergent (lowerTailKernel T) s) ∧
      DifferentiableOn ℂ (mellin (lowerTailKernel T)) {s | 0 < s.re} := by
  apply mellin_bounded_lower_kernel (measurable_lowerTailKernel hT).aestronglyMeasurable zero_le_one (norm_lowerTailKernel_le T hb)
  intro t ht
  apply indicator_of_notMem <;> grind

/-- The subtracted upper-tail kernel retains the stated faster power bound. -/
theorem norm_upperTailErrorKernel_le_power (T : ℝ → ℝ) (c₁ c₂ c₃ β₁ β₂ β₃ : ℝ)
    (hc₃ : 0 ≤ c₃)
    (htail : ∀ t , 1 ≤ t → |T t - c₁ * t ^ (-β₁) - c₂ * t ^ (-β₂)| ≤ c₃ * t ^ (-β₃))
    (t : ℝ) (ht : 1 ≤ t) :
    ‖upperTailErrorKernel T c₁ c₂ β₁ β₂ t‖ ≤ c₃ * t ^ (-β₃) := by
  by_cases h : t ∈ Ioi (1 : ℝ)
  · rw [upperTailErrorKernel, indicator_of_mem h, norm_real, Real.norm_eq_abs]
    grind
  · rw [upperTailErrorKernel, indicator_of_notMem h, norm_zero]
    positivity

include hT in
/-- The upper error transform converges and is holomorphic to the left of the third exponent. -/
theorem mellin_upperTailErrorKernel {c₂ c₃ β₁ β₂ β₃ : ℝ} (hc₃ : 0 ≤ c₃) (hβ₃ : 0 ≤ β₃) (htail : ∀ t , 1 ≤ t → |T t - c₁ * t ^ (-β₁) - c₂ * t ^ (-β₂)| ≤ c₃ * t ^ (-β₃)) :
    (∀ s , s.re < β₃ → MellinConvergent (upperTailErrorKernel T c₁ c₂ β₁ β₂) s) ∧
      DifferentiableOn ℂ (mellin (upperTailErrorKernel T c₁ c₂ β₁ β₂)) {s | s.re < β₃} := by
  apply mellin_upper_kernel ((Complex.continuous_ofReal.measurable.comp
                                 (by fun_prop)).indicator measurableSet_Ioi).aestronglyMeasurable β₃ hc₃ (show ∀ (t : ℝ), ‖upperTailErrorKernel T c₁ c₂ ..‖ ≤ c₃ by
      intro t
      by_cases ht : 1 < t
      · exact (norm_upperTailErrorKernel_le_power T c₁ c₂ c₃ β₁ β₂ β₃ hc₃ htail t ht.le).trans
          ((mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos ht.le (neg_nonpos.mpr hβ₃))
            hc₃).trans_eq (mul_one _))
      simp_all [upperTailErrorKernel])
  · grind [indicator_of_notMem]
  · apply norm_upperTailErrorKernel_le_power <;> assumption

/-- Two powers and a faster error imply a single upper power bound. -/
theorem tail_le_first_power (T : ℝ → ℝ) (c₁ c₂ c₃ β₁ β₂ β₃ : ℝ)
    (_hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hβ₁₂ : β₁ ≤ β₂) (hβ₂₃ : β₂ ≤ β₃)
    (htail : ∀ t , 1 ≤ t → |T t - c₁ * t ^ (-β₁) - c₂ * t ^ (-β₂)| ≤ c₃ * t ^ (-β₃))
    (t : ℝ) (ht : 1 ≤ t) : T t ≤ (c₁ + c₂ + c₃) * t ^ (-β₁) := by
  have h := (le_abs_self (T t - c₁ * t ^ (-β₁) - c₂ * t ^ (-β₂))).trans (htail t ht)
  have h₂ := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ht (neg_le_neg hβ₁₂)) hc₂
  have h₃ := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ht (neg_le_neg (hβ₁₂.trans hβ₂₃))) hc₃
  nlinarith

include hT hb in
/-- The full tail's Mellin transform converges in the original positive moment strip. -/
theorem mellin_full_tail (htop : ∀ t, 1 ≤ t → T t ≤ C * t ^ (-β)) (s : ℂ) (hs : 0 < s.re ∧ s.re < β) : MellinConvergent (fun t => (T t : ℂ)) s := by
  have hbound : ∀ t, ‖(T t : ℂ)‖ ≤ 1 := fun t => by
    grind [norm_real, Real.norm_of_nonneg]
  apply mellinConvergent_of_isBigO_rpow (locallyIntegrableOn_of_bound (Complex.continuous_ofReal.measurable.comp hT).aestronglyMeasurable zero_le_one hbound)
    (isBigO_at_top_of_power_bound (C := C) β fun t ht => by
      grind [norm_real, Real.norm_of_nonneg]) hs.2
    (b := 0)
  · apply IsBigO.of_bound 1
    simp_all
  linarith

/-- The leading upper power has its elementary rational Mellin transform. -/
theorem hasMellin_upperTailPowerKernel (c : ℝ) {s : ℂ} (hs : s.re < β) :
    HasMellin (upperTailPowerKernel c β) s (c / (β - s)) := by
  let a  := s - 1 - (β : ℂ)
  have ha : a.re < -1 := by dsimp [a]; linarith
  have heq : (fun t : ℝ => (t : ℂ) ^ (s - 1) • upperTailPowerKernel c β t) =
      (Ioi (1 : ℝ)).indicator  fun t => (c : ℂ) * (t : ℂ) ^ a  := by
    funext t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · have htpos : 0 < t := lt_trans zero_lt_one ht
      rw [upperTailPowerKernel, indicator_of_mem ht, indicator_of_mem ht,
        ofReal_mul, ofReal_cpow htpos.le, ofReal_neg, smul_eq_mul, mul_left_comm, ← cpow_add _ _ (ofReal_ne_zero.mpr htpos.ne')]
      rfl
    simp [upperTailPowerKernel, indicator_of_notMem ht]
  have hsub : Ioi (1 : ℝ) ⊆ Ioi 0 := fun _ => lt_trans zero_lt_one
  have hint : IntegrableOn (fun t : ℝ => (c : ℂ) * _) _ :=
    (integrableOn_Ioi_cpow_of_lt ha zero_lt_one).const_mul _
  constructor
  · rw [MellinConvergent, heq]
    exact hint.integrable_indicator measurableSet_Ioi |>.integrableOn
  · rw [mellin, heq, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict_of_subset hsub, integral_const_mul,
      integral_Ioi_cpow_of_lt ha zero_lt_one, ofReal_one, one_cpow]
    grind

/-- The real moment layer cake expressed as a complex Mellin identity. -/
theorem complexMoment_real_eq_mellin_tail [IsProbabilityMeasure P] (hpos : ∀ᵐ ω ∂P, 0 ≤ Y ω) {p : ℝ} (hp : 0 < p) (hm : MellinConvergent (fun t => (realUpperTail P Y hY t : ℂ)) p) :
    Integrable (fun ω => Y ω ^ p) P ∧
       ∫ ω, (Y ω : ℂ) ^ (p : ℂ) ∂P  = p *
        mellin (fun t => (realUpperTail P Y hY t : ℂ)) p := by
  have ht : IntegrableOn (fun t => (realUpperTail P Y hY) t * t ^ (p - 1)) (Ioi 0) := by
      apply ((mellin_convergent_iff_norm  Subset.rfl measurableSet_Ioi
      (Complex.continuous_ofReal.measurable.comp (measurable_realUpperTail hY)).aestronglyMeasurable.restrict ).mp hm).congr
      filter_upwards with t
      change t ^ (p - 1) * ‖((realUpperTail P Y hY) t : ℂ)‖ = _
      grind [norm_real, Real.norm_of_nonneg, realUpperTail_bounds]
  have hreal := integral_rpow_eq_tail_of_integrable hpos hY hp ht
  refine ⟨hreal.1, ?_⟩
  rw [integral_congr_ae (hpos.mono fun ω hω => (ofReal_cpow hω p).symm), integral_complex_ofReal, hreal.2, ofReal_mul]
  congr 1
  rw [mellin, ← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp [ofReal_cpow ht.le, mul_comm]

/-- The positive-strip remainder after upper-tail subtraction. -/
def twoTailRemainder (T : ℝ → ℝ) (c₁ c₂ β₁ β₂ : ℝ) (s : ℂ) : ℂ :=
  s * (mellin (lowerTailKernel T) s + mellin (upperTailErrorKernel T c₁ c₂ β₁ β₂) s)

/-- The lower-probability remainder extends the upper-error Mellin remainder through zero. -/
def inverseTailRemainder (T : ℝ → ℝ) (c₁ c₂ β₁ β₂ : ℝ) (s : ℂ) : ℂ :=
  1 - s * mellin (lowerTailKernel (fun t => 1 - T t)) s +
    s * mellin (upperTailErrorKernel T c₁ c₂ β₁ β₂) s

include hT hb in
/-- The two remainder formulas agree on positive real part. -/
theorem inverseTailRemainder_eq_twoTailRemainder (c₂ β₁ β₂ : ℝ) {s : ℂ} (hs : 0 < s.re) :
    inverseTailRemainder T c₁ c₂ β₁ β₂ s = twoTailRemainder T c₁ c₂ β₁ β₂ s := by
  have h : s * (mellin (lowerTailKernel T) s + mellin (lowerTailKernel fun t => 1 - T t) s) = 1 := by
      have hsum := hasMellin_add ((mellin_lowerTailKernel  hT hb).1 s hs)
        ((mellin_lowerTailKernel (T := fun t => 1 - T t) (measurable_const.sub hT) (by grind)).1 s hs)
      rw [show (fun t => lowerTailKernel T t + lowerTailKernel _ t) = (Ioc (0 : ℝ) 1).indicator  fun _ => (1 : ℂ)  by
          funext t
          by_cases ht : t ∈ Ioc (0 : ℝ) 1
          · simp [lowerTailKernel, indicator_of_mem ht]
          simp [lowerTailKernel, indicator_of_notMem ht]] at hsum
      have heq  :=
        hsum.2.symm.trans (hasMellin_one_Ioc hs).2
      have hne : s ≠ 0 := fun h => (ne_of_gt hs) (congrArg Complex.re h)
      grind
  unfold inverseTailRemainder twoTailRemainder
  grind

/-- A real-part half-plane is open. -/
theorem isOpen_realPart_lt : IsOpen {s : ℂ | s.re < β} :=
  isOpen_lt Complex.continuous_re continuous_const

/-- Scalar identity in a left half-plane from its positive real interval. -/
theorem eqOn_realPart_lt_of_positive_real (hβ : 0 < β) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f {s  | s.re < β}) (hg : DifferentiableOn ℂ g {s  | s.re < β}) (heq : ∀ p , 0 < p → p < β → f p = g p) :
    EqOn f g {s  | s.re < β} := by
  have ha : ((β / 2 : ℝ) : ℂ) ∈ {s  | s.re < β} := half_lt_self hβ
  apply (hf.analyticOnNhd (isOpen_realPart_lt β)).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd (isOpen_realPart_lt β)) ((convex_Iio β).linear_preimage Complex.reLm).isPreconnected ha
  apply frequently_eq_of_real_interval _ (β / 2) (half_pos hβ)
  grind

include hpos

/-- Proof of `DOZZ.complexMoment_two_tail_residues_of_inverse_moments`: the lower-tail extension,
with every inverse moment kept as a separate input. -/
theorem complexMoment_two_tail_residues_of_inverse_moments [IsProbabilityMeasure P] (hinv : ∀ q : ℝ, 0 < q → Integrable (fun ω => Y ω ^ (-q)) P) {c₂ c₃ β₁ β₂ β₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) (hβ₂₃ : β₂ < β₃) (htail : ∀ t , 1 ≤ t →
      |realUpperTail P Y hY t - c₁ * t ^ (-β₁) - c₂ * t ^ (-β₂)| ≤ c₃ * t ^ (-β₃)) :
    (∀ s : ℂ, s.re < β₁ → Integrable (fun ω => (Y ω : ℂ) ^ s) P) ∧
    DifferentiableOn ℂ (fun s : ℂ => ∫ ω, (Y ω : ℂ) ^ s ∂P)
      {s  | s.re < β₁} ∧
    ∃ r , DifferentiableOn ℂ r {s | s.re < β₃} ∧
      MeromorphicOn (fun s => twoTailRational c₁ c₂ β₁ β₂ s + r s) {s | s.re < β₃} ∧
      (∀ s , s.re < β₁ →
         ∫ ω, (Y ω : ℂ) ^ s ∂P  = twoTailRational c₁ c₂ β₁ β₂ s + r s) ∧
      r 0 = 1 ∧
      Tendsto (fun s => (s - β₁) *
        (twoTailRational c₁ c₂ β₁ β₂ s + r s)) (𝓝[≠] β₁) (𝓝 (-(β₁ * c₁ : ℝ))) ∧
      Tendsto (fun s => (s - β₂) *
        (twoTailRational c₁ c₂ β₁ β₂ s + r s)) (𝓝[≠] β₂) (𝓝 (-(β₂ * c₂ : ℝ) : ℂ)) := by
  let T := realUpperTail P Y hY
  have hT := measurable_realUpperTail   hY
  have hb := realUpperTail_bounds P Y hY
  have hβ₃ : 0 < β₃ := hβ₁.trans (hβ₁₂.trans hβ₂₃)
  have hord := complexMoments_of_positive_real_powers  (Y := Y) (S := Iio β₁) hY hpos isOpen_Iio (by
      intro p hp
      by_cases h : p < 0
      · simpa only [neg_neg] using hinv (-p) (neg_pos.mpr h)
      · by_cases hzero : p = 0
        · simp [hzero]
        · have hposp  := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hzero)
          exact (complexMoment_real_eq_mellin_tail (P := P) (Y := Y) (p := p) hY (hpos.mono fun _ h => h.le) hposp (mellin_full_tail (T := realUpperTail P Y hY) (C := c₁ + c₂ + c₃) (by fun_prop) β₁ (realUpperTail_bounds P Y hY) (tail_le_first_power (realUpperTail P Y hY) c₁ c₂ c₃ β₁ β₂ β₃
                                                    hc₁.le hc₂.le hc₃.le hβ₁₂.le hβ₂₃.le htail) p ⟨hposp, hp⟩)).1)
  let r := inverseTailRemainder T c₁ c₂ β₁ β₂
  have hr : DifferentiableOn ℂ r {s  | s.re < β₃} :=
    by
      have hc₃ := hc₃.le
      exact ((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.mul (show (∀ s : ℂ, MellinConvergent (lowerTailKernel fun t => 1 - realUpperTail P Y hY t) s) ∧ Differentiable ℂ (mellin (lowerTailKernel fun t => 1 - realUpperTail P Y hY t)) by
          let T t := 1 - realUpperTail P Y hY t
          have hb : ∀ (t : ℝ), 0 ≤ 1 - realUpperTail P Y hY t ∧ 1 - realUpperTail P Y hY t ≤ 1 := by
              grind
          have hlocal (s : ℂ) : MellinConvergent (lowerTailKernel T) s ∧
              DifferentiableAt ℂ (mellin (lowerTailKernel T)) s := by
            let q := max 1 (1 - s.re)
            have hq : 0 < q := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
            let C := ∫ ω, Y ω ^ (-q) ∂P
            have hC : 0 ≤ C := integral_nonneg_of_ae (hpos.mono fun ω hω => (Real.rpow_pos_of_pos hω _).le)
            have hpower : lowerTailKernel T =O[𝓝[>] 0] (fun t  => t ^ (-(-q))) := by
              apply IsBigO.of_bound C
              filter_upwards [self_mem_nhdsWithin] with t ht
              change 0 < t at ht
              rw [neg_neg, Real.norm_of_nonneg (Real.rpow_pos_of_pos ht q).le]
              by_cases h : t ∈ Ioc (0 : ℝ) 1
              · rw [lowerTailKernel, indicator_of_mem h, norm_real, Real.norm_of_nonneg (hb t).1]
                have hl : NullMeasurableSet {ω | Y ω ≤ t} P := hY.nullMeasurableSet_preimage measurableSet_Iic
                rw [show 1 - realUpperTail P Y hY t = ∫ ω, {ω | Y ω ≤ t}.indicator (fun _ => (1 : ℝ)) ω ∂P by
                    have hl : NullMeasurableSet {ω | Y ω ≤ t} P := hY.nullMeasurableSet_preimage measurableSet_Iic
                    have heq : {ω | Y ω ≤ t} = {ω | t < Y ω}ᶜ := by ext ω; simp
                    rw [integral_indicator₀ hl, integral_const]
                    simp only [smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ]
                    rw [heq]
                    exact (probReal_compl_eq_one_sub₀ (hY.nullMeasurableSet_preimage measurableSet_Ioi : NullMeasurableSet {ω | t < Y ω} P)).symm]
                have h := integral_mono_ae ((integrable_const 1).indicator₀ hl) ((hinv q hq).const_mul (t ^ q)) (by
                    filter_upwards [hpos] with ω hω
                    by_cases h : Y ω ≤ t
                    · rw [indicator_of_mem (show ω ∈ {ω | Y ω ≤ t} from h)]
                      have hp := mul_le_mul_of_nonneg_left
                        (Real.rpow_le_rpow_of_nonpos hω h (neg_nonpos.mpr hq.le)) (Real.rpow_pos_of_pos ht q).le
                      simp_all [← Real.rpow_add ht]
                    · rw [indicator_of_notMem (show ω ∉ {ω | Y ω ≤ t} from h)]
                      positivity)
                grind [integral_const_mul, mul_comm]
              · rw [lowerTailKernel, indicator_of_notMem h, norm_zero]
                positivity
            have hloc := locallyIntegrableOn_of_bound   (measurable_lowerTailKernel  (by fun_prop)).aestronglyMeasurable zero_le_one (norm_lowerTailKernel_le T hb)
            have htop := isBigO_at_top_of_eq_zero (g := lowerTailKernel T) (by
                intro t ht
                apply indicator_of_notMem <;> grind) (s.re + 1)
            exact ⟨mellinConvergent_of_isBigO_rpow hloc htop (by linarith) hpower (by grind),
              mellin_differentiableAt_of_isBigO_rpow hloc htop (by linarith) hpower (by grind)⟩
          exact ⟨fun s => (hlocal s).1, fun s => (hlocal s).2⟩).2.differentiableOn)).add
        (differentiableOn_id.mul (mellin_upperTailErrorKernel      (β₃ := β₃) (by fun_prop) c₁ hc₃ hβ₃.le htail).2)
  exact ⟨hord.1, hord.2, r, hr,
    show MeromorphicOn (fun s => twoTailRational c₁ c₂ β₁ β₂ s + r s) (({s | s.re < β₃}) : Set ℂ) by
      have hrat : MeromorphicOn (twoTailRational c₁ c₂ β₁ β₂) (({s | s.re < β₃}) : Set ℂ) :=
        fun s _ => (show Meromorphic (twoTailRational c₁ c₂ β₁ β₂) by
          intro z
          unfold twoTailRational
          fun_prop) s
      exact hrat.add ((hr.analyticOnNhd (isOpen_realPart_lt β₃)).meromorphicOn),
    fun s hs => (show EqOn (fun s  => ∫ ω, (Y ω : ℂ) ^ s ∂P)
      (fun s => twoTailRational c₁ c₂ β₁ β₂ s + r s) {s  | s.re < β₁} by
      apply eqOn_realPart_lt_of_positive_real β₁ hβ₁ hord.2 ((show DifferentiableOn ℂ (twoTailRational c₁ c₂ β₁ β₂) {s  | s.re < β₁} by
          intro s hs
          change s.re < β₁ at hs
          exact (((differentiableAt_const (c := (c₁ : ℂ))).mul differentiableAt_id).div
            (by fun_prop) (by
              intro h
              have hr := congrArg Complex.re (sub_eq_zero.mp h)
              simp_all) |>.add
            (((differentiableAt_const (c := (c₂ : ℂ))).mul differentiableAt_id).div
              (by fun_prop) (by
              intro h
              have hr := congrArg Complex.re (sub_eq_zero.mp h)
              simp at hr
              linarith))).differentiableWithinAt).add (hr.mono fun _ hs => hs.trans (hβ₁₂.trans hβ₂₃)))
      intro p hp hpβ
      change (∫ ω, (Y ω : ℂ) ^ (p : ℂ) ∂P) = twoTailRational c₁ c₂ β₁ β₂ (p : ℂ) +
        inverseTailRemainder T c₁ c₂ β₁ β₂ (p : ℂ)
      rw [inverseTailRemainder_eq_twoTailRemainder (T := T) (s := p) hT c₁ hb c₂ β₁ β₂ hp, (complexMoment_real_eq_mellin_tail (P := P) (Y := Y) (p := p) hY (hpos.mono fun _ h => h.le) hp (mellin_full_tail (T := T) (C := c₁ + c₂ + c₃) hT β₁ hb (tail_le_first_power T c₁ c₂ c₃ β₁ β₂ β₃ hc₁.le hc₂.le hc₃.le hβ₁₂.le hβ₂₃.le htail) (p : ℂ) ⟨hp, hpβ⟩)).2]
      show (p : ℂ) * mellin (fun t => (T t : ℂ)) (p : ℂ) = twoTailRational c₁ c₂ β₁ β₂ (p : ℂ) + (p : ℂ) * (mellin (lowerTailKernel T) (p : ℂ) + mellin (upperTailErrorKernel T c₁ c₂ β₁ β₂) (p : ℂ))
      have hp₁ := hasMellin_upperTailPowerKernel (s := (p : ℂ)) β₁ c₁ hpβ
      have hp₂ := hasMellin_upperTailPowerKernel (s := (p : ℂ)) β₂ c₂ (hpβ.trans hβ₁₂)
      have hr := hasMellin_add ((mellin_lowerTailKernel (T := T) hT hb).left (↑p) hp) ((mellin_upperTailErrorKernel (T := T) (c₂ := c₂) (c₃ := c₃) (β₁ := β₁) (β₂ := β₂) (β₃ := β₃) hT c₁ (LT.lt.le hc₃) (LT.lt.le hβ₃) htail).left (↑p) (LT.lt.trans hpβ (by linarith)))
      have hp := hasMellin_add hp₁.1 hp₂.1
      rw [show mellin (fun t => (T t : ℂ)) (p : ℂ) =
          mellin (fun t => lowerTailKernel T t + upperTailErrorKernel T c₁ c₂ β₁ β₂ t +
            (upperTailPowerKernel c₁ β₁ t + upperTailPowerKernel c₂ β₂ t)) (p : ℂ) by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro t ht
          exact congrArg (fun w : ℂ => (t : ℂ) ^ ((p : ℂ) - 1) • w)
            ((show EqOn (fun t => (T t : ℂ)) (fun t => (lowerTailKernel T t + upperTailErrorKernel T c₁ c₂ β₁ β₂ t) + (upperTailPowerKernel c₁ β₁ t + upperTailPowerKernel c₂ β₂ t)) (Ioi 0) by
              intro t ht
              change (T t : ℂ) = (lowerTailKernel T t + upperTailErrorKernel T c₁ c₂ β₁ β₂ t) +
                (upperTailPowerKernel c₁ β₁ t + upperTailPowerKernel c₂ β₂ t)
              by_cases h : t ≤ 1
              · simp_all [lowerTailKernel, upperTailErrorKernel, upperTailPowerKernel]
              simp_all [lowerTailKernel, upperTailErrorKernel, upperTailPowerKernel]) ht), (hasMellin_add hr.1 hp.1).2, hr.2, hp.2, hp₁.2, hp₂.2, twoTailRational]
      ring) hs, show inverseTailRemainder T c₁ c₂ β₁ β₂ 0 = 1 by simp [inverseTailRemainder], tendsto_twoTailRational_first (β₁ := β₁) (β₂ := β₂) (r := r) c₁ c₂ hβ₁₂.ne (hr.continuousOn.continuousAt ((isOpen_realPart_lt β₃).mem_nhds (hβ₁₂.trans hβ₂₃))), show Tendsto (fun s => (s - (β₂ : ℂ)) * (twoTailRational c₁ c₂ β₁ β₂ s + r s)) (𝓝[≠] (β₂ : ℂ)) (𝓝 (-(β₂ * c₂ : ℝ) : ℂ)) by
      convert  tendsto_twoTailRational_first (β₁ := β₂) (β₂ := β₁) (r := r) c₂ c₁ hβ₁₂.ne.symm (hr.continuousOn.continuousAt ((isOpen_realPart_lt β₃).mem_nhds hβ₂₃))  using 1
      funext s
      unfold twoTailRational
      ring⟩

end DOZZ.Proofs
