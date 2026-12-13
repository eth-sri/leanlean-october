module

public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.BarrierFunctionSpaceLinear
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import PDEFoundation.Sobolev.OneDimensional.PrimitiveWeakIdentity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Actual interval primitives of locally finite weighted real measures -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov

open MeasureTheory Set

/-- The oriented interval primitive of a real measure with a continuous scalar weight. -/
def bellmanMeasurePrimitive (μ : Measure ℝ) (g : ℝ → ℝ) (a y : ℝ) : ℝ :=
  ∫ z in a..y, g z ∂μ

/-- A continuous weight is integrable on every finite interval of a locally finite real
measure. -/
theorem bellmanMeasureWeight_intervalIntegrable μ
    [IsFiniteMeasureOnCompacts μ] (g : ℝ → ℝ) (hg : Continuous g) a b :
    IntervalIntegrable g μ a b := hg.continuousOn.intervalIntegrable

/-- The interval primitive of an arbitrary locally finite measure is measurable, even with
atoms. -/
theorem bellmanMeasurePrimitive_stronglyMeasurable μ [SFinite μ]
    g (hg : Measurable g) a :
    StronglyMeasurable (bellmanMeasurePrimitive μ g a) := by
  let A : Set (ℝ × ℝ) := {w | a < w.2 ∧ w.2 ≤ w.1}
  let B : Set (ℝ × ℝ) := {w | w.1 < w.2 ∧ w.2 ≤ a}
  have hA : MeasurableSet A := by measurability
  have hB : MeasurableSet B := by measurability
  have he : bellmanMeasurePrimitive μ g a =
      (fun y => ∫ z, A.indicator (g ·.2) (y, z) ∂μ) -
      (fun y => ∫ z, B.indicator (g ·.2) (y, z) ∂μ) := by
    funext y
    unfold bellmanMeasurePrimitive intervalIntegral
    have heA : (fun z => A.indicator (g ·.2) (y, z)) =
        (Ioc a y).indicator g := rfl
    have heB : (fun z => B.indicator (g ·.2) (y, z)) =
        (Ioc y a).indicator g := rfl
    simp [Pi.sub_apply]
    rw [heA, heB, integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc]
  rw [he]
  exact ((((hg.comp measurable_snd).indicator hA).stronglyMeasurable).integral_prod_right' (ν := μ)).sub
    ((((hg.comp measurable_snd).indicator hB).stronglyMeasurable).integral_prod_right' (ν := μ))

/-- Oriented measure primitives have the exact additive interval increment. -/
theorem bellmanMeasurePrimitive_sub μ [IsFiniteMeasureOnCompacts μ]
    g (hg : Continuous g) a b y :
    bellmanMeasurePrimitive μ g a y - bellmanMeasurePrimitive μ g a b =
      ∫ z in b..y, g z ∂μ := by
  have he := intervalIntegral.integral_add_adjacent_intervals
    (bellmanMeasureWeight_intervalIntegrable μ g hg a b)
    (bellmanMeasureWeight_intervalIntegrable μ g hg b y)
  change (∫ z in a..y, g z ∂μ) - (∫ z in a..b, g z ∂μ) = _
  linarith

/-! # Mixed-measure triangular Fubini for one-dimensional measure primitives -/

/-- Triangular Fubini for a real measure and real Lebesgue measure, retaining atoms of μ. -/
theorem bellman_measure_triangle_swap (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ]
    r R (g ψ : ℝ → ℝ) (hg : Continuous g) (hψ : Continuous ψ) :
    (∫ x in Icc r R, ∫ z in Ioc r x, g z * ψ x ∂μ) =
      ∫ z in Ioc r R, (∫ x in Icc z R, g z * ψ x) ∂μ := by
  let ν := μ.restrict (Ioc r R)
  let νvol := volume.restrict (Icc r R)
  let T : Set (ℝ × ℝ) := {w | w.1 ≤ w.2}
  have hp : Integrable (fun w => g w.1 * ψ w.2) (ν.prod νvol) :=
    (hg.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mul_prod
    hψ.continuousOn.integrableOn_Icc
  have ht := hp.indicator (isClosed_le continuous_fst continuous_snd).measurableSet
  have hleft : (∫ x, ∫ z, T.indicator (fun w => g w.1 * ψ w.2) (z, x)
      ∂ν ∂νvol) = ∫ x in Icc r R, ∫ z in Ioc r x, g z * ψ x ∂μ := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    change (∫ z, T.indicator (fun w => g w.1 * ψ w.2) (z, x) ∂ν) =
      ∫ z in Ioc r x, g z * ψ x ∂μ
    have he : (fun z => T.indicator (fun w => g w.1 * ψ w.2) (z, x)) =
        (Iic x).indicator (g · * ψ x) := rfl
    rw [he, integral_indicator measurableSet_Iic]
    rw [Measure.restrict_restrict measurableSet_Iic]
    have hs : Iic x ∩ Ioc r R = Ioc r x := by
      grind
    rw [hs]
  have hright : (∫ z, ∫ x, T.indicator (fun w => g w.1 * ψ w.2) (z, x)
      ∂νvol ∂ν) = ∫ z in Ioc r R, (∫ x in Icc z R, g z * ψ x) ∂μ := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro z hz
    change (∫ x, T.indicator (fun w => g w.1 * ψ w.2) (z, x) ∂νvol) =
      ∫ x in Icc z R, g z * ψ x
    have he : (fun x => T.indicator (fun w => g w.1 * ψ w.2) (z, x)) =
        (Ici z).indicator (g z * ψ ·) := rfl
    rw [he, integral_indicator measurableSet_Ici]
    rw [Measure.restrict_restrict measurableSet_Ici]
    have hs : Ici z ∩ Icc r R = Icc z R := by
      grind
    rw [hs]
  calc
    _ = ∫ x, ∫ z, T.indicator (fun w => g w.1 * ψ w.2) (z, x) ∂ν ∂νvol :=
      hleft.symm
    _ = ∫ z, ∫ x, T.indicator (fun w => g w.1 * ψ w.2) (z, x) ∂νvol ∂ν :=
      integral_integral_swap ht.swap
    _ = _ := hright

/-! # Local Lebesgue integrability of primitives of locally finite weighted measures -/

section
variable (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] (g : ℝ → ℝ) (hg : Continuous g)
include hg

/-- The actual weighted measure primitive is locally Lebesgue integrable. -/
theorem bellmanMeasurePrimitive_locallyIntegrable :
    LocallyIntegrable (bellmanMeasurePrimitive μ g 0) volume := by
  intro x
  refine ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
  let a := x - 1
  let b := x + 1
  apply (integrable_const (∫ z in Icc (min 0 a) (max 0 b), ‖g z‖ ∂μ)).mono' (bellmanMeasurePrimitive_stronglyMeasurable μ g hg.measurable 0).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hs : uIoc 0 x ⊆ Icc (min 0 a) (max 0 b) := by
    grind
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    (setIntegral_mono_set hg.norm.continuousOn.integrableOn_Icc (ae_of_all _ fun z => norm_nonneg (g z))
      (ae_of_all _ fun z hz => hs hz))

end

/-! # The actual distributional derivative of a weighted measure primitive -/

/-- The primitive based at zero has exactly the weighted measure as its distributional
derivative. -/
theorem bellmanMeasurePrimitive_weak μ [IsFiniteMeasureOnCompacts μ]
    g (hg : Continuous g) φ
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) :
    (∫ x, bellmanMeasurePrimitive μ g 0 x * deriv φ x) = -∫ x, g x * φ x ∂μ := by
  by_cases hn : (tsupport φ).Nonempty
  · obtain ⟨r₀, _, hmin⟩ := hcφ.exists_isMinOn hn continuousOn_id
    obtain ⟨R₀, _, hmax⟩ := hcφ.exists_isMaxOn hn continuousOn_id
    let r := r₀ - 1
    let R := R₀ + 1
    have hs : tsupport φ ⊆ Ioo r R := by
      intro x hx
      have hl : r₀ ≤ x := hmin hx
      have hr : x ≤ R₀ := hmax hx
      constructor <;> linarith
    have hdr := tsupport_deriv_subset.trans hs
    have hφd := (contDiff_infty_iff_deriv.mp hφ).2
    have hlhs : (∫ x, bellmanMeasurePrimitive μ g 0 x * deriv φ x) =
        ∫ x in Icc r R, bellmanMeasurePrimitive μ g 0 x * deriv φ x := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport
        (fun hd => hx ⟨(hdr hd).1.le, (hdr hd).2.le⟩), mul_zero]
    have hrhs : (∫ x, g x * φ x ∂μ) = ∫ x in Ioc r R, g x * φ x ∂μ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport
        (fun hd => hx ⟨(hs hd).1, (hs hd).2.le⟩), mul_zero]
    have he : (∫ x in Icc r R, bellmanMeasurePrimitive μ g 0 x * deriv φ x) =
        ∫ x in Icc r R, bellmanMeasurePrimitive μ g r x * deriv φ x := by
      have hfun : (fun x => bellmanMeasurePrimitive μ g r x * deriv φ x) =
          (fun x => bellmanMeasurePrimitive μ g 0 x * deriv φ x -
            bellmanMeasurePrimitive μ g 0 r * deriv φ x) := by
        funext x
        have hp := bellmanMeasurePrimitive_sub μ g hg 0 r x
        change _ =
          bellmanMeasurePrimitive μ g r x at hp
        rw [← hp]
        ring
      have hle : r ≤ R := by
        grind
      have hdInt : (∫ x in Icc r R, deriv φ x) = 0 := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
          intervalIntegral.integral_deriv_of_contDiffOn_Icc
            (hφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffOn hle,
          image_eq_zero_of_notMem_tsupport
            (fun h => (lt_irrefl r) (hs h).1), image_eq_zero_of_notMem_tsupport
            (fun h => (lt_irrefl R) (hs h).2), sub_self]
      rw [hfun, integral_sub (((bellmanMeasurePrimitive_locallyIntegrable μ g hg).integrableOn_isCompact
        isCompact_Icc).mul_continuousOn hφd.continuous.continuousOn isCompact_Icc) ((hφd.continuous.continuousOn.integrableOn_Icc).const_mul _), integral_const_mul, hdInt, mul_zero, sub_zero]
    rw [hlhs, hrhs, he]
    have he : (∫ x in Icc r R, bellmanMeasurePrimitive μ g r x * deriv φ x) =
        ∫ x in Icc r R, ∫ z in Ioc r x, g z * deriv φ x ∂μ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      change bellmanMeasurePrimitive μ g r x * deriv φ x =
        ∫ z in Ioc r x, g z * deriv φ x ∂μ
      rw [bellmanMeasurePrimitive, intervalIntegral.integral_of_le hx.1, integral_mul_const]
    rw [he, bellman_measure_triangle_swap μ r R g (deriv φ) hg (contDiff_infty_iff_deriv.mp hφ).2.continuous]
    have ht : (∫ z in Ioc r R, (∫ x in Icc z R, g z * deriv φ x) ∂μ) =
        ∫ z in Ioc r R, -(g z * φ z) ∂μ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro z hz
      change (∫ x in Icc z R, g z * deriv φ x) = _
      rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hz.2,
        intervalIntegral.integral_deriv_of_contDiffOn_Icc
          (hφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffOn hz.2,
        image_eq_zero_of_notMem_tsupport
          (fun h => (lt_irrefl R) (hs h).2)]
      ring
    rw [ht, integral_neg]
  · have hz : φ = 0 := by
      funext x
      exact image_eq_zero_of_notMem_tsupport (hn ⟨x, ·⟩)
    rw [hz, deriv_zero]
    simp only [Pi.zero_apply, mul_zero, integral_zero, neg_zero]

/-! # Compact smooth primitives of zero-mean tests on the real line -/

/-- A smooth compactly supported real test of integral zero has a smooth compact primitive. -/
theorem bellman_exists_test_primitive φ
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hm : (∫ x, φ x) = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ deriv ψ = φ := by
  by_cases hn : (tsupport φ).Nonempty
  · obtain ⟨a₀, _, hmin⟩ := hc.exists_isMinOn hn continuousOn_id
    obtain ⟨b₀, _, hmax⟩ := hc.exists_isMaxOn hn continuousOn_id
    let a := a₀ - 1
    let b := b₀ + 1
    let ψ := fun t => ∫ x in a..t, φ x
    have hleft : ∀ t : ℝ, t < a → ψ t = 0 := by
      intro t ht
      rw [show ψ t = ∫ x in a..t, φ x from rfl,
        intervalIntegral.integral_of_ge ht.le]
      apply neg_eq_zero.mpr
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      apply image_eq_zero_of_notMem_tsupport
      intro hs
      have hl : a₀ ≤ x := hmin hs
      have hr := hx.2
      linarith
    have hright : ∀ t : ℝ, b < t → ψ t = 0 := by
      intro t ht
      change (∫ x in a..t, φ x) = 0
      rw [intervalIntegral.integral_eq_integral_of_support_subset]
      · exact hm
      · intro x hx
        have hs := subset_tsupport φ hx
        have hl := hmin hs
        have hr := hmax hs
        dsimp [a, b] at *
        constructor <;> linarith
    have hderiv := by
      funext t
      exact hφ.continuous.deriv_integral _ a t
    refine ⟨ψ, ?_, isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (by
      intro t ht
      rcases lt_or_ge t a with hta | hta
      · simp_all
      · refine ⟨hta, ?_⟩
        by_contra hn
        exact ht (hright t (lt_of_not_ge hn))) isClosed_Icc), hderiv⟩
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨?_, ?_⟩
    · intro t
      exact (hφ.continuous.integral_hasStrictDerivAt a t).hasDerivAt.differentiableAt
    · rw [hderiv]
      exact hφ
  · have hz : φ = 0 := by
      funext t
      exact image_eq_zero_of_notMem_tsupport (hn ⟨t, ·⟩)
    refine ⟨0, contDiff_zero_fun, HasCompactSupport.zero, ?_⟩
    rw [hz]
    exact deriv_zero

/-! # The one-dimensional distributional derivative kernel on Mathlib test functions -/

/-- Mathlib's actual smooth compact test space on the whole real line. -/
abbrev BellmanRealTest := TestFunction (⊤ : TopologicalSpace.Opens ℝ) ℝ (⊤ : ℕ∞)

/-- The ordinary derivative of a real smooth compact test, in the same Mathlib test space. -/
def bellmanTestDerivative (φ : BellmanRealTest) : BellmanRealTest where
  toFun := deriv φ
  contDiff' := (contDiff_infty_iff_deriv.mp φ.contDiff).2
  hasCompactSupport' := φ.hasCompactSupport.deriv
  tsupport_subset' := subset_univ _

/-- A test-space linear functional annihilating all derivatives is a constant distribution. -/
theorem bellman_test_derivative_kernel (L : BellmanRealTest →ₗ[ℝ] ℝ)
    (hzero : ∀ ψ, L (bellmanTestDerivative ψ) = 0) :
    ∃ c, ∀ φ, L φ = c * (∫ x, φ x) := by
  let raw : ContDiffBump (0 : ℝ) :=
    { rIn := 1
      rOut := 2
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  let ρ : BellmanRealTest :=
    { toFun := raw.normed volume
      contDiff' := raw.contDiff_normed
      hasCompactSupport' := raw.hasCompactSupport_normed
      tsupport_subset' := subset_univ _ }
  have hρ : (∫ x, ρ x) = 1 := raw.integral_normed
  refine ⟨L ρ, ?_⟩
  intro φ
  let a := ∫ x, φ x
  let θ := φ - a • ρ
  obtain ⟨ψ, hψ, hcψ, hdψ⟩ :=
    bellman_exists_test_primitive θ θ.contDiff θ.hasCompactSupport (by
      change (∫ x, φ x - a * ρ x) = 0
      rw [integral_sub (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport) ((ρ.contDiff.continuous.integrable_of_hasCompactSupport ρ.hasCompactSupport).const_mul a), integral_const_mul, hρ]
      ring)
  let Ψ : BellmanRealTest := ⟨ψ, hψ, hcψ, subset_univ _⟩
  have he : bellmanTestDerivative Ψ = θ := by
    apply DFunLike.ext
    intro x
    exact congrFun hdψ x
  have hz := hzero Ψ
  rw [he] at hz
  rw [map_sub, map_smul] at hz
  change L φ - a * L ρ = 0 at hz
  linarith

/-! # Concrete weighted measure pairings on the native Mathlib test space -/

/-- The ordinary derivative is a linear map on the native real compact test space. -/
def bellmanTestDerivativeLinearMap : BellmanRealTest →ₗ[ℝ] BellmanRealTest where
  toFun := bellmanTestDerivative
  map_add' φ ψ := by
    apply DFunLike.ext
    intro x
    change deriv (fun y => φ y + ψ y) x = deriv φ x + deriv ψ x
    exact deriv_add (φ.contDiff.differentiable (by simp) x)
      (ψ.contDiff.differentiable (by simp) x)
  map_smul' c φ := by
    apply DFunLike.ext
    intro x
    change deriv (fun y => c * φ y) x = c * deriv φ x
    exact deriv_const_mul c (φ.contDiff.differentiable (by simp) x)

/-- The actual weighted measure pairing, using Mathlib's integral-against-test linear map. -/
def bellmanWeightedTestIntegral (μ : Measure ℝ) (g : ℝ → ℝ) : BellmanRealTest →ₗ[ℝ] ℝ :=
  (TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) μ g).toLinearMap

/-- For a locally integrable weight the concrete test pairing is its literal measure integral. -/
theorem bellmanWeightedTestIntegral_apply μ g
    (hg : LocallyIntegrable g μ) φ :
    bellmanWeightedTestIntegral μ g φ = ∫ x, φ x * g x ∂μ := TestFunction.integralAgainstBilinCLM_eq_integral (hg.locallyIntegrableOn Set.univ)

/-! # Continuity and positivity of actual absolutely continuous angular representatives -/

/-- Absolute continuity on every compact interval gives global continuity of the
representative. -/
theorem bellman_locallyAC_continuous {h : ℝ → ℝ}
    (hh : ∀ a b, a ≤ b → AbsolutelyContinuousOnInterval h a b) : Continuous h := by
  apply continuous_iff_continuousAt.mpr
  intro y
  have hle : y - 1 ≤ y + 1 := by linarith
  have hc := by
    simpa only [uIcc_of_le hle] using (hh (y - 1) (y + 1) hle).continuousOn
  exact hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- Almost everywhere ellipticity gives nonnegativity of the continuous angular density. -/
theorem bellmanAngularDensity_nonneg {f h : ℝ → ℝ}
    (hh : ∀ a b, a ≤ b → AbsolutelyContinuousOnInterval h a b)
    (hf : ∀ᵐ y ∂volume, 0 ≤ f y) (hfh : ∀ᵐ y ∂volume, f y ≤ h y) :
    ∀ y, 0 ≤ h y := by
  suffices hn : ∀ᵐ y ∂volume, 0 ≤ h y by
    have hs := ((isClosed_le continuous_const (bellman_locallyAC_continuous hh)).ae_eq_univ_iff_eq (μ := volume)).mp (by
      filter_upwards [hn] with y hy
      exact propext ⟨fun _ => trivial, fun _ => hy⟩)
    intro y
    have hy : y ∈ {y : ℝ | 0 ≤ h y} := by rw [hs]; trivial
    exact hy
  filter_upwards [hf, hfh] with y hy hfy
  exact hy.trans hfy

/-! # Lebesgue primitives of locally integrable angular fluxes -/

section
variable (g : ℝ → ℝ) (hg : LocallyIntegrable g volume)
include hg

/-- The oriented Lebesgue primitive of a locally integrable function is locally absolutely
continuous. -/
theorem bellman_lebesguePrimitive_locallyAC
    a b (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (fun x => ∫ z in 0..x, g z) a b := by
  let l := min 0 a
  let u := max 0 b
  have hlu := (min_le_left 0 a).trans (le_max_left 0 b)
  apply (((intervalIntegrable_iff').2 (hg.integrableOn_isCompact isCompact_uIcc)).absolutelyContinuousOnInterval_intervalIntegral
    (show 0 ∈ uIcc l u by
      rw [uIcc_of_le hlu]; exact ⟨min_le_left _ _, le_max_left _ _⟩)).mono
  rw [uIcc_of_le hab, uIcc_of_le hlu]
  exact Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)

/-- The oriented Lebesgue primitive is globally continuous. -/
theorem bellman_lebesguePrimitive_continuous : Continuous (fun x => ∫ z in 0..x, g z) :=
  bellman_locallyAC_continuous (bellman_lebesguePrimitive_locallyAC g hg)

/-- A locally integrable Lebesgue primitive has its original function as weak derivative. -/
theorem bellman_lebesguePrimitive_weak
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) :
    (∫ x, (∫ z in 0..x, g z) * deriv φ x) = -∫ x, g x * φ x := by
  by_cases hn : (tsupport φ).Nonempty
  · obtain ⟨r₀, _, hmin⟩ := hcφ.exists_isMinOn hn continuousOn_id
    obtain ⟨R₀, _, hmax⟩ := hcφ.exists_isMaxOn hn continuousOn_id
    let r := r₀ - 1
    let R := R₀ + 1
    have hs : tsupport φ ⊆ Ioo r R := by
      intro x hx
      have hl : r₀ ≤ x := hmin hx
      have hr : x ≤ R₀ := hmax hx
      constructor <;> linarith
    have hdr := tsupport_deriv_subset.trans hs
    have hφd := (contDiff_infty_iff_deriv.mp hφ).2
    have hlhs : (∫ x, (fun x => ∫ z in 0..x, g z) x * deriv φ x) =
        ∫ x in Icc r R, (fun x => ∫ z in 0..x, g z) x * deriv φ x := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport
        (fun hd => hx ⟨(hdr hd).1.le, (hdr hd).2.le⟩), mul_zero]
    have hrhs : (∫ x, g x * φ x ) = ∫ x in Icc r R, g x * φ x  := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport
        (fun hd => hx ⟨(hs hd).1.le, (hs hd).2.le⟩), mul_zero]
    have he : (∫ x in Icc r R, (fun x => ∫ z in 0..x, g z) x * deriv φ x) =
        ∫ x in Icc r R, (fun x => ∫ z in r..x, g z) x * deriv φ x := by
      have hfun : (fun x => (fun x => ∫ z in r..x, g z) x * deriv φ x) =
          (fun x => (fun x => ∫ z in 0..x, g z) x * deriv φ x -
            (fun x => ∫ z in 0..x, g z) r * deriv φ x) := by
        funext x
        have hp : (∫ z in 0..x, g z) - (∫ z in 0..r, g z) = ∫ z in r..x, g z := by
          have hi (a b : ℝ) : IntervalIntegrable g volume a b :=
            (intervalIntegrable_iff').2 (hg.integrableOn_isCompact isCompact_uIcc)
          have he := intervalIntegral.integral_add_adjacent_intervals (hi 0 r) (hi r x)
          linarith
        change _ =
          (fun x => ∫ z in r..x, g z) x at hp
        rw [← hp]
        ring
      have hle : r ≤ R := by
        grind
      have hdInt : (∫ x in Icc r R, deriv φ x) = 0 := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
          intervalIntegral.integral_deriv_of_contDiffOn_Icc
            (hφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffOn hle,
          image_eq_zero_of_notMem_tsupport
            (fun h => (lt_irrefl r) (hs h).1), image_eq_zero_of_notMem_tsupport
            (fun h => (lt_irrefl R) (hs h).2), sub_self]
      rw [hfun, integral_sub
        ((((bellman_lebesguePrimitive_continuous g hg).locallyIntegrable).integrableOn_isCompact
          isCompact_Icc).mul_continuousOn hφd.continuous.continuousOn isCompact_Icc) ((hφd.continuous.continuousOn.integrableOn_Icc).const_mul _), integral_const_mul, hdInt, mul_zero, sub_zero]
    rw [hlhs, hrhs, he]
    exact PDE.intervalPrimitive_scalar_weak_identity_Icc
      (hg.integrableOn_isCompact isCompact_Icc)
      (hφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))) hs
  · have hz : φ = 0 := by
      funext x
      exact image_eq_zero_of_notMem_tsupport (hn ⟨x, ·⟩)
    rw [hz, deriv_zero]
    simp only [Pi.zero_apply, mul_zero, integral_zero, neg_zero]

end

/-! # Radon–Nikodym comparison of locally integrable test pairings -/

section
variable (μ ν : Measure ℝ)

/-- A Radon measure has a locally integrable Radon–Nikodym density against any dominating
measure. -/
theorem bellman_rnDeriv_locallyIntegrable
    [IsFiniteMeasureOnCompacts μ] :
    LocallyIntegrable (fun x => (μ.rnDeriv ν x).toReal) ν := by
  rw [locallyIntegrable_iff]
  intro K hK
  exact Measure.integrableOn_toReal_rnDeriv hK.measure_lt_top.ne

/-- Equality on smooth tests gives equality of the two densities against a common dominator. -/
theorem bellman_test_pairing_rnDeriv_eq
    [IsFiniteMeasureOnCompacts μ] [SigmaFinite ν] (hμν : μ ≪ ν)
    f (hf : LocallyIntegrable f volume)
    (hvolν : volume ≪ ν)
    (ht : ∀ φ : BellmanRealTest, (∫ x, φ x ∂μ) = ∫ x, φ x * f x) :
    ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal = (volume.rnDeriv ν x).toReal * f x := by
  apply ae_eq_of_integral_contDiff_smul_eq
    (bellman_rnDeriv_locallyIntegrable μ ν)
    (by
      rw [locallyIntegrable_iff]
      intro K hK
      have ht := (integrable_toReal_rnDeriv_mul_iff hvolν).2
        ((integrable_indicator_iff hK.measurableSet).2 (hf.integrableOn_isCompact hK))
      rw [← integrable_indicator_iff hK.measurableSet]
      convert ht using 1
      funext x
      by_cases hx : x ∈ K <;> simp [hx])
  intro φ hφ hc
  have he := ht ⟨φ, hφ, hc, by simp⟩
  change (∫ x, φ x ∂μ) = _ at he
  simp [smul_eq_mul]
  calc
    (∫ x, φ x * (μ.rnDeriv ν x).toReal ∂ν) = ∫ x, φ x ∂μ := by
      rw [show (fun x => φ x * (μ.rnDeriv ν x).toReal) =
        (fun x => (μ.rnDeriv ν x).toReal * φ x) by funext x; ring]
      exact integral_toReal_rnDeriv_mul hμν
    _ = ∫ x, φ x * f x := he
    _ = ∫ x, φ x * ((volume.rnDeriv ν x).toReal * f x) ∂ν := by
      rw [show (fun x => φ x * ((volume.rnDeriv ν x).toReal * f x)) =
        (fun x => (volume.rnDeriv ν x).toReal * (φ x * f x)) by funext x; ring]
      exact (integral_toReal_rnDeriv_mul hvolν).symm

end

/-! # Density recovery from a first measure derivative -/

section
variable (F : Measure ℝ) [IsFiniteMeasureOnCompacts F] (g J : ℝ → ℝ) (hg : Continuous g)
  (hJ : LocallyIntegrable J volume)
include hg hJ

/-- The explicit primitive satisfies the corresponding first weak derivative identity. -/
theorem bellman_fluxMeasurePrimitive_weak a (φ : BellmanRealTest) :
    (∫ x, φ x * J x) - a * (∫ x, g x * φ x ∂F) =
      -(∫ x, deriv φ x *
        ((∫ z in 0..x, J z) - a * bellmanMeasurePrimitive F g 0 x)) := by
  have hd := (contDiff_infty_iff_deriv.mp φ.contDiff).2.continuous
  have hc := φ.hasCompactSupport.deriv
  have hi1 : Integrable (fun x => deriv φ x * (∫ z in 0..x, J z)) volume :=
    LocallyIntegrable.integrable_smul_left_of_hasCompactSupport
      (bellman_lebesguePrimitive_continuous J hJ).locallyIntegrable hd hc
  have hi2 : Integrable (fun x => deriv φ x * bellmanMeasurePrimitive F g 0 x) volume :=
    LocallyIntegrable.integrable_smul_left_of_hasCompactSupport
      (bellmanMeasurePrimitive_locallyIntegrable F g hg) hd hc
  rw [show (fun x => deriv φ x *
      ((∫ z in 0..x, J z) - a * bellmanMeasurePrimitive F g 0 x)) =
      (fun x => deriv φ x * (∫ z in 0..x, J z) -
        a * (deriv φ x * bellmanMeasurePrimitive F g 0 x)) by funext x; ring,
    integral_sub hi1 (hi2.const_mul a), integral_const_mul]
  have hs1 : (∫ x, deriv φ x * (∫ z in 0..x, J z)) = -∫ x, φ x * J x := by
    rw [show (fun x => deriv φ x * (∫ z in 0..x, J z)) =
      (fun x => (∫ z in 0..x, J z) * deriv φ x) by funext x; ring,
        bellman_lebesguePrimitive_weak J hJ φ φ.contDiff φ.hasCompactSupport]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun x => mul_comm _ _
  have hs2 : (∫ x, deriv φ x * bellmanMeasurePrimitive F g 0 x) =
      -∫ x, g x * φ x ∂F := by
    rw [show (fun x => deriv φ x * bellmanMeasurePrimitive F g 0 x) =
      (fun x => bellmanMeasurePrimitive F g 0 x * deriv φ x) by funext x; ring,
        (bellmanMeasurePrimitive_weak F g hg φ φ.contDiff φ.hasCompactSupport)]
  rw [hs1, hs2]
  ring

end

/-- A measure with flux minus weighted-measure derivative has an actual explicit density. -/
theorem bellman_measure_density_of_flux (F H : Measure ℝ)
    [IsFiniteMeasureOnCompacts F] [IsFiniteMeasureOnCompacts H]
    g J (hg : Continuous g) (hJ : LocallyIntegrable J volume) a
    (hw : ∀ φ : BellmanRealTest, (∫ x, deriv φ x ∂H) =
      a * (∫ x, g x * φ x ∂F) - (∫ x, φ x * J x)) :
    ∃ c, H = volume.withDensity (fun x => ENNReal.ofReal
      (c + (∫ z in 0..x, J z) - a * bellmanMeasurePrimitive F g 0 x)) ∧
      ∀ᵐ x ∂volume, 0 ≤ c + (∫ z in 0..x, J z) -
        a * bellmanMeasurePrimitive F g 0 x := by
  let p := fun x => (∫ z in 0..x, J z) - a * bellmanMeasurePrimitive F g 0 x
  have hp :
    LocallyIntegrable
    (fun x => (∫ z in 0..x, J z) - a * bellmanMeasurePrimitive F g 0 x) volume := by
    convert!
      (bellman_lebesguePrimitive_continuous J hJ).locallyIntegrable.sub
        ((bellmanMeasurePrimitive_locallyIntegrable F g hg).smul a) using 1
  have h1 : LocallyIntegrable (fun _ => (1 : ℝ)) H :=
    continuous_const.locallyIntegrable
  let L := bellmanWeightedTestIntegral H (fun _ => 1) - bellmanWeightedTestIntegral volume p
  have hzero : ∀ φ, L (bellmanTestDerivative φ) = 0 := by
    intro φ
    change bellmanWeightedTestIntegral H (fun _ => 1) (bellmanTestDerivative φ) -
      bellmanWeightedTestIntegral volume p (bellmanTestDerivative φ) = 0
    rw [bellmanWeightedTestIntegral_apply H _ h1,
      bellmanWeightedTestIntegral_apply volume p hp]
    change (∫ x, deriv φ x * 1 ∂H) - (∫ x, deriv φ x * p x) = 0
    simp [mul_one]
    rw [hw]
    have he := bellman_fluxMeasurePrimitive_weak F g J hg hJ a φ
    linarith
  obtain ⟨c, hc⟩ := bellman_test_derivative_kernel L hzero
  refine ⟨c, ?_⟩
  have hcp : LocallyIntegrable (c + p ·) volume :=
    continuous_const.locallyIntegrable.add hp
  have htest : ∀ φ : BellmanRealTest,
      (∫ x, φ x ∂H) = ∫ x, φ x * (c + p x) := by
    intro φ
    have he := hc φ
    change bellmanWeightedTestIntegral H (fun _ => 1) φ -
      bellmanWeightedTestIntegral volume p φ = _ at he
    rw [bellmanWeightedTestIntegral_apply H _ h1,
      bellmanWeightedTestIntegral_apply volume p hp] at he
    simp only [mul_one] at he
    have hi : Integrable (fun x => φ x * p x) volume := by
      convert! hp.integrable_smul_left_of_hasCompactSupport
        φ.contDiff.continuous φ.hasCompactSupport using 1
    rw [show (fun x => φ x * (c + p x)) =
      (fun x => c * φ x + φ x * p x) by funext x; ring,
      integral_add ((φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul c) hi, integral_const_mul]
    linarith
  have hmeasure : H = volume.withDensity (fun x => ENNReal.ofReal ((c + p ·) x)) := by
    let f := fun x => c + p x
    let ν := H + volume
    have hμν : H ≪ ν := (Measure.le_add_right le_rfl).absolutelyContinuous
    have hvolν : volume ≪ ν := (Measure.le_add_left le_rfl).absolutelyContinuous
    have hd : H.rnDeriv ν =ᵐ[ν]
        (fun x => volume.rnDeriv ν x * ENNReal.ofReal (f x)) := by
      filter_upwards [bellman_test_pairing_rnDeriv_eq H ν hμν f hcp hvolν htest, Measure.rnDeriv_lt_top H ν, Measure.rnDeriv_lt_top volume ν]
        with x hx hμ hvol
      rw [← ENNReal.ofReal_toReal hμ.ne, hx, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hvol.ne]
    calc
      H = ν.withDensity (H.rnDeriv ν) := (Measure.withDensity_rnDeriv_eq H ν hμν).symm
      _ = ν.withDensity (fun x => volume.rnDeriv ν x * ENNReal.ofReal (f x)) :=
        withDensity_congr_ae hd
      _ = (ν.withDensity (volume.rnDeriv ν)).withDensity
          (fun x => ENNReal.ofReal (f x)) :=
        withDensity_mul ν (Measure.measurable_rnDeriv volume ν) (measurable_const.add ((bellman_lebesguePrimitive_continuous J hJ).measurable.sub (measurable_const.mul (bellmanMeasurePrimitive_stronglyMeasurable F g hg.measurable 0).measurable))).ennreal_ofReal
      _ = volume.withDensity (fun x => ENNReal.ofReal (f x)) := by
        rw [Measure.withDensity_rnDeriv_eq volume ν hvolν]
  constructor
  · rw [hmeasure]
    congr 1
    funext x
    congr 1
    ring
  · filter_upwards [show ∀ᵐ x ∂volume, 0 ≤ (c + p ·) x from by
        let ν := H + volume
        have hvolν : volume ≪ ν := (Measure.le_add_left le_rfl).absolutelyContinuous
        filter_upwards [hvolν.ae_le (bellman_test_pairing_rnDeriv_eq H ν
          (Measure.le_add_right le_rfl).absolutelyContinuous (c + p ·) hcp hvolν htest), hvolν.ae_le (Measure.rnDeriv_lt_top volume ν), Measure.rnDeriv_pos hvolν] with x hx htest hxpos
        exact nonneg_of_mul_nonneg_right (by
          rw [← hx]
          exact ENNReal.toReal_nonneg) (ENNReal.toReal_pos hxpos.ne' htest.ne)] with x hx
    linarith

/-! # Interval integrations of the angular density and flux identities -/

/-- The oriented first angular moment from the source. -/
def bellmanAngularFirstMoment (f : ℝ → ℝ) (y : ℝ) : ℝ := ∫ z in 0..y, z * f z

/-- The oriented second angular moment from the source. -/
def bellmanAngularSecondMoment (f : ℝ → ℝ) (y : ℝ) : ℝ := ∫ z in 0..y, z ^ 2 * f z

/-- Local absolute continuity on ordered intervals also applies to oriented intervals. -/
theorem bellman_locallyAC_oriented {g : ℝ → ℝ}
    (hg : ∀ a b, a ≤ b → AbsolutelyContinuousOnInterval g a b) a b :
    AbsolutelyContinuousOnInterval g a b := by
  rcases le_total a b with h | h
  · exact hg a b h
  · exact (hg b a h).symm

/-- Locally integrable angular densities have integrable polynomial moments on every interval. -/
theorem bellmanAngularMoment_intervalIntegrable {f}
    (hf : LocallyIntegrable f volume) a b n :
    IntervalIntegrable (fun z => z ^ n * f z) volume a b := by
  apply (intervalIntegrable_iff').mpr
  exact (hf.integrableOn_isCompact isCompact_uIcc).continuousOn_mul
    (by fun_prop) isCompact_uIcc

/-! # Positive angular moment inequalities without pointwise density assumptions -/

/-- The second angular moment is nonnegative on positive oriented intervals. -/
theorem bellmanAngularSecondMoment_nonneg {f}
    (hf : ∀ᵐ z ∂volume, 0 ≤ f z) {y} (hy : 0 ≤ y) :
    0 ≤ bellmanAngularSecondMoment f y := by
  apply intervalIntegral.integral_nonneg_of_ae hy
  filter_upwards [hf] with z hz
  exact mul_nonneg (sq_nonneg z) hz

/-- On the positive half-line the second moment is bounded by y times the first moment. -/
theorem bellmanAngularSecondMoment_le {f}
    (hi : LocallyIntegrable f volume) (hf : ∀ᵐ z ∂volume, 0 ≤ f z)
    {y} (hy : 0 ≤ y) :
    bellmanAngularSecondMoment f y ≤ y * bellmanAngularFirstMoment f y := by
  rw [bellmanAngularSecondMoment, bellmanAngularFirstMoment,
    ← intervalIntegral.integral_const_mul]
  have hfirst := by
    simpa using bellmanAngularMoment_intervalIntegrable hi 0 y 1
  apply intervalIntegral.integral_mono_ae_restrict hy
    (bellmanAngularMoment_intervalIntegrable hi 0 y 2) (hfirst.const_mul y)
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [hf] with z hz
  intro hzy
  nlinarith [mul_nonneg (sub_nonneg.mpr hzy.2) (mul_nonneg hzy.1 hz)]

/-! # Comparing actual angular densities and converting their measure primitives -/

/-- Measure comparison implies almost everywhere comparison of real nonnegative densities. -/
theorem bellman_density_le_of_measure_le (f h : ℝ → ℝ)
    (hmf : Measurable f) (hnf : ∀ᵐ x ∂volume, 0 ≤ f x)
    (hnh : ∀ᵐ x ∂volume, 0 ≤ h x)
    (hm : volume.withDensity (fun x => ENNReal.ofReal (f x)) ≤
      volume.withDensity (fun x => ENNReal.ofReal (h x))) :
    ∀ᵐ x ∂volume, f x ≤ h x := by
  filter_upwards [by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hmf.ennreal_ofReal
    intro s hs _
    simpa only [← withDensity_apply _ hs] using hm s, hnf, hnh] with x hx hfx hhx
  simpa [ENNReal.toReal_ofReal hfx, ENNReal.toReal_ofReal hhx] using
    ENNReal.toReal_mono (by simp) hx

section
variable (F : Measure ℝ) [IsFiniteMeasureOnCompacts F] (hF : F ≪ volume)
include hF

/-- A weighted measure primitive becomes a literal moment of its Radon–Nikodym density. -/
theorem bellmanMeasurePrimitive_eq_rnMoment g y :
    bellmanMeasurePrimitive F g 0 y =
      ∫ z in 0..y, g z * (F.rnDeriv volume z).toReal := by
  dsimp [bellmanMeasurePrimitive]
  rcases le_total 0 y with hy | hy
  · rw [intervalIntegral.integral_of_le hy, intervalIntegral.integral_of_le hy]
    rw [show (fun z => g z * (F.rnDeriv volume z).toReal) =
      (fun z => (F.rnDeriv volume z).toReal * g z) by funext z; ring]
    exact (setIntegral_toReal_rnDeriv_mul hF measurableSet_Ioc).symm
  · rw [intervalIntegral.integral_of_ge hy, intervalIntegral.integral_of_ge hy]
    congr 1
    rw [show (fun z => g z * (F.rnDeriv volume z).toReal) =
      (fun z => (F.rnDeriv volume z).toReal * g z) by funext z; ring]
    exact (setIntegral_toReal_rnDeriv_mul hF measurableSet_Ioc).symm

end

/-! # Absolute continuity and derivatives of literal angular moments -/

/-- Multiplying a locally integrable density by a polynomial preserves local integrability. -/
theorem bellman_polynomial_locallyIntegrable (f : ℝ → ℝ)
    (hf : LocallyIntegrable f volume) n :
    LocallyIntegrable (fun x => x ^ n * f x) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  exact (hf.integrableOn_isCompact hK).continuousOn_mul (by fun_prop) hK

/-- A constant function is absolutely continuous on every interval. -/
theorem bellman_const_locallyAC (c a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun _ => c) a b :=
  ContDiffOn.absolutelyContinuousOnInterval
    contDiff_const.contDiffOn

/-- The flux written with its first moment has the asserted almost everywhere derivative. -/
theorem bellman_momentFlux_deriv f (hf : LocallyIntegrable f volume) j c :
    ∀ᵐ x ∂volume, deriv (fun y => j - c * (∫ z in 0..y, z * f z)) x = -c * x * f x := by
  filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral (by
    simpa using bellman_polynomial_locallyIntegrable f hf 1)] with x hx
  have hd := (hasDerivAt_const x j).sub ((hx 0).const_mul c)
  convert hd.deriv using 1; ring

/-! # Literal angular adjoint equation on the real line -/

/-- The source angular equation with the literal measure comparison bounds.
No density, regularity of a density, or moment bound is included in this predicate. -/
def IsBellmanAngularAdjointPair (lam Lam β : ℝ) (F H : Measure ℝ) : Prop :=
  IsFiniteMeasureOnCompacts F ∧ Measure.InnerRegular F ∧
    IsFiniteMeasureOnCompacts H ∧ Measure.InnerRegular H ∧ ENNReal.ofReal lam • F ≤ H ∧
    H ≤ ENNReal.ofReal Lam • F ∧
    ∀ (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ y, deriv (deriv φ) y ∂H) - (1 / 3 : ℝ) * (∫ y, y ^ 2 * deriv φ y ∂F) +
        ((β - 2) / 3) * (∫ y, y * φ y ∂F) = 0

/-! # Constructing the actual angular flux from the angular weak equation -/

/-- The angular equation gives a literal locally integrable flux with a weighted-measure
derivative. -/
theorem bellmanAngularFlux_weak R β F H
    (hang : IsBellmanAngularAdjointPair 1 R β F H) :
    ∃ j, ∀ φ : BellmanRealTest,
      (∫ x, deriv φ x ∂H) =
        (1 / 3) * (∫ x, x ^ 2 * φ x ∂F) -
          (∫ x, φ x * (j - ((β - 2) / 3) * bellmanMeasurePrimitive F id 0 x)) := by
  let : IsFiniteMeasureOnCompacts F := hang.1
  let : IsFiniteMeasureOnCompacts H := hang.2.2.1
  let A := bellmanMeasurePrimitive F id 0
  have hA :=
    bellmanMeasurePrimitive_locallyIntegrable F id continuous_id
  have h2F : LocallyIntegrable (· ^ 2) F :=
    (continuous_id.pow 2).locallyIntegrable
  let L :=
    (bellmanWeightedTestIntegral H (fun _ => 1)).comp bellmanTestDerivativeLinearMap -
      (1 / 3 : ℝ) • bellmanWeightedTestIntegral F (· ^ 2) -
      ((β - 2) / 3) • bellmanWeightedTestIntegral volume A
  have hL φ : L φ = (∫ x, deriv φ x ∂H) -
      (1 / 3) * (∫ x, φ x * x ^ 2 ∂F) -
      (β - 2) / 3 * (∫ x, φ x * A x) := by
    change bellmanWeightedTestIntegral H (fun _ => 1) (bellmanTestDerivative φ) -
      (1 / 3) * bellmanWeightedTestIntegral F (· ^ 2) φ -
      (β - 2) / 3 * bellmanWeightedTestIntegral volume A φ = _
    rw [bellmanWeightedTestIntegral_apply H _ continuous_const.locallyIntegrable,
      bellmanWeightedTestIntegral_apply F _ h2F,
      bellmanWeightedTestIntegral_apply volume A hA]
    simp only [bellmanTestDerivative, mul_one]
    rfl
  have hzero : ∀ φ : BellmanRealTest, L (bellmanTestDerivative φ) = 0 := by
    intro φ
    rw [hL]
    change (∫ x, deriv (deriv φ) x ∂H) -
      (1 / 3) * (∫ x, deriv φ x * x ^ 2 ∂F) -
      (β - 2) / 3 * (∫ x, deriv φ x * A x) = 0
    have he := hang.2.2.2.2.2.2 φ φ.contDiff φ.hasCompactSupport
    have hw := bellmanMeasurePrimitive_weak F id continuous_id φ
      φ.contDiff φ.hasCompactSupport
    have hswap : (∫ x, deriv φ x * A x) = -∫ x, x * φ x ∂F := by
      rw [show (fun x => deriv φ x * A x) = (fun x => A x * deriv φ x) by
        funext x; ring]
      exact hw
    have hswap2 : (∫ x, deriv φ x * x ^ 2 ∂F) = ∫ x, x ^ 2 * deriv φ x ∂F := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => mul_comm _ _
    rw [hswap, hswap2]
    linear_combination he
  obtain ⟨k, hk⟩ := bellman_test_derivative_kernel L hzero
  refine ⟨-k, ?_⟩
  intro φ
  have he := hk φ
  rw [hL] at he
  have hiA := by
    simpa using
      hA.integrable_smul_left_of_hasCompactSupport φ.contDiff.continuous φ.hasCompactSupport
  have hJI : (∫ x, φ x * (-k - (β - 2) / 3 * A x)) =
      -k * (∫ x, φ x) - (β - 2) / 3 * (∫ x, φ x * A x) := by
    rw [show (fun x => φ x * (-k - (β - 2) / 3 * A x)) =
        (fun x => -k * φ x - (β - 2) / 3 * (φ x * A x)) by funext x; ring,
      integral_sub ((φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul (-k)) (hiA.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hJI, show (fun x => x ^ 2 * φ x) = (fun x => φ x * x ^ 2) by funext x; ring]
  linarith

/-! # Actual absolutely continuous densities of the angular adjoint measures -/

/-- The angular weak equation and ellipticity produce densities and a locally AC flux. -/
theorem angular_has_densities R β (hR : 1 ≤ R) F H
    (hang : IsBellmanAngularAdjointPair 1 R β F H) :
    ∃ f h J,
      F = volume.withDensity (fun y => ENNReal.ofReal (f y)) ∧
      H = volume.withDensity (fun y => ENNReal.ofReal (h y)) ∧
      LocallyIntegrable f volume ∧ (∀ᵐ y ∂volume, 0 ≤ f y) ∧
      (∀ a b, a ≤ b → AbsolutelyContinuousOnInterval h a b) ∧
      (∀ a b, a ≤ b → AbsolutelyContinuousOnInterval J a b) ∧
      (∀ᵐ y ∂volume, f y ≤ h y ∧ h y ≤ R * f y) ∧
      (∀ᵐ y ∂volume, deriv h y = J y - y ^ 2 * f y / 3) ∧
      (∀ᵐ y ∂volume, deriv J y = -(β - 2) / 3 * y * f y) := by
  let : IsFiniteMeasureOnCompacts F := hang.1
  let : IsFiniteMeasureOnCompacts H := hang.2.2.1
  obtain ⟨j, hj⟩ := bellmanAngularFlux_weak R β F H hang
  let A := bellmanMeasurePrimitive F id 0
  let J := fun x => j - (β - 2) / 3 * A x
  have hA :=
    bellmanMeasurePrimitive_locallyIntegrable F id continuous_id
  have hJ : LocallyIntegrable J volume := by
    convert! continuous_const.locallyIntegrable.sub
      (hA.smul ((β - 2) / 3)) using 1
  obtain ⟨c, hH, hnH⟩ := bellman_measure_density_of_flux F H (· ^ 2) J
    (continuous_id.pow 2) hJ (1 / 3) hj
  let h := fun x => c + (∫ z in 0..x, J z) -
    (1 / 3) * bellmanMeasurePrimitive F (· ^ 2) 0 x
  have hFH := by simpa using hang.2.2.2.2.1
  have hFvol : F ≪ volume := hFH.absolutelyContinuous.trans (by
    rw [hH]; exact withDensity_absolutelyContinuous _ _)
  let f := fun x => (F.rnDeriv volume x).toReal
  have hfm := (Measure.measurable_rnDeriv F volume).ennreal_toReal
  have hf := bellman_rnDeriv_locallyIntegrable F volume
  have hfn : ∀ᵐ x ∂volume, 0 ≤ f x := ae_of_all _ fun _ => ENNReal.toReal_nonneg
  have hF := by
    calc
      F = volume.withDensity (F.rnDeriv volume) :=
        (Measure.withDensity_rnDeriv_eq F volume hFvol).symm
      _ = _ := by
        apply withDensity_congr_ae
        filter_upwards [Measure.rnDeriv_lt_top F volume] with x hx
        exact (ENNReal.ofReal_toReal hx.ne).symm
  have hJeq : J = fun y => j - (β - 2) / 3 * (∫ z in 0..y, z * f z) := by
    funext y
    dsimp [J, A]
    rw [bellmanMeasurePrimitive_eq_rnMoment F hFvol]
    rfl
  have hheq : h = fun y => c + (∫ z in 0..y, J z) -
      (1 / 3) * (∫ z in 0..y, z ^ 2 * f z) := by
    funext y
    dsimp [h]
    rw [bellmanMeasurePrimitive_eq_rnMoment F hFvol]
  have hhac : ∀ a b, a ≤ b → AbsolutelyContinuousOnInterval h a b := by
    intro a b hab
    rw [hheq]
    convert! ((bellman_const_locallyAC c a b).add
      (bellman_lebesguePrimitive_locallyAC J hJ a b hab)).sub
      ((bellman_lebesguePrimitive_locallyAC _ (bellman_polynomial_locallyIntegrable f hf 2) a b hab).const_mul (1 / 3)) using 1
  have hhn := hnH
  refine ⟨f, h, J, hF, hH, hf, hfn, hhac, by
    intro a b hab
    rw [hJeq]
    have hi := by
      simpa using bellman_polynomial_locallyIntegrable f hf 1
    convert! (bellman_const_locallyAC j a b).sub
      ((bellman_lebesguePrimitive_locallyAC _ hi a b hab).const_mul ((β - 2) / 3)) using 1, ?_, ?_, ?_⟩
  · filter_upwards [bellman_density_le_of_measure_le f h hfm hfn hhn (by rw [← hF, ← hH]; exact hFH), by
      apply bellman_density_le_of_measure_le h (R * f ·)
        (bellman_locallyAC_continuous hhac).measurable hhn (by
        filter_upwards [hfn] with x hx
        bound)
      have he : volume.withDensity (fun x => ENNReal.ofReal (R * f x)) =
          ENNReal.ofReal R • F := by
        rw [show (fun x => ENNReal.ofReal (R * f x)) =
          ENNReal.ofReal R • (fun x => ENNReal.ofReal (f x)) by
            funext x; exact ENNReal.ofReal_mul (by linarith),
          withDensity_smul _ hfm.ennreal_ofReal, ← hF]
      rw [← hH, he]
      exact hang.2.2.2.2.2.1] with x hx hy
    exact ⟨hx, hy⟩
  · rw [hheq]
    filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hJ,
      _root_.LocallyIntegrable.ae_hasDerivAt_integral (bellman_polynomial_locallyIntegrable f hf 2)] with x hx hix
    have hd := ((hasDerivAt_const x c).add (hx 0)).sub ((hix 0).const_mul (1 / 3))
    convert hd.deriv using 1; ring
  · rw [hJeq]
    filter_upwards [bellman_momentFlux_deriv f hf j ((β - 2) / 3)] with x hx
    rw [hx]
    ring

end HypoellipticAleksandrov.KineticAleksandrov
