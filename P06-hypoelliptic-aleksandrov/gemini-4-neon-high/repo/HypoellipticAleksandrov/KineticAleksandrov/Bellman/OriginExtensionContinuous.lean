module

public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.MeasureDerivativePrimitive
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.HomogeneousTestLift
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.AxisAnnihilationJets
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov

variable {alpha : ℝ} {phi : (ℝ × ℝ) → ℝ}

section
open MeasureTheory Set
/-- The primitive is bounded by the integral of |g| on any collar containing zero and x. -/
theorem bellmanMeasurePrimitive_norm_bound (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ]
    (g : ℝ → ℝ) (hg : Continuous g) (a b x : ℝ) (hx : x ∈ Icc a b) :
    ‖bellmanMeasurePrimitive μ g 0 x‖ ≤
      ∫ z in Icc (min 0 a) (max 0 b), ‖g z‖ ∂μ := by
  have hs : uIoc (0 : ℝ) x ⊆ Icc (min 0 a) (max 0 b) := by
    intro z hz
    rcases le_total (0 : ℝ) x with h | h
    · rw [uIoc_of_le h] at hz
      exact ⟨(min_le_left 0 a).trans hz.1.le,
        hz.2.trans (hx.2.trans (le_max_right 0 b))⟩
    · rw [uIoc_of_ge h] at hz
      exact ⟨(min_le_right 0 a).trans (hx.1.trans hz.1.le),
        hz.2.trans (le_max_left 0 b)⟩
  have hi : IntegrableOn (fun z => ‖g z‖) (Icc (min 0 a) (max 0 b)) μ :=
    hg.norm.continuousOn.integrableOn_Icc
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    (setIntegral_mono_set hi (ae_of_all _ fun z => norm_nonneg (g z))
      (ae_of_all _ fun z hz => hs hz))

/-- A weighted measure primitive is Lebesgue integrable on every compact real interval. -/
theorem bellmanMeasurePrimitive_integrableOn_Icc (μ : Measure ℝ)
    [IsFiniteMeasureOnCompacts μ] (g : ℝ → ℝ) (hg : Continuous g) (a b : ℝ) :
    IntegrableOn (bellmanMeasurePrimitive μ g 0) (Icc a b) volume := by
  have hm := bellmanMeasurePrimitive_stronglyMeasurable μ g hg.measurable 0
  let C := ∫ z in Icc (min 0 a) (max 0 b), ‖g z‖ ∂μ
  apply (integrable_const C).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact bellmanMeasurePrimitive_norm_bound μ g hg a b x hx

/-- The actual weighted measure primitive is locally Lebesgue integrable. -/
theorem bellmanMeasurePrimitive_locallyIntegrable (μ : Measure ℝ)
    [IsFiniteMeasureOnCompacts μ] (g : ℝ → ℝ) (hg : Continuous g) :
    LocallyIntegrable (bellmanMeasurePrimitive μ g 0) volume := by
  intro x
  refine ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
  exact bellmanMeasurePrimitive_integrableOn_Icc μ g hg (x - 1) (x + 1)

/-- A smooth compactly supported real test of integral zero has a smooth compact primitive. -/
theorem bellman_exists_test_primitive (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hm : (∫ x, φ x) = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ deriv ψ = φ := by
  by_cases hn : (tsupport φ).Nonempty
  · obtain ⟨a₀, _, hmin⟩ := hc.exists_isMinOn hn continuousOn_id
    obtain ⟨b₀, _, hmax⟩ := hc.exists_isMaxOn hn continuousOn_id
    let a := a₀ - 1
    let b := b₀ + 1
    let ψ : ℝ → ℝ := fun t => ∫ x in a..t, φ x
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
      dsimp [a] at hr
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
    have hsupp : Function.support ψ ⊆ Icc a b := by
      intro t ht
      rcases lt_or_ge t a with hta | hta
      · exact False.elim (ht (hleft t hta))
      · have htb : t ≤ b := by
          by_contra hn
          exact ht (hright t (lt_of_not_ge hn))
        exact ⟨hta, htb⟩
    have hts := closure_minimal hsupp isClosed_Icc
    have hderiv : deriv ψ = φ := by
      funext t
      exact hφ.continuous.deriv_integral _ a t
    refine ⟨ψ, ?_, isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hts, hderiv⟩
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨?_, ?_⟩
    · intro t
      exact (hφ.continuous.integral_hasStrictDerivAt a t).hasDerivAt.differentiableAt
    · rw [hderiv]
      exact hφ
  · have hz : φ = 0 := by
      funext t
      exact image_eq_zero_of_notMem_tsupport (fun ht => hn ⟨t, ht⟩)
    refine ⟨0, contDiff_zero_fun, HasCompactSupport.zero, ?_⟩
    rw [hz]
    exact deriv_zero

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
    (hzero : ∀ ψ : BellmanRealTest, L (bellmanTestDerivative ψ) = 0) :
    ∃ c : ℝ, ∀ φ : BellmanRealTest, L φ = c * (∫ x, φ x) := by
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
  let θ : BellmanRealTest := φ - a • ρ
  have hiφ : Integrable (fun x => φ x) volume :=
    φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hiρ : Integrable (fun x => ρ x) volume :=
    ρ.contDiff.continuous.integrable_of_hasCompactSupport ρ.hasCompactSupport
  have hmean : (∫ x, θ x) = 0 := by
    change (∫ x, φ x - a * ρ x) = 0
    rw [integral_sub hiφ (hiρ.const_mul a), integral_const_mul, hρ]
    change a - a * 1 = 0
    ring
  obtain ⟨ψ, hψ, hcψ, hdψ⟩ :=
    bellman_exists_test_primitive θ θ.contDiff θ.hasCompactSupport hmean
  let Ψ : BellmanRealTest := ⟨ψ, hψ, hcψ, subset_univ _⟩
  have he : bellmanTestDerivative Ψ = θ := by
    apply DFunLike.ext
    intro x
    exact congrFun hdψ x
  have hz := hzero Ψ
  rw [he] at hz
  change L (φ - a • ρ) = 0 at hz
  rw [map_sub, map_smul] at hz
  change L φ - a * L ρ = 0 at hz
  change L φ = L ρ * a
  linarith
end

section
open MeasureTheory
/-- The ordinary derivative is a linear map on the native real compact test space. -/
def bellmanTestDerivativeLinearMap : BellmanRealTest →ₗ[ℝ] BellmanRealTest where
  toFun := bellmanTestDerivative
  map_add' φ ψ := by
    apply DFunLike.ext
    intro x
    exact deriv_add (φ.contDiff.differentiable (by simp) x)
      (ψ.contDiff.differentiable (by simp) x)
  map_smul' c φ := by
    apply DFunLike.ext
    intro x
    exact deriv_const_mul c (φ.contDiff.differentiable (by simp) x)

/-- The actual weighted measure pairing, using Mathlib's integral-against-test linear map. -/
def bellmanWeightedTestIntegral (μ : Measure ℝ) (g : ℝ → ℝ) : BellmanRealTest →ₗ[ℝ] ℝ :=
  (TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) μ g).toLinearMap

/-- For a locally integrable weight the concrete test pairing is its literal measure integral. -/
theorem bellmanWeightedTestIntegral_apply (μ : Measure ℝ) (g : ℝ → ℝ)
    (hg : LocallyIntegrable g μ) (φ : BellmanRealTest) :
    bellmanWeightedTestIntegral μ g φ = ∫ x, φ x * g x ∂μ := by
  exact TestFunction.integralAgainstBilinCLM_eq_integral (hg.locallyIntegrableOn Set.univ)
end

section
open MeasureTheory Set
/-- A Radon measure has a locally integrable Radon–Nikodym density against any dominating
measure. -/
theorem bellman_rnDeriv_locallyIntegrable (μ ν : Measure ℝ)
    [IsFiniteMeasureOnCompacts μ] :
    LocallyIntegrable (fun x => (μ.rnDeriv ν x).toReal) ν := by
  rw [locallyIntegrable_iff]
  intro K hK
  exact Measure.integrableOn_toReal_rnDeriv hK.measure_lt_top.ne

/-- Multiplying a locally integrable function by the density transfers local integrability. -/
theorem bellman_rnDeriv_mul_locallyIntegrable (μ ν : Measure ℝ)
    [SigmaFinite μ] [SigmaFinite ν] (hμν : μ ≪ ν) (f : ℝ → ℝ)
    (hf : LocallyIntegrable f μ) :
    LocallyIntegrable (fun x => (μ.rnDeriv ν x).toReal * f x) ν := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hi :=
    (integrable_indicator_iff hK.measurableSet).2 (hf.integrableOn_isCompact hK)
  have ht := (integrable_toReal_rnDeriv_mul_iff hμν).2 hi
  rw [← integrable_indicator_iff hK.measurableSet]
  convert ht using 1
  funext x
  by_cases hx : x ∈ K <;> simp [hx]

/-- Equality on smooth tests gives equality of the two densities against a common dominator. -/
theorem bellman_test_pairing_rnDeriv_eq (μ ν : Measure ℝ)
    [IsFiniteMeasureOnCompacts μ] [SigmaFinite ν] (hμν : μ ≪ ν)
    (f : ℝ → ℝ) (hf : LocallyIntegrable f volume)
    (hvolν : volume ≪ ν)
    (ht : ∀ φ : BellmanRealTest, (∫ x, φ x ∂μ) = ∫ x, φ x * f x) :
    ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal = (volume.rnDeriv ν x).toReal * f x := by
  apply ae_eq_of_integral_contDiff_smul_eq
    (bellman_rnDeriv_locallyIntegrable μ ν)
    (bellman_rnDeriv_mul_locallyIntegrable volume ν hvolν f hf)
  intro φ hφ hc
  let ψ : BellmanRealTest := ⟨φ, hφ, hc, by simp⟩
  have he := ht ψ
  change (∫ x, φ x ∂μ) = ∫ x, φ x * f x at he
  simp only [smul_eq_mul]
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

/-- A positive Radon measure represented on smooth tests has the asserted Lebesgue density. -/
theorem bellman_measure_eq_withDensity_of_test_pairing (μ : Measure ℝ)
    [IsFiniteMeasureOnCompacts μ] (f : ℝ → ℝ) (hm : Measurable f)
    (hf : LocallyIntegrable f volume)
    (ht : ∀ φ : BellmanRealTest, (∫ x, φ x ∂μ) = ∫ x, φ x * f x) :
    μ = volume.withDensity (fun x => ENNReal.ofReal (f x)) := by
  let ν := μ + volume
  have hμν : μ ≪ ν := (Measure.le_add_right le_rfl).absolutelyContinuous
  have hvolν : volume ≪ ν := (Measure.le_add_left le_rfl).absolutelyContinuous
  have he := bellman_test_pairing_rnDeriv_eq μ ν hμν f hf hvolν ht
  have hd : μ.rnDeriv ν =ᵐ[ν]
      (fun x => volume.rnDeriv ν x * ENNReal.ofReal (f x)) := by
    filter_upwards [he, Measure.rnDeriv_lt_top μ ν, Measure.rnDeriv_lt_top volume ν]
      with x hx hμ hvol
    rw [← ENNReal.ofReal_toReal hμ.ne, hx, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hvol.ne]
  calc
    μ = ν.withDensity (μ.rnDeriv ν) := (Measure.withDensity_rnDeriv_eq μ ν hμν).symm
    _ = ν.withDensity (fun x => volume.rnDeriv ν x * ENNReal.ofReal (f x)) :=
      withDensity_congr_ae hd
    _ = (ν.withDensity (volume.rnDeriv ν)).withDensity
        (fun x => ENNReal.ofReal (f x)) :=
      withDensity_mul ν (Measure.measurable_rnDeriv volume ν) (hm.ennreal_ofReal)
    _ = volume.withDensity (fun x => ENNReal.ofReal (f x)) := by
      rw [Measure.withDensity_rnDeriv_eq volume ν hvolν]

/-- A density representing a positive measure on smooth tests is nonnegative almost
everywhere. -/
theorem bellman_nonneg_of_test_pairing (μ : Measure ℝ)
    [IsFiniteMeasureOnCompacts μ] (f : ℝ → ℝ) (hf : LocallyIntegrable f volume)
    (ht : ∀ φ : BellmanRealTest, (∫ x, φ x ∂μ) = ∫ x, φ x * f x) :
    ∀ᵐ x ∂volume, 0 ≤ f x := by
  let ν := μ + volume
  have hμν : μ ≪ ν := (Measure.le_add_right le_rfl).absolutelyContinuous
  have hvolν : volume ≪ ν := (Measure.le_add_left le_rfl).absolutelyContinuous
  have he := hvolν.ae_le (bellman_test_pairing_rnDeriv_eq μ ν hμν f hf hvolν ht)
  have htop := hvolν.ae_le (Measure.rnDeriv_lt_top volume ν)
  filter_upwards [he, htop, Measure.rnDeriv_pos hvolν] with x hx ht hxpos
  have hv := ENNReal.toReal_pos hxpos.ne' ht.ne
  have hp : 0 ≤ (volume.rnDeriv ν x).toReal * f x := by
    rw [← hx]
    exact ENNReal.toReal_nonneg
  exact nonneg_of_mul_nonneg_right hp hv

/-- Triangular Fubini for a real measure and real Lebesgue measure, retaining atoms of μ. -/
theorem bellman_measure_triangle_swap (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ]
    (r R : ℝ) (g ψ : ℝ → ℝ) (hg : Continuous g) (hψ : Continuous ψ) :
    (∫ x in Icc r R, ∫ z in Ioc r x, g z * ψ x ∂μ) =
      ∫ z in Ioc r R, (∫ x in Icc z R, g z * ψ x) ∂μ := by
  let ν := μ.restrict (Ioc r R)
  let νvol := volume.restrict (Icc r R)
  let T : Set (ℝ × ℝ) := {w | w.1 ≤ w.2}
  have hT : MeasurableSet T := (isClosed_le continuous_fst continuous_snd).measurableSet
  have hgi : Integrable g ν := hg.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hψi : Integrable ψ νvol := hψ.continuousOn.integrableOn_Icc
  have hp := hgi.mul_prod hψi
  have ht := hp.indicator hT
  have hleft : (∫ x, ∫ z, T.indicator (fun w : ℝ × ℝ => g w.1 * ψ w.2) (z, x)
      ∂ν ∂νvol) = ∫ x in Icc r R, ∫ z in Ioc r x, g z * ψ x ∂μ := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    change (∫ z, T.indicator (fun w : ℝ × ℝ => g w.1 * ψ w.2) (z, x) ∂ν) =
      ∫ z in Ioc r x, g z * ψ x ∂μ
    have he : (fun z => T.indicator (fun w : ℝ × ℝ => g w.1 * ψ w.2) (z, x)) =
        (Iic x).indicator (fun z => g z * ψ x) := by
      funext z
      rfl
    rw [he, integral_indicator measurableSet_Iic]
    rw [Measure.restrict_restrict measurableSet_Iic]
    have hs : Iic x ∩ Ioc r R = Ioc r x := by
      ext z
      change (z ≤ x ∧ r < z ∧ z ≤ R) ↔ r < z ∧ z ≤ x
      constructor
      · exact fun h => ⟨h.2.1, h.1⟩
      · exact fun h => ⟨h.2, h.1, h.2.trans hx.2⟩
    rw [hs]
  have hright : (∫ z, ∫ x, T.indicator (fun w : ℝ × ℝ => g w.1 * ψ w.2) (z, x)
      ∂νvol ∂ν) = ∫ z in Ioc r R, (∫ x in Icc z R, g z * ψ x) ∂μ := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro z hz
    change (∫ x, T.indicator (fun w : ℝ × ℝ => g w.1 * ψ w.2) (z, x) ∂νvol) =
      ∫ x in Icc z R, g z * ψ x
    have he : (fun x => T.indicator (fun w : ℝ × ℝ => g w.1 * ψ w.2) (z, x)) =
        (Ici z).indicator (fun x => g z * ψ x) := by
      funext x
      rfl
    rw [he, integral_indicator measurableSet_Ici]
    rw [Measure.restrict_restrict measurableSet_Ici]
    have hs : Ici z ∩ Icc r R = Icc z R := by
      ext x
      change (z ≤ x ∧ r ≤ x ∧ x ≤ R) ↔ z ≤ x ∧ x ≤ R
      constructor
      · exact fun h => ⟨h.1, h.2.2⟩
      · exact fun h => ⟨h.1, hz.1.le.trans h.1, h.2⟩
    rw [hs]
  calc
    _ = ∫ x, ∫ z, T.indicator (fun w : ℝ × ℝ => g w.1 * ψ w.2) (z, x) ∂ν ∂νvol :=
      hleft.symm
    _ = ∫ z, ∫ x, T.indicator (fun w : ℝ × ℝ => g w.1 * ψ w.2) (z, x) ∂νvol ∂ν :=
      integral_integral_swap ht.swap
    _ = _ := hright

/-- A weighted measure primitive satisfies the weak derivative identity on a test collar. -/
theorem bellmanMeasurePrimitive_weak_Icc (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ]
    (g : ℝ → ℝ) (hg : Continuous g) (r R : ℝ) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : tsupport φ ⊆ Ioo r R) :
    (∫ x in Icc r R, bellmanMeasurePrimitive μ g r x * deriv φ x) =
      -∫ z in Ioc r R, g z * φ z ∂μ := by
  have hφd := (contDiff_infty_iff_deriv.mp hφ).2
  have hR := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl R) (hs h).2)
  have he : (∫ x in Icc r R, bellmanMeasurePrimitive μ g r x * deriv φ x) =
      ∫ x in Icc r R, ∫ z in Ioc r x, g z * deriv φ x ∂μ := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    change bellmanMeasurePrimitive μ g r x * deriv φ x =
      ∫ z in Ioc r x, g z * deriv φ x ∂μ
    rw [bellmanMeasurePrimitive, intervalIntegral.integral_of_le hx.1, integral_mul_const]
  rw [he, bellman_measure_triangle_swap μ r R g (deriv φ) hg hφd.continuous]
  have ht : (∫ z in Ioc r R, (∫ x in Icc z R, g z * deriv φ x) ∂μ) =
      ∫ z in Ioc r R, -(g z * φ z) ∂μ := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro z hz
    change (∫ x in Icc z R, g z * deriv φ x) = -(g z * φ z)
    rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hz.2,
      intervalIntegral.integral_deriv_of_contDiffOn_Icc
        (hφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffOn hz.2,
      hR]
    ring
  rw [ht, integral_neg]

/-- The primitive based at zero has exactly the weighted measure as its distributional
derivative. -/
theorem bellmanMeasurePrimitive_weak (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ]
    (g : ℝ → ℝ) (hg : Continuous g) (φ : ℝ → ℝ)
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
      dsimp [r, R]
      constructor <;> linarith
    have hdr : tsupport (deriv φ) ⊆ Ioo r R := tsupport_deriv_subset.trans hs
    have hφd := (contDiff_infty_iff_deriv.mp hφ).2
    have hr0 := image_eq_zero_of_notMem_tsupport
      (fun h => (lt_irrefl r) (hs h).1)
    have hR0 := image_eq_zero_of_notMem_tsupport
      (fun h => (lt_irrefl R) (hs h).2)
    have hlhs : (∫ x, bellmanMeasurePrimitive μ g 0 x * deriv φ x) =
        ∫ x in Icc r R, bellmanMeasurePrimitive μ g 0 x * deriv φ x := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (f := deriv φ)
        (fun hd => hx ⟨(hdr hd).1.le, (hdr hd).2.le⟩), mul_zero]
    have hrhs : (∫ x, g x * φ x ∂μ) = ∫ x in Ioc r R, g x * φ x ∂μ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (f := φ)
        (fun hd => hx ⟨(hs hd).1, (hs hd).2.le⟩), mul_zero]
    have he : (∫ x in Icc r R, bellmanMeasurePrimitive μ g 0 x * deriv φ x) =
        ∫ x in Icc r R, bellmanMeasurePrimitive μ g r x * deriv φ x := by
      have hi : IntegrableOn (fun x => bellmanMeasurePrimitive μ g 0 x * deriv φ x)
          (Icc r R) volume :=
        ((bellmanMeasurePrimitive_locallyIntegrable μ g hg).integrableOn_isCompact
          isCompact_Icc).mul_continuousOn hφd.continuous.continuousOn isCompact_Icc
      have hc : IntegrableOn (fun x => bellmanMeasurePrimitive μ g 0 r * deriv φ x)
          (Icc r R) volume :=
        (hφd.continuous.continuousOn.integrableOn_Icc).const_mul _
      have hfun : (fun x => bellmanMeasurePrimitive μ g r x * deriv φ x) =
          (fun x => bellmanMeasurePrimitive μ g 0 x * deriv φ x -
            bellmanMeasurePrimitive μ g 0 r * deriv φ x) := by
        funext x
        have hp := bellmanMeasurePrimitive_sub μ g hg 0 r x
        change bellmanMeasurePrimitive μ g 0 x - bellmanMeasurePrimitive μ g 0 r =
          bellmanMeasurePrimitive μ g r x at hp
        rw [← hp]
        ring
      have hle : r ≤ R := by
        obtain ⟨x, hx⟩ := hn
        exact (hs hx).1.le.trans (hs hx).2.le
      have hdInt : (∫ x in Icc r R, deriv φ x) = 0 := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
          intervalIntegral.integral_deriv_of_contDiffOn_Icc
            (hφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffOn hle,
          hr0, hR0, sub_self]
      rw [hfun, integral_sub hi hc, integral_const_mul, hdInt, mul_zero, sub_zero]
    rw [hlhs, hrhs, he]
    exact bellmanMeasurePrimitive_weak_Icc μ g hg r R φ hφ hs
  · have hz : φ = 0 := by
      funext x
      exact image_eq_zero_of_notMem_tsupport (fun hx => hn ⟨x, hx⟩)
    rw [hz, deriv_zero]
    simp only [Pi.zero_apply, mul_zero, integral_zero, neg_zero]
end

section
open Set Filter
open scoped Topology
/-- Homogeneity is an equality on a neighborhood of every punctured point. -/
theorem IsBellmanHomogeneous.eventually_scaling
    (h : IsBellmanHomogeneous alpha phi) {r : ℝ} (hr : 0 < r)
    {q : ℝ × ℝ} (hq : q ∈ bellmanPuncturedSet) :
    (fun z => phi (bellmanPlaneDilation r z)) =ᶠ[𝓝 q] fun z => r ^ alpha * phi z := by
  filter_upwards [bellmanPuncturedSet_isOpen.mem_nhds hq] with z hz
  exact h.2 r hr z hz

/-- The first position jet has homogeneous degree alpha minus three. -/
theorem IsBellmanHomogeneous.dx_scaling
    (h : IsBellmanHomogeneous alpha phi) {r : ℝ} (hr : 0 < r)
    {q : ℝ × ℝ} (hq : q ∈ bellmanPuncturedSet) :
    bellmanDx phi (bellmanPlaneDilation r q) = r ^ (alpha - 3) * bellmanDx phi q := by
  have hd := (h.1.contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds
    (bellmanPlaneDilation_ne_zero r hr q hq))).differentiableAt (by norm_num)
  have hh := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0))
    (h.eventually_scaling hr hq).fderiv_eq
  change bellmanDx (fun z => phi (bellmanPlaneDilation r z)) q =
    (fderiv ℝ ((r ^ alpha) • phi) q) (1, 0) at hh
  rw [bellmanDx_comp_dilation r phi q hd] at hh
  rw [fderiv_const_smul_field] at hh
  apply mul_left_cancel₀ (pow_ne_zero 3 hr.ne')
  calc
    r ^ 3 * bellmanDx phi (bellmanPlaneDilation r q) =
        r ^ alpha * bellmanDx phi q := hh
    _ = r ^ 3 * (r ^ (alpha - 3) * bellmanDx phi q) := by
      rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hr]
      congr 2
      ring

/-- The first velocity jet has homogeneous degree alpha minus one. -/
theorem IsBellmanHomogeneous.dv_scaling
    (h : IsBellmanHomogeneous alpha phi) {r : ℝ} (hr : 0 < r)
    {q : ℝ × ℝ} (hq : q ∈ bellmanPuncturedSet) :
    bellmanDv phi (bellmanPlaneDilation r q) = r ^ (alpha - 1) * bellmanDv phi q := by
  have hd := (h.1.contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds
    (bellmanPlaneDilation_ne_zero r hr q hq))).differentiableAt (by norm_num)
  have hh := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1))
    (h.eventually_scaling hr hq).fderiv_eq
  change bellmanDv (fun z => phi (bellmanPlaneDilation r z)) q =
    (fderiv ℝ ((r ^ alpha) • phi) q) (0, 1) at hh
  rw [bellmanDv_comp_dilation r phi q hd] at hh
  rw [fderiv_const_smul_field] at hh
  apply mul_left_cancel₀ hr.ne'
  calc
    r * bellmanDv phi (bellmanPlaneDilation r q) = r ^ alpha * bellmanDv phi q := hh
    _ = r * (r ^ (alpha - 1) * bellmanDv phi q) := by
      have he : r * r ^ (alpha - 1) = r ^ alpha := by
        calc
          r * r ^ (alpha - 1) = r ^ (1 : ℝ) * r ^ (alpha - 1) := by
            rw [Real.rpow_one]
          _ = r ^ (1 + (alpha - 1)) := (Real.rpow_add hr _ _).symm
          _ = r ^ alpha := by congr 1; ring
      rw [← mul_assoc, he]

/-- The second velocity jet has homogeneous degree alpha minus two. -/
theorem IsBellmanHomogeneous.dvv_scaling
    (h : IsBellmanHomogeneous alpha phi) {r : ℝ} (hr : 0 < r)
    {q : ℝ × ℝ} (hq : q ∈ bellmanPuncturedSet) :
    bellmanDvv phi (bellmanPlaneDilation r q) = r ^ (alpha - 2) * bellmanDvv phi q := by
  have he : bellmanDv (fun z => phi (bellmanPlaneDilation r z)) =ᶠ[𝓝 q]
      (r ^ alpha) • bellmanDv phi := by
    filter_upwards [bellmanPuncturedSet_isOpen.mem_nhds hq] with z hz
    have hh := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1))
      (h.eventually_scaling hr hz).fderiv_eq
    change bellmanDv (fun z => phi (bellmanPlaneDilation r z)) z =
      (fderiv ℝ ((r ^ alpha) • phi) z) (0, 1) at hh
    rw [fderiv_const_smul_field] at hh
    exact hh
  have hh := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) he.fderiv_eq
  change bellmanDvv (fun z => phi (bellmanPlaneDilation r z)) q = _ at hh
  rw [bellmanDvv_comp_dilation r hr phi h.1 q hq, fderiv_const_smul_field] at hh
  apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne')
  calc
    r ^ 2 * bellmanDvv phi (bellmanPlaneDilation r q) =
        r ^ alpha * bellmanDvv phi q := hh
    _ = r ^ 2 * (r ^ (alpha - 2) * bellmanDvv phi q) := by
      rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hr]
      congr 2
      ring
end

section
open Set
/-- Normalize a punctured point on the literal kinetic unit sphere. -/
def bellmanUnitPoint (q : ℝ × ℝ) : ℝ × ℝ :=
  bellmanPlaneDilation (bellmanGauge q)⁻¹ q

/-- The normalization has gauge one. -/
theorem bellmanUnitPoint_gauge {q : ℝ × ℝ} (hq : q ≠ (0, 0)) :
    bellmanGauge (bellmanUnitPoint q) = 1 := by
  rw [bellmanUnitPoint, bellmanGauge_dilation _ (inv_pos.mpr (bellmanGauge_pos q hq))]
  exact inv_mul_cancel₀ (bellmanGauge_pos q hq).ne'

/-- Positive radial dilation recovers the original point. -/
theorem bellmanUnitPoint_recover {q : ℝ × ℝ} (hq : q ≠ (0, 0)) :
    bellmanPlaneDilation (bellmanGauge q) (bellmanUnitPoint q) = q := by
  rw [bellmanUnitPoint, bellmanPlaneDilation_comp,
    mul_inv_cancel₀ (bellmanGauge_pos q hq).ne']
  simp only [bellmanPlaneDilation, one_pow, one_mul, Prod.mk.eta]

/-- Every continuous homogeneous scalar function is bounded by its literal gauge degree. -/
theorem bellman_homogeneous_gauge_bound (beta : ℝ) (f : (ℝ × ℝ) → ℝ)
    (hc : ContinuousOn f bellmanPuncturedSet)
    (hs : ∀ r : ℝ, 0 < r → ∀ q ∈ bellmanPuncturedSet,
      f (bellmanPlaneDilation r q) = r ^ beta * f q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ bellmanPuncturedSet, |f q| ≤ C * bellmanGauge q ^ beta := by
  have hsU : {q : ℝ × ℝ | bellmanGauge q = 1} ⊆ bellmanPuncturedSet :=
    fun q hq => BellmanSphere.ne_zero ⟨q, hq⟩
  obtain ⟨C, hC⟩ := bellmanSphere_isCompact.bddAbove_image (hc.mono hsU).abs
  refine ⟨max C 0, le_max_right _ _, fun q hq => ?_⟩
  have hz := bellmanUnitPoint_gauge hq
  have hn := hsU hz
  have hb :=
    (hC (mem_image_of_mem _ hz)).trans (le_max_left C 0)
  have he := hs (bellmanGauge q) (bellmanGauge_pos q hq) _ hn
  rw [bellmanUnitPoint_recover hq] at he
  rw [he, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (bellmanGauge_pos q hq) beta)]
  exact (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg (bellmanGauge_nonneg q) beta)).trans_eq
    (mul_comm _ _)

/-- The actual Bellman function and all three jets have their exact source gauge bounds. -/
theorem IsBellmanHomogeneous.origin_jet_bounds
    (h : IsBellmanHomogeneous alpha phi) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ bellmanPuncturedSet,
      |phi q| ≤ C * bellmanGauge q ^ alpha) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ bellmanPuncturedSet,
      |bellmanDx phi q| ≤ C * bellmanGauge q ^ (alpha - 3)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ bellmanPuncturedSet,
      |bellmanDv phi q| ≤ C * bellmanGauge q ^ (alpha - 1)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ bellmanPuncturedSet,
      |bellmanDvv phi q| ≤ C * bellmanGauge q ^ (alpha - 2)) := by
  refine ⟨bellman_homogeneous_gauge_bound alpha phi h.1.continuousOn h.2, ?_, ?_, ?_⟩
  · exact bellman_homogeneous_gauge_bound (alpha - 3) (bellmanDx phi) h.dx_continuousOn
      (fun _ hr _ hq => h.dx_scaling hr hq)
  · exact bellman_homogeneous_gauge_bound (alpha - 1) (bellmanDv phi)
      (h.directional_contDiffOn (0, 1)).continuousOn (fun _ hr _ hq => h.dv_scaling hr hq)
  · exact bellman_homogeneous_gauge_bound (alpha - 2) (bellmanDvv phi) h.dvv_continuousOn
      (fun _ hr _ hq => h.dvv_scaling hr hq)
end

section
open Set Filter
open scoped Topology
/-- Extend the punctured homogeneous function by its forced value zero at the origin. -/
def bellmanOriginExtension (phi : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ) : ℝ :=
  if q = (0, 0) then 0 else phi q

/-- The extension has zero origin value. -/
theorem bellmanOriginExtension_zero (phi : (ℝ × ℝ) → ℝ) :
    bellmanOriginExtension phi (0, 0) = 0 := ite_eq_left rfl

/-- The extension retains the given punctured function. -/
theorem bellmanOriginExtension_eqOn (phi : (ℝ × ℝ) → ℝ) :
    EqOn (bellmanOriginExtension phi) phi bellmanPuncturedSet :=
  fun _ hq => ite_eq_right hq

/-- Positive homogeneous degree forces continuity of the extension at the origin. -/
theorem IsBellmanHomogeneous.origin_extension_continuous (h : IsBellmanHomogeneous alpha phi) (ha : 0 < alpha) :
    Continuous (bellmanOriginExtension phi) := by
  obtain ⟨C, hC, hCb⟩ := h.origin_jet_bounds.1
  have hbound (q : ℝ × ℝ) :
      |bellmanOriginExtension phi q| ≤ C * bellmanGauge q ^ alpha := by
    by_cases hq : q = (0, 0)
    · rw [hq, bellmanOriginExtension_zero, abs_zero]
      exact mul_nonneg hC (Real.rpow_nonneg (bellmanGauge_nonneg _) _)
    · rw [bellmanOriginExtension, ite_eq_right hq]
      exact hCb q hq
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases hq : q = (0, 0)
  · subst q
    rw [ContinuousAt, bellmanOriginExtension_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hb : Tendsto (fun q => C * bellmanGauge q ^ alpha) (𝓝 (0, 0)) (𝓝 0) := by
      have hc : Continuous (fun q : ℝ × ℝ => C * bellmanGauge q ^ alpha) :=
        continuous_const.mul ((Real.continuous_rpow_const ha.le).comp bellmanGauge_continuous)
      have hh := hc.continuousAt.tendsto (x := (0, 0))
      simpa only [bellmanGauge, bellmanGaugePower, zero_pow (by decide : (2 : ℕ) ≠ 0),
        zero_pow (by decide : (6 : ℕ) ≠ 0), zero_add,
        Real.zero_rpow (by norm_num : (1 / 6 : ℝ) ≠ 0), Real.zero_rpow ha.ne',
        mul_zero] using hh
    apply squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) hb
    rw [Real.norm_eq_abs]
    exact hbound q
  · have he : bellmanOriginExtension phi =ᶠ[𝓝 q] phi := by
      filter_upwards [bellmanPuncturedSet_isOpen.mem_nhds hq] with z hz
      exact bellmanOriginExtension_eqOn phi hz
    exact (h.1.contDiffAt (bellmanPuncturedSet_isOpen.mem_nhds hq)).continuousAt.congr he.symm
end

end HypoellipticAleksandrov.KineticAleksandrov
