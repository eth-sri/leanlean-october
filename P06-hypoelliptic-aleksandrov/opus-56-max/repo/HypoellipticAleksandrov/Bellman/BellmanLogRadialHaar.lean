module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.BellmanMeasureTriangleSwap
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import HypoellipticAleksandrov.Bellman.BellmanDerivativeMajorant
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology Interval NNReal

namespace KineticAleksandrovChallenge

/-- The primitive of a locally integrable density has that density as weak derivative. -/
theorem primitive_weak (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] {g : ℝ → ℝ}
    (hg : LocallyIntegrable g μ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ x, (∫ z in 0..x, g z ∂μ) * deriv φ x) = -∫ x, g x * φ x ∂μ := by
  obtain ⟨R, hR0, hR⟩ := hc.isBounded.exists_pos_norm_lt
  have hd := hφ.continuous_deriv le_rfl
  have hout {x} (hx : x ∉ Icc (-R) R) : x ∉ tsupport φ := fun h =>
    hx (abs_le.1 (hR x h).le)
  have h0 {x} (hx : x ∉ Icc (-R) R) : φ x = 0 := image_eq_zero_of_notMem_tsupport (hout hx)
  have h1 {x} (hx : x ∉ Icc (-R) R) : deriv φ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hout hx (tsupport_deriv_subset h)
  let s (x z : ℝ) : ℝ := (Ioc 0 x).indicator 1 z - (Ioc x 0).indicator 1 z
  have hs1 x z : ‖s x z‖ ≤ 1 := by
    simp only [s, indicator, Pi.one_apply]
    split_ifs <;> simp
  have hsm : Measurable (Function.uncurry s) :=
    (Measurable.ite (measurableSet_lt measurable_const measurable_snd |>.inter
      (measurableSet_le measurable_snd measurable_fst)) measurable_const measurable_const).sub
      (Measurable.ite (measurableSet_lt measurable_fst measurable_snd |>.inter
        (measurableSet_le measurable_snd measurable_const)) measurable_const measurable_const)
  have hgi : Integrable ((Icc (-R) R).indicator g) μ :=
    (integrable_indicator_iff measurableSet_Icc).2 (hg.integrableOn_isCompact isCompact_Icc)
  have hint : Integrable (fun p : ℝ × ℝ => deriv φ p.1 * (Icc (-R) R).indicator g p.2 * s p.1 p.2)
      (volume.prod μ) :=
    ((hd.integrable_of_hasCompactSupport hc.deriv).mul_prod hgi).mul_bdd (c := 1)
      hsm.aestronglyMeasurable (ae_of_all _ fun p => hs1 _ _)
  have hF x : (∫ z in 0..x, g z ∂μ) * deriv φ x =
      ∫ z, deriv φ x * (Icc (-R) R).indicator g z * s x z ∂μ := by
    by_cases hx : x ∈ Icc (-R) R
    · have e : (fun z => deriv φ x * (Icc (-R) R).indicator g z * s x z) = fun z =>
          deriv φ x * ((Ioc 0 x).indicator g z - (Ioc x 0).indicator g z) := by
        funext z
        simp only [s, indicator, Pi.one_apply, mem_Icc, mem_Ioc] at hx ⊢
        split_ifs <;> first | ring1 | grind
      have hi a b : IntegrableOn g (Ioc a b) μ :=
        (hg.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
      rw [e, integral_const_mul, integral_sub ((hi _ _).integrable_indicator measurableSet_Ioc)
        ((hi _ _).integrable_indicator measurableSet_Ioc), integral_indicator measurableSet_Ioc,
        integral_indicator measurableSet_Ioc, intervalIntegral, mul_comm]
    · simp [h1 hx]
  have hG z : (∫ x, deriv φ x * (Icc (-R) R).indicator g z * s x z) = -(g z * φ z) := by
    by_cases hz : z ∈ Icc (-R) R
    · by_cases hz0 : 0 < z
      · have e : (fun x => deriv φ x * (Icc (-R) R).indicator g z * s x z) =
            fun x => g z * (Ici z).indicator (deriv φ) x := by
          funext x
          simp only [s, indicator, Pi.one_apply, mem_Icc, mem_Ioc, mem_Ici] at hz ⊢
          split_ifs <;> first | ring1 | grind
        rw [e, integral_const_mul, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
          hc.integral_Ioi_deriv_eq hφ, mul_neg]
      · have e : (fun x => deriv φ x * (Icc (-R) R).indicator g z * s x z) =
            fun x => -g z * (Iio z).indicator (deriv φ) x := by
          funext x
          simp only [s, indicator, Pi.one_apply, mem_Icc, mem_Ioc, mem_Iio] at hz ⊢
          split_ifs <;> first | ring1 | grind
        rw [e, integral_const_mul, integral_indicator measurableSet_Iio, ← integral_Iic_eq_integral_Iio,
          hc.integral_Iic_deriv_eq hφ, neg_mul]
    · simp [h0 hz, indicator, hz]
  simp_rw [hF]
  rw [integral_integral_swap hint, ← integral_neg]
  exact integral_congr_ae (ae_of_all _ hG)

/-- Triangular Fubini on a closed real interval. -/
theorem setIntegral_setIntegral_Icc_swap
    {r R : ℝ} {g ψ : ℝ → ℝ}
    (hg : IntegrableOn g (Icc r R) volume)
    (hψ : ContinuousOn ψ (Icc r R)) :
    ∫ x in Icc r R, (∫ y in Icc r x, g y * ψ x) =
      ∫ y in Icc r R, (∫ x in Icc y R, g y * ψ x) := by
  let I := Icc r R
  let μ := volume.restrict I
  let T : Set (ℝ × ℝ) := {z | z.1 ≤ z.2}
  have hgμ : Integrable g μ := by
    assumption
  have hψμ : Integrable ψ μ := by
    simpa only using! hψ.integrableOn_Icc
  have hleft :
      (∫ x, ∫ y, T.indicator (fun z => g z.1 * ψ z.2) (y, x) ∂μ ∂μ) =
        ∫ x in Icc r R, (∫ y in Icc r x, g y * ψ x) := by
    rw [show (∫ x, ∫ y, T.indicator (fun z : ℝ × ℝ => g z.1 * ψ z.2) (y, x) ∂μ ∂μ) =
        ∫ x in I, ∫ y, T.indicator (fun z : ℝ × ℝ => g z.1 * ψ z.2) (y, x) ∂μ ∂volume by
          rfl]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    change (∫ y, T.indicator (fun z => g z.1 * ψ z.2) (y, x) ∂μ) = _
    have hsection :
        (fun y => T.indicator (fun z => g z.1 * ψ z.2) (y, x)) =
          (Iic x).indicator (fun y => g y * ψ x) := by
      rfl
    rw [hsection, integral_indicator measurableSet_Iic]
    rw [Measure.restrict_restrict measurableSet_Iic]
    have hIx : Iic x ∩ I = Icc r x := by
      grind
    grind
  have hright :
      (∫ y, ∫ x, T.indicator (fun z => g z.1 * ψ z.2) (y, x) ∂μ ∂μ) =
        ∫ y in Icc r R, (∫ x in Icc y R, g y * ψ x) := by
    rw [show (∫ y, ∫ x, T.indicator (fun z : ℝ × ℝ => g z.1 * ψ z.2) (y, x) ∂μ ∂μ) =
        ∫ y in I, ∫ x, T.indicator (fun z : ℝ × ℝ => g z.1 * ψ z.2) (y, x) ∂μ ∂volume by
          rfl]
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    change (∫ x, T.indicator (fun z => g z.1 * ψ z.2) (y, x) ∂μ) = _
    have hsection :
        (fun x => T.indicator (fun z => g z.1 * ψ z.2) (y, x)) =
          (Ici y).indicator (fun x => g y * ψ x) := by
      rfl
    rw [hsection, integral_indicator measurableSet_Ici]
    rw [Measure.restrict_restrict measurableSet_Ici]
    have hIy : Ici y ∩ I = Icc y R := by
      grind
    grind
  calc
    ∫ x in Icc r R, (∫ y in Icc r x, g y * ψ x) =
        ∫ x, ∫ y, T.indicator (fun z => g z.1 * ψ z.2) (y, x) ∂μ ∂μ :=
      hleft.symm
    _ = _ :=
      integral_integral_swap ((hgμ.mul_prod hψμ).indicator (isClosed_le continuous_fst continuous_snd).measurableSet).swap
    _ = _ := hright

/-- A measure with flux minus weighted-measure derivative has an actual explicit density. -/
theorem bellman_measure_density_of_flux (F H : Measure ℝ)
    [IsFiniteMeasureOnCompacts F] [IsFiniteMeasureOnCompacts H]
    (g J : ℝ → ℝ) (hg : Continuous g) (hJ : LocallyIntegrable J volume) (a : ℝ)
    (hw : ∀ φ : BellmanRealTest, (∫ x, deriv φ x ∂H) =
      a * (∫ x, g x * φ x ∂F) - (∫ x, φ x * J x)) :
    ∃ c , H = volume.withDensity (fun x => ENNReal.ofReal
      (c + (∫ z in 0..x, J z) - a * bellmanMeasurePrimitive F g 0 x)) ∧
      ∀ᵐ x ∂volume, 0 ≤ c + (∫ z in 0..x, J z) -
        a * bellmanMeasurePrimitive F g 0 x := by
  let p := fun x => (∫ z in 0..x, J z) - a * bellmanMeasurePrimitive F g 0 x
  have hp :=
    bellman_fluxMeasurePrimitive_locallyIntegrable F g J hg hJ a
  have h1 : LocallyIntegrable (fun _ : ℝ => (1 : ℝ)) H :=
    continuous_const.locallyIntegrable
  let L := bellmanWeightedTestIntegral H (fun _ => 1) - bellmanWeightedTestIntegral volume p
  have hzero : ∀ φ , L (bellmanTestDerivative φ) = 0 := by
    intro φ
    change bellmanWeightedTestIntegral H (fun _ => 1) (bellmanTestDerivative φ) -
      bellmanWeightedTestIntegral volume p (bellmanTestDerivative φ) = 0
    rw [bellmanWeightedTestIntegral_apply H _ h1,
      bellmanWeightedTestIntegral_apply volume p hp]
    change (∫ x, deriv φ x * 1 ∂H) - (∫ x, deriv φ x * p x) = 0
    simp
    rw [hw φ]
    -- The explicit primitive satisfies the corresponding first weak derivative identity.
    have bellman_fluxMeasurePrimitive_weak : (∫ x, φ x * J x) - a * (∫ x, g x * φ x ∂F) =
          -(∫ x, deriv φ x *
            ((∫ z in 0..x, J z) - a * bellmanMeasurePrimitive F g 0 x)) := by
      have hd := (contDiff_infty_iff_deriv.mp φ.contDiff).2.continuous
      have hc := φ.hasCompactSupport.deriv
      have hi1 : Integrable (fun x => deriv φ x * (∫ z in 0..x, J z)) volume := LocallyIntegrable.integrable_smul_left_of_hasCompactSupport
          (bellman_lebesguePrimitive_continuous J hJ).locallyIntegrable hd hc
      have hi2 : Integrable (fun x => deriv φ x * bellmanMeasurePrimitive F g 0 x) volume := LocallyIntegrable.integrable_smul_left_of_hasCompactSupport
          (bellmanMeasurePrimitive_locallyIntegrable F g hg) hd hc
      rw [show (fun x => deriv φ x *
          ((∫ z in 0..x, J z) - a * bellmanMeasurePrimitive F g 0 x)) =
          (fun x => deriv φ x * (∫ z in 0..x, J z) -
            a * (deriv φ x * bellmanMeasurePrimitive F g 0 x)) by grind,
        integral_sub hi1 (hi2.const_mul a), integral_const_mul]
      have hs1 : (∫ x, deriv φ x * (∫ z in 0..x, J z)) = -∫ x, φ x * J x := by
        rw [show (fun x => deriv φ x * (∫ z in 0..x, J z)) =
          (fun x => (∫ z in 0..x, J z) * deriv φ x) by grind, primitive_weak volume hJ (φ.contDiff.of_le (by simp)) φ.hasCompactSupport]
        grind
      have hs2 : (∫ x, deriv φ x * bellmanMeasurePrimitive F g 0 x) =
          -∫ x, g x * φ x ∂F := by
        rw [show (fun x => deriv φ x * bellmanMeasurePrimitive F g 0 x) =
          (fun x => bellmanMeasurePrimitive F g 0 x * deriv φ x) by grind, primitive_weak F hg.locallyIntegrable (φ.contDiff.of_le (by simp)) φ.hasCompactSupport]
      grind
    have he := bellman_fluxMeasurePrimitive_weak
    linarith
  obtain ⟨c, hc⟩ := bellman_test_derivative_kernel L hzero
  refine ⟨c, ?_⟩
  have hcp : LocallyIntegrable (fun x => c + p x) volume :=
    continuous_const.locallyIntegrable.add hp
  have htest : ∀ φ : BellmanRealTest,
      (∫ x, φ x ∂H) = ∫ x, φ x * (c + p x) := by
    intro φ
    have he := hc φ
    change bellmanWeightedTestIntegral H (fun _ => 1) φ -
      bellmanWeightedTestIntegral volume p φ = c * (∫ x, φ x) at he
    rw [bellmanWeightedTestIntegral_apply H _ h1,
      bellmanWeightedTestIntegral_apply volume p hp] at he
    simp at he
    have hi : Integrable (fun x => φ x * p x) volume := by
      convert! hp.integrable_smul_left_of_hasCompactSupport
        φ.contDiff.continuous φ.hasCompactSupport using 1
    rw [show (fun x => φ x * (c + p x)) =
      (fun x => c * φ x + φ x * p x) by grind,
      integral_add ((φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul c) hi, integral_const_mul]
    linarith
  have hmeasure := bellman_measure_eq_withDensity_of_test_pairing H (fun x => c + p x)
    (measurable_const.add ((bellman_lebesguePrimitive_continuous J hJ).measurable.sub
      (measurable_const.mul
        (bellmanMeasurePrimitive_stronglyMeasurable F g hg.measurable 0).measurable))) hcp htest
  constructor
  · grind
  · have hn := bellman_nonneg_of_test_pairing H (fun x => c + p x) hcp htest
    grind

/-- Measure comparison implies almost everywhere comparison of real nonnegative densities. -/
theorem bellman_density_le_of_measure_le (f h : ℝ → ℝ)
    (hmf : Measurable f) (hnf : ∀ᵐ x ∂volume, 0 ≤ f x)
    (hnh : ∀ᵐ x ∂volume, 0 ≤ h x)
    (hm : volume.withDensity (fun x => ENNReal.ofReal (f x)) ≤
      volume.withDensity (fun x => ENNReal.ofReal (h x))) :
    ∀ᵐ x ∂volume, f x ≤ h x := by
  have he : (fun x => ENNReal.ofReal (f x)) ≤ᵐ[volume]
      (fun x => ENNReal.ofReal (h x)) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hmf.ennreal_ofReal
    intro s hs _
    simpa [← withDensity_apply _ hs] using hm s
  filter_upwards [he, hnf, hnh] with x hx hfx hhx
  simp_all

/-- A weighted measure primitive becomes a literal moment of its Radon–Nikodym density. -/
theorem bellmanMeasurePrimitive_eq_rnMoment (F : Measure ℝ) [IsFiniteMeasureOnCompacts F]
    (hF : F ≪ volume) (g : ℝ → ℝ) (y : ℝ) :
    bellmanMeasurePrimitive F g 0 y =
      ∫ z in 0..y, g z * (F.rnDeriv volume z).toReal := by
  dsimp [bellmanMeasurePrimitive]
  rcases le_total 0 y with hy | hy
  · rw [intervalIntegral.integral_of_le hy, intervalIntegral.integral_of_le hy]
    rw [show (fun z => g z * (F.rnDeriv volume z).toReal) =
      (fun z => (F.rnDeriv volume z).toReal * g z) by grind]
    exact (setIntegral_toReal_rnDeriv_mul hF measurableSet_Ioc).symm
  · rw [intervalIntegral.integral_of_ge hy, intervalIntegral.integral_of_ge hy]
    congr 1
    rw [show (fun z => g z * (F.rnDeriv volume z).toReal) =
      (fun z => (F.rnDeriv volume z).toReal * g z) by grind]
    exact (setIntegral_toReal_rnDeriv_mul hF measurableSet_Ioc).symm

/-- A constant function is absolutely continuous on every interval. -/
theorem bellman_const_locallyAC (c a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun _ => c) a b :=
  ContDiffOn.absolutelyContinuousOnInterval
    contDiff_const.contDiffOn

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

/-- The angular weak equation and ellipticity produce densities and a locally AC flux. -/
theorem angular_has_densities (R β : ℝ) (hR : 1 ≤ R) (F H : Measure ℝ)
    (hang : IsBellmanAngularAdjointPair 1 R β F H) :
    ∃ f h J ,
      F = volume.withDensity (fun y => ENNReal.ofReal (f y)) ∧
      H = volume.withDensity (fun y => ENNReal.ofReal (h y)) ∧
      LocallyIntegrable f volume ∧ (∀ᵐ y ∂volume, 0 ≤ f y) ∧
      (∀ a b , a ≤ b → AbsolutelyContinuousOnInterval h a b) ∧
      (∀ a b , a ≤ b → AbsolutelyContinuousOnInterval J a b) ∧
      (∀ᵐ y ∂volume, f y ≤ h y ∧ h y ≤ R * f y) ∧
      (∀ᵐ y ∂volume, deriv h y = J y - y ^ 2 * f y / 3) ∧
      (∀ᵐ y ∂volume, deriv J y = -(β - 2) / 3 * y * f y) := by
  let := hang.1
  let := hang.2.2.1
  -- The angular equation gives a literal locally integrable flux with a weighted-measure
  -- derivative.
  obtain ⟨j, hj⟩ : ∃ j , ∀ φ : BellmanRealTest,
        (∫ x, deriv φ x ∂H) =
          (1 / 3) * (∫ x, x ^ 2 * φ x ∂F) -
            (∫ x, φ x * (j - ((β - 2) / 3) * bellmanMeasurePrimitive F id 0 x)) := by
    let := hang.1
    let := hang.2.2.1
    let A := bellmanMeasurePrimitive F id 0
    have hA :=
      bellmanMeasurePrimitive_locallyIntegrable F id continuous_id
    have h2F : LocallyIntegrable (fun x : ℝ => x ^ 2) F :=
      (continuous_id.pow 2).locallyIntegrable
    let L :=
      (bellmanWeightedTestIntegral H (fun _ => 1)).comp bellmanTestDerivativeLinearMap -
        (1 / 3 : ℝ) • bellmanWeightedTestIntegral F (fun x => x ^ 2) -
        ((β - 2) / 3) • bellmanWeightedTestIntegral volume A
    have hL (φ : BellmanRealTest) : L φ = (∫ x, deriv φ x ∂H) -
        (1 / 3) * (∫ x, φ x * x ^ 2 ∂F) -
        ((β - 2) / 3) * (∫ x, φ x * A x) := by
      change bellmanWeightedTestIntegral H (fun _ => 1) (bellmanTestDerivative φ) -
        (1 / 3) * bellmanWeightedTestIntegral F (fun x => x ^ 2) φ -
        ((β - 2) / 3) * bellmanWeightedTestIntegral volume A φ = _
      rw [bellmanWeightedTestIntegral_apply H _ continuous_const.locallyIntegrable,
        bellmanWeightedTestIntegral_apply F _ h2F,
        bellmanWeightedTestIntegral_apply volume A hA]
      simp
      rfl
    have hzero : ∀ φ , L (bellmanTestDerivative φ) = 0 := by
      intro φ
      rw [hL]
      change (∫ x, deriv (deriv φ) x ∂H) -
        (1 / 3) * (∫ x, deriv φ x * x ^ 2 ∂F) -
        ((β - 2) / 3) * (∫ x, deriv φ x * A x) = 0
      have he := hang.2.2.2.2.2.2 φ φ.contDiff φ.hasCompactSupport
      have hw := primitive_weak F continuous_id.locallyIntegrable (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
      grind
    obtain ⟨k, hk⟩ := bellman_test_derivative_kernel L hzero
    refine ⟨-k, ?_⟩
    intro φ
    have he := hk φ
    rw [hL] at he
    have hiA : Integrable (fun x => φ x * A x) volume := by
      simpa using
        hA.integrable_smul_left_of_hasCompactSupport φ.contDiff.continuous φ.hasCompactSupport
    have hJI : (∫ x, φ x * (-k - ((β - 2) / 3) * A x)) =
        -k * (∫ x, φ x) - ((β - 2) / 3) * (∫ x, φ x * A x) := by
      rw [show (fun x => φ x * (-k - ((β - 2) / 3) * A x)) =
          (fun x => -k * φ x - ((β - 2) / 3) * (φ x * A x)) by funext x; ring,
        integral_sub ((φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul (-k)) (hiA.const_mul _),
        integral_const_mul, integral_const_mul]
    grind
  let A := bellmanMeasurePrimitive F id 0
  let J := fun x => j - ((β - 2) / 3) * A x
  have hJ : LocallyIntegrable J volume := by
    convert! continuous_const.locallyIntegrable.sub
      ((bellmanMeasurePrimitive_locallyIntegrable F id continuous_id).smul ((β - 2) / 3)) using 1
  obtain ⟨c, hH, hnH⟩ := bellman_measure_density_of_flux F H (fun x => x ^ 2) J
    (continuous_id.pow 2) hJ (1 / 3) hj
  let h := fun x => c + (∫ z in 0..x, J z) -
    (1 / 3) * bellmanMeasurePrimitive F (fun z => z ^ 2) 0 x
  have hFH : F ≤ H := by simpa using hang.2.2.2.2.1
  have hFvol : F ≪ volume := hFH.absolutelyContinuous.trans (by
    rw [hH]; exact withDensity_absolutelyContinuous _ _)
  let f := fun x => (F.rnDeriv volume x).toReal
  have hfm := (Measure.measurable_rnDeriv F volume).ennreal_toReal
  have hf := bellman_rnDeriv_locallyIntegrable F volume
  have hfn : ∀ᵐ x ∂volume, 0 ≤ f x := ae_of_all _ fun _ => ENNReal.toReal_nonneg
  -- The Radon–Nikodym representative is an actual density of an absolutely continuous Radon
  -- measure.
  have hF :=
    by
      calc
        F = volume.withDensity (F.rnDeriv volume) :=
          (Measure.withDensity_rnDeriv_eq F volume hFvol).symm
        _ = _ := by
          apply withDensity_congr_ae
          filter_upwards [Measure.rnDeriv_lt_top F volume] with x hx
          exact (ENNReal.ofReal_toReal hx.ne).symm
  have hJeq : J = fun y => j - ((β - 2) / 3) * (∫ z in 0..y, z * f z) := by
    funext y
    dsimp [J, A]
    rw [bellmanMeasurePrimitive_eq_rnMoment F hFvol]
    rfl
  have hheq : h = fun y => c + (∫ z in 0..y, J z) -
      (1 / 3) * (∫ z in 0..y, z ^ 2 * f z) := by
    funext y
    dsimp [h]
    rw [bellmanMeasurePrimitive_eq_rnMoment F hFvol]
  have hhac : ∀ a b , a ≤ b → AbsolutelyContinuousOnInterval h a b := by
    intro a b hab
    rw [hheq]
    -- Literal moments of a locally integrable angular density are locally absolutely continuous.
    convert! ((bellman_const_locallyAC c a b).add
      (bellman_lebesguePrimitive_locallyAC J hJ a b hab)).sub
      ((bellman_lebesguePrimitive_locallyAC _ (bellman_polynomial_locallyIntegrable f hf 2) a b hab).const_mul (1 / 3)) using 1
  have hJac : ∀ a b , a ≤ b → AbsolutelyContinuousOnInterval J a b := by
    intro a b hab
    rw [hJeq]
    have hi : LocallyIntegrable (fun x => x * f x) volume := by
      simpa using bellman_polynomial_locallyIntegrable f hf 1
    convert! (bellman_const_locallyAC j a b).sub
      ((bellman_lebesguePrimitive_locallyAC _ hi a b hab).const_mul ((β - 2) / 3)) using 1
  have hhn := hnH
  have hRf : ∀ᵐ x ∂volume, 0 ≤ R * f x := by
    filter_upwards [hfn] with x hx
    positivity
  have hHR : ∀ᵐ x ∂volume, h x ≤ R * f x := by
    apply bellman_density_le_of_measure_le h (fun x => R * f x) (bellman_locallyAC_continuous hhac).measurable hhn hRf
    have he : volume.withDensity (fun x => ENNReal.ofReal (R * f x)) =
        ENNReal.ofReal R • F := by
      rw [show (fun x => ENNReal.ofReal (R * f x)) =
        ENNReal.ofReal R • (fun x => ENNReal.ofReal (f x)) by
          funext x; exact ENNReal.ofReal_mul (by linarith),
        withDensity_smul _ hfm.ennreal_ofReal, ← hF]
    rw [← hH, he]
    exact hang.2.2.2.2.2.1
  refine ⟨f, h, J, hF, hH, hf, hfn, hhac, hJac, ?_, ?_, ?_⟩
  · filter_upwards [(bellman_density_le_of_measure_le f h hfm hfn hhn (by grind)), hHR] with x hx hy
    grind
  · rw [hheq]
    -- The density written with the second moment has the asserted almost everywhere derivative.
    filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hJ,
      _root_.LocallyIntegrable.ae_hasDerivAt_integral (bellman_polynomial_locallyIntegrable f hf 2)] with x hx hix
    convert (((hasDerivAt_const x c).add (hx 0)).sub ((hix 0).const_mul (1 / 3))).deriv using 1; ring
  · rw [hJeq]
    -- The flux written with its first moment has the asserted almost everywhere derivative.
    have bellman_momentFlux_deriv : ∀ᵐ x ∂volume, deriv (fun y => j - ((β - 2) / 3) * (∫ z in 0..y, z * f z)) x = -((β - 2) / 3) * x * f x := by
      have hi : LocallyIntegrable (fun x => x * f x) volume := by
        simpa using bellman_polynomial_locallyIntegrable f hf 1
      filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hi] with x hx
      convert ((hasDerivAt_const x j).sub ((hx 0).const_mul ((β - 2) / 3))).deriv using 1; ring
    filter_upwards [bellman_momentFlux_deriv] with x hx
    linarith

/-- The literal angular point map is continuous. -/
theorem continuous_bellmanAngularPoint : Continuous bellmanAngularPoint := by
  unfold bellmanAngularPoint
  fun_prop

/-- The source rectangle combines both velocity signs while avoiding zero velocity. -/
def bellmanAngularTailRectangle : Set BellmanPuncturedPlane :=
  {q | 0 ≤ q.val.1 ∧ q.val.1 ≤ 1 ∧ 1 ≤ |q.val.2| ∧ |q.val.2| ≤ 2}

/-- The rectangle stays compact on the punctured plane because its velocities avoid zero. -/
theorem bellmanAngularTailRectangle_isCompact : IsCompact bellmanAngularTailRectangle := by
  have he : bellmanAngularTailRectangle =
      Subtype.val ⁻¹'
        (Icc 0 1 ×ˢ {v | 1 ≤ |v| ∧ |v| ≤ 2}) := by
    ext q
    simp [bellmanAngularTailRectangle, mem_Icc, and_assoc]
  rw [he]
  -- The velocity annulus on the real line is compact.
  apply Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_Icc.prod (by
      apply isCompact_Icc.of_isClosed_subset
        ((isClosed_le continuous_const continuous_abs).inter
          (isClosed_le continuous_abs continuous_const))
      intro v hv
      exact abs_le.mp hv.2))
  intro q hq
  refine ⟨⟨q, ?_⟩, rfl⟩
  intro hz
  grind

/-- A positive position scale acts as an actual homeomorphism of the positive radial carrier. -/
def bellmanRadialScale (r : ℝ) (hr : 0 < r) :
    BellmanPositiveTime ≃ₜ BellmanPositiveTime where
  toFun s := ⟨r * s.val, mul_pos hr s.property⟩
  invFun s := ⟨r⁻¹ * s.val, mul_pos (inv_pos.mpr hr) s.property⟩
  left_inv s := by
    apply Subtype.ext
    simp [inv_mul_cancel_left₀ hr.ne']
  right_inv s := by
    apply Subtype.ext
    simp [mul_inv_cancel_left₀ hr.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A homeomorphism transports a measurable density by its actual inverse. -/
theorem bellman_map_withDensity {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B] (T : A ≃ₜ B) (μ : Measure A)
    (f : A → ENNReal) (hf : Measurable f) :
    Measure.map T (μ.withDensity f) =
      (Measure.map T μ).withDensity (fun q => f (T.symm q)) := by
  ext S hS
  rw [Measure.map_apply T.measurable hS, withDensity_apply _ (T.measurable hS),
    withDensity_apply _ hS]
  rw [setLIntegral_map hS (show Measurable (fun q => f (T.symm q)) from
    hf.comp T.symm.measurable) T.measurable]
  simp

/-- Positive radial volume transforms by the inverse radial factor. -/
theorem map_bellmanPositiveTimeVolume_radialScale (r : ℝ) (hr : 0 < r) :
    Measure.map (bellmanRadialScale r hr) bellmanPositiveTimeVolume =
      ENNReal.ofReal r⁻¹ • bellmanPositiveTimeVolume := by
  have he : MeasurableEmbedding (Subtype.val : BellmanPositiveTime → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  apply he.map_injective
  rw [Measure.map_map he.measurable (bellmanRadialScale r hr).measurable]
  change Measure.map ((fun t => r * t) ∘
    Subtype.val) bellmanPositiveTimeVolume = _
  rw [← Measure.map_map (by fun_prop) he.measurable,
    map_bellmanPositiveTimeVolume_coe, map_positiveVolume_mul r hr,
    Measure.map_smul _ he.measurable.aemeasurable, map_bellmanPositiveTimeVolume_coe]

/-- A radial strip at velocity y has exactly the source tail weight times a fixed positive
mass. -/
theorem bellmanRadialWeight_velocity_strip (β y : ℝ) (hy : 0 < y) :
    bellmanRadialWeight β {s | 1 ≤ y * s.val ∧ y * s.val ≤ 2} =
      ENNReal.ofReal (y ^ (β - 4)) *
        bellmanRadialWeight β {s | 1 ≤ s.val ∧ s.val ≤ 2} := by
  have hm : MeasurableSet {s : BellmanPositiveTime | 1 ≤ s.val ∧ s.val ≤ 2} := by
    measurability
  -- The degree-dependent radial measure transforms with exponent beta minus four.
  have bellmanRadialWeight_map_scale : Measure.map (bellmanRadialScale y hy) (bellmanRadialWeight β) =
        ENNReal.ofReal (y ^ (β - 4)) • bellmanRadialWeight β := by
    rw [bellmanRadialWeight, bellman_map_withDensity _ _ _ (by fun_prop),
      map_bellmanPositiveTimeVolume_radialScale, withDensity_smul_measure]
    have he : (fun s =>
        ENNReal.ofReal (((bellmanRadialScale y hy).symm s).val ^ (3 - β))) =
        ENNReal.ofReal (y ^ (β - 3)) •
          (fun s => ENNReal.ofReal (s.val ^ (3 - β))) := by
      funext s
      change ENNReal.ofReal ((y⁻¹ * s.val) ^ (3 - β)) = _
      rw [Real.mul_rpow (inv_nonneg.mpr hy.le) s.property.le,
        ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hy.le) _)]
      have hp : (y⁻¹) ^ (3 - β) = y ^ (β - 3) := by
        rw [← Real.rpow_neg_eq_inv_rpow]
        congr 1
        ring
      simp_all
    rw [he, withDensity_smul _ (by fun_prop), smul_smul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hy.le)]
    have hp : y⁻¹ * y ^ (β - 3) = y ^ (β - 4) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hy]
      congr 1
      ring
    simp_all
  have he := congrArg (fun μ =>
      μ {s | 1 ≤ s.val ∧ s.val ≤ 2}) (bellmanRadialWeight_map_scale)
  rwa [Measure.map_apply (bellmanRadialScale y hy).measurable hm,
    Measure.smul_apply] at he

open Measure in
/-- Integrating the two-sided velocity strips gives the literal angular tail factor. -/
theorem bellmanAngularTail_strip_mass (β : ℝ) (F : Measure ℝ)
    [IsFiniteMeasureOnCompacts F] :
    (bellmanRadialWeight β).prod F
      {w | 2 < |w.2| ∧
        1 ≤ |w.1.val * w.2| ∧ |w.1.val * w.2| ≤ 2} =
      bellmanRadialWeight β {s | 1 ≤ s.val ∧ s.val ≤ 2} *
        (∫⁻ y in {y | 2 < |y|}, ENNReal.ofReal (|y| ^ (β - 4)) ∂F) := by
  rw [Measure.prod_apply_symm (by measurability)]
  have hf : (fun y => bellmanRadialWeight β
      ((fun s => (s, y)) ⁻¹' {w | 2 < |w.2| ∧
        1 ≤ |w.1.val * w.2| ∧ |w.1.val * w.2| ≤ 2})) =
      {y | 2 < |y|}.indicator (fun y =>
        ENNReal.ofReal (|y| ^ (β - 4)) *
          bellmanRadialWeight β {s | 1 ≤ s.val ∧ s.val ≤ 2}) := by
    funext y
    by_cases hy : 2 < |y|
    · rw [indicator_of_mem (show y ∈ {y : ℝ | 2 < |y|} from hy)]
      have he : ((fun s => (s, y)) ⁻¹'
          {w | 2 < |w.2| ∧
            1 ≤ |w.1.val * w.2| ∧ |w.1.val * w.2| ≤ 2}) =
          {s : BellmanPositiveTime | 1 ≤ |y| * s.val ∧ |y| * s.val ≤ 2} := by
        ext s
        simp [hy, abs_of_pos s.property, mul_comm s.val |y|]
      rw [he]
      exact bellmanRadialWeight_velocity_strip β |y| (by linarith)
    · rw [indicator_of_notMem (show y ∉ {y : ℝ | 2 < |y|} from hy)]
      have he : ((fun s => (s, y)) ⁻¹'
          {w : BellmanPositiveTime × ℝ | 2 < |w.2| ∧
            1 ≤ |w.1.val * w.2| ∧ |w.1.val * w.2| ≤ 2}) = ∅ := by
        grind
      simp_all
  rw [hf, lintegral_indicator (by measurability), lintegral_mul_const _ (by fun_prop)]
  ring

/-- The finite weighted angular mass is the source tail integrability for its actual density. -/
theorem bellmanAngularDensity_tail (β : ℝ) (μ : Measure BellmanPuncturedPlane)
    [IsFiniteMeasureOnCompacts μ] (F : Measure ℝ) [IsFiniteMeasureOnCompacts F]
    (hrep : μ.restrict {q | 0 < q.val.1} = bellmanAngularRep β F)
    (f : ℝ → ℝ) (hF : F = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (hf : LocallyIntegrable f volume) (hn : ∀ᵐ x ∂volume, 0 ≤ f x) :
    IntegrableOn (fun y => f y * |y| ^ (β - 4)) {y : ℝ | 2 < |y|} volume := by
  let S : Set ℝ := {y | 2 < |y|}
  have hS : MeasurableSet S := by measurability
  have hm : Measurable (fun y : ℝ => |y| ^ (β - 4)) := by fun_prop
  have hi : IntegrableOn (fun y : ℝ => |y| ^ (β - 4)) S F := by
    apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (ae_of_all _ fun y => Real.rpow_nonneg (abs_nonneg y) _)).mp
    have bellmanAngularTail_lintegral_finite : (∫⁻ y in {y | 2 < |y|}, ENNReal.ofReal (|y| ^ (β - 4)) ∂F) < ⊤ := by
      -- Local finiteness on the original plane bounds both angular velocity strips.
      have bellmanAngularTail_strip_finite : (bellmanRadialWeight β).prod F
            {w | 2 < |w.2| ∧
              1 ≤ |w.1.val * w.2| ∧ |w.1.val * w.2| ≤ 2} < ⊤ := by
        have he : (bellmanRadialWeight β).prod F
            (bellmanAngularPoint ⁻¹' bellmanAngularTailRectangle) =
            μ.restrict {q | 0 < q.val.1} bellmanAngularTailRectangle := by
          rw [hrep, bellmanAngularRep, Measure.map_apply continuous_bellmanAngularPoint.measurable bellmanAngularTailRectangle_isCompact.measurableSet]
        -- In radial coordinates the source rectangle contains the full velocity strips at large
        -- angle.
        calc
          _ ≤ (bellmanRadialWeight β).prod F
              (bellmanAngularPoint ⁻¹' bellmanAngularTailRectangle) :=
            measure_mono (by
                intro w hw
                have hs : w.1.val ≤ 1 := by
                  have hv := hw.2.2
                  rw [abs_mul, abs_of_pos w.1.property] at hv
                  nlinarith [w.1.property, hw.1]
                exact ⟨pow_nonneg w.1.property.le 3,
                  (pow_le_pow_left₀ w.1.property.le hs 3).trans_eq (one_pow 3), hw.2.1, hw.2.2⟩)
          _ = _ := he
          _ ≤ _ := Measure.restrict_le_self _
          _ < ⊤ := bellmanAngularTailRectangle_isCompact.measure_lt_top
      have hm := bellmanAngularTail_strip_finite
      rw [bellmanAngularTail_strip_mass] at hm
      exact ENNReal.lt_top_of_mul_ne_top_right hm.ne (by
          have hn : ({s : BellmanPositiveTime | 1 < s.val ∧ s.val < 2}).Nonempty := by
            refine ⟨⟨3 / 2, by norm_num⟩, ?_⟩
            norm_num
          apply ne_of_gt
          exact (((isOpen_lt continuous_const continuous_subtype_val).inter
              (isOpen_lt continuous_subtype_val continuous_const)).measure_pos (bellmanRadialWeight β) hn).trans_le (measure_mono (fun s hs => ⟨hs.1.le, hs.2.le⟩)))
    exact (bellmanAngularTail_lintegral_finite).ne
  have hfm := hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [hF, IntegrableOn, restrict_withDensity hS] at hi
  have ht := (integrable_withDensity_iff_integrable_smul₀' hfm.restrict
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)).mp hi
  apply ht.congr
  filter_upwards [ae_restrict_of_ae hn] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul]

/-- The real-valued radius used in a separated test on positive position. -/
def bellmanTestRadius (q : ℝ × ℝ) : ℝ := q.1 ^ ((3 : ℝ)⁻¹)

/-- The angular coordinate used in a separated test on positive position. -/
def bellmanTestAngle (q : ℝ × ℝ) : ℝ := q.2 / bellmanTestRadius q

/-- The literal separated expression, before extension across the position axis. -/
def bellmanSeparatedExpression (ζ φ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ζ (bellmanTestRadius q) * φ (bellmanTestAngle q)

/-- A separated angular test, extended by zero to nonpositive position. -/
def bellmanAngularTest (ζ φ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  if 0 < q.1 then bellmanSeparatedExpression ζ φ q else 0

/-- The open positive-position half-plane, with its actual product-plane carrier. -/
abbrev BellmanPositivePositionPlane := {q : ℝ × ℝ // 0 < q.1}

/-- The positive cubic root used in the inverse coordinate map. -/
def bellmanPositionRoot (q : BellmanPositivePositionPlane) : BellmanPositiveTime :=
  ⟨q.val.1 ^ (3⁻¹), Real.rpow_pos_of_pos q.property _⟩

/-- Radial-angular coordinates are a homeomorphism onto the positive-position half-plane. -/
def bellmanAngularHomeomorph :
    (BellmanPositiveTime × ℝ) ≃ₜ BellmanPositivePositionPlane where
  toFun w := ⟨(w.1.val ^ 3, w.1.val * w.2), pow_pos w.1.property 3⟩
  invFun q := (bellmanPositionRoot q, q.val.2 / (bellmanPositionRoot q).val)
  left_inv w := by
    have he : ((w.1.val ^ 3 : ℝ) ^ ((3 : ℝ)⁻¹)) = w.1.val :=
      Real.pow_rpow_inv_natCast w.1.property.le (by norm_num)
    apply Prod.ext
    · exact Subtype.ext he
    · dsimp [bellmanPositionRoot]
      rw [he, mul_div_cancel_left₀ _ w.1.property.ne']
  right_inv q := by
    apply Subtype.ext
    -- The position root cubed is the original positive position.
    exact Prod.ext (Real.rpow_inv_natCast_pow q.property.le (by norm_num))
      (mul_div_cancel₀ q.val.2 (bellmanPositionRoot q).property.ne')
  continuous_toFun := by
    fun_prop
  continuous_invFun := by
    have hroot : Continuous (fun q : BellmanPositivePositionPlane =>
        q.val.1 ^ ((3 : ℝ)⁻¹)) := by
      apply Continuous.rpow_const
      · fun_prop
      · intro q
        exact Or.inl q.property.ne'
    apply Continuous.prodMk
    · exact hroot.subtype_mk _
    · exact (continuous_snd.comp continuous_subtype_val).div hroot
        (fun q => (Real.rpow_pos_of_pos q.property _).ne')

/-- Every positive-position point is the literal angular point of its inverse coordinates. -/
theorem bellmanAngularPoint_inverse (q : ℝ × ℝ) (hq : 0 < q.1) :
    (bellmanAngularPoint (bellmanAngularHomeomorph.symm ⟨q, hq⟩)).val = q := congrArg Subtype.val (bellmanAngularHomeomorph.apply_symm_apply ⟨q, hq⟩)

/-- A compact positive radial support times a compact angular support stays away from the
origin. -/
theorem bellmanAngularTest_support_data (ζ φ : ℝ → ℝ)
    (hcζ : HasCompactSupport ζ) (hcφ : HasCompactSupport φ)
    (hs : tsupport ζ ⊆ Ioi 0) :
    HasCompactSupport (bellmanAngularTest ζ φ) ∧
      tsupport (bellmanAngularTest ζ φ) ⊆ {q | 0 < q.1} := by
  let K : Set (BellmanPositiveTime × ℝ) :=
    (Subtype.val ⁻¹' tsupport ζ) ×ˢ tsupport φ
  let P := fun w => (bellmanAngularPoint w).val
  have hk : IsCompact K := by
    apply IsCompact.prod _ hcφ
    apply Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hcζ
    aesop
  have hPK := hk.image (continuous_subtype_val.comp continuous_bellmanAngularPoint)
  have hin : Function.support (bellmanAngularTest ζ φ) ⊆ P '' K := by
    intro q hq
    have hx : 0 < q.1 := by
      by_contra hn
      exact hq (ite_eq_right hn)
    let w := bellmanAngularHomeomorph.symm ⟨q, hx⟩
    have hm : ζ (bellmanTestRadius q) * φ (bellmanTestAngle q) ≠ 0 := by
      simpa [bellmanAngularTest, ite_eq_left hx, bellmanSeparatedExpression] using hq
    refine ⟨w, ?_, bellmanAngularPoint_inverse q hx⟩
    constructor
    · change w.1.val ∈ tsupport ζ
      have hr : bellmanTestRadius q = w.1.val := by
        rfl
      rw [← hr]
      exact subset_tsupport ζ ((mul_ne_zero_iff.mp hm).1)
    · have ha : bellmanTestAngle q = w.2 := by
        rfl
      rw [← ha]
      exact subset_tsupport φ ((mul_ne_zero_iff.mp hm).2)
  have hts :=
    closure_minimal hin hPK.isClosed
  refine ⟨hPK.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans ?_⟩
  rintro q ⟨w, _, rfl⟩
  exact pow_pos w.1.property 3

/-- Pullback along the literal source coordinates, retaining possible angular singular
measures. -/
def bellmanAngularPullback (μ : Measure BellmanPuncturedPlane) :
    Measure (BellmanPositiveTime × ℝ) := Measure.comap bellmanAngularPoint μ

/-- Positive radius and log radius are homeomorphic, with exponential as the inverse. -/
def bellmanLogRadiusHomeomorph : BellmanPositiveTime ≃ₜ ℝ where
  toFun s := Real.log s.val
  invFun t := ⟨Real.exp t, Real.exp_pos t⟩
  left_inv s := by
    apply Subtype.ext
    exact Real.exp_log s.property
  right_inv t := Real.log_exp t
  continuous_toFun := continuous_subtype_val.log (fun s => s.property.ne')
  continuous_invFun := Real.continuous_exp.subtype_mk _

/-- The log-radius/angular product coordinates retain the literal angular variable. -/
def bellmanLogAngularHomeomorph : (BellmanPositiveTime × ℝ) ≃ₜ (ℝ × ℝ) :=
  bellmanLogRadiusHomeomorph.prodCongr (Homeomorph.refl ℝ)

/-- The exact weight which removes the radial density degree. -/
def bellmanRadialDegreeWeight (β : ℝ) (w : BellmanPositiveTime × ℝ) : ENNReal :=
  ENNReal.ofReal (w.1.val ^ (β - 4))

/-- The literal reweighted homogeneous measure in log-radius/angular coordinates. -/
def bellmanLogAngularMeasure (β : ℝ) (μ : Measure BellmanPuncturedPlane) :
    Measure (ℝ × ℝ) :=
  Measure.map bellmanLogAngularHomeomorph
    ((bellmanAngularPullback μ).withDensity (bellmanRadialDegreeWeight β))

open Measure in
/-- The angular section obtained by restricting log radius to the unit interval. -/
def bellmanUnitSection (ρ : Measure (ℝ × ℝ)) : Measure ℝ :=
  Measure.map Prod.snd (ρ.restrict (Ioc 0 1 ×ˢ univ))

open Measure in
/-- The ds/s measure in log radius. -/
def bellmanLogRadialHaar : Measure ℝ :=
  Measure.map bellmanLogRadiusHomeomorph bellmanRadialHaar

open Measure in
/-- The reference log-radius measure is finite on compact sets. -/
instance bellmanLogRadialHaar_finiteOnCompacts :
    IsFiniteMeasureOnCompacts bellmanLogRadialHaar where
  lt_top_of_isCompact K hK := by
    rw [bellmanLogRadialHaar, Measure.map_apply bellmanLogRadiusHomeomorph.measurable
      hK.measurableSet]
    have he : bellmanLogRadiusHomeomorph ⁻¹' K = bellmanLogRadiusHomeomorph.symm '' K := by
      ext q
      constructor
      · aesop
      · rintro ⟨z, hz, rfl⟩
        simp_all
    rw [he]
    exact (hK.image bellmanLogRadiusHomeomorph.symm.continuous).measure_lt_top

end KineticAleksandrovChallenge
