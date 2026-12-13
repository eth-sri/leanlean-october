module

public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.Geometry
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.OriginExtensionContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.AngularEquationTestIntegrability
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.AnnularNormalizationBounds
import PDEFoundation.Sobolev.OneDimensional.PrimitiveWeakIdentity
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open Real
open Filter
open scoped Topology
open MeasureTheory Set

variable {f : ℝ → ℝ}

section
variable (g : ℝ → ℝ) (hg : LocallyIntegrable g volume)
include hg

/-- The oriented Lebesgue primitive of a locally integrable function is locally absolutely
continuous. -/
theorem bellman_lebesguePrimitive_locallyAC
    (a b : ℝ) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (fun x => ∫ z in 0..x, g z) a b := by
  let l := min 0 a
  let u := max 0 b
  have hlu := (min_le_left 0 a).trans (le_max_left 0 b)
  have hi : IntervalIntegrable g volume l u :=
    (intervalIntegrable_iff').2 (hg.integrableOn_isCompact isCompact_uIcc)
  have hc := hi.absolutelyContinuousOnInterval_intervalIntegral
    (show (0 : ℝ) ∈ uIcc l u by
      rw [uIcc_of_le hlu]; exact ⟨min_le_left _ _, le_max_left _ _⟩)
  apply hc.mono
  rw [uIcc_of_le hab, uIcc_of_le hlu]
  exact Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)

/-- The oriented Lebesgue primitive is globally continuous. -/
theorem bellman_lebesguePrimitive_continuous : Continuous (fun x => ∫ z in 0..x, g z) :=
  bellman_locallyAC_continuous (bellman_lebesguePrimitive_locallyAC g hg)

/-- Changing the base point of a Lebesgue primitive subtracts a constant. -/
theorem bellman_lebesguePrimitive_sub
    (r x : ℝ) : (∫ z in 0..x, g z) - (∫ z in 0..r, g z) = ∫ z in r..x, g z := by
  have hi (a b : ℝ) : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff').2 (hg.integrableOn_isCompact isCompact_uIcc)
  have he := intervalIntegral.integral_add_adjacent_intervals (hi 0 r) (hi r x)
  linarith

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
      dsimp [r, R]
      constructor <;> linarith
    have hdr : tsupport (deriv φ) ⊆ Ioo r R := tsupport_deriv_subset.trans hs
    have hφd := (contDiff_infty_iff_deriv.mp hφ).2
    have hr0 := image_eq_zero_of_notMem_tsupport
      (fun h => (lt_irrefl r) (hs h).1)
    have hR0 := image_eq_zero_of_notMem_tsupport
      (fun h => (lt_irrefl R) (hs h).2)
    have hlhs : (∫ x, (fun x => ∫ z in 0..x, g z) x * deriv φ x) =
        ∫ x in Icc r R, (fun x => ∫ z in 0..x, g z) x * deriv φ x := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (f := deriv φ)
        (fun hd => hx ⟨(hdr hd).1.le, (hdr hd).2.le⟩), mul_zero]
    have hrhs : (∫ x, g x * φ x ) = ∫ x in Icc r R, g x * φ x  := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (f := φ)
        (fun hd => hx ⟨(hs hd).1.le, (hs hd).2.le⟩), mul_zero]
    have he : (∫ x in Icc r R, (fun x => ∫ z in 0..x, g z) x * deriv φ x) =
        ∫ x in Icc r R, (fun x => ∫ z in r..x, g z) x * deriv φ x := by
      have hi : IntegrableOn (fun x => (fun x => ∫ z in 0..x, g z) x * deriv φ x)
          (Icc r R) volume :=
        (((bellman_lebesguePrimitive_continuous g hg).locallyIntegrable).integrableOn_isCompact
          isCompact_Icc).mul_continuousOn hφd.continuous.continuousOn isCompact_Icc
      have hc : IntegrableOn (fun x => (fun x => ∫ z in 0..x, g z) r * deriv φ x)
          (Icc r R) volume :=
        (hφd.continuous.continuousOn.integrableOn_Icc).const_mul _
      have hfun : (fun x => (fun x => ∫ z in r..x, g z) x * deriv φ x) =
          (fun x => (fun x => ∫ z in 0..x, g z) x * deriv φ x -
            (fun x => ∫ z in 0..x, g z) r * deriv φ x) := by
        funext x
        have hp := bellman_lebesguePrimitive_sub g hg r x
        change (fun x => ∫ z in 0..x, g z) x - (fun x => ∫ z in 0..x, g z) r =
          (fun x => ∫ z in r..x, g z) x at hp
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
    exact PDE.intervalPrimitive_scalar_weak_identity_Icc
      (hg.integrableOn_isCompact isCompact_Icc)
      (hφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))) hs
  · have hz : φ = 0 := by
      funext x
      exact image_eq_zero_of_notMem_tsupport (fun hx => hn ⟨x, hx⟩)
    rw [hz, deriv_zero]
    simp only [Pi.zero_apply, mul_zero, integral_zero, neg_zero]

end

/-- The explicit primitive of a flux minus a weighted measure is locally integrable. -/
theorem bellman_fluxMeasurePrimitive_locallyIntegrable (F : Measure ℝ)
    [IsFiniteMeasureOnCompacts F] (g J : ℝ → ℝ) (hg : Continuous g)
    (hJ : LocallyIntegrable J volume) (a : ℝ) :
    LocallyIntegrable
      (fun x => (∫ z in 0..x, J z) - a * bellmanMeasurePrimitive F g 0 x) volume := by
  convert!
    (bellman_lebesguePrimitive_continuous J hJ).locallyIntegrable.sub
      ((bellmanMeasurePrimitive_locallyIntegrable F g hg).smul a) using 1

/-- The explicit primitive satisfies the corresponding first weak derivative identity. -/
theorem bellman_fluxMeasurePrimitive_weak (F : Measure ℝ)
    [IsFiniteMeasureOnCompacts F] (g J : ℝ → ℝ) (hg : Continuous g)
    (hJ : LocallyIntegrable J volume) (a : ℝ) (φ : BellmanRealTest) :
    (∫ x, φ x * J x) - a * (∫ x, g x * φ x ∂F) =
      -(∫ x, deriv φ x *
        ((∫ z in 0..x, J z) - a * bellmanMeasurePrimitive F g 0 x)) := by
  have h1 := bellman_lebesguePrimitive_weak J hJ φ φ.contDiff φ.hasCompactSupport
  have h2 := bellmanMeasurePrimitive_weak F g hg φ φ.contDiff φ.hasCompactSupport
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
      (fun x => (∫ z in 0..x, J z) * deriv φ x) by funext x; ring, h1]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun x => mul_comm _ _
  have hs2 : (∫ x, deriv φ x * bellmanMeasurePrimitive F g 0 x) =
      -∫ x, g x * φ x ∂F := by
    rw [show (fun x => deriv φ x * bellmanMeasurePrimitive F g 0 x) =
      (fun x => bellmanMeasurePrimitive F g 0 x * deriv φ x) by funext x; ring, h2]
  rw [hs1, hs2]
  ring

/-- A measure with flux minus weighted-measure derivative has an actual explicit density. -/
theorem bellman_measure_density_of_flux (F H : Measure ℝ)
    [IsFiniteMeasureOnCompacts F] [IsFiniteMeasureOnCompacts H]
    (g J : ℝ → ℝ) (hg : Continuous g) (hJ : LocallyIntegrable J volume) (a : ℝ)
    (hw : ∀ φ : BellmanRealTest, (∫ x, deriv φ x ∂H) =
      a * (∫ x, g x * φ x ∂F) - (∫ x, φ x * J x)) :
    ∃ c : ℝ, H = volume.withDensity (fun x => ENNReal.ofReal
      (c + (∫ z in 0..x, J z) - a * bellmanMeasurePrimitive F g 0 x)) ∧
      ∀ᵐ x ∂volume, 0 ≤ c + (∫ z in 0..x, J z) -
        a * bellmanMeasurePrimitive F g 0 x := by
  let p := fun x => (∫ z in 0..x, J z) - a * bellmanMeasurePrimitive F g 0 x
  have hp :=
    bellman_fluxMeasurePrimitive_locallyIntegrable F g J hg hJ a
  have h1 : LocallyIntegrable (fun _ : ℝ => (1 : ℝ)) H :=
    continuous_const.locallyIntegrable
  let L := bellmanWeightedTestIntegral H (fun _ => 1) - bellmanWeightedTestIntegral volume p
  have hzero : ∀ φ : BellmanRealTest, L (bellmanTestDerivative φ) = 0 := by
    intro φ
    change bellmanWeightedTestIntegral H (fun _ => 1) (bellmanTestDerivative φ) -
      bellmanWeightedTestIntegral volume p (bellmanTestDerivative φ) = 0
    rw [bellmanWeightedTestIntegral_apply H _ h1,
      bellmanWeightedTestIntegral_apply volume p hp]
    change (∫ x, deriv φ x * 1 ∂H) - (∫ x, deriv φ x * p x) = 0
    simp only [mul_one]
    rw [hw φ]
    have he := bellman_fluxMeasurePrimitive_weak F g J hg hJ a φ
    change (∫ x, φ x * J x) - a * (∫ x, g x * φ x ∂F) =
      -(∫ x, deriv φ x * p x) at he
    linarith
  obtain ⟨c, hc⟩ := bellman_test_derivative_kernel L hzero
  refine ⟨c, ?_⟩
  have hm : Measurable p :=
    (bellman_lebesguePrimitive_continuous J hJ).measurable.sub
      (measurable_const.mul
        (bellmanMeasurePrimitive_stronglyMeasurable F g hg.measurable 0).measurable)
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
    simp only [mul_one] at he
    have hi : Integrable (fun x => φ x * p x) volume := by
      convert! hp.integrable_smul_left_of_hasCompactSupport
        φ.contDiff.continuous φ.hasCompactSupport using 1
    have hiφ : Integrable (fun x => φ x) volume :=
      φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    rw [show (fun x => φ x * (c + p x)) =
      (fun x => c * φ x + φ x * p x) by funext x; ring,
      integral_add (hiφ.const_mul c) hi, integral_const_mul]
    linarith
  have hmeasure := bellman_measure_eq_withDensity_of_test_pairing H (fun x => c + p x)
    (measurable_const.add hm) hcp htest
  constructor
  · rw [hmeasure]
    congr 1
    funext x
    congr 1
    dsimp [p]
    ring
  · have hn := bellman_nonneg_of_test_pairing H (fun x => c + p x) hcp htest
    filter_upwards [hn] with x hx
    dsimp [p] at hx
    linarith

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
    simpa only [← withDensity_apply _ hs] using hm s
  filter_upwards [he, hnf, hnh] with x hx hfx hhx
  have ht := ENNReal.toReal_mono (by simp) hx
  simpa only [ENNReal.toReal_ofReal hfx, ENNReal.toReal_ofReal hhx] using ht

/-- The Radon–Nikodym representative is an actual density of an absolutely continuous Radon
measure. -/
theorem bellman_rnDeriv_density (F : Measure ℝ) [IsFiniteMeasureOnCompacts F]
    (hF : F ≪ volume) :
    F = volume.withDensity (fun x => ENNReal.ofReal ((F.rnDeriv volume x).toReal)) := by
  calc
    F = volume.withDensity (F.rnDeriv volume) :=
      (Measure.withDensity_rnDeriv_eq F volume hF).symm
    _ = _ := by
      apply withDensity_congr_ae
      filter_upwards [Measure.rnDeriv_lt_top F volume] with x hx
      exact (ENNReal.ofReal_toReal hx.ne).symm

/-- A weighted measure primitive becomes a literal moment of its Radon–Nikodym density. -/
theorem bellmanMeasurePrimitive_eq_rnMoment (F : Measure ℝ) [IsFiniteMeasureOnCompacts F]
    (hF : F ≪ volume) (g : ℝ → ℝ) (y : ℝ) :
    bellmanMeasurePrimitive F g 0 y =
      ∫ z in 0..y, g z * (F.rnDeriv volume z).toReal := by
  dsimp [bellmanMeasurePrimitive]
  rcases le_total (0 : ℝ) y with hy | hy
  · rw [intervalIntegral.integral_of_le hy, intervalIntegral.integral_of_le hy]
    rw [show (fun z => g z * (F.rnDeriv volume z).toReal) =
      (fun z => (F.rnDeriv volume z).toReal * g z) by funext z; ring]
    exact (setIntegral_toReal_rnDeriv_mul hF measurableSet_Ioc).symm
  · rw [intervalIntegral.integral_of_ge hy, intervalIntegral.integral_of_ge hy]
    congr 1
    rw [show (fun z => g z * (F.rnDeriv volume z).toReal) =
      (fun z => (F.rnDeriv volume z).toReal * g z) by funext z; ring]
    exact (setIntegral_toReal_rnDeriv_mul hF measurableSet_Ioc).symm

/-- Multiplying a locally integrable density by a polynomial preserves local integrability. -/
theorem bellman_polynomial_locallyIntegrable (f : ℝ → ℝ)
    (hf : LocallyIntegrable f volume) (n : ℕ) :
    LocallyIntegrable (fun x => x ^ n * f x) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  exact (hf.integrableOn_isCompact hK).continuousOn_mul (by fun_prop) hK

/-- A constant function is absolutely continuous on every interval. -/
theorem bellman_const_locallyAC (c a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun _ : ℝ => c) a b :=
  ContDiffOn.absolutelyContinuousOnInterval
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => c)).contDiffOn

section
variable (f : ℝ → ℝ) (hf : LocallyIntegrable f volume)
include hf

/-- Literal moments of a locally integrable angular density are locally absolutely continuous. -/
theorem bellman_moment_locallyAC
    (n : ℕ) (a b : ℝ) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (fun x => ∫ z in 0..x, z ^ n * f z) a b :=
  bellman_lebesguePrimitive_locallyAC _ (bellman_polynomial_locallyIntegrable f hf n) a b hab

/-- The flux written with its first moment has the asserted almost everywhere derivative. -/
theorem bellman_momentFlux_deriv (j c : ℝ) :
    ∀ᵐ x ∂volume, deriv (fun y => j - c * (∫ z in 0..y, z * f z)) x = -c * x * f x := by
  have hi : LocallyIntegrable (fun x => x * f x) volume := by
    simpa only [pow_one] using bellman_polynomial_locallyIntegrable f hf 1
  filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hi] with x hx
  have hd := (hasDerivAt_const x j).sub ((hx 0).const_mul c)
  convert hd.deriv using 1; ring

end

/-- The density written with the second moment has the asserted almost everywhere derivative. -/
theorem bellman_momentDensity_deriv (f J : ℝ → ℝ) (hf : LocallyIntegrable f volume)
    (hJ : LocallyIntegrable J volume) (c : ℝ) :
    ∀ᵐ x ∂volume, deriv (fun y => c + (∫ z in 0..y, J z) -
      (1 / 3 : ℝ) * (∫ z in 0..y, z ^ 2 * f z)) x = J x - x ^ 2 * f x / 3 := by
  have hi := bellman_polynomial_locallyIntegrable f hf 2
  filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hJ,
    _root_.LocallyIntegrable.ae_hasDerivAt_integral hi] with x hx hix
  have hd := ((hasDerivAt_const x c).add (hx 0)).sub ((hix 0).const_mul (1 / 3))
  convert hd.deriv using 1; ring

section
variable (hf : ∀ᵐ z ∂volume, 0 ≤ f z) {y : ℝ} (hy : y ≤ 0)
include hf hy

/-- The oriented first moment stays nonnegative on the negative half-line. -/
theorem bellmanAngularFirstMoment_nonneg_negative :
    0 ≤ bellmanAngularFirstMoment f y := by
  rw [bellmanAngularFirstMoment, intervalIntegral.integral_of_ge hy]
  apply neg_nonneg.mpr
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hf] with z hz hfz
  exact mul_nonpos_of_nonpos_of_nonneg hz.2 hfz

/-- The oriented second moment is nonpositive on the negative half-line. -/
theorem bellmanAngularSecondMoment_nonpos_negative :
    bellmanAngularSecondMoment f y ≤ 0 := by
  rw [bellmanAngularSecondMoment, intervalIntegral.integral_symm]
  apply neg_nonpos.mpr
  apply intervalIntegral.integral_nonneg_of_ae hy
  filter_upwards [hf] with z hz
  exact mul_nonneg (sq_nonneg z) hz

end

section
variable (hi : LocallyIntegrable f volume) (hf : ∀ᵐ z ∂volume, 0 ≤ f z)
include hi hf

/-- On the negative side minus the second moment is bounded by minus y times the first moment. -/
theorem bellmanAngularSecondMoment_negative_bound
    {y : ℝ} (hy : y ≤ 0) :
    -bellmanAngularSecondMoment f y ≤ -y * bellmanAngularFirstMoment f y := by
  rw [bellmanAngularSecondMoment, bellmanAngularFirstMoment,
    intervalIntegral.integral_symm (a := y) (b := 0),
    intervalIntegral.integral_symm (a := y) (b := 0), neg_neg]
  have he : -y * (-(∫ z in y..0, z * f z)) = ∫ z in y..0, y * (z * f z) := by
    rw [intervalIntegral.integral_const_mul]
    ring
  rw [he]
  have hfirst : IntervalIntegrable (fun z => z * f z) volume y 0 := by
    simpa only [pow_one] using bellmanAngularMoment_intervalIntegrable hi y 0 1
  apply intervalIntegral.integral_mono_ae_restrict hy
    (bellmanAngularMoment_intervalIntegrable hi y 0 2) (hfirst.const_mul y)
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [hf] with z hz
  intro hzy
  nlinarith [mul_nonneg (sub_nonneg.mpr hzy.1) (mul_nonneg (neg_nonneg.mpr hzy.2) hz)]

/-- The second moment divided by its endpoint is bounded in norm by the first moment. -/
theorem bellmanAngularSecondMoment_div_norm_le (y : ℝ) :
    ‖bellmanAngularSecondMoment f y / y‖ ≤ bellmanAngularFirstMoment f y := by
  rcases lt_trichotomy y 0 with hy | hy | hy
  · have hm := bellmanAngularSecondMoment_nonpos_negative hf hy.le
    have hb := bellmanAngularSecondMoment_negative_bound hi hf hy.le
    rw [norm_eq_abs, abs_of_nonneg (div_nonneg_of_nonpos hm hy.le)]
    apply (div_le_iff_of_neg hy).mpr
    linarith
  · subst y
    simp only [div_zero, norm_zero, bellmanAngularFirstMoment, intervalIntegral.integral_same]
    exact le_rfl
  · have hm := bellmanAngularSecondMoment_nonneg hf hy.le
    have hb := bellmanAngularSecondMoment_le hi hf hy.le
    rw [norm_eq_abs, abs_of_nonneg (div_nonneg hm hy.le)]
    exact (div_le_iff₀ hy).mpr (by simpa only [mul_comm] using hb)

end

/-- The negative first moment grows as the endpoint moves to the left. -/
theorem bellmanAngularFirstMoment_negative_mono
    (hf : LocallyIntegrable f volume) (hn : ∀ᵐ z ∂volume, 0 ≤ f z)
    (y a : ℝ) (hya : y ≤ a) (ha : a ≤ 0) :
    bellmanAngularFirstMoment f a ≤ bellmanAngularFirstMoment f y := by
  have hi (u v : ℝ) : IntervalIntegrable (fun z => z * f z) volume u v := by
    simpa only [pow_one] using bellmanAngularMoment_intervalIntegrable hf u v 1
  have he := intervalIntegral.integral_add_adjacent_intervals (hi y a) (hi a 0)
  have hnon : (∫ z in y..a, z * f z) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hya]
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hn] with z hz hfz
    exact mul_nonpos_of_nonpos_of_nonneg (hz.2.trans ha) hfz
  rw [bellmanAngularFirstMoment, bellmanAngularFirstMoment,
    intervalIntegral.integral_symm (a := a) (b := 0),
    intervalIntegral.integral_symm (a := y) (b := 0)]
  linarith

/-- The integrated angular identity gives the source negative linear lower bound. -/
theorem bellmanAngularDensity_negative_lower (β : ℝ) (f h J : ℝ → ℝ)
    (hβ : 3 ≤ β) (hf : LocallyIntegrable f volume) (hn : ∀ᵐ z ∂volume, 0 ≤ f z)
    (h0 : h 0 = 0) (hj0 : J 0 = 0)
    (he : ∀ y : ℝ, h y = h 0 + J 0 * y - ((β - 2) / 3) * y *
      bellmanAngularFirstMoment f y + ((β - 3) / 3) * bellmanAngularSecondMoment f y)
    (y : ℝ) (hy : y ≤ 0) :
    (-y / 3) * bellmanAngularFirstMoment f y ≤ h y := by
  have hb := bellmanAngularSecondMoment_negative_bound hf hn hy
  have hd : 0 ≤ (β - 3) / 3 := by linarith
  have hm := mul_le_mul_of_nonneg_left hb hd
  rw [he y, h0, hj0]
  nlinarith

/-- The angular weak equation and ellipticity produce densities and a locally AC flux. -/
theorem angular_has_densities (R β : ℝ) (hR : 1 ≤ R) (F H : Measure ℝ)
    (hang : IsBellmanAngularAdjointPair 1 R β F H) :
    ∃ f h J : ℝ → ℝ,
      F = volume.withDensity (fun y => ENNReal.ofReal (f y)) ∧
      H = volume.withDensity (fun y => ENNReal.ofReal (h y)) ∧
      LocallyIntegrable f volume ∧ (∀ᵐ y ∂volume, 0 ≤ f y) ∧
      (∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval h a b) ∧
      (∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval J a b) ∧
      (∀ᵐ y ∂volume, f y ≤ h y ∧ h y ≤ R * f y) ∧
      (∀ᵐ y ∂volume, deriv h y = J y - y ^ 2 * f y / 3) ∧
      (∀ᵐ y ∂volume, deriv J y = -(β - 2) / 3 * y * f y) := by
  let : IsFiniteMeasureOnCompacts F := hang.1
  let : IsFiniteMeasureOnCompacts H := hang.2.2.1
  obtain ⟨j, hj⟩ := bellmanAngularFlux_weak R β F H hang
  let A := bellmanMeasurePrimitive F id 0
  let J := fun x => j - ((β - 2) / 3) * A x
  have hA :=
    bellmanMeasurePrimitive_locallyIntegrable F id continuous_id
  have hJ : LocallyIntegrable J volume := by
    convert! (continuous_const : Continuous (fun _ : ℝ => j)).locallyIntegrable.sub
      (hA.smul ((β - 2) / 3)) using 1
  obtain ⟨c, hH, hnH⟩ := bellman_measure_density_of_flux F H (fun x => x ^ 2) J
    (continuous_id.pow 2) hJ (1 / 3) hj
  let h := fun x => c + (∫ z in 0..x, J z) -
    (1 / 3 : ℝ) * bellmanMeasurePrimitive F (fun z => z ^ 2) 0 x
  have hFH : F ≤ H := by simpa only [ENNReal.ofReal_one, one_smul] using hang.2.2.2.2.1
  have hFvol : F ≪ volume := hFH.absolutelyContinuous.trans (by
    rw [hH]; exact withDensity_absolutelyContinuous _ _)
  let f := fun x => (F.rnDeriv volume x).toReal
  have hfm : Measurable f := (Measure.measurable_rnDeriv F volume).ennreal_toReal
  have hf : LocallyIntegrable f volume := bellman_rnDeriv_locallyIntegrable F volume
  have hfn : ∀ᵐ x ∂volume, 0 ≤ f x := ae_of_all _ fun _ => ENNReal.toReal_nonneg
  have hF :=
    bellman_rnDeriv_density F hFvol
  have hJeq : J = fun y => j - ((β - 2) / 3) * (∫ z in 0..y, z * f z) := by
    funext y
    dsimp [J, A]
    rw [bellmanMeasurePrimitive_eq_rnMoment F hFvol]
    rfl
  have hheq : h = fun y => c + (∫ z in 0..y, J z) -
      (1 / 3 : ℝ) * (∫ z in 0..y, z ^ 2 * f z) := by
    funext y
    dsimp [h]
    rw [bellmanMeasurePrimitive_eq_rnMoment F hFvol]
  have hhac : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval h a b := by
    intro a b hab
    rw [hheq]
    convert! ((bellman_const_locallyAC c a b).add
      (bellman_lebesguePrimitive_locallyAC J hJ a b hab)).sub
      ((bellman_moment_locallyAC f hf 2 a b hab).const_mul (1 / 3)) using 1
  have hJac : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval J a b := by
    intro a b hab
    rw [hJeq]
    have hi : LocallyIntegrable (fun x => x * f x) volume := by
      simpa only [pow_one] using bellman_polynomial_locallyIntegrable f hf 1
    convert! (bellman_const_locallyAC j a b).sub
      ((bellman_lebesguePrimitive_locallyAC _ hi a b hab).const_mul ((β - 2) / 3)) using 1
  have hhm := (bellman_locallyAC_continuous hhac).measurable
  have hhn := hnH
  have hfH : ∀ᵐ x ∂volume, f x ≤ h x :=
    bellman_density_le_of_measure_le f h hfm hfn hhn (by rw [← hF, ← hH]; exact hFH)
  have hRf : ∀ᵐ x ∂volume, 0 ≤ R * f x := by
    filter_upwards [hfn] with x hx
    exact mul_nonneg (by linarith) hx
  have hHR : ∀ᵐ x ∂volume, h x ≤ R * f x := by
    apply bellman_density_le_of_measure_le h (fun x => R * f x) hhm hhn hRf
    have he : volume.withDensity (fun x => ENNReal.ofReal (R * f x)) =
        ENNReal.ofReal R • F := by
      rw [show (fun x => ENNReal.ofReal (R * f x)) =
        ENNReal.ofReal R • (fun x => ENNReal.ofReal (f x)) by
          funext x; exact ENNReal.ofReal_mul (by linarith),
        withDensity_smul _ hfm.ennreal_ofReal, ← hF]
    rw [← hH, he]
    exact hang.2.2.2.2.2.1
  refine ⟨f, h, J, hF, hH, hf, hfn, hhac, hJac, ?_, ?_, ?_⟩
  · filter_upwards [hfH, hHR] with x hx hy
    exact ⟨hx, hy⟩
  · rw [hheq]
    exact bellman_momentDensity_deriv f J hf hJ c
  · rw [hJeq]
    filter_upwards [bellman_momentFlux_deriv f hf j ((β - 2) / 3)] with x hx
    rw [hx]
    ring

/-- Two integrations of the actual density and flux give the source angular identity. -/
theorem angular_integrated (R β : ℝ) (F H : Measure ℝ) (f h J : ℝ → ℝ)
    (hd :
    F = volume.withDensity (fun y => ENNReal.ofReal (f y)) ∧
    H = volume.withDensity (fun y => ENNReal.ofReal (h y)) ∧
    LocallyIntegrable f volume ∧ (∀ᵐ y ∂volume, 0 ≤ f y) ∧
    (∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval h a b) ∧
    (∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval J a b) ∧
    (∀ᵐ y ∂volume, f y ≤ h y ∧ h y ≤ R * f y) ∧
    (∀ᵐ y ∂volume, deriv h y = J y - y ^ 2 * f y / 3) ∧
    (∀ᵐ y ∂volume, deriv J y = -(β - 2) / 3 * y * f y)) :
    ∀ y : ℝ, h y = h 0 + J 0 * y - ((β - 2) / 3) * y * bellmanAngularFirstMoment f y +
      ((β - 3) / 3) * bellmanAngularSecondMoment f y := by
  exact bellmanAngularDensity_integrated β f h J hd.2.2.1 hd.2.2.2.2.1
    hd.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2

/-- Finite positive first moment forces the second moment divided by y to vanish. -/
theorem bellmanAngularSecondMoment_div_tendsto (f : ℝ → ℝ)
    (_hf : LocallyIntegrable f volume)
    (hi : IntegrableOn (fun z => z * f z) (Ioi 0) volume) :
    Tendsto (fun y => bellmanAngularSecondMoment f y / y) atTop (𝓝 0) := by
  let G := fun y : ℝ => (Iic y).indicator (fun z => (z / y) * (z * f z))
  have hmeas : ∀ᶠ y : ℝ in atTop,
      AEStronglyMeasurable (G y) (volume.restrict (Ioi 0)) := by
    apply Eventually.of_forall
    intro y
    exact ((measurable_id.div_const y).aestronglyMeasurable.mul
      hi.aestronglyMeasurable).indicator measurableSet_Iic
  have hbound : ∀ᶠ y : ℝ in atTop, ∀ᵐ z ∂volume.restrict (Ioi 0),
      ‖G y z‖ ≤ ‖z * f z‖ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    by_cases hzy : z ≤ y
    · rw [show G y z = (z / y) * (z * f z) from indicator_of_mem (show z ∈ Iic y from hzy) _]
      rw [norm_mul, norm_eq_abs, abs_of_nonneg (div_nonneg hz.le (by linarith))]
      apply mul_le_of_le_one_left (norm_nonneg _)
      exact (div_le_one (by linarith : 0 < y)).mpr hzy
    · rw [show G y z = 0 from indicator_of_notMem (show z ∉ Iic y from hzy) _]
      simpa only [norm_zero] using norm_nonneg (z * f z)
  have hlim : ∀ᵐ z ∂volume.restrict (Ioi 0),
      Tendsto (fun y => G y z) atTop (𝓝 (0 : ℝ)) := by
    apply ae_of_all
    intro z
    have he : (fun y => G y z) =ᶠ[atTop] (fun y => (z / y) * (z * f z)) := by
      filter_upwards [eventually_ge_atTop z] with y hy
      exact indicator_of_mem (show z ∈ Iic y from hy) _
    have hr : Tendsto (fun y : ℝ => z / y) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have ht := hr.mul_const (z * f z)
    simpa only [zero_mul] using ht.congr' he.symm
  have ht := tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖z * f z‖) hmeas hbound hi.norm hlim
  simp at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
  dsimp [G]
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    show Iic y ∩ Ioi (0 : ℝ) = Ioc 0 y from
      ext (fun z => by simp only [mem_inter_iff, mem_Iic, mem_Ioi, mem_Ioc]; tauto),
    bellmanAngularSecondMoment, intervalIntegral.integral_of_le (by linarith : 0 ≤ y)]
  rw [← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro z _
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
      (ae_of_all _ fun y => rpow_nonneg (abs_nonneg y) _)).mp
    exact (bellmanAngularTail_lintegral_finite β μ F hrep).ne
  have hfm := hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [hF, IntegrableOn, restrict_withDensity hS] at hi
  have ht := (integrable_withDensity_iff_integrable_smul₀' hfm.restrict
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)).mp hi
  apply ht.congr
  filter_upwards [ae_restrict_of_ae hn] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul]

end HypoellipticAleksandrov.KineticAleksandrov
