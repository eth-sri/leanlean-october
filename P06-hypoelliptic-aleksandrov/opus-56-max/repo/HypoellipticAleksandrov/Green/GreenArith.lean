module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Reconstruction.IntegralMulRegDensity
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.PeakFunction
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.Linarith
public import HypoellipticAleksandrov.Maximum.TruncLe
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Occupation.GreenPhase
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Evolution.KineticAffineScalingPointPointInv
public import Mathlib.Probability.Kernel.RadonNikodym
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Topology NNReal ProbabilityTheory

namespace KineticAleksandrovChallenge

open Complex in
open Module in
/-- The regularised density converges weakly to `μ` against compactly supported
continuous test functions. -/
lemma tendsto_integral_mul_regDensity {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [IsFiniteMeasure μ]
    {ψ : V → ℝ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ) :
    Tendsto (fun c : ℝ => ∫ z, ψ z * regDensity μ c z) atTop (𝓝 (∫ x, ψ x ∂μ)) := by
  have hψi : Integrable ψ := hψ.integrable_of_hasCompactSupport hψs
  obtain ⟨B, hB⟩ := hψs.exists_bound_of_continuous hψ
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0)
  have hlim : Tendsto (fun c : ℝ => ∫ x, (∫ z, gaussPeak V c (z - x) * ψ z) ∂μ) atTop
      (𝓝 (∫ x, ψ x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
      (integrable_const _) ?_
    · refine Filter.Eventually.of_forall fun c => ?_
      have hK := continuous_gaussPeak (V := V) c
      exact (StronglyMeasurable.integral_prod_right
        (f := fun x z : V => gaussPeak V c (z - x) * ψ z)
        (by exact (by fun_prop : Continuous fun p : V × V =>
          gaussPeak V c (p.2 - p.1) * ψ p.2).stronglyMeasurable)).aestronglyMeasurable
    · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
      refine Filter.Eventually.of_forall fun x => ?_
      have hI : Integrable (fun z : V => gaussPeak V c (z - x)) :=
        integrable_of_integral_eq_one (integral_gaussPeak_sub hc x)
      calc ‖∫ z, gaussPeak V c (z - x) * ψ z‖
          ≤ ∫ z, B * gaussPeak V c (z - x) := by
            refine norm_integral_le_of_norm_le (hI.const_mul B)
              (Filter.Eventually.of_forall fun z => ?_)
            rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (gaussPeak_nonneg hc.le _), mul_comm]
            exact mul_le_mul_of_nonneg_right (hB z) (gaussPeak_nonneg hc.le _)
        _ = B := by rw [integral_const_mul, integral_gaussPeak_sub hc x, mul_one]
    · exact Filter.Eventually.of_forall fun x => tendsto_peak_conv hψi hψ x
  refine hlim.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
  exact (integral_mul_regDensity μ hc hψ hψs).symm

open Complex in
open Module in
/-- The regularised density converges to the inversion density against compactly
supported test functions (dominated convergence). -/
lemma tendsto_integral_mul_regDensity_inv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [IsFiniteMeasure μ]
    (hφ : Integrable (measureFourier μ)) {ψ : V → ℝ} (hψ : Continuous ψ)
    (hψs : HasCompactSupport ψ) :
    Tendsto (fun c : ℝ => ∫ z, ψ z * regDensity μ c z) atTop
      (𝓝 (∫ z, ψ z * invDensity μ z)) := by
  have hψi : Integrable ψ := hψ.integrable_of_hasCompactSupport hψs
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖ψ z‖ * (((2 * Real.pi) ^ finrank ℝ V)⁻¹ * ∫ ξ, ‖measureFourier μ ξ‖)) ?_ ?_
    (hψi.norm.mul_const _) ?_
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
    exact (hψ.mul (continuous_regDensity μ hc.le)).aestronglyMeasurable
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
    refine Filter.Eventually.of_forall fun z => ?_
    rw [norm_mul, Real.norm_eq_abs (regDensity μ c z),
      abs_of_nonneg (regDensity_nonneg μ hc.le z)]
    exact mul_le_mul_of_nonneg_left (regDensity_le μ hφ hc z) (norm_nonneg _)
  · exact Filter.Eventually.of_forall fun z => (tendsto_regDensity μ hφ z).const_mul (ψ z)

open Complex in
open Module in
/-- **Fourier inversion for finite measures.**  A finite measure on `V` with integrable Fourier
transform equals Lebesgue measure with the (nonnegative, continuous) density `invDensity μ`. -/
theorem eq_withDensity_invDensity {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [IsFiniteMeasure μ]
    (hφ : Integrable (measureFourier μ)) :
    μ = volume.withDensity (fun z => ENNReal.ofReal (invDensity μ z)) := by
  set ν := volume.withDensity (fun z => ENNReal.ofReal (invDensity μ z)) with hν
  have : IsFiniteMeasureOnCompacts ν := by
    refine ⟨fun K hK => ?_⟩
    calc ν K ≤ ∫⁻ z in K, ENNReal.ofReal (((2 * Real.pi) ^ finrank ℝ V)⁻¹ *
          ∫ ξ, ‖measureFourier μ ξ‖) := by
          rw [hν, withDensity_apply _ hK.measurableSet]
          exact setLIntegral_mono measurable_const fun z _ =>
            ENNReal.ofReal_le_ofReal (invDensity_le μ hφ z)
      _ < ⊤ := by
          rw [setLIntegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  rw [hν, integral_withDensity_eq_integral_toReal_smul ((continuous_invDensity μ hφ).measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (invDensity_nonneg μ hφ _), smul_eq_mul]
  have := tendsto_nhds_unique (tendsto_integral_mul_regDensity μ f.continuous f.hasCompactSupport)
      (tendsto_integral_mul_regDensity_inv μ hφ f.continuous f.hasCompactSupport)
  simp [mul_comm (invDensity μ _)]
  exact this

open Complex in
/-- Fourier inversion on `ℝ^d`: a finite measure with integrable Fourier transform has the
density `vecInvDensity μ` with respect to Lebesgue measure. -/
theorem eq_withDensity_vecInvDensity {d : ℕ} (μ : Measure (Vec d)) [IsFiniteMeasure μ] (hφ : Integrable (vecFourier μ)) :
    μ = volume.withDensity (fun z => ENNReal.ofReal (vecInvDensity μ z)) := by
  ext S hS
  have he := (toEuclid d).measurableEmbedding
  have h1 : μ S = (μ.map (toEuclid d)) (toEuclid d '' S) := by
    rw [he.map_apply, (toEuclid d).injective.preimage_image]
  rw [h1, eq_withDensity_invDensity (μ.map (toEuclid d)) ((integrable_vecFourier_iff μ).2 hφ), withDensity_apply _ (he.measurableSet_image.2 hS), withDensity_apply _ hS]
  calc ∫⁻ a in toEuclid d '' S, ENNReal.ofReal (invDensity (μ.map (toEuclid d)) a)
      = ∫⁻ a in S, ENNReal.ofReal (invDensity (μ.map (toEuclid d)) (toEuclid d a)) :=
        ((PiLp.volume_preserving_toLp (Fin d)).setLIntegral_comp_emb he
          (fun a => ENNReal.ofReal (invDensity (μ.map (toEuclid d)) a)) S).symm
    _ = _ := setLIntegral_congr_fun hS fun z _ => by
        simp [MeasurableEquiv.toLp_apply, invDensity_eq]

open Complex in
/-- The Fourier transform of `g(y) • κ y` is the fibre representative `k̃^ξ(y)`. -/
lemma vecFourier_smul_kernel {Y : Type*} [MeasurableSpace Y] {d : ℕ} (κ : Kernel Y (Vec d)) (g : Y → ℝ≥0∞) (y : Y)
    (ξ : Vec d) : vecFourier ((g y) • κ y) ξ = fiberDensity g κ ξ y := by
  unfold vecFourier fiberDensity fiberFourier
  rw [integral_smul_measure, Complex.real_smul]

open Complex in
/-- Fibre inversion at a single `y`: the measure `g(y) π_y` equals the Lebesgue measure with
density `G(y, ·)`, and `G(y, ·) ≤ H(y)`. -/
lemma fiber_inversion_at {Y : Type*} [MeasurableSpace Y] {d : ℕ} (κ : Kernel Y (Vec d)) [IsMarkovKernel κ] (g : Y → ℝ≥0∞) (y : Y)
    (hy : g y < ⊤) (hint : Integrable (fun ξ => fiberDensity g κ ξ y)) :
    (volume : Measure (Vec d)).withDensity (fun z => fiberInversionDensity g κ (y, z)) =
        (g y) • κ y ∧
      ∀ z, fiberInversionDensity g κ (y, z) ≤ fiberHeight g κ y := by
  have : IsFiniteMeasure ((g y) • κ y) :=
    ⟨by simp [Measure.smul_apply, hy]⟩
  have hfun : vecFourier ((g y) • κ y) = fun ξ => fiberDensity g κ ξ y :=
    funext (vecFourier_smul_kernel κ g y)
  have hφ : Integrable (vecFourier ((g y) • κ y)) := by rw [hfun]; exact hint
  have hG : ∀ z, fiberInversionDensity g κ (y, z) =
      ENNReal.ofReal (vecInvDensity ((g y) • κ y) z) := by
    intro z
    simp only [fiberInversionDensity, vecInvDensity, hfun]
  refine ⟨?_, fun z => ?_⟩
  · calc (volume : Measure (Vec d)).withDensity (fun z => fiberInversionDensity g κ (y, z))
        = (volume : Measure (Vec d)).withDensity
            (fun z => ENNReal.ofReal (vecInvDensity ((g y) • κ y) z)) := by
          simp only [hG]
      _ = (g y) • κ y := (eq_withDensity_vecInvDensity ((g y) • κ y) hφ).symm
  · rw [hG]
    have hle := vecInvDensity_le ((g y) • κ y) hφ z
    refine (ENNReal.ofReal_le_ofReal hle).trans (le_of_eq ?_)
    rw [fiberHeight, ENNReal.ofReal_mul (by positivity), hfun]
    congr 1
    rw [ofReal_integral_norm_eq_lintegral_enorm hint]

open Complex in
/-- The fibre inversion density is jointly measurable in `(y, z)`. -/
lemma measurable_fiberInversionDensity {Y : Type*} [MeasurableSpace Y] {d : ℕ} {g : Y → ℝ≥0∞} (hg : Measurable g)
    (κ : Kernel Y (Vec d)) [IsSFiniteKernel κ] : Measurable (fiberInversionDensity g κ) := by
  unfold fiberInversionDensity
  refine ENNReal.measurable_ofReal.comp (measurable_const.mul (Complex.measurable_re.comp ?_))
  have hc : Continuous fun q : Vec d × Vec d =>
      cexp (I * ((vecDot q.1 q.2 : ℝ) : ℂ)) := by
    unfold vecDot
    fun_prop
  have hf : Measurable fun q : (Y × Vec d) × Vec d =>
      cexp (I * ((vecDot q.2 q.1.2 : ℝ) : ℂ)) * fiberDensity g κ q.2 q.1.1 :=
    (hc.measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).mul
      ((measurable_fiberDensity hg κ).comp (measurable_snd.prodMk
        (measurable_fst.comp measurable_fst)))
  exact (StronglyMeasurable.integral_prod_right (f := fun (p : Y × Vec d) (ξ : Vec d) =>
    cexp (I * ((vecDot ξ p.2 : ℝ) : ℂ)) * fiberDensity g κ ξ p.1)
    hf.stronglyMeasurable).measurable

open Complex in
/-- Pointwise `L^q` bound on a fibre from `G ≤ H` and `∫ G = g`. -/
lemma lintegral_rpow_le_of_le {d : ℕ} {μ : Measure (Vec d)} {G : Vec d → ℝ≥0∞} {H a : ℝ≥0∞}
    {q : ℝ} (hq : 1 < q) (hHT : H ≠ ⊤) (hG : ∀ z, G z ≤ H) (hint : ∫⁻ z, G z ∂μ = a) :
    ∫⁻ z, G z ^ q ∂μ ≤ H ^ (q - 1) * a := by
  calc ∫⁻ z, G z ^ q ∂μ ≤ ∫⁻ z, H ^ (q - 1) * G z ∂μ := by
        refine lintegral_mono fun z => ?_
        calc G z ^ q = G z ^ (q - 1) * G z := by
              conv_lhs => rw [show q = (q - 1) + 1 by ring]
              rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by linarith), ENNReal.rpow_one]
          _ ≤ H ^ (q - 1) * G z :=
              mul_le_mul_left (ENNReal.rpow_le_rpow (hG z) (by linarith)) _
    _ = H ^ (q - 1) * a := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hHT), hint]

open Complex in
/-- The final Hölder step: `∫ H^{q-1} g ≤ (∫ H^γ)^{(q-1)/γ} (∫ g^{q₁})^{1/q₁}`. -/
lemma lintegral_rpow_mul_le {Y : Type*} [MeasurableSpace Y] {m : Measure Y} {H g : Y → ℝ≥0∞} (hH : Measurable H)
    (hg : Measurable g) {q γ q₁ : ℝ} (hq : 1 < q) (hqγ : q < γ)
    (hq₁ : (q - 1) / γ + 1 / q₁ = 1) :
    ∫⁻ y, H y ^ (q - 1) * g y ∂m ≤
      (∫⁻ y, H y ^ γ ∂m) ^ ((q - 1) / γ) * (∫⁻ y, g y ^ q₁ ∂m) ^ (1 / q₁) := by
  have hq0 : 0 < q - 1 := by linarith
  have hγ0 : 0 < γ := by linarith
  set P : ℝ := γ / (q - 1) with hP
  have hP1 : 1 < P := by rw [hP, lt_div_iff₀ hq0]; linarith
  have hPinv : P⁻¹ = (q - 1) / γ := by rw [hP, inv_div]
  have hconj : P.HolderConjugate q₁ :=
    Real.holderConjugate_iff.2 ⟨hP1, by rw [hPinv, one_div] at *; exact hq₁⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq m hconj (hH.pow_const (q - 1)).aemeasurable
    hg.aemeasurable
  have h2 : ∫⁻ y, (H y ^ (q - 1)) ^ P ∂m = ∫⁻ y, H y ^ γ ∂m := by
    refine lintegral_congr fun y => ?_
    rw [← ENNReal.rpow_mul, hP, mul_div_cancel₀ _ hq0.ne']
  simp only [Pi.mul_apply, h2] at h
  rwa [one_div, hPinv] at h

open Complex in
/-- **Lemma Lemma 5.2** (Reconstruction from the marginal and the Fourier bounds).

Let `m` be a σ-finite measure on `Y`, `Γ` a finite measure on `Y × ℝ^d` whose `Y`-marginal is
`g dm`, `1 < q < γ`, `(q-1)/γ + 1/q₁ = 1` and `g ∈ L^{q₁}(m)`. Suppose that for every
`ξ ∈ ℝ^d` the complex measure `E ↦ ∫_{E × ℝ^d} e^{-i ξ·z} dΓ` has the density `k ξ ∈ L^1(m)` with
respect to `m`, and that `𝖧 = (2π)^{-d} ∫ ‖k ξ‖_{L^γ(m)} dξ < ∞`. Then `Γ` has a measurable
density `G` with respect to `m ⊗ Leb`, and `‖G‖_{L^q}^q = ∫ G^q ≤ 𝖧^{q-1} ‖g‖_{L^{q₁}(m)} < ∞`.

The paper's `Y` (a Borel subset of a Euclidean space with its Borel `σ`-algebra) is the special
case `Y = ↥S` of an arbitrary measurable space. Here `ℝ^d` is `Vec d = Fin d → ℝ` with
product Lebesgue measure and `ξ·z = vecDot ξ z`.
The hypothesis that each `k ξ` lies in `L^γ(m)` is not needed beyond `𝖧 < ∞`. -/
theorem reconstruction {Y : Type*} [MeasurableSpace Y] {d : ℕ} {m : Measure Y} [SigmaFinite m]
    (Γ : Measure (Y × Vec d)) [IsFiniteMeasure Γ] {g : Y → ℝ≥0∞} (hgm : AEMeasurable g m)
    (hΓ : Γ.fst = m.withDensity g) {q γ q₁ : ℝ} (hq : 1 < q) (hqγ : q < γ)
    (hq₁ : (q - 1) / γ + 1 / q₁ = 1) (hgL : eLpNorm g (ENNReal.ofReal q₁) m < ⊤)
    (k : Vec d → Y → ℂ)
    (hk : ∀ ξ, Integrable (k ξ) m ∧ ∀ E, MeasurableSet E →
      ∫ y in E, k ξ y ∂m = ∫ p in E ×ˢ univ,
        cexp (-((vecDot ξ p.2) * I)) ∂Γ)
    (hH : ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
      ∫⁻ ξ, eLpNorm (k ξ) (ENNReal.ofReal γ) m < ⊤) :
    ∃ G : Y × Vec d → ℝ≥0∞, Measurable G ∧ Γ = (m.prod volume).withDensity G ∧
      ∫⁻ p, G p ^ q ∂(m.prod volume) ≤
        (ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
          ∫⁻ ξ, eLpNorm (k ξ) (ENNReal.ofReal γ) m) ^ (q - 1) *
        eLpNorm g (ENNReal.ofReal q₁) m ∧
      ∫⁻ p, G p ^ q ∂(m.prod volume) < ⊤ := by
  have hae := hgm.ae_eq_mk
  rw [eLpNorm_congr_ae hae] at hgL ⊢
  have hγ1 := hq.trans hqγ
  have hγ0 : 0 < γ := by linarith
  have hq0 : 0 < q - 1 := by linarith
  have hq₁0 : 0 < q₁ := by
    by_contra hneg
    have h2 : (q - 1) / γ < 1 := by rw [div_lt_one hγ0]; linarith
    have h3 : 1 / q₁ ≤ 0 := by simp_all
    linarith
  obtain ⟨hGm, hΓG, hfib⟩ : Measurable (fiberInversionDensity (AEMeasurable.mk g hgm) Γ.condKernel) ∧
        Γ = (m.prod volume).withDensity (fiberInversionDensity (AEMeasurable.mk g hgm) Γ.condKernel) ∧
        ∀ᵐ y ∂m, (∀ z, fiberInversionDensity (AEMeasurable.mk g hgm) Γ.condKernel (y, z) ≤ fiberHeight (AEMeasurable.mk g hgm) Γ.condKernel y) ∧
          ∫⁻ z, fiberInversionDensity (AEMeasurable.mk g hgm) Γ.condKernel (y, z) = (AEMeasurable.mk g hgm) y ∧
          ∫⁻ z, fiberInversionDensity (AEMeasurable.mk g hgm) Γ.condKernel (y, z) ^ q ≤
            fiberHeight (AEMeasurable.mk g hgm) Γ.condKernel y ^ (q - 1) * (AEMeasurable.mk g hgm) y := by
    obtain ⟨hdis, -⟩ := fiber_disintegration Γ hgm.measurable_mk (hΓ.trans (withDensity_congr_ae hae)) k hk
    set κ := Γ.condKernel with hκ
    have hGm := measurable_fiberInversionDensity hgm.measurable_mk κ
    have hfib : ∀ᵐ y ∂m, volume.withDensity
          (fun z => fiberInversionDensity (AEMeasurable.mk g hgm) κ (y, z)) = ((AEMeasurable.mk g hgm) y) • κ y ∧
        ∀ z, fiberInversionDensity (AEMeasurable.mk g hgm) κ (y, z) ≤ fiberHeight (AEMeasurable.mk g hgm) κ y ∧ fiberHeight (AEMeasurable.mk g hgm) κ y < ⊤ := by
      filter_upwards [(ae_lt_top hgm.measurable_mk (lintegral_ne_top_of_fst_eq Γ (hΓ.trans (withDensity_congr_ae hae)))), ((fiber_height_minkowski Γ hgm.measurable_mk (hΓ.trans (withDensity_congr_ae hae)) k hk hγ1).2 hH)] with y hy hy2
      obtain ⟨h1, h2⟩ := fiber_inversion_at κ (AEMeasurable.mk g hgm) y hy hy2.2
      grind
    refine ⟨hGm, ?_, ?_⟩
    · ext S hS
      have hS' : ∀ y, MeasurableSet (Prod.mk y ⁻¹' S) := fun y => measurable_prodMk_left hS
      have hL : Γ S = ∫⁻ y, (AEMeasurable.mk g hgm) y * κ y (Prod.mk y ⁻¹' S) ∂m := by
        rw [congrArg (fun μ => μ S) hdis, Measure.compProd_apply hS,
          lintegral_withDensity_eq_lintegral_mul _ hgm.measurable_mk (Kernel.measurable_kernel_prodMk_left hS)]
        rfl
      have hR : ((m.prod volume).withDensity (fiberInversionDensity (AEMeasurable.mk g hgm) κ)) S =
          ∫⁻ y, ∫⁻ z in Prod.mk y ⁻¹' S, fiberInversionDensity (AEMeasurable.mk g hgm) κ (y, z) ∂volume ∂m := by
        rw [withDensity_apply _ hS, ← lintegral_indicator hS,
          lintegral_prod _ ((hGm.indicator hS).aemeasurable)]
        refine lintegral_congr fun y => ?_
        rw [← lintegral_indicator (hS' y)]
        rfl
      rw [hL, hR]
      refine lintegral_congr_ae ?_
      filter_upwards [hfib] with y ⟨h1, _⟩
      have := congrArg (fun μ => μ (Prod.mk y ⁻¹' S)) h1
      simp [withDensity_apply _ (hS' y), smul_eq_mul] at this
      exact this.symm
    · filter_upwards [hfib] with y ⟨h1, h2⟩
      have hint : ∫⁻ z, fiberInversionDensity (AEMeasurable.mk g hgm) κ (y, z) = (AEMeasurable.mk g hgm) y := by
        have := congrArg (fun μ => μ univ) h1
        simp at this
        exact this
      exact ⟨fun z => (h2 z).1, hint, lintegral_rpow_le_of_le hq (h2 0).2.ne (fun z => (h2 z).1) hint⟩
  have hmink := (fiber_height_minkowski Γ hgm.measurable_mk (hΓ.trans (withDensity_congr_ae hae)) k hk hγ1).1
  set κ := Γ.condKernel with hκ
  set H := fiberHeight (AEMeasurable.mk g hgm) κ with hHdef
  have hHm : Measurable H := measurable_fiberHeight hgm.measurable_mk κ
  have hq1 : ∀ᵐ y ∂m, ∫⁻ z, fiberInversionDensity (AEMeasurable.mk g hgm) κ (y, z) ^ q ≤ H y ^ (q - 1) * (AEMeasurable.mk g hgm) y := by
    filter_upwards [hfib] with y hy using hy.2.2
  have hbound : ∫⁻ p, fiberInversionDensity (AEMeasurable.mk g hgm) κ p ^ q ∂(m.prod volume) ≤
      (ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
        ∫⁻ ξ, eLpNorm (k ξ) (ENNReal.ofReal γ) m) ^ (q - 1) *
      eLpNorm (AEMeasurable.mk g hgm) (ENNReal.ofReal q₁) m := by
   calc ∫⁻ p, fiberInversionDensity (AEMeasurable.mk g hgm) κ p ^ q ∂(m.prod volume)
      = ∫⁻ y, ∫⁻ z, fiberInversionDensity (AEMeasurable.mk g hgm) κ (y, z) ^ q ∂volume ∂m :=
        lintegral_prod _ (hGm.pow_const q).aemeasurable
    _ ≤ _ := lintegral_mono_ae hq1
    _ ≤ _ :=
        lintegral_rpow_mul_le hHm hgm.measurable_mk hq hqγ hq₁
    _ ≤ _ := by
        have hHnorm : eLpNorm H (ENNReal.ofReal γ) m = (∫⁻ y, H y ^ γ ∂m) ^ (1 / γ) := by
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top
            hHm.aestronglyMeasurable, ENNReal.toReal_ofReal hγ0.le]
          simp
        have hgnorm : eLpNorm (AEMeasurable.mk g hgm) (ENNReal.ofReal q₁) m = (∫⁻ y, (AEMeasurable.mk g hgm) y ^ q₁ ∂m) ^ (1 / q₁) := by
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top
            hgm.measurable_mk.aestronglyMeasurable, ENNReal.toReal_ofReal hq₁0.le]
          simp
        rw [← hgnorm]
        refine mul_le_mul' ?_ le_rfl
        have : (∫⁻ y, H y ^ γ ∂m) ^ ((q - 1) / γ) = eLpNorm H (ENNReal.ofReal γ) m ^ (q - 1) := by
          rw [hHnorm, ← ENNReal.rpow_mul]
          congr 1
          field_simp
        rw [this]
        gcongr
  exact ⟨_, hGm, hΓG, hbound, lt_of_le_of_lt hbound
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq0.le hH.ne) hgL)⟩

/-- The slab restriction of `Γ`, regrouped from `(τ, (w, z))` to `((τ, w), z)`. -/
def slabRegroup (d : ℕ) : GreenCarrier d ≃ᵐ SlabBase d × Vec d :=
  MeasurableEquiv.prodAssoc.symm

/-- The slab regrouped measure `Γ.restrict (slab)` on `(SlabBase d) × ℝ^d`. -/
def slabMeasure (d : ℕ) (T : ℝ) (Γ : Measure (GreenCarrier d)) :
    Measure (SlabBase d × Vec d) :=
  (Γ.restrict (slabSet T)).map (slabRegroup d)

/-- Density transport along a measure-preserving measurable equivalence. -/
lemma eq_withDensity_of_map_eq {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (e : X ≃ᵐ Z) {ν : Measure X} {ρ : Measure Z} (he : MeasurePreserving e ν ρ)
    {Γ' : Measure X} {G' : Z → ℝ≥0∞} (hG : Γ'.map e = ρ.withDensity G') :
    Γ' = ν.withDensity (fun x => G' (e x)) := by
  ext B hB
  have h1 : Γ' B = (Γ'.map e) (e.symm ⁻¹' B) := by
    rw [e.map_apply]
    congr 1
    ext x
    simp
  have hB' : MeasurableSet (e.symm ⁻¹' B) := e.symm.measurable hB
  rw [h1, hG, withDensity_apply _ hB', withDensity_apply _ hB]
  have := he.setLIntegral_comp_preimage_emb e.measurableEmbedding G' (e.symm ⁻¹' B)
  rw [← this]
  congr 2
  ext x
  simp

/-- The regrouping carries Lebesgue measure on the slab to `slabBase ⊗ Leb`. -/
lemma measurePreserving_slabRegroup (d : ℕ) (T : ℝ) :
    MeasurePreserving (slabRegroup d) ((greenLebesgue d).restrict (slabSet T))
      ((slabBase d T).prod volume) := by
  have h : (greenLebesgue d).restrict (slabSet T) =
      ((elapsedVolume ⊤).restrict (slabTimeSet T)).prod
        (volume : Measure (EvolutionAmbientState d)) := by
    unfold greenLebesgue slabSet
    have := Measure.prod_restrict (μ := elapsedVolume ⊤)
      (ν := (volume : Measure (EvolutionAmbientState d))) (slabTimeSet T) univ
    rw [Measure.restrict_univ, Set.prod_univ] at this
    exact this.symm
  rw [h]
  exact (measurePreserving_prodAssoc _ _ _).symm

/-- Total mass of the regrouped slab measure. -/
lemma slabMeasure_univ {d : ℕ} (T : ℝ) (Γ : Measure (GreenCarrier d)) :
    slabMeasure d T Γ univ = Γ (slabSet T) := by
  unfold slabMeasure
  rw [MeasurableEquiv.map_apply, preimage_univ, Measure.restrict_apply MeasurableSet.univ,
    univ_inter]

/-- The preimage of a base set under the regrouping, intersected with the slab. -/
lemma regroup_preimage_prod {d : ℕ} (T : ℝ) (E : Set (SlabBase d)) :
    (slabRegroup d) ⁻¹' (E ×ˢ (univ : Set (Vec d))) ∩ slabSet T =
      {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} := by
  ext p
  simp [slabRegroup, slabSet, slabTimeSet, MeasurableEquiv.prodAssoc, and_comm]

/-- The marginal identity of Lemma 5.1 for the regrouped slab measure. -/
lemma slabMeasure_fst {d : ℕ} (T : ℝ) (Γ : Measure (GreenCarrier d))
    (g : SlabBase d → ℝ≥0∞)
    (hg : ∀ E : Set (SlabBase d), MeasurableSet E →
      Γ {p | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} =
        ∫⁻ y in E, g y ∂slabBase d T) :
    (slabMeasure d T Γ).fst = (slabBase d T).withDensity g := by
  ext E hE
  rw [Measure.fst_apply hE, withDensity_apply _ hE]
  unfold slabMeasure
  rw [MeasurableEquiv.map_apply, Measure.restrict_apply
    ((slabRegroup d).measurable (measurable_fst hE)), ← hg E hE,
    ← regroup_preimage_prod T E]
  congr 2
  ext p
  simp [slabRegroup, MeasurableEquiv.prodAssoc]

/-- The Fourier-marginal identity of Lemma 5.1 for the regrouped slab measure. -/
lemma slabMeasure_fourier {d : ℕ} (T : ℝ) (Γ : Measure (GreenCarrier d))
    (ξ : Vec d) (k : SlabBase d → ℂ)
    (hk : ∀ E : Set (SlabBase d), MeasurableSet E →
      ∫ y in E, k y ∂slabBase d T =
        ∫ p in {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T},
          Complex.exp (-((vecDot ξ p.2.2 : ℝ) * Complex.I)) ∂Γ)
    (E : Set (SlabBase d)) (hE : MeasurableSet E) :
    ∫ y in E, k y ∂slabBase d T =
      ∫ p in E ×ˢ (univ : Set (Vec d)),
        Complex.exp (-((vecDot ξ p.2 : ℝ) * Complex.I)) ∂slabMeasure d T Γ := by
  rw [hk E hE]
  unfold slabMeasure
  rw [MeasureTheory.setIntegral_map_equiv, Measure.restrict_restrict
    ((slabRegroup d).measurable (hE.prod MeasurableSet.univ)), regroup_preimage_prod T E]
  rfl

lemma slab_d_pos {d : ℕ} {q : ℝ} (hq : 1 < q) (hqd : q < 1 + 1 / (d : ℝ)) : 0 < (d : ℝ) := by
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h
    simp at hqd
    linarith
  · exact_mod_cast h

lemma slabGamma0_eq {d : ℕ} (hd : 0 < (d : ℝ)) : slabGamma0 d = 1 + 1 / (d : ℝ) := by
  unfold slabGamma0
  field_simp

lemma slab_q_lt_gamma {d : ℕ} {q : ℝ} (hq : 1 < q) (hqd : q < 1 + 1 / (d : ℝ)) :
    q < slabGamma d q ∧ slabGamma d q < slabGamma0 d := by
  have hd := slab_d_pos hq hqd
  unfold slabGamma
  rw [slabGamma0_eq hd]
  constructor <;> linarith [hqd]

lemma slab_gamma_one_lt {d : ℕ} {q : ℝ} (hq : 1 < q) (hqd : q < 1 + 1 / (d : ℝ)) : 1 < slabGamma d q :=
  hq.trans (slab_q_lt_gamma hq hqd).1

lemma slab_hq₁ {d : ℕ} {q : ℝ} (hq : 1 < q) (hqd : q < 1 + 1 / (d : ℝ)) :
    (q - 1) / slabGamma d q + 1 / slabQ1 d q = 1 := by
  have hγ := slab_gamma_one_lt hq hqd
  have h0 : slabGamma d q - q + 1 ≠ 0 := by linarith [(slab_q_lt_gamma hq hqd).1]
  unfold slabQ1
  field_simp
  ring

lemma slab_q1_bounds {d : ℕ} {q : ℝ} (hq : 1 < q) (hqd : q < 1 + 1 / (d : ℝ)) :
    1 ≤ slabQ1 d q ∧ slabQ1 d q ≤ slabGamma0 d := by
  have hd := slab_d_pos hq hqd
  have hγ := slab_gamma_one_lt hq hqd
  have hlt := (slab_q_lt_gamma hq hqd).1
  have hpos : 0 < slabGamma d q - q + 1 := by linarith
  unfold slabQ1
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos, slabGamma0_eq hd]
    have h1 : (d : ℝ) * (q - 1) < 1 := by
      have := mul_lt_mul_of_pos_left (sub_lt_sub_right hqd 1) hd
      rw [show 1 + 1 / (d : ℝ) - 1 = 1 / (d : ℝ) by ring, mul_one_div_cancel hd.ne'] at this
      exact this
    have h2 : (d : ℝ) * (1 + 1 / (d : ℝ)) = d + 1 := by field_simp
    have h3 : slabGamma d q ≤ (1 + 1 / (d : ℝ)) * (slabGamma d q - q + 1) := by
      have : (d : ℝ) * slabGamma d q ≤ (d + 1) * (slabGamma d q - q + 1) := by
        nlinarith
      have h4 : (1 + 1 / (d : ℝ)) * (slabGamma d q - q + 1) =
          ((d : ℝ) + 1) * (slabGamma d q - q + 1) / d := by field_simp
      rw [h4, le_div_iff₀ hd]
      linarith
    exact h3

/-- The power of `T` in Proposition 5.3. -/
lemma slab_exponent {d : ℕ} {q : ℝ} (hq : 1 < q) (hqd : q < 1 + 1 / (d : ℝ)) :
    (q - 1) * (slabBeta d (slabGamma d q) - 3 * (d : ℝ) / 2) +
        slabBeta d (slabQ1 d q) = 1 - 2 * d * (q - 1) := by
  have hγ0 : slabGamma d q ≠ 0 := by linarith [slab_gamma_one_lt hq hqd]
  have hq1 := slab_hq₁ hq hqd
  have hq10 : slabQ1 d q ≠ 0 := by
    intro h; rw [h] at hq1; simp at hq1
    have : (q - 1) / slabGamma d q < 1 := by
      rw [div_lt_one (by linarith [slab_gamma_one_lt hq hqd])]
      linarith [(slab_q_lt_gamma hq hqd).1]
    linarith
  unfold slabBeta
  have key : ((d : ℝ) + 2) / (2 * slabGamma d q) * (q - 1) +
      ((d : ℝ) + 2) / (2 * slabQ1 d q) = ((d : ℝ) + 2) / 2 := by
    have : ((d : ℝ) + 2) / (2 * slabGamma d q) * (q - 1) +
        ((d : ℝ) + 2) / (2 * slabQ1 d q) =
        ((d : ℝ) + 2) / 2 * ((q - 1) / slabGamma d q + 1 / slabQ1 d q) := by
      field_simp
    rw [this, hq1, mul_one]
  nlinarith [key]

/-- The two slab factors combine, including an exponential factor of rate `k`. -/
lemma slab_arith (a b : ℝ≥0) (M : ℝ≥0∞) {T e₁ e₂ s q k : ℝ} (hT : 0 < T) (hq : 1 < q)
    (hs : (q - 1) * e₁ + e₂ = s) :
    ((a : ℝ≥0∞) * M * ENNReal.ofReal (T ^ e₁ * Real.exp (-k * T))) ^ (q - 1) *
        ((b : ℝ≥0∞) * M * ENNReal.ofReal (T ^ e₂)) =
      ((a ^ (q - 1) * b : ℝ≥0) : ℝ≥0∞) * M ^ q *
        ENNReal.ofReal (T ^ s * Real.exp (-(k * (q - 1)) * T)) := by
  have hq0 : 0 ≤ q - 1 := by linarith
  have hT1 := (Real.rpow_pos_of_pos hT e₁).le
  have hT2 := (Real.rpow_pos_of_pos hT e₂).le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq0, ENNReal.mul_rpow_of_nonneg _ _ hq0,
    ← ENNReal.coe_rpow_of_nonneg _ hq0, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0,
    Real.mul_rpow hT1 (Real.exp_pos _).le, ← Real.rpow_mul hT.le, ← Real.exp_mul, ENNReal.coe_mul]
  have hMq : M ^ q = M ^ (q - 1) * M := by
    conv_lhs => rw [show q = (q - 1) + 1 by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ hq0 zero_le_one, ENNReal.rpow_one]
  have hTs : ENNReal.ofReal (T ^ (e₁ * (q - 1)) * Real.exp (-k * T * (q - 1))) *
      ENNReal.ofReal (T ^ e₂) = ENNReal.ofReal (T ^ s * Real.exp (-(k * (q - 1)) * T)) := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_right_comm, ← Real.rpow_add hT]
    congr 3 <;> linarith
  rw [hMq, ← hTs]
  ring

/-- **Conditional Proposition 5.3 (case W).**  If the Green measure `Γ_μ^∞` has the outputs
`SlabFourierBounds` of Lemma 5.1 on the slab `(T,2T)`, then for `1 < q < 1 + 1/d` it has
a Lebesgue density `G` on `(T,2T) × ℝ^d × ℝ^d` with
`‖G‖_{L^q}^q ≤ C_q M^q T^{1-2d(q-1)}`, where `C_q = slabConstant d q C` depends only on `d`, `q`
and the constants `C_γ` of Lemma 5.1. The only premise besides the Green measure
`hΓ` ((2.6)) is `hbounds`, which Lemma 5.1 must discharge. -/
theorem slab_density_of_fourier_marginals {d : ℕ} (C : ℝ → ℝ≥0) (c : ℝ)
    (K : MovingFiberKernel (wholeSpace d) (fun _ => 0)) (σ₀ : ℝ)
    (μ : Measure (EvolutionState (wholeSpace d) (fun _ => 0) σ₀))
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d)) (hΓ : IsGreenMeasure K σ₀ ⊤ μ Γ)
    {q T : ℝ} (hq : 1 < q) (hqd : q < 1 + 1 / d) (hT : 0 < T)
    (hbounds : SlabFourierBounds d C c (μ univ) T Γ) :
    ∃ G , Measurable G ∧
      Γ.restrict (slabSet T) = ((greenLebesgue d).restrict (slabSet T)).withDensity G ∧
      ∫⁻ p in slabSet T, G p ^ q ∂greenLebesgue d ≤
        (slabConstant d q C) * μ univ ^ q *
          ENNReal.ofReal (T ^ (1 - 2 * d * (q - 1)) * Real.exp (-(c * (q - 1)) * T)) := by
  obtain ⟨⟨g, hgm, hgmarg, hgnorm⟩, ⟨k, hk, hkb⟩⟩ := hbounds
  have hq0 : 0 ≤ q - 1 := by linarith
  obtain ⟨hqγ, hγ0⟩ := slab_q_lt_gamma hq hqd
  obtain ⟨hq1a, hq1b⟩ := slab_q1_bounds hq hqd
  have hγ1 := (slab_gamma_one_lt hq hqd).le
  have hMfin : μ univ < ⊤ := measure_lt_top μ _
  have hfin : IsFiniteMeasure (slabMeasure d T Γ) := ⟨by
    rw [slabMeasure_univ]
    exact (green_slab_le K σ₀ μ Γ hΓ hT).trans_lt
      (ENNReal.mul_lt_top hMfin ENNReal.ofReal_lt_top)⟩
  have hgn := hgnorm (slabQ1 d q) hq1a hq1b
  have hgL :=
    hgn.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hMfin)
      ENNReal.ofReal_lt_top)
  have hkγ := hkb (slabGamma d q) hγ1 hγ0.le
  have hH :=
    hkγ.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hMfin)
      ENNReal.ofReal_lt_top)
  obtain ⟨G', hG'm, hΓG', hbd, -⟩ := reconstruction
    (slabMeasure d T Γ) hgm.aemeasurable (slabMeasure_fst T Γ g hgmarg) hq hqγ (slab_hq₁ hq hqd) hgL k
    (fun ξ => ⟨(hk ξ).1, slabMeasure_fourier T Γ ξ (k ξ) (hk ξ).2⟩) hH
  refine ⟨fun p => G' (slabRegroup d p), hG'm.comp (slabRegroup d).measurable,
    eq_withDensity_of_map_eq (slabRegroup d) (measurePreserving_slabRegroup d T) hΓG', ?_⟩
  calc ∫⁻ p in slabSet T, G' (slabRegroup d p) ^ q ∂greenLebesgue d
      = ∫⁻ y, G' y ^ q ∂((slabBase d T).prod volume) :=
        (measurePreserving_slabRegroup d T).lintegral_comp_emb
          (slabRegroup d).measurableEmbedding (fun y => G' y ^ q)
    _ ≤ _ := hbd
    _ ≤ ((C (slabGamma d q)) * μ univ *
          ENNReal.ofReal (T ^ (slabBeta d (slabGamma d q) - 3 * d / 2) * Real.exp (-c * T))) ^ (q - 1) *
        ((C (slabQ1 d q)) * μ univ * ENNReal.ofReal (T ^ slabBeta d (slabQ1 d q))) :=
        mul_le_mul' (ENNReal.rpow_le_rpow hkγ hq0) hgn
    _ = _ := by
        rw [slab_arith _ _ _ hT hq (slab_exponent hq hqd)]
        rfl

lemma measurableEmbedding_elapsedInclusion {T S : ℝ≥0∞} (hTS : T ≤ S) :
    MeasurableEmbedding (elapsedInclusion hTS) := by
  have hT : MeasurableEmbedding (Subtype.val : ElapsedTime T → ℝ) :=
    MeasurableEmbedding.subtype_coe (measurableSet_elapsedTime T)
  refine ⟨?_, measurable_elapsedInclusion hTS, ?_⟩
  · intro a b hab
    exact Subtype.ext (by simpa [elapsedInclusion] using congrArg Subtype.val hab)
  · intro B hB
    have : elapsedInclusion hTS '' B = (Subtype.val : ElapsedTime S → ℝ) ⁻¹'
        ((Subtype.val : ElapsedTime T → ℝ) '' B) := by
      ext τ
      constructor
      · rintro ⟨σ, hσ, rfl⟩
        exact ⟨σ, hσ, rfl⟩
      · rintro ⟨σ, hσ, h⟩
        exact ⟨σ, hσ, Subtype.ext h⟩
    rw [this]
    exact measurable_subtype_coe (hT.measurableSet_image.2 hB)

lemma measurableEmbedding_horizonInclusion (d : ℕ) (S : ℝ≥0∞) :
    MeasurableEmbedding (horizonInclusion d S) :=
  (measurableEmbedding_elapsedInclusion (le_top : S ≤ ⊤)).prodMap MeasurableEmbedding.id

/-- Density transport along a measurable embedding. -/
lemma eq_withDensity_of_map_eq_emb {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {f : X → Z} (hf : MeasurableEmbedding f) {ν Γ' : Measure X} {G' : Z → ℝ≥0∞}
    (h : Γ'.map f = (ν.map f).withDensity G') :
    Γ' = ν.withDensity (fun x => G' (f x)) := by
  ext B hB
  have h1 : Γ' B = (Γ'.map f) (f '' B) := by
    rw [hf.map_apply, Set.preimage_image_eq _ hf.injective]
  rw [h1, h, withDensity_apply _ (hf.measurableSet_image.2 hB), withDensity_apply _ hB]
  exact ((MeasurePreserving.mk hf.measurable rfl).setLIntegral_comp_emb hf G' B).symm

/-- Lebesgue measure on the finite carrier pushes forward to the time-restricted one. -/
lemma map_horizonInclusion_lebesgue (d : ℕ) (S : ℝ≥0∞) :
    ((elapsedVolume S).prod (volume : Measure (EvolutionAmbientState d))).map
        (horizonInclusion d S) =
      (greenLebesgue d).restrict {p | ENNReal.ofReal p.1.1 < S} := by
  have h1 := Measure.map_prod_map (elapsedVolume S) (volume : Measure (EvolutionAmbientState d))
    (measurable_elapsedInclusion (le_top : S ≤ ⊤)) measurable_id
  rw [Measure.map_id, elapsedInclusion_map] at h1
  have h2 := Measure.prod_restrict (μ := elapsedVolume ⊤)
    (ν := (volume : Measure (EvolutionAmbientState d))) {τ : ElapsedTime ⊤ | ENNReal.ofReal τ.1 < S}
    univ
  rw [Measure.restrict_univ, Set.prod_univ] at h2
  have h3 : (greenLebesgue d).restrict {p | ENNReal.ofReal p.1.1 < S} =
      ((elapsedVolume ⊤).restrict {τ : ElapsedTime ⊤ | ENNReal.ofReal τ.1 < S}).prod
        (volume : Measure (EvolutionAmbientState d)) := h2.symm
  rw [h3]
  exact h1.symm

/-- `∫_0^S T^{-1} (K T^δ) dT = K S^δ / δ`. -/
lemma lintegral_inv_mul_rpow {S δ : ℝ} (hS : 0 < S) (hδ : 0 < δ) (K : ℝ≥0∞) :
    ∫⁻ T in Ioc 0 S, ENNReal.ofReal T⁻¹ * (K * ENNReal.ofReal (T ^ δ)) =
      K * ENNReal.ofReal (S ^ δ / δ) := by
  have h1 : ∀ T ∈ Ioc 0 S, ENNReal.ofReal T⁻¹ * (K * ENNReal.ofReal (T ^ δ)) =
      K * ENNReal.ofReal (T ^ (δ - 1)) := by
    intro T hT
    have hT0 : 0 < T := hT.1
    have : T ^ (δ - 1) = T⁻¹ * T ^ δ := by
      rw [Real.rpow_sub hT0, Real.rpow_one]; field_simp
    rw [this, ENNReal.ofReal_mul (inv_nonneg.2 hT0.le), mul_left_comm]
  have hmeas : Measurable fun x : ℝ => ENNReal.ofReal (x ^ (δ - 1)) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  rw [setLIntegral_congr_fun measurableSet_Ioc h1, lintegral_const_mul K hmeas]
  congr 1
  have hint : IntegrableOn (fun T : ℝ => T ^ (δ - 1)) (Ioc 0 S) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := S)
      (by linarith : -1 < δ - 1)).1
    simpa [Set.uIoc_of_le hS.le] using this
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun T hT =>
      (Real.rpow_pos_of_pos hT.1 _).le))]
  congr 1
  rw [← intervalIntegral.integral_of_le hS.le, integral_rpow (Or.inl (by linarith))]
  have : δ - 1 + 1 = δ := by ring
  rw [this, Real.zero_rpow hδ.ne']
  ring

lemma greenDelta_pos {d : ℕ} {q : ℝ} (hq : 1 < q) (hqd : q < 1 + 1 / (2 * (d : ℝ))) :
    0 < greenDelta d q := by
  have hd : 0 < (d : ℝ) := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hqd; linarith
    · exact_mod_cast h
  unfold greenDelta
  have h1 : q - 1 < 1 / (2 * (d : ℝ)) := by linarith
  rw [lt_div_iff₀ (by positivity)] at h1
  linarith

/-- The final `ℝ≥0∞` arithmetic: `(c₁ · M^q · (log 2)⁻¹ · S^δ/δ)^{1/q} = C_g · M · S^{δ/q}`. -/
lemma green_arith (a : ℝ≥0) (M : ℝ≥0∞) {S δ q : ℝ} (hS : 0 < S) (hδ : 0 < δ) (hq : 1 < q) :
    ((a : ℝ≥0∞) * M ^ q * (ENNReal.ofReal (Real.log 2))⁻¹ * ENNReal.ofReal (S ^ δ / δ)) ^
        (1 / q) =
      ((a : ℝ≥0∞) * (ENNReal.ofReal (Real.log 2))⁻¹ * ENNReal.ofReal (1 / δ)) ^ (1 / q) * M *
        ENNReal.ofReal (S ^ (δ / q)) := by
  have hq0 : 0 < q := by linarith
  have h1q : 0 ≤ 1 / q := by positivity
  have hS1 : 0 ≤ S ^ δ := (Real.rpow_pos_of_pos hS _).le
  have e1 : ENNReal.ofReal (S ^ δ / δ) = ENNReal.ofReal (1 / δ) * ENNReal.ofReal (S ^ δ) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have e2 : ENNReal.ofReal (S ^ (δ / q)) = ENNReal.ofReal (S ^ δ) ^ (1 / q) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hS1 h1q, ← Real.rpow_mul hS.le]
    congr 2
    ring
  have e3 : (M ^ q) ^ (1 / q) = M := by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  calc ((a : ℝ≥0∞) * M ^ q * (ENNReal.ofReal (Real.log 2))⁻¹ * ENNReal.ofReal (S ^ δ / δ)) ^
        (1 / q)
      = (((a : ℝ≥0∞) * (ENNReal.ofReal (Real.log 2))⁻¹ * ENNReal.ofReal (1 / δ)) * M ^ q *
          ENNReal.ofReal (S ^ δ)) ^ (1 / q) := by
        rw [e1]; congr 1; ring
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1q, ENNReal.mul_rpow_of_nonneg _ _ h1q, e3, e2]

end KineticAleksandrovChallenge
