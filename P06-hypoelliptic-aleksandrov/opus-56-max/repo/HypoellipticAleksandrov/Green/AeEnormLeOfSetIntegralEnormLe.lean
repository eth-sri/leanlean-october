module

public import HypoellipticAleksandrov.Definitions
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Occupation.GreenPhase
public import HypoellipticAleksandrov.Evolution.KineticAffineScalingPointPointInv
public import Mathlib.Probability.Kernel.RadonNikodym
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.MeasureTheory.Measure.Prod
public import HypoellipticAleksandrov.Decay.FourierKernelComposition
public import HypoellipticAleksandrov.Occupation.ElapsedQuery
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace KineticAleksandrovChallenge

lemma integrable_phase_finite {W : Type*} [MeasurableSpace W] (ν : Measure W) [IsFiniteMeasure ν]
    (ph : W → ℂ) (hph : Measurable ph) (hph1 : ∀ y, ‖ph y‖ = 1) : Integrable ph ν :=
  Integrable.mono' (integrable_const (1 : ℝ)) hph.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun w => (hph1 w).le))

lemma measurable_greenPhase {d : ℕ} (ξ : Vec d) : Measurable (greenPhase d ξ) := by
  unfold greenPhase vecDot
  fun_prop

lemma greenPhase_eq {d : ℕ} (ξ : Vec d) (τ : ElapsedTime ⊤) (w : EvolutionAmbientState d) :
    greenPhase d ξ (τ, w) = fourierPhase ξ 0 w := by
  unfold greenPhase fourierPhase
  rw [sub_zero, neg_mul, mul_comm]

lemma norm_greenPhase {d : ℕ} (ξ : Vec d) (p : GreenCarrier d) : ‖greenPhase d ξ p‖ = 1 := by
  rw [greenPhase_eq ξ p.1 p.2]
  exact norm_fourierPhase ξ 0 p.2

/-- The positive weight `w(τ, y) = exp(-|y|^{2/3})` making `w · slabBase` finite. -/
def slabWeight (d : ℕ) (y : SlabBase d) : ℝ≥0∞ := decayProfile d 1 y.2

/-- The finite reference measure `m' = w · slabBase`. -/
def slabRef (d : ℕ) (T : ℝ) : Measure (SlabBase d) := (slabBase d T).withDensity (slabWeight d)

/-- The `ℝ≥0∞`-valued density `ofReal (F (e^{-iξ·z'}))` on the Green carrier. -/
def phaseDensity (d : ℕ) (F : ℂ → ℝ) (ξ : Vec d) (p : GreenCarrier d) : ℝ≥0∞ :=
  ENNReal.ofReal (F (greenPhase d ξ p))

/-- The kernel `ξ ↦` pushforward of `φ_ξ`-channel `F` times `Γ|slab` to the slab base. -/
def phaseKernel (d : ℕ) (T : ℝ) (Γ : Measure (GreenCarrier d)) [IsFiniteMeasure
    (Γ.restrict (slabSet T))] (F : ℂ → ℝ) : Kernel (Vec d) (SlabBase d) :=
  (Kernel.withDensity (Kernel.const (Vec d) (Γ.restrict (slabSet T)))
    (phaseDensity d F)).map (fun p => (p.1, p.2.1))

/-- The slab set of a measurable `E ⊆ SlabBase`. -/
lemma slabPreimage_eq {d : ℕ} (T : ℝ) (E : Set (SlabBase d)) :
    {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} =
      (fun p : GreenCarrier d => (p.1, p.2.1)) ⁻¹' E ∩ slabSet T := by
  ext p; simp [slabSet, slabTimeSet]

lemma measurable_greenPhase_joint (d : ℕ) :
    Measurable (fun x : Vec d × GreenCarrier d => greenPhase d x.1 x.2) := by
  unfold greenPhase vecDot
  fun_prop

lemma measurable_phaseDensity {d : ℕ} {F : ℂ → ℝ} (hF : Measurable F) :
    Measurable (Function.uncurry (phaseDensity d F)) :=
  ENNReal.measurable_ofReal.comp (hF.comp (measurable_greenPhase_joint d))

lemma phaseKernel_apply {d : ℕ} {T : ℝ} {Γ : Measure (GreenCarrier d)} [IsFiniteMeasure (Γ.restrict (slabSet (d := d) T))] {F : ℂ → ℝ} (hF : Measurable F) (ξ : Vec d) {E : Set (SlabBase d)}
    (hE : MeasurableSet E) :
    phaseKernel d T Γ F ξ E =
      ∫⁻ p in {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T},
        phaseDensity d F ξ p ∂Γ := by
  have hπ : Measurable (fun p : GreenCarrier d => (p.1, p.2.1)) := by fun_prop
  unfold phaseKernel
  rw [Kernel.map_apply' _ hπ _ hE, Kernel.withDensity_apply' _ (measurable_phaseDensity hF),
    Kernel.const_apply, Measure.restrict_restrict (hπ hE), slabPreimage_eq T E, inter_comm]

lemma measurable_slabWeight (d : ℕ) : Measurable (slabWeight d) :=
  (measurable_decayProfile d 1).comp measurable_snd

lemma slabWeight_pos {d : ℕ} (y : SlabBase d) : 0 < slabWeight d y :=
  ENNReal.ofReal_pos.2 (Real.exp_pos _)

lemma isFiniteMeasure_slabRef {d : ℕ} (hd : 0 < d) {T : ℝ} (hT : 0 < T) :
    IsFiniteMeasure (slabRef d T) := by
  refine ⟨?_⟩
  rw [slabRef, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h : ∫⁻ y, slabWeight d y ∂slabBase d T =
      (∫⁻ _τ : ElapsedTime ⊤, (1 : ℝ≥0∞) ∂(elapsedVolume ⊤).restrict (slabTimeSet T)) *
        ∫⁻ ζ, decayProfile d 1 ζ := by
    unfold slabBase slabWeight
    have := lintegral_prod_mul (μ := (elapsedVolume ⊤).restrict (slabTimeSet T))
      (ν := (volume : Measure (Vec d))) (f := fun _ => (1 : ℝ≥0∞))
      (g := decayProfile d 1) aemeasurable_const (measurable_decayProfile d 1).aemeasurable
    simpa only [one_mul] using this
  rw [h, lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    elapsedVolume_slabTimeSet hT]
  exact ENNReal.mul_lt_top (by simp)
    (lintegral_decayProfile_lt_top hd one_pos)

lemma phaseKernel_le {d : ℕ} {T : ℝ} {Γ : Measure (GreenCarrier d)} [IsFiniteMeasure (Γ.restrict (slabSet (d := d) T))] {F : ℂ → ℝ} (hF : Measurable F) (hFb : ∀ z : ℂ, ‖z‖ = 1 → F z ≤ 1) (ξ : Vec d)
    {E : Set (SlabBase d)} (hE : MeasurableSet E) :
    phaseKernel d T Γ F ξ E ≤
      Γ {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} := by
  rw [phaseKernel_apply hF ξ hE]
  calc ∫⁻ p in {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T},
        phaseDensity d F ξ p ∂Γ
      ≤ ∫⁻ _p in {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T}, 1 ∂Γ := by
        refine lintegral_mono (fun p => ?_)
        unfold phaseDensity
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hFb _ (norm_greenPhase ξ p))
    _ = _ := by rw [setLIntegral_const, one_mul]

/-- **One real channel.**  A jointly measurable family `r^ξ ≥ 0` of densities, on the slab base,
of the measures `E ↦ ∫_{S_E} ofReal (F (e^{-iξ·z'})) dΓ`. -/
theorem exists_channel {d : ℕ} {T : ℝ} {Γ : Measure (GreenCarrier d)} [IsFiniteMeasure (Γ.restrict (slabSet (d := d) T))] {F : ℂ → ℝ} (hd : 0 < d) (hT : 0 < T) (hF : Measurable F)
    (hFb : ∀ z , ‖z‖ = 1 → F z ≤ 1) (g : SlabBase d → ℝ≥0∞)
    (hg : ∀ E : Set (SlabBase d), MeasurableSet E →
      Γ {p | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} = ∫⁻ y in E, g y ∂slabBase d T) :
    ∃ r , Measurable (Function.uncurry r) ∧ ∀ ξ, Integrable (r ξ) (slabBase d T) ∧ ∀ E , MeasurableSet E →
        ∫ y in E, r ξ y ∂slabBase d T =
          (∫⁻ p in {p | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T},
            ENNReal.ofReal (F (greenPhase d ξ p)) ∂Γ).toReal := by
  have hmfin := isFiniteMeasure_slabRef hd hT
  have phaseKernel_isFiniteKernel : IsFiniteKernel (phaseKernel d T Γ F) := by
    have h : IsFiniteKernel (Kernel.withDensity (Kernel.const (Vec d) (Γ.restrict (slabSet T)))
        (phaseDensity d F)) := by
      refine Kernel.isFiniteKernel_withDensity_of_bounded _ ENNReal.one_ne_top
        (fun ξ p => ?_)
      unfold phaseDensity
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hFb _ (norm_greenPhase ξ p))
    unfold phaseKernel
    infer_instance
  have hκfin := phaseKernel_isFiniteKernel
  set κ := phaseKernel d T Γ F with hκ
  let η := Kernel.const (Vec d) (slabRef d T)
  have hac : ∀ ξ, κ ξ ≪ η ξ := by
    intro ξ s hs
    rw [Kernel.const_apply] at hs
    obtain ⟨t, hst, ht, hnull⟩ := exists_measurable_superset_of_null hs
    refine measure_mono_null hst ?_
    have h1 : slabBase d T t = 0 := by
      rw [slabRef, withDensity_apply _ ht] at hnull
      have h2 := (lintegral_eq_zero_iff' (measurable_slabWeight d).aemeasurable).1 hnull
      have h3 :=
        h2.mono (fun x hx => (slabWeight_pos x).ne' hx)
      rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at h3
      simp_all
    have h2 := phaseKernel_le (T := T) (Γ := Γ) hF hFb ξ ht
    rw [hg t ht, setLIntegral_measure_zero _ _ h1] at h2
    exact nonpos_iff_eq_zero.1 h2
  have hset : ∀ ξ E, MeasurableSet E →
      ∫⁻ y in E, slabWeight d y * κ.rnDeriv η ξ y ∂slabBase d T = κ ξ E := by
    intro ξ E hE
    have hr : Measurable (fun y => κ.rnDeriv η ξ y) :=
      (Kernel.measurable_rnDeriv κ η).comp (measurable_const.prodMk measurable_id)
    have h1 := setLIntegral_withDensity_eq_setLIntegral_mul (slabBase d T)
      (measurable_slabWeight d) hr hE
    have h2 := Kernel.setLIntegral_rnDeriv (hac ξ) hE
    rw [Kernel.const_apply] at h2
    exact h1.symm.trans h2
  refine ⟨fun ξ y => (slabWeight d y * κ.rnDeriv η ξ y).toReal, ?_,
    fun ξ => ?_⟩
  · exact ENNReal.measurable_toReal.comp (((measurable_slabWeight d).comp measurable_snd).mul
      (Kernel.measurable_rnDeriv κ η))
  · have hmeas : Measurable (fun y => slabWeight d y * κ.rnDeriv η ξ y) :=
      (measurable_slabWeight d).mul ((Kernel.measurable_rnDeriv κ η).comp (measurable_const.prodMk measurable_id))
    have hfin : ∫⁻ y, slabWeight d y * κ.rnDeriv η ξ y ∂slabBase d T ≠ ⊤ := by
      have := hset ξ univ MeasurableSet.univ
      rw [Measure.restrict_univ] at this
      rw [this]
      simp
    refine ⟨integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hfin, fun E hE => ?_⟩
    have hfinE : ∫⁻ y in E, slabWeight d y * κ.rnDeriv η ξ y ∂slabBase d T ≠ ⊤ := by
      rw [hset ξ E hE]; simp
    rw [integral_toReal hmeas.aemeasurable (ae_lt_top hmeas hfinE), hset ξ E hE,
      hκ, phaseKernel_apply hF ξ hE]
    rfl

/-- **A jointly Borel family of Fourier densities.**  For every `ξ` the function `k^ξ` is a density
of the complex measure `E ↦ ∫_{(τ,w)∈E, T<τ<2T} e^{-iξ·z'} dΓ`, and `(ξ, y) ↦ k^ξ(y)` is Borel. -/
theorem exists_measurable_fourier_family {d : ℕ} (hd : 0 < d) {T : ℝ} (hT : 0 < T)
    (Γ : Measure (GreenCarrier d)) [IsFiniteMeasure (Γ.restrict (slabSet T))]
    (g : SlabBase d → ℝ≥0∞)
    (hg : ∀ E : Set (SlabBase d), MeasurableSet E →
      Γ {p | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} = ∫⁻ y in E, g y ∂slabBase d T) :
    ∃ k , Measurable (Function.uncurry k) ∧
      ∀ ξ, Integrable (k ξ) (slabBase d T) ∧ ∀ E , MeasurableSet E →
        ∫ y in E, k ξ y ∂slabBase d T =
          ∫ p in {p | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T},
            greenPhase d ξ p ∂Γ := by
  obtain ⟨r1, hm1, h1⟩ := exists_channel hd hT
    Complex.measurable_re (fun z hz => (le_abs_self _).trans ((Complex.abs_re_le_norm z).trans hz.le)) g hg
  obtain ⟨r2, hm2, h2⟩ := exists_channel hd hT
    Complex.measurable_re.neg (fun z hz => (neg_le_abs _).trans ((Complex.abs_re_le_norm z).trans hz.le)) g hg
  obtain ⟨r3, hm3, h3⟩ := exists_channel hd hT
    Complex.measurable_im (fun z hz => (le_abs_self _).trans ((Complex.abs_im_le_norm z).trans hz.le)) g hg
  obtain ⟨r4, hm4, h4⟩ := exists_channel hd hT
    Complex.measurable_im.neg (fun z hz => (neg_le_abs _).trans ((Complex.abs_im_le_norm z).trans hz.le)) g hg
  refine ⟨fun ξ y => (r1 ξ y - r2 ξ y : ℝ) + (r3 ξ y - r4 ξ y : ℝ) * Complex.I,
    ?_, fun ξ => ⟨?_, fun E hE => ?_⟩⟩
  · fun_prop
  · exact (((h1 ξ).1.sub (h2 ξ).1).ofReal).add
      (((h3 ξ).1.sub (h4 ξ).1).ofReal.mul_const Complex.I)
  · have hki : Integrable (fun y => ((r1 ξ y - r2 ξ y : ℝ) : ℂ) +
        ((r3 ξ y - r4 ξ y : ℝ) : ℂ) * Complex.I) (slabBase d T) :=
      (((h1 ξ).1.sub (h2 ξ).1).ofReal).add
        (((h3 ξ).1.sub (h4 ξ).1).ofReal.mul_const Complex.I)
    have hsub : {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} ⊆
        slabSet T := fun p hp => ⟨hp.2.1, hp.2.2⟩
    have hΓE :=
      isFiniteMeasure_of_le (Γ.restrict (slabSet T)) (Measure.restrict_mono hsub le_rfl)
    have hφ : Integrable (greenPhase d ξ) (Γ.restrict
        {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T}) :=
      integrable_phase_finite _ _ (measurable_greenPhase ξ) (norm_greenPhase ξ)
    apply Complex.ext
    · have e1 := integral_re (hki.restrict (s := E))
      have e2 := integral_re hφ
      simp only [RCLike.re_eq_complex_re] at e1 e2
      rw [← e1, ← e2]
      simp
      rw [integral_sub (h1 ξ).1.integrableOn (h2 ξ).1.integrableOn, (h1 ξ).2 E hE, (h2 ξ).2 E hE]
      exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hφ.re).symm
    · have e1 := integral_im (hki.restrict (s := E))
      have e2 := integral_im hφ
      simp only [RCLike.im_eq_complex_im] at e1 e2
      rw [← e1, ← e2]
      simp
      rw [integral_sub (h3 ξ).1.integrableOn (h4 ξ).1.integrableOn, (h3 ξ).2 E hE, (h4 ξ).2 E hE]
      exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hφ.im).symm

lemma one_le_slabK1_factor {d : ℕ} {Cdec : ℝ} (hCdec : 0 < Cdec) (cdec : ℝ) :
    1 ≤ (1 + Cdec) * (1 + ((2 * Real.pi) ^ d)⁻¹ * slabFreqConstant d (cdec / 2)) := by
  have : 0 ≤ ((2 * Real.pi) ^ d)⁻¹ * slabFreqConstant d (cdec / 2) := by
    unfold slabFreqConstant; positivity
  nlinarith

/-- Real arithmetic of the frequency integral. -/
lemma freq_arith (Co Cd a M t1 t2 A q : ℝ) (hCo : 0 ≤ Co) (hCd : 0 ≤ Cd) (ha : 0 ≤ a)
    (hM : 0 ≤ M) (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (hA : 0 ≤ A) (hq : 0 ≤ q) :
    q * ((Co * Cd * a) * M * t1 * (t2 * A)) ≤
      (Co * (a * (1 + Cd) * (1 + q * A))) * M * (t1 * t2) := by
  have hP : 0 ≤ Co * a * M * t1 * t2 := by positivity
  have key : q * Cd * A ≤ (1 + Cd) * (1 + q * A) := by
    nlinarith [mul_nonneg hq hA, mul_nonneg hCd (mul_nonneg hq hA)]
  calc q * ((Co * Cd * a) * M * t1 * (t2 * A)) = (Co * a * M * t1 * t2) * (q * Cd * A) := by ring
    _ ≤ (Co * a * M * t1 * t2) * ((1 + Cd) * (1 + q * A)) := mul_le_mul_of_nonneg_left key hP
    _ = _ := by ring

/-- The frequency-integral arithmetic in `ℝ≥0∞`. -/
lemma freq_ennreal (Co Cd a M t1 t2 A q K1 s : ℝ) (hCo : 0 ≤ Co) (hCd : 0 ≤ Cd) (ha : 0 ≤ a)
    (hM : 0 ≤ M) (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (hA : 0 ≤ A) (hq : 0 ≤ q)
    (hK : K1 = a * (1 + Cd) * (1 + q * A)) (hs : s = t1 * t2) :
    ENNReal.ofReal q * (ENNReal.ofReal (Co * Cd * a) * ENNReal.ofReal M * ENNReal.ofReal t1 *
        (ENNReal.ofReal t2 * ENNReal.ofReal A)) ≤
      ENNReal.ofReal (Co * K1) * ENNReal.ofReal M * ENNReal.ofReal s := by
  have h1 : 0 ≤ Co * Cd * a := by positivity
  have h2 : 0 ≤ Co * Cd * a * M := by positivity
  have h3 : 0 ≤ Co * Cd * a * M * t1 := by positivity
  have h4 : 0 ≤ t2 * A := by positivity
  have hK0 : 0 ≤ K1 := by rw [hK]; positivity
  rw [← ENNReal.ofReal_mul ht2, ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h2,
    ← ENNReal.ofReal_mul h3, ← ENNReal.ofReal_mul hq, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hK, hs]
  exact freq_arith Co Cd a M t1 t2 A q hCo hCd ha hM ht1 ht2 hA hq

/-- The complex measure of the half-time evolution. -/
def evolvedMeasure {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] (μ : Measure X) (κ : ProbabilityTheory.Kernel X Y) (ph : Y → ℂ) (π : Y → Z) :
    VectorMeasure Z ℂ :=
  (((μ ⊗ₘ κ).snd).withDensityᵥ ph).map π

/-- The variation measure of `η` is finite. -/
lemma evolved_variation_finite {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] (μ : Measure X) [IsFiniteMeasure μ] (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsFiniteKernel κ] (ph : Y → ℂ) (π : Y → Z) (hph : Measurable ph) (hph1 : ∀ y, ‖ph y‖ = 1) :
    IsFiniteMeasure (evolvedMeasure μ κ ph π).variation := by
  have hle : (evolvedMeasure μ κ ph π).variation ≤ ((μ ⊗ₘ κ).snd).map π := by
    unfold evolvedMeasure
    refine VectorMeasure.variation_map_le.trans ?_
    rw [variation_density_one _ ph hph hph1]
  have : IsFiniteMeasure (((μ ⊗ₘ κ).snd).map π) := inferInstance
  exact isFiniteMeasure_of_le _ hle

/-- Initial phase `e^{-iξ·z₁}` at the half time. -/
def halfPhase (d : ℕ) (ξ : Vec d) (r : ℝ) :
    EvolutionState (wholeSpace d) (fun _ => 0) r → ℂ :=
  fun w => fourierPhase ξ 0 w.1

/-- Velocity coordinate of a half-time state. -/
def halfVelocity (d : ℕ) (r : ℝ) :
    EvolutionState (wholeSpace d) (fun _ => 0) r → Vec d := fun w => w.1.1

lemma measurable_halfPhase {d : ℕ} (ξ : Vec d) (r : ℝ) : Measurable (halfPhase d ξ r) :=
  (continuous_fourierPhase ξ 0).measurable.comp measurable_subtype_coe

lemma norm_halfPhase {d : ℕ} (ξ : Vec d) (r : ℝ) (w) : ‖halfPhase d ξ r w‖ = 1 :=
  norm_fourierPhase ξ 0 w.1

/-- The half time `σ₀ + T/2`. -/
lemma le_halfTime (σ₀ T : ℝ) (hT : 0 ≤ T) : σ₀ ≤ σ₀ + T / 2 :=
  le_add_of_nonneg_right (by positivity)

/-- The complex velocity measure `η_T^ξ` of the half-time evolution of `μ`. -/
def halfMeasure {d : ℕ} (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d))) (σ₀ T : ℝ) (hT : 0 ≤ T)
    (μ : Measure (EvolutionState (wholeSpace d) (fun _ => 0) σ₀)) (ξ : Vec d) :
    VectorMeasure (Vec d) ℂ :=
  evolvedMeasure μ (halfKernel K σ₀ (σ₀ + T / 2) (le_halfTime σ₀ T hT))
    (halfPhase d ξ (σ₀ + T / 2)) (halfVelocity d (σ₀ + T / 2))

/-- The phase `e^{-iξ·z'}` cut to the velocity set `E`. -/
def phaseSection (d : ℕ) (ξ : Vec d) (E : Set (Vec d)) : EvolutionAmbientState d → ℂ :=
  (E ×ˢ univ).indicator (fourierPhase ξ 0)

/-- The elapsed-query map is measurable on the fixed source fiber. -/
theorem measurable_elapsedQuery {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (σ₀ : ℝ) (S : ℝ≥0∞) :
    Measurable (fun q : EvolutionState Ω γ σ₀ × ElapsedTime S => elapsedQuery σ₀ q.1 q.2) := by
  apply Measurable.subtype_mk
  fun_prop

/-- The literal master-kernel pullback at elapsed queries. -/
def elapsedKernel {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (σ₀ : ℝ) (S : ℝ≥0∞) :
    ProbabilityTheory.Kernel (EvolutionState Ω γ σ₀ × ElapsedTime S)
      (EvolutionAmbientState d) :=
  K.master.comap (fun q => elapsedQuery σ₀ q.1 q.2) (measurable_elapsedQuery σ₀ S)

/-- The explicit product-kernel measure satisfies the Green characterization. -/
theorem compProd_isGreenMeasure {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (σ₀ : ℝ) (S : ℝ≥0∞)
    (μ : Measure (EvolutionState Ω γ σ₀)) [IsFiniteMeasure μ] :
    IsGreenMeasure K σ₀ S μ
      (((μ.prod (elapsedVolume S)).compProd (elapsedKernel K σ₀ S)).map
        (fun q => (q.1.2, q.2))) := by
  intro F hF
  have hm : Measurable (fun q : (EvolutionState Ω γ σ₀ × ElapsedTime S) ×
      EvolutionAmbientState d => (q.1.2, q.2)) := by fun_prop
  have : ProbabilityTheory.IsFiniteKernel (elapsedKernel K σ₀ S) := by
    unfold elapsedKernel
    infer_instance
  rw [lintegral_map hF hm]
  calc
    _ = ∫⁻ a, ∫⁻ w, F (a.2, w) ∂elapsedKernel K σ₀ S a
        ∂μ.prod (elapsedVolume S) :=
      Measure.lintegral_compProd
         (hF.comp hm)
    _ = _ := lintegral_prod _
        ((hF.comp hm).lintegral_kernel_prod_right'.aemeasurable)

/-- Unique Green measure for a finite source measure and positive horizon. -/
theorem existsUnique_greenMeasure {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (σ₀ : ℝ) (S : ℝ≥0∞) (μ : Measure (EvolutionState Ω γ σ₀)) [IsFiniteMeasure μ]:
    ∃! Γ ,
      IsGreenMeasure K σ₀ S μ Γ := by
  refine ⟨_, compProd_isGreenMeasure K σ₀ S μ, ?_⟩
  intro Γ hΓ
  apply Measure.ext_of_lintegral
  intro F hF
  exact (hΓ F hF).trans ((compProd_isGreenMeasure K σ₀ S μ F hF).symm)

/-- **Green integral calculus.**  For bounded complex Borel `f` supported in the slab,
`∫ f dΓ = ∫_τ ∫_μ ∫_{master (σ₀ → σ₀ + τ)} f(τ, ·)`. -/
theorem green_integral {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (σ₀ : ℝ) (μ : Measure (EvolutionState Ω γ σ₀))
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d)) (hΓ : IsGreenMeasure K σ₀ ⊤ μ Γ)
    {T : ℝ} (hT : 0 < T) (f : GreenCarrier d → ℂ) (hf : Measurable f)
    (hfb : ∀ p, ‖f p‖ ≤ 1) (hsupp : ∀ p, p ∉ slabSet T → f p = 0) :
    ∫ p, f p ∂Γ = ∫ τ, (∫ p, (∫ w, f (τ, w) ∂K.master (elapsedQuery σ₀ p τ)) ∂μ)
      ∂elapsedVolume ⊤ := by
  -- A bounded Borel function supported in the slab is integrable against a Green measure.
  have hint := by
    have hfin :=
      (green_slab_le K σ₀ μ Γ hΓ hT).trans_lt
        (ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top)
    have hi : Integrable ((slabSet (d := d) T).indicator (fun _ => (1 : ℝ))) Γ :=
      (integrable_indicator_iff (measurableSet_slabSet T)).2 (integrableOn_const hfin.ne)
    refine Integrable.mono' hi hf.aestronglyMeasurable (Filter.Eventually.of_forall (fun p => ?_))
    by_cases hp : p ∈ slabSet T
    · simpa [Set.indicator_of_mem hp] using hfb p
    · simp [hsupp p hp, Set.indicator_of_notMem hp]
  have hι : Measurable (fun q : (EvolutionState Ω γ σ₀ × ElapsedTime ⊤) × EvolutionAmbientState d =>
      (q.1.2, q.2)) := by fun_prop
  set Ξ := (μ.prod (elapsedVolume ⊤)).compProd (elapsedKernel K σ₀ ⊤) with hΞ
  -- A Green measure is the explicit kernel-product measure.
  rw [((existsUnique_greenMeasure K σ₀ ⊤ μ).unique hΓ (compProd_isGreenMeasure K σ₀ ⊤ μ))] at hint ⊢
  rw [integral_map hι.aemeasurable hf.aestronglyMeasurable]
  have hint' : Integrable (fun q : (EvolutionState Ω γ σ₀ × ElapsedTime ⊤) ×
      EvolutionAmbientState d => f (q.1.2, q.2)) Ξ :=
    (integrable_map_measure hf.aestronglyMeasurable hι.aemeasurable).1 hint
  have hfk : ProbabilityTheory.IsFiniteKernel (elapsedKernel K σ₀ ⊤) := by
    unfold elapsedKernel; infer_instance
  rw [Measure.integral_compProd hint']
  -- inner function on the product of source states and elapsed times
  set G :=
    fun a => ∫ w, f (a.2, w) ∂elapsedKernel K σ₀ ⊤ a with hG
  have hGm : StronglyMeasurable G := by
    exact (hf.comp hι).stronglyMeasurable.integral_kernel_prod_right'
  have hGb : ∀ a, ‖G a‖ ≤ (slabTimeSet T).indicator (fun _ => 1) a.2 := by
    intro a
    by_cases ha : a.2 ∈ slabTimeSet T
    · rw [Set.indicator_of_mem ha]
      calc ‖G a‖ ≤ ∫ w, ‖f (a.2, w)‖ ∂elapsedKernel K σ₀ ⊤ a := norm_integral_le_integral_norm _
        _ ≤ _ :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall (fun w => norm_nonneg _))
              (integrable_const _) (Filter.Eventually.of_forall (fun w => hfb _))
        _ ≤ 1 := by
            have : elapsedKernel K σ₀ ⊤ a univ ≤ 1 := K.mass_le_one _
            simp
            exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
    · rw [Set.indicator_of_notMem ha]
      have : ∀ w, f (a.2, w) = 0 := fun w => hsupp _ (ha)
      simp [hG, this]
  have hGi : Integrable G (μ.prod (elapsedVolume ⊤)) := by
    have hfinT : (μ.prod (elapsedVolume ⊤)) (univ ×ˢ slabTimeSet T) < ⊤ := by
      rw [Measure.prod_prod, elapsedVolume_slabTimeSet hT]
      exact ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top
    have hi : Integrable (fun a =>
        (slabTimeSet T).indicator (fun _ => (1 : ℝ)) a.2) (μ.prod (elapsedVolume ⊤)) := by
      have : (fun a : EvolutionState Ω γ σ₀ × ElapsedTime ⊤ =>
          (slabTimeSet T).indicator (fun _ => (1 : ℝ)) a.2) =
          (univ ×ˢ slabTimeSet T).indicator (fun _ => 1) := by
        funext a; by_cases ha : a.2 ∈ slabTimeSet T <;> simp [Set.indicator, ha]
      rw [this]
      exact (integrable_indicator_iff (MeasurableSet.univ.prod (measurableSet_slabTimeSet T))).2
        (integrableOn_const hfinT.ne)
    exact Integrable.mono' hi hGm.aestronglyMeasurable (Filter.Eventually.of_forall hGb)
  rw [integral_prod_symm G hGi]
  rfl

lemma measurable_halfVelocity {d : ℕ} (r : ℝ) : Measurable (halfVelocity d r) :=
  measurable_fst.comp measurable_subtype_coe

/-- Integrals against the second marginal of a kernel product. -/
lemma integral_snd_compProd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) [IsFiniteMeasure μ] (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsFiniteKernel κ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Y → E) (hf : Integrable f (μ ⊗ₘ κ).snd) :
    ∫ y, f y ∂(μ ⊗ₘ κ).snd = ∫ x, ∫ y, f y ∂κ x ∂μ := by
  have hsnd : Measurable (Prod.snd : X × Y → Y) := measurable_snd
  have hf' : Integrable (fun p : X × Y => f p.2) (μ ⊗ₘ κ) := by
    rw [Measure.snd] at hf
    exact (integrable_map_measure hf.aestronglyMeasurable hsnd.aemeasurable).1 hf
  have hf'' : AEStronglyMeasurable f (Measure.map Prod.snd (μ ⊗ₘ κ)) := by
    rw [Measure.snd] at hf
    exact hf.aestronglyMeasurable
  rw [Measure.snd, integral_map hsnd.aemeasurable hf'', Measure.integral_compProd hf']

/-- Pairing of bounded Borel `h` with `η`, as an iterated kernel integral. -/
lemma evolved_integral {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] (μ : Measure X) [IsFiniteMeasure μ] (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsFiniteKernel κ] (ph : Y → ℂ) (π : Y → Z) (hph : Measurable ph) (hph1 : ∀ y, ‖ph y‖ = 1) (hπ : Measurable π)
    (h : Z → ℂ) (hh : Measurable h) (hb : ∃ C : ℝ, ∀ z, ‖h z‖ ≤ C) :
    (∫ᵛ z, h z ∂[ContinuousLinearMap.mul ℝ ℂ; evolvedMeasure μ κ ph π]) =
      ∫ x, ∫ y, h (π y) * ph y ∂κ x ∂μ := by
  set Λ : Measure Y := (μ ⊗ₘ κ).snd with hΛ
  have hv : (Λ.withDensityᵥ ph).variation = Λ := variation_density_one Λ ph hph hph1
  have hi : Integrable (fun y : Y => h (π y)) Λ := by
    obtain ⟨C, hC⟩ := hb
    exact Integrable.mono' (integrable_const C) (hh.comp hπ).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun y => hC (π y)))
  have hiv : (Λ.withDensityᵥ ph).Integrable (h ∘ π) := by
    simpa only [VectorMeasure.Integrable, hv, Function.comp_def] using hi
  unfold evolvedMeasure
  rw [VectorMeasure.integral_map hπ hh.aestronglyMeasurable hiv,
    integral_density_one Λ ph hph hph1 _ hi]
  exact integral_snd_compProd μ κ (fun y => h (π y) * ph y)
    (hi.mul_bdd hph.aestronglyMeasurable (Filter.Eventually.of_forall (fun y => (hph1 y).le)))

/-- `‖∫ h dη‖ ≤ ∫ ‖h‖ d|η|`. -/
lemma evolved_integral_enorm_le {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] (μ : Measure X) [IsFiniteMeasure μ] (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsFiniteKernel κ] (ph : Y → ℂ) (π : Y → Z) (hph : Measurable ph) (hph1 : ∀ y, ‖ph y‖ = 1) (hπ : Measurable π)
    (h : Z → ℂ) (hh : Measurable h) (hb : ∃ C : ℝ, ∀ z, ‖h z‖ ≤ C) :
    ‖∫ x, ∫ y, h (π y) * ph y ∂κ x ∂μ‖ₑ ≤ ∫⁻ z, ‖h z‖ₑ ∂(evolvedMeasure μ κ ph π).variation := by
  rw [← evolved_integral μ κ ph π hph hph1 hπ h hh hb]
  refine VectorMeasure.enorm_integral_le_lintegral_enorm.trans ?_
  have : ‖(ContinuousLinearMap.mul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ENNReal.ofReal_le_one]
    exact ContinuousLinearMap.opNorm_mul_le ℝ ℂ
  calc _ ≤ 1 * ∫⁻ z, ‖h z‖ₑ ∂(evolvedMeasure μ κ ph π).variation := by gcongr
    _ = _ := one_mul _

/-- The displacement phase integrated over a `v`-slab: `e^{-iξ·z}` times the Fourier kernel. -/
lemma master_phase_integral {d : ℕ} (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d)))
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K)
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ v z : Vec d) {E : Set (Vec d)} (hE : MeasurableSet E) :
    ∫ w, (E ×ˢ (univ : Set (Vec d))).indicator (fourierPhase ξ 0) w
        ∂K.master (wholeSpaceQuery σ τ hστ v z) =
      fourierPhase ξ 0 (v, z) * fourierKernel K σ τ hστ ξ v E := by
  rw [← fourierKernel_eq_startingPosition K hcov σ τ hστ ξ v z,
    fourierProjection_spec K (wholeSpaceQuery σ τ hστ v z) ξ E hE, ← integral_const_mul,
    ← integral_indicator (hE.prod MeasurableSet.univ)]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun w => ?_))
  by_cases hw : w ∈ E ×ˢ (univ : Set (Vec d))
  · simp only [Set.indicator_of_mem hw]
    exact fourierPhase_factor ξ 0 (v, z) w
  · simp only [Set.indicator_of_notMem hw]

lemma measurable_phaseSection {d : ℕ} (ξ : Vec d) {E : Set (Vec d)} (hE : MeasurableSet E) :
    Measurable (phaseSection d ξ E) :=
  (continuous_fourierPhase ξ 0).measurable.indicator (hE.prod MeasurableSet.univ)

lemma norm_phaseSection_le {d : ℕ} (ξ : Vec d) (E : Set (Vec d)) (w : EvolutionAmbientState d) :
    ‖phaseSection d ξ E w‖ ≤ 1 := by
  unfold phaseSection
  by_cases hw : w ∈ E ×ˢ (univ : Set (Vec d))
  · rw [Set.indicator_of_mem hw, norm_fourierPhase]
  · rw [Set.indicator_of_notMem hw, norm_zero]; exact zero_le_one

/-- Queries at equal times coincide. -/
lemma wholeSpaceQuery_congr {d : ℕ} (σ a b : ℝ) (h₁ : σ ≤ a) (h₂ : σ ≤ b) (hab : a = b)
    (v z : Vec d) : wholeSpaceQuery σ a h₁ v z = wholeSpaceQuery σ b h₂ v z := by
  subst hab; rfl

/-- At a time `τ` in the slab, `occupationKernel` from the half time is the velocity marginal. -/
lemma occupationKernel_half {d : ℕ} (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d))) (σ₀ T : ℝ) (τ : ℝ) (hτ : T < τ) (hT : 0 < T) (v : Vec d) :
    occupationKernel K (σ₀ + T / 2) (τ - T / 2) v =
      K.firstMarginal (wholeSpaceQuery (σ₀ + T / 2) (σ₀ + τ)
        (by linarith) v 0) := by
  rw [occupationKernel_of_nonneg K _ _ (by linarith) v]
  rw [wholeSpaceQuery_congr (σ₀ + T / 2) _ (σ₀ + τ) _ (by linarith) (by ring) v 0]

/-- **Per-section bound.**  For `τ` in the slab, the section integral is dominated by the occupation
of `|η_T^ξ|`. -/
theorem slab_section_bound {d : ℕ} (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d)))
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K)
    (hcomp : K.HasComposition MeasurableSet.univ) (σ₀ : ℝ)
    (μ : Measure (EvolutionState (wholeSpace d) (fun _ => 0) σ₀))
    [IsFiniteMeasure μ] {T : ℝ} (hT : 0 < T) (ξ : Vec d) (τ : ElapsedTime ⊤)
    (hτ : T < τ.1) {E : Set (Vec d)} (hE : MeasurableSet E) :
    ‖∫ p, ∫ w, phaseSection d ξ E w ∂K.master (elapsedQuery σ₀ p τ) ∂μ‖ₑ ≤
      ∫⁻ v, occupationKernel K (σ₀ + T / 2) (τ.1 - T / 2) v E
        ∂(halfMeasure K σ₀ T hT.le μ ξ).variation := by
  have hrτ : σ₀ + T / 2 ≤ σ₀ + τ.1 := by linarith
  -- **Composition and covariance at the half time.**
  have slab_pairing : ∫ p, ∫ w, phaseSection d ξ E w ∂K.master (elapsedQuery σ₀ p τ) ∂μ =
        ∫ x, ∫ y, fourierKernel K (σ₀ + T / 2) (σ₀ + τ.1) hrτ ξ (halfVelocity d (σ₀ + T / 2) y) E * halfPhase d ξ (σ₀ + T / 2) y
          ∂halfKernel K σ₀ (σ₀ + T / 2) (le_halfTime σ₀ T hT.le) x ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
    dsimp only
    have hq : elapsedQuery σ₀ p τ = evolutionQueryOfState (wholeSpace d) (fun _ => 0) σ₀ (σ₀ + τ.1)
        (le_add_of_nonneg_right τ.2.1.le) p := rfl
    rw [hq, master_integral_composition K MeasurableSet.univ hcomp σ₀ (σ₀ + T / 2) (σ₀ + τ.1) (le_halfTime σ₀ T hT.le) hrτ p
      (phaseSection d ξ E) (measurable_phaseSection ξ hE) ⟨1, norm_phaseSection_le ξ E⟩]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
    dsimp only
    have hq' : evolutionQueryOfState (wholeSpace d) (fun _ => 0) (σ₀ + T / 2) (σ₀ + τ.1) hrτ y =
        wholeSpaceQuery (σ₀ + T / 2) (σ₀ + τ.1) hrτ y.1.1 y.1.2 := rfl
    rw [hq']
    have := master_phase_integral K hcov (σ₀ + T / 2) (σ₀ + τ.1) hrτ ξ y.1.1 y.1.2 hE
    rw [mul_comm]
    exact this
  rw [slab_pairing]
  refine (evolved_integral_enorm_le μ (halfKernel K σ₀ (σ₀ + T / 2) (le_halfTime σ₀ T hT.le))
    (halfPhase d ξ (σ₀ + T / 2)) (halfVelocity d (σ₀ + T / 2)) (measurable_halfPhase ξ _)
    (norm_halfPhase ξ _) (measurable_halfVelocity _)
    (fun v => fourierKernel K (σ₀ + T / 2) (σ₀ + τ.1) hrτ ξ v E)
    (measurable_fourierKernel_apply K _ _ hrτ ξ E hE) ⟨1, fun v => fourierKernel_apply_norm_le_one K _ _ hrτ ξ v E⟩).trans ?_
  refine lintegral_mono (fun v => ?_)
  rw [occupationKernel_half K σ₀ T τ.1 hτ hT v]
  refine (VectorMeasure.enorm_measure_le_variation _ E).trans ?_
  -- Total variation is dominated by the positive velocity marginal as a measure.
  exact Measure.le_iff.1 ((fourierProjection_variation_le K _ ξ _ (fourierKernel_spec K (σ₀ + T / 2) (σ₀ + ↑τ) hrτ ξ v) : (fourierKernel K (σ₀ + T / 2) (σ₀ + ↑τ) hrτ ξ v).variation ≤
          K.firstMarginal (wholeSpaceQuery (σ₀ + T / 2) (σ₀ + ↑τ) hrτ v 0))) E hE

lemma measurableSet_slabPreimage {d : ℕ} (T : ℝ) {E : Set (SlabBase d)} (hE : MeasurableSet E) :
    MeasurableSet {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} := by
  rw [slabPreimage_eq]
  exact (hE.preimage (by fun_prop)).inter (measurableSet_slabSet T)

/-- **Domination of the Fourier marginal (`#fourier-domination`, inequality for sets).** -/
theorem slab_domination_ineq {d : ℕ} (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : Vec d)))
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K)
    (hcomp : K.HasComposition MeasurableSet.univ) (σ₀ : ℝ)
    (μ : Measure (EvolutionState (wholeSpace d) (fun _ => 0) σ₀))
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d)) (hΓ : IsGreenMeasure K σ₀ ⊤ μ Γ)
    {T : ℝ} (hT : 0 < T) (ξ : Vec d) {E : Set (SlabBase d)} (hE : MeasurableSet E) :
    ‖∫ p in {p | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T},
        greenPhase d ξ p ∂Γ‖ₑ ≤
      ∫⁻ v, (∫⁻ τ in slabTimeSet T, occupationKernel K (σ₀ + T / 2) (τ.1 - T / 2) v
          {w | (τ, w) ∈ E} ∂elapsedVolume ⊤) ∂(halfMeasure K σ₀ T hT.le μ ξ).variation := by
  set ρ := (halfMeasure K σ₀ T hT.le μ ξ).variation with hρ
  have hρfin : IsFiniteMeasure ρ :=
    evolved_variation_finite μ _ _ _ (measurable_halfPhase ξ _) (norm_halfPhase ξ _)
  have hSEm := measurableSet_slabPreimage T hE
  set SE : Set (GreenCarrier d) := {p | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T} with hSE
  have hSEsub : SE ⊆ slabSet T := fun p hp => ⟨hp.2.1, hp.2.2⟩
  have hf1b : ∀ p, ‖SE.indicator (greenPhase d ξ) p‖ ≤ 1 := by
    intro p
    by_cases hp : p ∈ SE
    · rw [Set.indicator_of_mem hp, norm_greenPhase]
    simp_all
  rw [← integral_indicator hSEm,
    green_integral K σ₀ μ Γ hΓ hT _ ((measurable_greenPhase ξ).indicator hSEm) hf1b (fun p hp => Set.indicator_of_notMem (fun h => hp (hSEsub h)) _)]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hmeas : Measurable (fun x : ElapsedTime ⊤ × Vec d =>
      occupationKernel K (σ₀ + T / 2) (x.1.1 - T / 2) x.2 {w | (x.1, w) ∈ E}) := by
    have hE' : MeasurableSet {z : (ElapsedTime ⊤ × Vec d) × Vec d | (z.1.1, z.2) ∈ E} :=
      hE.preimage (by fun_prop)
    exact measurable_occupationKernel_sectionGen K (σ₀ + T / 2)
      (f := fun x : ElapsedTime ⊤ × Vec d => x.1.1 - T / 2)
      (by fun_prop) (by fun_prop) hE'
  calc ∫⁻ τ, ‖∫ p, ∫ w, SE.indicator (greenPhase d ξ) (τ, w) ∂K.master (elapsedQuery σ₀ p τ) ∂μ‖ₑ
        ∂elapsedVolume ⊤
      ≤ ∫⁻ τ, (slabTimeSet T).indicator (fun τ => ∫⁻ v, occupationKernel K (σ₀ + T / 2)
          (τ.1 - T / 2) v {w | (τ, w) ∈ E} ∂ρ) τ ∂elapsedVolume ⊤ := by
        refine lintegral_mono (fun τ => ?_)
        by_cases hτ : τ ∈ slabTimeSet T
        · rw [Set.indicator_of_mem hτ]
          have hfun : ∀ w , SE.indicator (greenPhase d ξ) (τ, w) =
              phaseSection d ξ {w' | (τ, w') ∈ E} w := by
            intro w
            unfold phaseSection
            by_cases hw : (τ, w.1) ∈ E
            · have h1 : (τ, w) ∈ SE := ⟨hw, hτ.1, hτ.2⟩
              have h2 : w ∈ ({w' : Vec d | (τ, w') ∈ E} ×ˢ (univ : Set (Vec d))) :=
                ⟨hw, mem_univ _⟩
              rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, greenPhase_eq]
            simp_all
          simp_rw [hfun]
          exact slab_section_bound K hcov hcomp σ₀ μ hT ξ τ hτ.1 (measurable_prodMk_left hE)
        · rw [Set.indicator_of_notMem hτ]
          have hz : ∀ w : EvolutionAmbientState d, SE.indicator (greenPhase d ξ) (τ, w) = 0 :=
            fun w => Set.indicator_of_notMem (fun h => hτ ⟨h.2.1, h.2.2⟩) _
          simp [hz]
    _ = _ :=
        lintegral_indicator (measurableSet_slabTimeSet T) _
    _ = _ := by
        refine lintegral_lintegral_swap ?_
        exact hmeas.aemeasurable

/-- A density `k` with `‖∫_E k‖ ≤ ∫_E ĝ` for all measurable `E` satisfies `‖k‖ ≤ ĝ` a.e. -/
theorem ae_enorm_le_of_setIntegral_enorm_le {α : Type*} [MeasurableSpace α] (m : Measure α)
    [SigmaFinite m] (k : α → ℂ) (hk : Integrable k m) (G : α → ℝ≥0∞)
    (h : ∀ E, MeasurableSet E → ‖∫ y in E, k y ∂m‖ₑ ≤ ∫⁻ y in E, G y ∂m) :
    ∀ᵐ y ∂m, ‖k y‖ₑ ≤ G y := by
  have hle : (m.withDensityᵥ k).variation ≤ m.withDensity G := by
    refine VectorMeasure.variation_le_of_forall_enorm_le (fun E hE => ?_)
    rw [withDensityᵥ_apply hk hE, withDensity_apply _ hE]
    grind
  rw [Measure.variation_withDensityᵥ hk] at hle
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ hk.aestronglyMeasurable.enorm
    (fun E hE _ => ?_)
  have := Measure.le_iff.1 hle E hE
  simp_all

end KineticAleksandrovChallenge
