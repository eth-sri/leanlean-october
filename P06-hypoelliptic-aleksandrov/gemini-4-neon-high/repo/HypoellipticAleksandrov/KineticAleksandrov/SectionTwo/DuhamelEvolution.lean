module

public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.Fourier
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.UniquenessMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import HypoellipticAleksandrov.Geometry.KineticPointMeasure
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Compact

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open PDE Filter Real
open MeasureTheory Set

section
open scoped ENNReal ProbabilityTheory
/-- Variation is dominated by the source velocity marginal. -/
theorem fourierProjection_variation_le {d : ℕ} {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ)
    (q : EvolutionQuery Ω γ) (ξ : Vec d)
    (ν : ComplexMeasure (Vec d)) (hν : IsFourierProjection K q ξ ν) :
    ν.variation ≤ K.firstMarginal q := by
  rw [fourierProjection_eq_densityMap K q ξ ν hν]
  calc
    _ ≤ (((K.master q).withDensityᵥ (fourierPhase ξ q.1.2.2.2)).variation).map Prod.fst :=
      VectorMeasure.variation_map_le
    _ = (K.master q).map Prod.fst := by
      rw [Measure.variation_withDensityᵥ (fourierPhase_integrable K q ξ _)]
      have hphase : (fun w => ‖fourierPhase ξ q.1.2.2.2 w‖ₑ) = 1 := by
        funext w
        rw [← ofReal_norm, norm_fourierPhase]
        norm_num
      rw [hphase, withDensity_one]
    _ = K.firstMarginal q := by
      rw [MovingFiberKernel.firstMarginal, ProbabilityTheory.Kernel.fst_apply]

/-- Total variation on the whole carrier, before any conversion to real. -/
abbrev totalVariationNorm {d : ℕ} (ν : ComplexMeasure (Vec d)) : ℝ≥0∞ :=
  ν.variation univ

section
variable {d : ℕ}

/-- The projected measure has total variation at most one. -/
theorem fourierProjection_totalVariation_le_one {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ)
    (q : EvolutionQuery Ω γ) (ξ : Vec d)
    (ν : ComplexMeasure (Vec d)) (hν : IsFourierProjection K q ξ ν) :
    totalVariationNorm ν ≤ 1 := by
  apply (Measure.le_iff.1 (fourierProjection_variation_le K q ξ ν hν) univ
    MeasurableSet.univ).trans
  rw [MovingFiberKernel.firstMarginal, ProbabilityTheory.Kernel.fst_apply,
    Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
  exact K.mass_le_one q

/-- The zero frequency is the positive velocity marginal. -/
theorem fourierProjection_zero {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ)
    (q : EvolutionQuery Ω γ) (ν : ComplexMeasure (Vec d))
    (hν : IsFourierProjection K q 0 ν) (E : Set (Vec d))
    (hE : MeasurableSet E) : ν E = ((K.firstMarginal q E).toReal : ℂ) := by
  have hz : fourierPhase (0 : Vec d) q.1.2.2.2 = fun _ => (1 : ℂ) := by
    funext w
    simp only [fourierPhase, vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [hν E hE, hz]
  change _ = (((Measure.map Prod.fst (K.master q)) E).toReal : ℂ)
  rw [Measure.map_apply measurable_fst hE]
  have hset : (Prod.fst : EvolutionAmbientState d → Vec d) ⁻¹' E = E ×ˢ univ := by
    ext w
    simp only [mem_preimage, mem_prod, mem_univ, and_true]
  rw [hset]
  simp only [setIntegral_const, measureReal_def, Complex.real_smul, mul_one]

/-- A full zero-mode equality usable for vector-measure rewriting. -/
theorem fourierProjection_zero_measure {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (q : EvolutionQuery Ω γ)
    (ν : ComplexMeasure (Vec d)) (hν : IsFourierProjection K q 0 ν) :
    ν = (K.firstMarginal q).withDensityᵥ (fun _ => (1 : ℂ)) := by
  have hm : IsFiniteMeasure (K.firstMarginal q) := by
    change IsFiniteMeasure ((K.master q).map Prod.fst)
    infer_instance
  apply VectorMeasure.ext
  intro E hE
  rw [fourierProjection_zero K q ν hν E hE, withDensityᵥ_apply (integrable_const (1 : ℂ)) hE]
  simp only [setIntegral_const, measureReal_def, Complex.real_smul, mul_one]
end

end

section
open scoped ENNReal
/-- Complex bounded Borel integration uses the explicit complex multiplication pairing. -/
theorem fourierProjection_integral_complex {d : ℕ} {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (q : EvolutionQuery Ω γ)
    (ξ : Vec d) (ν : ComplexMeasure (Vec d)) (hν : IsFourierProjection K q ξ ν)
    (f : Vec d → ℂ) (hf : Measurable f) (hbounded : ∃ C : ℝ, ∀ v, ‖f v‖ ≤ C) :
    (∫ᵛ v, f v ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) =
      ∫ w, f w.1 * fourierPhase ξ q.1.2.2.2 w ∂K.master q := by
  rw [fourierProjection_eq_densityMap K q ξ ν hν]
  let g := fourierPhase ξ q.1.2.2.2
  have hv : ((K.master q).withDensityᵥ g).variation = K.master q :=
    variation_density_one _ g (continuous_fourierPhase ξ _).measurable
      (norm_fourierPhase ξ _)
  have hi : Integrable (fun w : EvolutionAmbientState d => f w.1) (K.master q) := by
    obtain ⟨C, hC⟩ := hbounded
    exact Integrable.mono' (integrable_const C)
      (hf.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall (fun w => hC w.1))
  have hiv : ((K.master q).withDensityᵥ g).Integrable (f ∘ Prod.fst) := by
    simpa only [VectorMeasure.Integrable, hv, Function.comp_def] using hi
  rw [VectorMeasure.integral_map measurable_fst hf.aestronglyMeasurable hiv]
  exact integral_density_one _ g (continuous_fourierPhase ξ _).measurable
    (norm_fourierPhase ξ _) _ hi
end

section
open scoped ENNReal ProbabilityTheory
/-- Source Green action, with elapsed time and (v,z) kept in that order. -/
def IsGreenMeasure {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (σ₀ : ℝ) (S : ℝ≥0∞)
    (μ : Measure (EvolutionState Ω γ σ₀))
    (Γ : Measure (ElapsedTime S × EvolutionAmbientState d)) : Prop :=
  ∀ F : ElapsedTime S × EvolutionAmbientState d → ℝ≥0∞, Measurable F →
    (∫⁻ q, F q ∂Γ) =
      ∫⁻ p, ∫⁻ τ, ∫⁻ w, F (τ, w) ∂K.master (elapsedQuery σ₀ p τ)
        ∂elapsedVolume S ∂μ


/-- The master kernel is finite by its existing uniform mass bound. -/
instance master_isFiniteKernel {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) : ProbabilityTheory.IsFiniteKernel K.master :=
  ⟨1, ENNReal.one_lt_top, K.mass_le_one⟩

section
variable {d : ℕ}

/-- The elapsed-query map is measurable on the fixed source fiber. -/
theorem measurable_elapsedQuery {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (σ₀ : ℝ) (S : ℝ≥0∞) :
    Measurable (fun q : EvolutionState Ω γ σ₀ × ElapsedTime S => elapsedQuery σ₀ q.1 q.2) := by
  apply Measurable.subtype_mk
  change Measurable (fun q : EvolutionState Ω γ σ₀ × ElapsedTime S =>
    (σ₀, (σ₀ + q.2.1, q.1.1)))
  fun_prop

/-- The literal master-kernel pullback at elapsed queries. -/
def elapsedKernel {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (σ₀ : ℝ) (S : ℝ≥0∞) :
    ProbabilityTheory.Kernel (EvolutionState Ω γ σ₀ × ElapsedTime S)
      (EvolutionAmbientState d) :=
  K.master.comap (fun q => elapsedQuery σ₀ q.1 q.2) (measurable_elapsedQuery σ₀ S)

/-- The explicit product-kernel measure satisfies the Green characterization. -/
theorem compProd_isGreenMeasure {Ω : Set (Vec d)} {γ : ℝ → Vec d}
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
      Measure.lintegral_compProd (μ := μ.prod (elapsedVolume S))
        (κ := elapsedKernel K σ₀ S) (hF.comp hm)
    _ = _ :=
      lintegral_prod _
        ((hF.comp hm).lintegral_kernel_prod_right'.aemeasurable)

/-- Unique Green measure for a finite source measure and positive horizon. -/
theorem existsUnique_greenMeasure {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ)
    (σ₀ : ℝ) (S : ℝ≥0∞) (hS : 0 < S)
    (μ : Measure (EvolutionState Ω γ σ₀)) [IsFiniteMeasure μ] :
    ∃! Γ : Measure (ElapsedTime S × EvolutionAmbientState d),
      IsGreenMeasure K σ₀ S μ Γ := by
  refine ⟨_, compProd_isGreenMeasure K σ₀ S μ, ?_⟩
  intro Γ hΓ
  apply Measure.ext_of_lintegral
  intro F hF
  exact (hΓ F hF).trans ((compProd_isGreenMeasure K σ₀ S μ F hF).symm)


/-- Green measure chosen only from the proved existence and uniqueness theorem. -/
def greenMeasure {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (σ₀ : ℝ) (S : ℝ≥0∞) (hS : 0 < S)
    (μ : Measure (EvolutionState Ω γ σ₀)) [IsFiniteMeasure μ] :
    Measure (ElapsedTime S × EvolutionAmbientState d) :=
  (existsUnique_greenMeasure K σ₀ S hS μ).exists.choose

/-- The defining Green action accompanies the unique-choice measure. -/
theorem greenMeasure_spec {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (σ₀ : ℝ) (S : ℝ≥0∞) (hS : 0 < S)
    (μ : Measure (EvolutionState Ω γ σ₀)) [IsFiniteMeasure μ] :
    IsGreenMeasure K σ₀ S μ (greenMeasure K σ₀ S hS μ) :=
  (existsUnique_greenMeasure K σ₀ S hS μ).exists.choose_spec

/-- Set-wise Green mass controls slabs and infinite-horizon local mass. -/
theorem greenMeasure_timeMarginal_le {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (σ₀ : ℝ) (S : ℝ≥0∞)
    (μ : Measure (EvolutionState Ω γ σ₀)) [IsFiniteMeasure μ]
    (Γ : Measure (ElapsedTime S × EvolutionAmbientState d))
    (hΓ : IsGreenMeasure K σ₀ S μ Γ) (A : Set (ElapsedTime S))
    (hA : MeasurableSet A) : Γ (Prod.fst ⁻¹' A) ≤ μ univ * elapsedVolume S A := by
  have hpre : MeasurableSet ((Prod.fst : ElapsedTime S × EvolutionAmbientState d →
      ElapsedTime S) ⁻¹' A) := measurable_fst hA
  rw [← lintegral_indicator_one hpre]
  rw [hΓ ((Prod.fst ⁻¹' A).indicator 1) (measurable_one.indicator hpre)]
  calc
    _ ≤ ∫⁻ p, ∫⁻ τ, A.indicator (fun _ => (1 : ℝ≥0∞)) τ ∂elapsedVolume S ∂μ := by
      apply lintegral_mono
      intro p
      apply lintegral_mono
      intro τ
      by_cases ht : τ ∈ A
      · simp only [indicator_of_mem ht]
        simpa only [indicator, mem_preimage, ht, ↓reduceIte, Pi.one_apply,
          lintegral_one] using K.mass_le_one (elapsedQuery σ₀ p τ)
      · simp only [indicator, mem_preimage, ht, ↓reduceIte, lintegral_zero, le_refl]
    _ = μ univ * elapsedVolume S A := by
      have he : (∫⁻ τ, A.indicator (fun _ => (1 : ℝ≥0∞)) τ ∂elapsedVolume S) =
          elapsedVolume S A := lintegral_indicator_one hA
      rw [he, lintegral_const]
      exact mul_comm _ _


/-- Restricting the horizon commutes with the Green action, without renormalization. -/
theorem greenMeasure_horizonRestriction {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (σ₀ : ℝ)
    (T S : ℝ≥0∞) (hTS : T ≤ S)
    (μ : Measure (EvolutionState Ω γ σ₀)) [IsFiniteMeasure μ]
    (ΓT : Measure (ElapsedTime T × EvolutionAmbientState d))
    (ΓS : Measure (ElapsedTime S × EvolutionAmbientState d))
    (hT : IsGreenMeasure K σ₀ T μ ΓT) (hS : IsGreenMeasure K σ₀ S μ ΓS) :
    ΓT.map (fun q => (elapsedInclusion hTS q.1, q.2)) =
      ΓS.restrict {q | ENNReal.ofReal q.1.1 < T} := by
  apply Measure.ext_of_lintegral
  intro F hF
  have hmap : Measurable (fun q : ElapsedTime T × EvolutionAmbientState d =>
      (elapsedInclusion hTS q.1, q.2)) :=
    ((measurable_elapsedInclusion hTS).comp measurable_fst).prodMk measurable_snd
  have htime : MeasurableSet {τ : ElapsedTime S | ENNReal.ofReal τ.1 < T} :=
    (ENNReal.measurable_ofReal.comp measurable_subtype_coe) measurableSet_Iio
  have hset : MeasurableSet {q : ElapsedTime S × EvolutionAmbientState d |
      ENNReal.ofReal q.1.1 < T} := htime.preimage measurable_fst
  rw [lintegral_map hF hmap, ← lintegral_indicator hset]
  rw [hS _ (hF.indicator hset)]
  calc
    _ = ∫⁻ p, ∫⁻ τ, ∫⁻ w, F (elapsedInclusion hTS τ, w)
        ∂K.master (elapsedQuery σ₀ p τ) ∂elapsedVolume T ∂μ := hT _ (hF.comp hmap)
    _ = ∫⁻ p, ∫⁻ τ in {τ : ElapsedTime S | ENNReal.ofReal τ.1 < T},
        ∫⁻ w, F (τ, w) ∂K.master (elapsedQuery σ₀ p τ) ∂elapsedVolume S ∂μ := by
      apply lintegral_congr
      intro p
      have Hm : Measurable (fun τ : ElapsedTime S =>
          ∫⁻ w, F (τ, w) ∂K.master (elapsedQuery σ₀ p τ)) := by
        have hm : Measurable (fun q : (EvolutionState Ω γ σ₀ × ElapsedTime S) ×
            EvolutionAmbientState d => F (q.1.2, q.2)) :=
          hF.comp (measurable_fst.snd.prodMk measurable_snd)
        have : ProbabilityTheory.IsFiniteKernel (elapsedKernel K σ₀ S) := by
          unfold elapsedKernel
          infer_instance
        exact (hm.lintegral_kernel_prod_right' (κ := elapsedKernel K σ₀ S)).comp
          (measurable_const.prodMk measurable_id)
      rw [← elapsedInclusion_map hTS, lintegral_map Hm (measurable_elapsedInclusion hTS)]
      rfl
    _ = _ := by
      apply lintegral_congr
      intro p
      rw [← lintegral_indicator htime]
      apply lintegral_congr
      intro τ
      by_cases ht : ENNReal.ofReal τ.1 < T
      · simp only [indicator, mem_ofPred_eq, ht, ↓reduceIte]
      · simp only [indicator, mem_ofPred_eq, ht, ↓reduceIte, lintegral_zero]


/-- Finite-horizon mass bound uses the initial mass and the unnormalized time length. -/
theorem greenMeasure_mass_le {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ)
    (σ₀ S : ℝ) (hS : 0 < S)
    (μ : Measure (EvolutionState Ω γ σ₀)) [IsFiniteMeasure μ]
    (Γ : Measure (ElapsedTime (ENNReal.ofReal S) × EvolutionAmbientState d))
    (hΓ : IsGreenMeasure K σ₀ (ENNReal.ofReal S) μ Γ) :
    Γ univ ≤ μ univ * ENNReal.ofReal S := by
  simpa only [preimage_univ, elapsedVolume_univ S hS] using
    greenMeasure_timeMarginal_le K σ₀ (ENNReal.ofReal S) μ Γ hΓ univ MeasurableSet.univ

/-- Integrate a source at the terminal time of a valid evolution query. -/
def duhamelSourceIntegral {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (g : KineticPoint d → ℝ)
    (q : EvolutionQuery Ω γ) : ℝ :=
  ∫ w, g ⟨q.1.2.1, w.1, w.2⟩ ∂K.master q

/-- The source-time integrand is zero outside the valid starting fiber. -/
def duhamelIntegrand {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (g : KineticPoint d → ℝ)
    (p : KineticPoint d) (r : ℝ) : ℝ := by
  classical
  exact if h : p.time ≤ r ∧ p.position ∈ movingDomain Ω γ p.time then
    duhamelSourceIntegral K g
      ⟨(p.time, (r, (p.position, p.velocity))), h.1, h.2, mem_univ _⟩
  else 0

/-- The Duhamel potential is the absolute-time source integral, extended by zero off the fiber. -/
def duhamelPotential {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (τplus : ℝ) (g : KineticPoint d → ℝ)
    (p : KineticPoint d) : ℝ :=
  ∫ r in Ioc p.time τplus, duhamelIntegrand K g p r

/-- Nonnegative sources have nonnegative kernel integrals. -/
theorem duhamelSourceIntegral_nonneg {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (g : KineticPoint d → ℝ)
    (hgn : ∀ p, 0 ≤ g p) (q : EvolutionQuery Ω γ) :
    0 ≤ duhamelSourceIntegral K g q :=
  integral_nonneg (fun w => hgn ⟨q.1.2.1, w.1, w.2⟩)

/-- Contraction bounds each nonnegative source-time kernel integral. -/
theorem duhamelSourceIntegral_le {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (g : KineticPoint d → ℝ)
    (hgn : ∀ p, 0 ≤ g p) (C : ℝ) (hC : 0 ≤ C) (hgb : ∀ p, g p ≤ C)
    (q : EvolutionQuery Ω γ) : duhamelSourceIntegral K g q ≤ C := by
  have hn : ‖duhamelSourceIntegral K g q‖ ≤ C * (K.master q).real univ := by
    apply norm_integral_le_of_norm_le_const
    exact Eventually.of_forall fun w => by
      rw [norm_eq_abs, abs_of_nonneg (hgn _)]
      exact hgb _
  have hm : (K.master q).real univ ≤ 1 := by
    simpa only [Measure.real, ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (K.mass_le_one q)
  rw [norm_eq_abs] at hn
  exact (le_abs_self _).trans (hn.trans (by nlinarith))

/-- The valid-branch source-time integrand is nonnegative. -/
theorem duhamelIntegrand_nonneg {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (g : KineticPoint d → ℝ)
    (hgn : ∀ p, 0 ≤ g p) (p : KineticPoint d) (r : ℝ) :
    0 ≤ duhamelIntegrand K g p r := by
  unfold duhamelIntegrand
  split
  · exact duhamelSourceIntegral_nonneg K g hgn _
  · exact le_rfl

/-- Contraction also bounds the integrand on its zero branch. -/
theorem duhamelIntegrand_le {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (g : KineticPoint d → ℝ)
    (hgn : ∀ p, 0 ≤ g p) (C : ℝ) (hC : 0 ≤ C) (hgb : ∀ p, g p ≤ C)
    (p : KineticPoint d) (r : ℝ) : duhamelIntegrand K g p r ≤ C := by
  unfold duhamelIntegrand
  split
  · exact duhamelSourceIntegral_le K g hgn C hC hgb _
  · exact hC

/-- Query-dependent integration of a measurable source is Borel. -/
theorem measurable_duhamelSourceIntegral {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (g : KineticPoint d → ℝ)
    (hg : Measurable g) : Measurable (duhamelSourceIntegral K g) := by
  have hm : Measurable (fun q : EvolutionQuery Ω γ × EvolutionAmbientState d =>
      g ⟨q.1.1.2.1, q.2.1, q.2.2⟩) := by
    have ht : Measurable (fun q : EvolutionQuery Ω γ × EvolutionAmbientState d =>
        q.1.1.2.1) := measurable_subtype_coe.snd.fst.comp measurable_fst
    convert hg.comp ((KineticPoint.measurable_equivProd_symm d).comp
      (ht.prodMk (measurable_snd.fst.prodMk measurable_snd.snd))) using 1
    rfl
  exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := K.master)).measurable

/-- Joint Borel dependence of the source-time integrand uses no default kernel query. -/
theorem measurable_duhamelIntegrand {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω)
    (hγ : Continuous γ) (g : KineticPoint d → ℝ) (hg : Measurable g) :
    Measurable (fun q : KineticPoint d × ℝ => duhamelIntegrand K g q.1 q.2) := by
  classical
  let D : Set (KineticPoint d × ℝ) :=
    {q | q.1.time ≤ q.2 ∧ q.1.position ∈ movingDomain Ω γ q.1.time}
  have hD : MeasurableSet D := by
    have ht : MeasurableSet {q : KineticPoint d × ℝ | q.1.time ≤ q.2} :=
      measurableSet_le (continuous_time.measurable.comp measurable_fst) measurable_snd
    have hp : MeasurableSet {q : KineticPoint d × ℝ | q.1.position - γ q.1.time ∈ Ω} :=
      hΩ.preimage
      ((continuous_position.measurable.comp measurable_fst).sub
        (hγ.measurable.comp (continuous_time.measurable.comp measurable_fst)))
    convert ht.inter hp using 1
    ext q
    simp only [D, mem_ofPred_eq, mem_inter_iff]
    change (_ ∧ _ ∈ translateSet (γ q.1.time) Ω) ↔ _
    rw [mem_translateSet_iff_sub_mem]
  let Q : D → EvolutionQuery Ω γ := fun q =>
    ⟨(q.1.1.time, (q.1.2, (q.1.1.position, q.1.1.velocity))),
      q.2.1, q.2.2, mem_univ _⟩
  have hQ : Measurable Q := by
    apply Measurable.subtype_mk
    change Measurable (fun q : D =>
      (q.1.1.time, (q.1.2, (q.1.1.position, q.1.1.velocity))))
    exact (continuous_time.measurable.comp measurable_subtype_coe.fst).prodMk
      (measurable_subtype_coe.snd.prodMk
        ((continuous_position.measurable.comp measurable_subtype_coe.fst).prodMk
          (continuous_velocity.measurable.comp measurable_subtype_coe.fst)))
  exact ((measurable_duhamelSourceIntegral K g hg).comp hQ).dite measurable_const hD

/-- The absolute-time Duhamel potential is Borel for every measurable source. -/
theorem measurable_duhamelPotential {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω)
    (hγ : Continuous γ) (τplus : ℝ) (g : KineticPoint d → ℝ) (hg : Measurable g) :
    Measurable (duhamelPotential K τplus g) := by
  let D : Set (KineticPoint d × ℝ) := {q | q.1.time < q.2 ∧ q.2 ≤ τplus}
  have hD : MeasurableSet D :=
    (measurableSet_lt (continuous_time.measurable.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hi := ((measurable_duhamelIntegrand K hΩ hγ g hg).indicator hD).stronglyMeasurable
  convert (hi.integral_prod_right' (ν := (volume : Measure ℝ))).measurable using 1
  funext p
  rw [duhamelPotential, ← integral_indicator measurableSet_Ioc]
  rfl

/-- Nonnegative bounded sources satisfy the advertised finite-horizon Duhamel estimate. -/
theorem duhamelPotential_nonneg_le {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (τplus : ℝ)
    (g : KineticPoint d → ℝ) (hgn : ∀ p, 0 ≤ g p)
    (C : ℝ) (hC : 0 ≤ C) (hgb : ∀ p, g p ≤ C)
    (p : KineticPoint d) (hp : p.time ≤ τplus) :
    0 ≤ duhamelPotential K τplus g p ∧
      duhamelPotential K τplus g p ≤ (τplus - p.time) * C := by
  have hnon : 0 ≤ duhamelPotential K τplus g p :=
    integral_nonneg (fun r => duhamelIntegrand_nonneg K g hgn p r)
  refine ⟨hnon, ?_⟩
  have hn := norm_integral_le_of_norm_le_const
    (μ := volume.restrict (Ioc p.time τplus)) (f := duhamelIntegrand K g p)
    (C := C) (Eventually.of_forall fun r => by
      rw [norm_eq_abs, abs_of_nonneg (duhamelIntegrand_nonneg K g hgn p r)]
      exact duhamelIntegrand_le K g hgn C hC hgb p r)
  unfold duhamelPotential at hnon ⊢
  rw [norm_eq_abs, abs_of_nonneg hnon] at hn
  simpa only [Measure.real, Measure.restrict_apply_univ, volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp), mul_comm] using hn

/-- At and after the terminal time the zero-extended potential vanishes. -/
theorem duhamelPotential_eq_zero_of_terminal_le {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (τplus : ℝ)
    (g : KineticPoint d → ℝ) (p : KineticPoint d) (hp : τplus ≤ p.time) :
    duhamelPotential K τplus g p = 0 := by
  rw [duhamelPotential, Ioc_eq_empty_of_le hp, Measure.restrict_empty, integral_zero_measure]

/-- Outside the open starting fiber the zero extension vanishes by definition. -/
theorem duhamelPotential_eq_zero_of_not_mem {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (τplus : ℝ)
    (g : KineticPoint d → ℝ) (p : KineticPoint d)
    (hp : p.position ∉ movingDomain Ω γ p.time) :
    duhamelPotential K τplus g p = 0 := by
  have hz : duhamelIntegrand K g p = 0 := by
    funext r
    exact dite_eq_right (fun h => hp h.2)
  simp only [duhamelPotential, hz, Pi.zero_apply, integral_zero]
end

end

section
variable {d : ℕ}

/-- Source-time integration vanishes outside the source's time support window. -/
theorem duhamelIntegrand_eq_zero_of_time_not_mem {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (g : KineticPoint d → ℝ)
    (a b : ℝ) (hgt : ∀ p, p.time ∉ Icc a b → g p = 0)
    (p : KineticPoint d) (r : ℝ) (hr : r ∉ Icc a b) :
    duhamelIntegrand K g p r = 0 := by
  unfold duhamelIntegrand
  split
  · unfold duhamelSourceIntegral
    have hf : (fun w : EvolutionAmbientState d => g ⟨r, w.1, w.2⟩) = 0 := by
      funext w
      exact hgt ⟨r, w.1, w.2⟩ hr
    rw [hf]
    exact integral_zero' _ _
  · rfl

/-- A finite source time window gives a uniform bound on the entire Duhamel potential. -/
theorem duhamelPotential_le_time_window {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (τplus : ℝ)
    (g : KineticPoint d → ℝ) (hgn : ∀ p, 0 ≤ g p)
    (C : ℝ) (hC : 0 ≤ C) (hgb : ∀ p, g p ≤ C)
    (a b : ℝ) (hab : a ≤ b) (hgt : ∀ p, p.time ∉ Icc a b → g p = 0)
    (p : KineticPoint d) : duhamelPotential K τplus g p ≤ (b - a) * C := by
  let f := (Icc a b).indicator (fun _ => C)
  have hf :=
    (integrableOn_const (C := C) (s := Icc a b)
      (by rw [volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc
  have hfn : ∀ r, 0 ≤ f r := by
    intro r
    exact indicator_nonneg (fun _ _ => hC) r
  have hn : ∀ r, ‖duhamelIntegrand K g p r‖ ≤ f r := by
    intro r
    by_cases hr : r ∈ Icc a b
    · rw [norm_eq_abs, abs_of_nonneg (duhamelIntegrand_nonneg K g hgn p r)]
      exact (duhamelIntegrand_le K g hgn C hC hgb p r).trans_eq
        (indicator_of_mem hr (fun _ => C)).symm
    · rw [duhamelIntegrand_eq_zero_of_time_not_mem K g a b hgt p r hr]
      simp only [norm_zero, f, indicator_of_notMem hr, le_refl]
  have hnorm := norm_integral_le_of_norm_le
    (μ := volume.restrict (Ioc p.time τplus)) (f := duhamelIntegrand K g p)
    (hf.mono_measure Measure.restrict_le_self) (Eventually.of_forall hn)
  have hnon : 0 ≤ duhamelPotential K τplus g p :=
    integral_nonneg (fun r => duhamelIntegrand_nonneg K g hgn p r)
  calc
    duhamelPotential K τplus g p ≤ ∫ r in Ioc p.time τplus, f r := by
      change |duhamelPotential K τplus g p| ≤ _ at hnorm
      rwa [abs_of_nonneg hnon] at hnorm
    _ ≤ ∫ r, f r := integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall hfn) hf
    _ = (b - a) * C := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const]
      simp only [Measure.real, volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
        smul_eq_mul]

/-- Compact spacetime support is contained in a finite absolute-time window. -/
theorem exists_time_window_of_hasCompactSupport
    (g : KineticPoint d → ℝ) (hg : HasCompactSupport g) :
    ∃ a b : ℝ, a ≤ b ∧ ∀ p, p.time ∉ Icc a b → g p = 0 := by
  have ht := hg.image continuous_time
  obtain ⟨a, ha⟩ := ht.bddBelow
  obtain ⟨b, hb⟩ := ht.bddAbove
  refine ⟨min a b, max a b, min_le_max, ?_⟩
  intro p hp
  apply image_eq_zero_of_notMem_tsupport
  intro hpg
  apply hp
  have hpt : p.time ∈ KineticPoint.time '' tsupport g := ⟨p, hpg, rfl⟩
  exact ⟨(min_le_left a b).trans (ha hpt), (hb hpt).trans (le_max_right a b)⟩

/-- Continuous compact nonnegative sources give a globally bounded Duhamel potential. -/
theorem duhamelPotential_exists_bound {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (τplus : ℝ)
    (g : KineticPoint d → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgn : ∀ p, 0 ≤ g p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, |duhamelPotential K τplus g p| ≤ C := by
  obtain ⟨C, hC⟩ := hg.bddAbove_range_of_hasCompactSupport hgc
  obtain ⟨a, b, hab, hgt⟩ := exists_time_window_of_hasCompactSupport g hgc
  refine ⟨(b - a) * max C 0, mul_nonneg (sub_nonneg.mpr hab) (le_max_right C 0), ?_⟩
  intro p
  have hnon : 0 ≤ duhamelPotential K τplus g p :=
    integral_nonneg (fun r => duhamelIntegrand_nonneg K g hgn p r)
  rw [abs_of_nonneg hnon]
  exact duhamelPotential_le_time_window K τplus g hgn (max C 0) (le_max_right C 0)
    (fun q => (hC (mem_range_self q)).trans (le_max_left C 0)) a b hab hgt p

/-- The source potential is bounded Borel for continuous compact nonnegative sources. -/
theorem duhamelPotential_boundedBorel {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω)
    (hγ : Continuous γ) (τplus : ℝ) (g : KineticPoint d → ℝ)
    (hg : Continuous g) (hgc : HasCompactSupport g) (hgn : ∀ p, 0 ≤ g p) :
    Measurable (duhamelPotential K τplus g) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ p, |duhamelPotential K τplus g p| ≤ C :=
  ⟨measurable_duhamelPotential K hΩ hγ τplus g hg.measurable,
    duhamelPotential_exists_bound K τplus g hg hgc hgn⟩

/-- A bounded Borel spacetime source restricted to one absolute-time state slice. -/
def duhamelSlice (g : BoundedBorel (KineticPoint d)) (r : ℝ) :
    BoundedBorel (EvolutionAmbientState d) := by
  refine ⟨fun w => g ⟨r, w.1, w.2⟩, ?_, ?_⟩
  · convert g.measurable.comp ((KineticPoint.measurable_equivProd_symm d).comp
      (measurable_const.prodMk measurable_id)) using 1
    rfl
  · obtain ⟨C, hC, hg⟩ := g.exists_bound
    exact ⟨C, hC, fun w => hg ⟨r, w.1, w.2⟩⟩

/-- Each source-time kernel integral equals the supplied terminal evolution action. -/
theorem duhamelSourceIntegral_eq_evolution {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (hΩ : MeasurableSet Ω)
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (g : BoundedBorel (KineticPoint d)) (σ r : ℝ) (hσr : σ ≤ r)
    (p : EvolutionState Ω γ σ) :
    duhamelSourceIntegral K g (evolutionQueryOfState Ω γ σ r hσr p) =
      S σ r hσr (terminalStateDatum (duhamelSlice g r)) p := by
  rw [hreal.2.1 σ r hσr p (terminalStateDatum (duhamelSlice g r))]
  unfold duhamelSourceIntegral
  rw [← K.map_fiberKernel_eq_master hΩ σ r hσr p]
  exact integral_map measurable_subtype_coe.aemeasurable
    (duhamelSlice g r).measurable.aestronglyMeasurable

end

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
