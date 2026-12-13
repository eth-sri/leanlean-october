module

public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.Realization
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-! # Elapsed-time Lebesgue measure for finite and infinite horizons -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

open MeasureTheory Set
open scoped ENNReal

/-- Positive elapsed times strictly below a finite or infinite horizon. -/
abbrev ElapsedTime (S : ℝ≥0∞) := {τ : ℝ // 0 < τ ∧ ENNReal.ofReal τ < S}

/-- Elapsed-time Lebesgue measure on its literal interval subtype. -/
def elapsedVolume (S : ℝ≥0∞) : Measure (ElapsedTime S) :=
  Measure.comap Subtype.val volume

/-- The literal ordered query at a positive elapsed time. -/
def elapsedQuery {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}
    (σ₀ : ℝ) (p : EvolutionState Ω γ σ₀) {S : ℝ≥0∞} (τ : ElapsedTime S) :
    EvolutionQuery Ω γ :=
  ⟨(σ₀, (σ₀ + τ.1, p.1)), le_add_of_nonneg_right τ.2.1.le, p.2⟩

/-- The elapsed-time carrier is a Borel subset, even at an infinite horizon. -/
theorem measurableSet_elapsedTime S :
    MeasurableSet {τ : ℝ | 0 < τ ∧ ENNReal.ofReal τ < S} :=
  measurableSet_Ioi.inter (ENNReal.measurable_ofReal measurableSet_Iio)

/-- Comap on this subtype is ordinary Lebesgue measure of its image. -/
theorem elapsedVolume_apply S s
    (hs : MeasurableSet s) : elapsedVolume S s = volume (Subtype.val '' s) := (MeasurableEmbedding.subtype_coe (measurableSet_elapsedTime S)).comap_apply volume s

/-- Elapsed Lebesgue measure is sigma finite for every horizon, including infinity. -/
instance elapsedVolume_sigmaFinite (S : ℝ≥0∞) : SigmaFinite (elapsedVolume S) := by
  apply SigmaFinite.of_map (elapsedVolume S)
    (f := (Subtype.val : ElapsedTime S → ℝ)) measurable_subtype_coe.aemeasurable
  have heq : (elapsedVolume S).map (Subtype.val : ElapsedTime S → ℝ) =
      volume.restrict {τ : ℝ | 0 < τ ∧ ENNReal.ofReal τ < S} := by
    exact map_comap_subtype_coe (measurableSet_elapsedTime S) volume
  rw [heq]
  infer_instance

/-- The Green construction has an s-finite elapsed measure for every horizon. -/
instance elapsedVolume_sFinite (S : ℝ≥0∞) : SFinite (elapsedVolume S) := inferInstance

section
variable {T S : ℝ≥0∞}

/-- The literal inclusion of a shorter elapsed-time carrier. -/
def elapsedInclusion (hTS : T ≤ S) : ElapsedTime T → ElapsedTime S :=
  fun τ => ⟨τ.1, τ.2.1, τ.2.2.trans_le hTS⟩

/-- The shorter-horizon inclusion is measurable. -/
theorem measurable_elapsedInclusion (hTS : T ≤ S) :
    Measurable (elapsedInclusion hTS) := measurable_subtype_coe.subtype_mk

/-- Horizon inclusion pushes Lebesgue measure to its exact time restriction. -/
theorem elapsedInclusion_map hTS :
    (elapsedVolume T).map (elapsedInclusion hTS) =
      (elapsedVolume S).restrict {τ | ENNReal.ofReal τ.1 < T} := by
  have ht : MeasurableSet {τ : ElapsedTime S | ENNReal.ofReal τ.1 < T} :=
    (ENNReal.measurable_ofReal.comp measurable_subtype_coe) measurableSet_Iio
  ext A hA
  rw [Measure.map_apply (measurable_elapsedInclusion hTS) hA,
    elapsedVolume_apply T _ ((measurable_elapsedInclusion hTS) hA),
    Measure.restrict_apply hA, elapsedVolume_apply S _ (hA.inter ht)]
  congr 1
  ext t
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨elapsedInclusion hTS τ, ⟨hτ, τ.2.2⟩, rfl⟩
  · rintro ⟨τ, ⟨hτ, htτ⟩, rfl⟩
    exact ⟨⟨τ.1, τ.2.1, htτ⟩, hτ, rfl⟩

end

/-- Finite elapsed-time volume is exactly the unnormalized horizon length. -/
theorem elapsedVolume_univ S (hS : 0 < S) :
    elapsedVolume (ENNReal.ofReal S) univ = ENNReal.ofReal S := by
  rw [elapsedVolume_apply _ _ MeasurableSet.univ]
  have himage : (Subtype.val : ElapsedTime (ENNReal.ofReal S) → ℝ) '' univ =
      {τ : ℝ | 0 < τ ∧ ENNReal.ofReal τ < ENNReal.ofReal S} := by
    aesop
  rw [himage]
  have he : {τ : ℝ | 0 < τ ∧ ENNReal.ofReal τ < ENNReal.ofReal S} = Ioo 0 S := by
    ext τ
    simp [mem_ofPred_eq, mem_Ioo, ENNReal.ofReal_lt_ofReal_iff hS]
  rw [he, Real.volume_Ioo, sub_zero]

open scoped ProbabilityTheory

/-! # Green measures from measurable kernel integration -/

/-- Source Green action, with elapsed time and (v,z) kept in that order. -/
def IsGreenMeasure {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}
    (K : MovingFiberKernel Ω γ) (σ₀ : ℝ) (S : ℝ≥0∞)
    (μ : Measure (EvolutionState Ω γ σ₀))
    (Γ : Measure (ElapsedTime S × EvolutionAmbientState d)) : Prop :=
  ∀ F : ElapsedTime S × EvolutionAmbientState d → ℝ≥0∞, Measurable F →
    (∫⁻ q, F q ∂Γ) =
      ∫⁻ p, ∫⁻ τ, ∫⁻ w, F (τ, w) ∂K.master (elapsedQuery σ₀ p τ)
        ∂elapsedVolume S ∂μ

/-- The master kernel is finite by its existing uniform mass bound. -/
instance master_isFiniteKernel {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}
    (K : MovingFiberKernel Ω γ) : ProbabilityTheory.IsFiniteKernel K.master :=
  ⟨1, ENNReal.one_lt_top, K.mass_le_one⟩

section
variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}

/-- The elapsed-query map is measurable on the fixed source fiber. -/
theorem measurable_elapsedQuery
    σ₀ S :
    Measurable (fun q : EvolutionState Ω γ σ₀ × ElapsedTime S => elapsedQuery σ₀ q.1 q.2) := by
  apply Measurable.subtype_mk
  fun_prop

/-- The literal master-kernel pullback at elapsed queries. -/
def elapsedKernel
    (K : MovingFiberKernel Ω γ) (σ₀ : ℝ) (S : ℝ≥0∞) :
    ProbabilityTheory.Kernel (EvolutionState Ω γ σ₀ × ElapsedTime S)
      (EvolutionAmbientState d) :=
  K.master.comap (fun q => elapsedQuery σ₀ q.1 q.2) (measurable_elapsedQuery σ₀ S)

section
variable (K : MovingFiberKernel Ω γ)

/-- The explicit product-kernel measure satisfies the Green characterization. -/
theorem compProd_isGreenMeasure σ₀ S
    μ [IsFiniteMeasure μ] :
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
      Measure.lintegral_compProd (hF.comp hm)
    _ = _ := lintegral_prod _
        ((hF.comp hm).lintegral_kernel_prod_right'.aemeasurable)

/-- Unique Green measure for a finite source measure and positive horizon. -/
theorem existsUnique_greenMeasure
    σ₀ S (hS : 0 < S)
    μ [IsFiniteMeasure μ] :
    ∃! Γ : Measure (ElapsedTime S × EvolutionAmbientState d),
      IsGreenMeasure K σ₀ S μ Γ := by
  refine ⟨_, compProd_isGreenMeasure K σ₀ S μ, ?_⟩
  intro Γ hΓ
  apply Measure.ext_of_lintegral
  intro F hF
  exact (hΓ F hF).trans (compProd_isGreenMeasure K σ₀ S μ F hF).symm

end

/-- Green measure chosen only from the proved existence and uniqueness theorem. -/
def greenMeasure
    (K : MovingFiberKernel Ω γ) (σ₀ : ℝ) (S : ℝ≥0∞) (hS : 0 < S)
    (μ : Measure (EvolutionState Ω γ σ₀)) [IsFiniteMeasure μ] :
    Measure (ElapsedTime S × EvolutionAmbientState d) :=
  (existsUnique_greenMeasure K σ₀ S hS μ).exists.choose

section
variable (K : MovingFiberKernel Ω γ)

/-- The defining Green action accompanies the unique-choice measure. -/
theorem greenMeasure_spec σ₀ S hS
    μ [IsFiniteMeasure μ] :
    IsGreenMeasure K σ₀ S μ (greenMeasure K σ₀ S hS μ) :=
  (existsUnique_greenMeasure K σ₀ S hS μ).exists.choose_spec

/-- Set-wise Green mass controls slabs and infinite-horizon local mass. -/
theorem greenMeasure_timeMarginal_le σ₀ S
    μ [IsFiniteMeasure μ]
    (Γ : Measure (ElapsedTime S × EvolutionAmbientState d))
    (hΓ : IsGreenMeasure K σ₀ S μ Γ) A
    (hA : MeasurableSet A) : Γ (Prod.fst ⁻¹' A) ≤ μ univ * elapsedVolume S A := by
  have hpre : MeasurableSet ((Prod.fst : ElapsedTime S × EvolutionAmbientState d →
      ElapsedTime S) ⁻¹' A) := measurable_fst hA
  rw [← lintegral_indicator_one hpre]
  rw [hΓ ((Prod.fst ⁻¹' A).indicator 1) (measurable_one.indicator hpre)]
  calc
    _ ≤ ∫⁻ p, ∫⁻ τ, A.indicator (fun _ => 1) τ ∂elapsedVolume S ∂μ := by
      apply lintegral_mono
      intro p
      apply lintegral_mono
      intro τ
      by_cases ht : τ ∈ A
      · simpa only [Set.indicator, mem_preimage, ht, ↓reduceIte, Pi.one_apply,
          lintegral_one] using K.mass_le_one (elapsedQuery σ₀ p τ)
      · simp [ht, ↓reduceIte]
    _ = μ univ * elapsedVolume S A := by
      have he : (∫⁻ τ, A.indicator (fun _ => 1) τ ∂elapsedVolume S) =
          elapsedVolume S A := lintegral_indicator_one hA
      rw [he, lintegral_const]
      exact mul_comm _ _

/-- Restricting the horizon commutes with the Green action, without renormalization. -/
theorem greenMeasure_horizonRestriction σ₀
    T S hTS
    μ [IsFiniteMeasure μ]
    ΓT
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
      have Hm : Measurable (fun τ =>
          ∫⁻ w, F (τ, w) ∂K.master (elapsedQuery σ₀ p τ)) := by
        have : ProbabilityTheory.IsFiniteKernel (elapsedKernel K σ₀ S) := by
          unfold elapsedKernel
          infer_instance
        exact ((hF.comp (measurable_fst.snd.prodMk measurable_snd)).lintegral_kernel_prod_right' (κ := elapsedKernel K σ₀ S)).comp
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
      · simp [ht, ↓reduceIte]
      · simp only [Set.indicator, mem_ofPred_eq, ht, ↓reduceIte, lintegral_zero]

/-- Finite-horizon mass bound uses the initial mass and the unnormalized time length. -/
theorem greenMeasure_mass_le
    σ₀ S (hS : 0 < S)
    μ [IsFiniteMeasure μ]
    (Γ : Measure (ElapsedTime (ENNReal.ofReal S) × EvolutionAmbientState d))
    (hΓ : IsGreenMeasure K σ₀ (ENNReal.ofReal S) μ Γ) :
    Γ Set.univ ≤ μ Set.univ * ENNReal.ofReal S := by
  simpa [preimage_univ, elapsedVolume_univ S hS] using
    greenMeasure_timeMarginal_le K σ₀ (ENNReal.ofReal S) μ Γ hΓ univ MeasurableSet.univ

end

end

/-! # Fourier projection by its unique measure characterization -/

section
variable {d : ℕ}

/-- Displacement Fourier phase, with terminal states ordered (v,z). -/
def fourierPhase (ξ z : PDE.Vec d) (q : EvolutionAmbientState d) : ℂ :=
  Complex.exp (-Complex.I * (PDE.vecDot ξ (q.2 - z) : ℂ))

/-- Exact source characterization of the Fourier-projected complex measure. -/
def IsFourierProjection {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}
    (K : MovingFiberKernel Ω γ) (q : EvolutionQuery Ω γ) (ξ : PDE.Vec d)
    (ν : ComplexMeasure (PDE.Vec d)) : Prop :=
  ∀ E : Set (PDE.Vec d), MeasurableSet E →
    ν E = ∫ w in E ×ˢ Set.univ, fourierPhase ξ q.1.2.2.2 w ∂K.master q

/-- The phase has modulus one. -/
theorem norm_fourierPhase ξ z (q : EvolutionAmbientState d) :
    ‖fourierPhase ξ z q‖ = 1 := by
  simp [fourierPhase, Complex.norm_exp, Complex.mul_re]

/-- The phase is continuous. -/
theorem continuous_fourierPhase (ξ z : PDE.Vec d) :
    Continuous (fourierPhase ξ z) := by
  unfold fourierPhase PDE.vecDot
  fun_prop

end

/-- Master measures are finite by their sub-Markov bound. -/
instance master_isFiniteMeasure {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}
    (K : MovingFiberKernel Ω γ) (q : EvolutionQuery Ω γ) : IsFiniteMeasure (K.master q) :=
  ⟨(K.mass_le_one q).trans_lt ENNReal.one_lt_top⟩

section
variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}

section
variable (K : MovingFiberKernel Ω γ) (q : EvolutionQuery Ω γ)

/-- Modulus-one phases are integrable without additional hypotheses. -/
theorem fourierPhase_integrable (ξ z : PDE.Vec d) :
    Integrable (fourierPhase ξ z) (K.master q) := Integrable.mono' (integrable_const 1)
    (continuous_fourierPhase ξ z).measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun w => (norm_fourierPhase ξ z w).le))

/-- The concrete density pushforward has the source characterization. -/
theorem densityMap_isFourierProjection
    (ξ : PDE.Vec d) : IsFourierProjection K q ξ
      (((K.master q).withDensityᵥ (fourierPhase ξ q.1.2.2.2)).map Prod.fst) := by
  intro E hE
  rw [VectorMeasure.map_apply _ measurable_fst hE,
    withDensityᵥ_apply (fourierPhase_integrable K q ξ _) (measurable_fst hE)]
  have hset : (Prod.fst : EvolutionAmbientState d → PDE.Vec d) ⁻¹' E = E ×ˢ univ := by
    ext w
    simp
  rw [hset]

/-- Well-definedness must be proved before materializing the Fourier measure. -/
theorem existsUnique_fourierProjection ξ :
    ∃! ν : ComplexMeasure (PDE.Vec d), IsFourierProjection K q ξ ν := by
  refine ⟨_, densityMap_isFourierProjection K q ξ, ?_⟩
  intro ν hν
  apply VectorMeasure.ext
  intro E hE
  exact (hν E hE).trans (densityMap_isFourierProjection K q ξ E hE).symm

end

/-- Fourier measure selected only after existence and uniqueness are proved. -/
def fourierProjection
    (K : MovingFiberKernel Ω γ) (q : EvolutionQuery Ω γ) (ξ : PDE.Vec d) :
    ComplexMeasure (PDE.Vec d) := (existsUnique_fourierProjection K q ξ).exists.choose

section
variable (K : MovingFiberKernel Ω γ) (q : EvolutionQuery Ω γ) (ξ : PDE.Vec d)

/-- The full characterization accompanies the unique-choice definition. -/
theorem fourierProjection_spec :
    IsFourierProjection K q ξ (fourierProjection K q ξ) :=
  (existsUnique_fourierProjection K q ξ).exists.choose_spec

/-- Any characterized measure equals the integrable density pushforward. -/
theorem fourierProjection_eq_densityMap ν (hν : IsFourierProjection K q ξ ν) :
    ν = ((K.master q).withDensityᵥ (fourierPhase ξ q.1.2.2.2)).map Prod.fst := by
  apply VectorMeasure.ext
  intro E hE
  exact (hν E hE).trans (densityMap_isFourierProjection K q ξ E hE).symm

end

end

/-! # Variation and support of Fourier projection -/

section
variable {d : ℕ}

/-- Variation is dominated by the source velocity marginal. -/
theorem fourierProjection_variation_le {Ω}
    {γ} K
    (q : EvolutionQuery Ω γ) (ξ : PDE.Vec d)
    ν (hν : IsFourierProjection K q ξ ν) :
    ν.variation ≤ K.firstMarginal q := by
  rw [fourierProjection_eq_densityMap K q ξ ν hν]
  calc
    _ ≤ (((K.master q).withDensityᵥ (fourierPhase ξ q.1.2.2.2)).variation).map Prod.fst :=
      VectorMeasure.variation_map_le
    _ = (K.master q).map Prod.fst := by
      rw [Measure.variation_withDensityᵥ (fourierPhase_integrable K q ξ _)]
      have hphase : (‖fourierPhase ξ q.1.2.2.2 ·‖ₑ) = 1 := by
        funext w
        rw [← ofReal_norm, norm_fourierPhase]
        norm_num
      rw [hphase, withDensity_one]
    _ = K.firstMarginal q := rfl

/-- Total variation on the whole carrier, before any conversion to real. -/
abbrev totalVariationNorm (ν : ComplexMeasure (PDE.Vec d)) : ℝ≥0∞ :=
  ν.variation Set.univ

section
variable {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d} (K : MovingFiberKernel Ω γ)
  (q : EvolutionQuery Ω γ)

/-- The projected measure has total variation at most one. -/
theorem fourierProjection_totalVariation_le_one (ξ : PDE.Vec d)
    ν (hν : IsFourierProjection K q ξ ν) :
    totalVariationNorm ν ≤ 1 := by
  apply (Measure.le_iff.1 (fourierProjection_variation_le K q ξ ν hν) univ
    MeasurableSet.univ).trans
  rw [MovingFiberKernel.firstMarginal, ProbabilityTheory.Kernel.fst_apply,
    Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
  exact K.mass_le_one q

section
variable (ν : ComplexMeasure (PDE.Vec d)) (hν : IsFourierProjection K q 0 ν)
include hν

/-- A full zero-mode equality usable for vector-measure rewriting. -/
theorem fourierProjection_zero_measure :
    ν = (K.firstMarginal q).withDensityᵥ (fun _ => 1) := by
  have hm : IsFiniteMeasure (K.firstMarginal q) := by
    change IsFiniteMeasure ((K.master q).map Prod.fst)
    infer_instance
  apply VectorMeasure.ext
  intro E hE
  rw [show ν E = (K.firstMarginal q E).toReal from by
      have hz : fourierPhase 0 q.1.2.2.2 = fun _ => (1 : ℂ) := by
        funext w
        simp [fourierPhase, PDE.vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
          Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      rw [hν E hE, hz]
      change _ = (((Measure.map Prod.fst (K.master q)) E).toReal : ℂ)
      rw [Measure.map_apply measurable_fst hE]
      have hset : (Prod.fst : EvolutionAmbientState d → PDE.Vec d) ⁻¹' E = E ×ˢ univ := by
        ext w
        simp
      rw [hset]
      simp only [setIntegral_const, measureReal_def, Complex.real_smul, mul_one], withDensityᵥ_apply (integrable_const 1) hE]
  simp [setIntegral_const, measureReal_def, Complex.real_smul, mul_one]

end

end

end

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-!
# Smooth compactly supported tests determine finite measures

Two finite Borel measures on a finite-dimensional real normed space which both
vanish off an open set `U` are equal as soon as they have the same integral
against every smooth `[0,1]`-valued function with compact support inside `U`.
-/

open MeasureTheory Set Topology

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A smooth cutoff, compactly supported in an open set, equal to one on a compact set. -/
theorem exists_smooth_cutoff {C V : Set E} (hC : IsCompact C) (hV : IsOpen V) (hCV : C ⊆ V) :
    ∃ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ V ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ ∀ x ∈ C, φ x = 1 := by
  obtain ⟨W, hW, hCW, hWV, hWc⟩ := exists_open_between_and_isCompact_closure hC hV hCV
  obtain ⟨φ, hφ, hrange, hsupp, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hW hC.isClosed hCW
  have hts : tsupport φ = closure W := by rw [tsupport, hsupp]
  refine ⟨φ, hφ, ?_, ?_, fun x => hrange (mem_range_self x), fun x hx => (hone x).mp hx⟩
  · rw [HasCompactSupport, hts]; exact hWc
  · rw [hts]; exact hWV

section
variable {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Finite measures vanishing off an open set `U` are determined by smooth compact tests in `U`. -/
theorem measure_eq_of_smooth_integral_eq {U} (hU : IsOpen U) (hμ : μ Uᶜ = 0) (hν : ν Uᶜ = 0)
    (h : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) → ∫ x, φ x ∂μ = ∫ x, φ x ∂ν) :
    μ = ν := by
  have hle : ∀ {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      (∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
        (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) → ∫ x, φ x ∂μ = ∫ x, φ x ∂ν) →
      ∀ V, IsOpen V → V ⊆ U → μ V ≤ ν V := by
    intro μ ν _ _ h V hV hVU
    refine le_of_forall_lt fun r hr => ?_
    obtain ⟨C, hCV, hCc, hrC⟩ := hV.exists_lt_isCompact hr
    exact hrC.trans_le (by
        obtain ⟨φ, hφ, hφc, hφV, hφr, hφ1⟩ := exists_smooth_cutoff hCc hV hCV
        have hint : ∀ (m : Measure E) [IsFiniteMeasure m], Integrable φ m := fun m _ =>
          (hφ.continuous).integrable_of_hasCompactSupport hφc
        have h1 := by
          calc μ.real C = ∫ x, C.indicator 1 x ∂μ := by
                rw [integral_indicator_one hCc.measurableSet]
            _ ≤ ∫ x, φ x ∂μ := by
                refine integral_mono ((integrable_const (1 : ℝ)).indicator hCc.measurableSet) (hint μ) ?_
                intro x
                by_cases hx : x ∈ C
                · simp [hx, hφ1]
                · simpa [hx] using (hφr x).1
        exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
          (h1.trans ((h φ hφ hφc (hφV.trans hVU) hφr).le.trans (by
            calc ∫ x, φ x ∂ν ≤ ∫ x, V.indicator 1 x ∂ν := by
                  refine integral_mono (hint ν) ((integrable_const (1 : ℝ)).indicator hV.measurableSet) ?_
                  intro x
                  by_cases hx : x ∈ V
                  · simpa [hx] using (hφr x).2
                  · have : φ x = 0 := by
                      by_contra hne
                      exact hx (hφV (subset_tsupport φ hne))
                    simp [hx, this]
              _ = ν.real V := by rw [integral_indicator_one hV.measurableSet]))))
  have hopen : ∀ {m : Measure E}, m Uᶜ = 0 → ∀ O, m O = m (O ∩ U) := by
    intro m hm O
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    calc m O ≤ m ((O ∩ U) ∪ Uᶜ) := measure_mono (fun x hx => by
          grind)
      _ ≤ m (O ∩ U) + m Uᶜ := measure_union_le _ _
      _ = m (O ∩ U) := by rw [hm, add_zero]
  have key : ∀ O, IsOpen O → μ O = ν O := by
    intro O hO
    rw [hopen hμ, hopen hν]
    have hOU := hO.inter hU
    grind
  exact ext_of_generate_finite {s : Set E | IsOpen s} BorelSpace.measurable_eq
    isPiSystem_isOpen key (key univ isOpen_univ)

end

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-!
# Uniqueness of supplied terminal-evolution realizations

Two supplied realizations `(S, K)` and `(S', K')` of the same terminal-evolution data are
equal.  Classical uniqueness identifies the operators on smooth compactly supported data; the
integral representation then identifies the finite kernel measures against all smooth
compactly supported tests in the open terminal fiber, which determine finite Borel measures.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

open MeasureTheory Set
open HypoellipticAleksandrov.Parabolic

variable {d : ℕ} {Ω : Set (PDE.Vec d)} {γ : ℝ → PDE.Vec d}

/-- A smooth `[0,1]`-valued function, viewed as a bounded Borel datum. -/
def smoothTestDatum (φ : EvolutionAmbientState d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hr : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) : BoundedBorel (EvolutionAmbientState d) :=
  ⟨φ, hφ.continuous.measurable, 1, zero_le_one, fun x => by
    rw [abs_of_nonneg (hr x).1]; exact (hr x).2⟩

/-- Two realizations give the same operator value on every smooth compact datum. -/
theorem realizes_fiber_integral_eq {B} {b}
    {S S'} {K K'}
    hΩ
    (h : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (h' : RealizesTerminalEvolution Ω γ hΩ B b S' K')
    σ τ hστ p
    F (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    ∫ q, F q.1 ∂K.fiberKernel hΩ σ τ hστ p = ∫ q, F q.1 ∂K'.fiberKernel hΩ σ τ hστ p := by
  obtain ⟨u, hu, hup, huniq⟩ := h.1 τ F hF
  obtain ⟨u', hu', hup', -⟩ := h'.1 τ F hF
  have hmem : ⟨σ, p.1.1, p.1.2⟩ ∈ evolutionPastClosedCylinder Ω γ τ :=
    ⟨hστ, subset_closure p.2.1⟩
  have hEq := huniq u' hu' hmem
  calc ∫ q, F q.1 ∂K.fiberKernel hΩ σ τ hστ p
      = S σ τ hστ (terminalStateDatum F) p := (h.2.1 σ τ hστ p (terminalStateDatum F)).symm
    _ = u ⟨σ, p.1.1, p.1.2⟩ := (hup σ hστ p).symm
    _ = u' ⟨σ, p.1.1, p.1.2⟩ := hEq.symm
    _ = S' σ τ hστ (terminalStateDatum F) p := hup' σ hστ p
    _ = ∫ q, F q.1 ∂K'.fiberKernel hΩ σ τ hστ p := h'.2.1 σ τ hστ p (terminalStateDatum F)

/-- The ambient master integral of a measurable function is the fiber integral of its
restriction. -/
theorem integral_master_eq_fiber (K : MovingFiberKernel Ω γ) hΩ
    σ τ hστ p (F : EvolutionAmbientState d → ℝ)
    (hF : Measurable F) :
    ∫ x, F x ∂K.master (evolutionQueryOfState Ω γ σ τ hστ p) =
      ∫ q, F q.1 ∂K.fiberKernel hΩ σ τ hστ p := by
  rw [← K.map_fiberKernel_eq_master,
    integral_map measurable_subtype_coe.aemeasurable hF.aestronglyMeasurable]

/-- Source uniqueness extends from compact smooth data to kernels and all Borel data. -/
theorem terminalEvolution_unique {d} Ω
    γ hΩ
    (B : FullKineticCoefficient d) b
    S S' K K'
    (h : RealizesTerminalEvolution Ω γ
      (measurableSet_of_isAdmissibleEvolutionDomain hΩ) B b S K)
    (h' : RealizesTerminalEvolution Ω γ
      (measurableSet_of_isAdmissibleEvolutionDomain hΩ) B b S' K') :
    S = S' ∧ K = K' := by
  have hK : K = K' := by
    let hΩo := isOpen_of_isAdmissibleEvolutionDomain hΩ
    have hm : K.master = K'.master := by
      ext q : 1
      have hU : IsOpen (evolutionStateSet Ω γ q.1.2.1) :=
        (isOpen_movingDomain hΩo _).prod isOpen_univ
      have hq : evolutionQueryOfState Ω γ q.1.1 q.1.2.1 q.2.1 ⟨q.1.2.2, q.2.2⟩ = q := rfl
      have : ProbabilityTheory.IsFiniteKernel K.master := ⟨1, ENNReal.one_lt_top, K.mass_le_one⟩
      have : ProbabilityTheory.IsFiniteKernel K'.master := ⟨1, ENNReal.one_lt_top, K'.mass_le_one⟩
      have hz : ∀ m : Measure (EvolutionAmbientState d),
          m.restrict (evolutionStateSet Ω γ q.1.2.1) = m → m (evolutionStateSet Ω γ q.1.2.1)ᶜ = 0 := by
        intro m hm
        rw [← hm, Measure.restrict_apply hU.measurableSet.compl, compl_inter_self, measure_empty]
      refine measure_eq_of_smooth_integral_eq hU (hz _ (K.terminal_support q))
        (hz _ (K'.terminal_support q)) ?_
      intro φ hφ hφc hφU hφr
      have hF : IsSmoothCompactTerminalDatum Ω γ q.1.2.1 (smoothTestDatum φ hφ hφr) :=
        ⟨hφ, hφc, hφU⟩
      rw [← hq]
      rw [integral_master_eq_fiber K hΩo.measurableSet _ _ _ _ φ hφ.continuous.measurable,
        integral_master_eq_fiber K' hΩo.measurableSet _ _ _ _ φ hφ.continuous.measurable]
      exact realizes_fiber_integral_eq hΩo.measurableSet h h' q.1.1 q.1.2.1 q.2.1
        ⟨q.1.2.2, q.2.2⟩ _ hF
    obtain ⟨m, hs, hl⟩ := K
    obtain ⟨m', hs', hl'⟩ := K'
    cases hm
    rfl
  subst hK
  refine ⟨?_, rfl⟩
  funext σ τ hστ
  apply LinearMap.ext
  intro f
  apply BoundedBorel.ext
  intro p
  rw [h.2.1, h'.2.1]

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
