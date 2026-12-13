module

public import HypoellipticAleksandrov.KineticAleksandrov.Green.SlabFourier
public import HypoellipticAleksandrov.KineticAleksandrov.Interval.Decay
public import HypoellipticAleksandrov.KineticAleksandrov.Interval.Occupation

/-! # Literal zero extension of the interval transition kernel

The extension is zero for starting velocities outside the interval. It is a
measure-theoretic carrier adapter, not a whole-space PDE realization.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Interval

open Set MeasureTheory HypoellipticAleksandrov
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open HypoellipticAleksandrov.KineticAleksandrov.Decay

/-- The whole-space carrier used by the adapter is measurable. -/
theorem intervalWholeSpace_measurable : MeasurableSet (wholeSpace 1) := MeasurableSet.univ

section
variable {a c : ℝ}

/-- Include a literal interval query in the stationary whole-space query carrier. -/
def intervalQueryInclusion :
    EvolutionQuery (PDE.oneDimensionalAxisBox a c) stationary →
      EvolutionQuery (wholeSpace 1) (fun _ => (0 : PDE.Vec 1)) :=
  fun q => ⟨q.1, q.2.1, by rw [movingDomain_wholeSpace]; trivial, q.2.2.2⟩

/-- Inclusion of interval queries is a measurable embedding. -/
theorem intervalQueryInclusion_measurableEmbedding
    (hJ : MeasurableSet (PDE.oneDimensionalAxisBox a c)) :
    MeasurableEmbedding (intervalQueryInclusion (a := a) (c := c)) := by
  have hq : MeasurableSet {q : RawEvolutionQuery 1 |
      q.1 ≤ q.2.1 ∧ q.2.2.1 ∈ movingDomain (PDE.oneDimensionalAxisBox a c)
        stationary q.1 ∧ q.2.2.2 ∈ univ} := by
    simp only [movingDomain_stationary, mem_univ, and_true]
    exact (measurableSet_le
      (show Measurable (fun q : RawEvolutionQuery 1 => q.1) from by fun_prop)
      (show Measurable (fun q : RawEvolutionQuery 1 => q.2.1) from by fun_prop)).inter
      (hJ.preimage (show Measurable (fun q : RawEvolutionQuery 1 => q.2.2.1) from
        by fun_prop))
  have he := MeasurableEmbedding.subtype_coe hq
  refine ⟨?_, ?_, ?_⟩
  · intro p q hpq
    apply Subtype.ext
    exact congrArg (·.1) hpq
  · apply Measurable.subtype_mk
    exact measurable_subtype_coe
  · intro A hA
    have heq : intervalQueryInclusion '' A =
        (Subtype.val : EvolutionQuery (wholeSpace 1) (fun _ => 0) →
          RawEvolutionQuery 1) ⁻¹' (Subtype.val '' A) := by
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, rfl⟩
      · rintro ⟨p, hp, he⟩
        exact ⟨p, hp, Subtype.ext he⟩
    rw [heq]
    exact (he.measurableSet_image.2 hA).preimage measurable_subtype_coe

/-- Zero-extended master kernel, with the same ambient terminal state measure. -/
def intervalExtensionMaster
    (hJ : MeasurableSet (PDE.oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (PDE.oneDimensionalAxisBox a c) stationary) :
    ProbabilityTheory.Kernel
      (EvolutionQuery (wholeSpace 1) (fun _ => (0 : PDE.Vec 1))) (EvolutionAmbientState 1) where
  toFun := Function.extend intervalQueryInclusion K.master (fun _ => 0)
  measurable' := (intervalQueryInclusion_measurableEmbedding hJ).measurable_extend
    K.master.measurable measurable_const

/-- The zero extension agrees exactly with the interval master at interior queries. -/
theorem intervalExtensionMaster_inside
    (hJ : MeasurableSet (PDE.oneDimensionalAxisBox a c))
    K
    q :
    intervalExtensionMaster hJ K (intervalQueryInclusion q) = K.master q := by
  change Function.extend intervalQueryInclusion K.master (fun _ => 0)
    (intervalQueryInclusion q) = K.master q
  exact (intervalQueryInclusion_measurableEmbedding hJ).injective.extend_apply _ _ q

/-- The adapted kernel has whole-space carriers and zero transitions outside the interval. -/
def intervalExtension
    (hJ : MeasurableSet (PDE.oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (PDE.oneDimensionalAxisBox a c) stationary) :
    MovingFiberKernel (wholeSpace 1) (fun _ => (0 : PDE.Vec 1)) where
  master := intervalExtensionMaster hJ K
  terminal_support := by
    intro q
    simp only [evolutionStateSet, movingDomain_wholeSpace, univ_prod_univ,
      Measure.restrict_univ]
  mass_le_one := by
    intro q
    by_cases hq : ∃ p : EvolutionQuery (PDE.oneDimensionalAxisBox a c) stationary,
      intervalQueryInclusion p = q
    · obtain ⟨p, rfl⟩ := hq
      rw [intervalExtensionMaster_inside]
      exact K.mass_le_one p
    · change (Function.extend intervalQueryInclusion K.master (fun _ => 0) q) univ ≤ 1
      rw [Function.extend_apply' _ _ _ hq]
      exact zero_le

end

/-! # Fixed-time fibers of the zero extension

Interior fibers are the exact pushforwards under inclusion of interval states.
Exterior starting fibers vanish.
-/

section
variable {a c : ℝ}

/-- Include an interval state in the whole-space fiber at the same time. -/
def intervalStateInclusion (σ : ℝ) :
    EvolutionState (PDE.oneDimensionalAxisBox a c) stationary σ →
      EvolutionState (wholeSpace 1) (fun _ => (0 : PDE.Vec 1)) σ :=
  fun p => ⟨p.1, by rw [evolutionStateSet, movingDomain_wholeSpace]; trivial⟩

/-- The fixed-time state inclusion is measurable. -/
theorem measurable_intervalStateInclusion σ :
    Measurable (intervalStateInclusion (a := a) (c := c) σ) :=
  measurable_subtype_coe.subtype_mk

section
variable (hJ : MeasurableSet (PDE.oneDimensionalAxisBox a c))

/-- Exterior queries have zero master measure under the extension. -/
theorem intervalExtensionMaster_outside
    K
    q
    (hq : q.1.2.2.1 ∉ PDE.oneDimensionalAxisBox a c) :
    intervalExtensionMaster hJ K q = 0 := by
  apply Function.extend_apply'
  rintro ⟨p, hp⟩
  have he : p.1 = q.1 := congrArg Subtype.val hp
  apply hq
  rw [← he]
  simpa using p.2.2.1

/-- Interior extended fibers are literal pushforwards of the original interval fibers. -/
theorem intervalExtension_fiber_inside
    K
    σ τ hστ
    p :
    (intervalExtension hJ K).fiberKernel intervalWholeSpace_measurable σ τ hστ
      (intervalStateInclusion σ p) =
      (K.fiberKernel hJ σ τ hστ p).map (intervalStateInclusion τ) := by
  apply (MeasurableEmbedding.subtype_coe
    (measurableSet_evolutionStateSet intervalWholeSpace_measurable τ)).map_injective
  rw [(intervalExtension hJ K).map_fiberKernel_eq_master,
    Measure.map_map measurable_subtype_coe (measurable_intervalStateInclusion τ)]
  change intervalExtensionMaster hJ K
    (intervalQueryInclusion (evolutionQueryOfState (PDE.oneDimensionalAxisBox a c)
      stationary σ τ hστ p)) =
    (K.fiberKernel hJ σ τ hστ p).map Subtype.val
  rw [intervalExtensionMaster_inside, K.map_fiberKernel_eq_master]

/-- Starting outside the interval gives the zero fixed-time fiber. -/
theorem intervalExtension_fiber_outside
    K
    σ τ hστ
    p
    (hp : p.1.1 ∉ PDE.oneDimensionalAxisBox a c) :
    (intervalExtension hJ K).fiberKernel intervalWholeSpace_measurable σ τ hστ p = 0 := by
  rw [MovingFiberKernel.fiberKernel_apply]
  change Measure.comap Subtype.val (intervalExtensionMaster hJ K
    (evolutionQueryOfState (wholeSpace 1) (fun _ => 0) σ τ hστ p)) = 0
  rw [intervalExtensionMaster_outside hJ K _ hp, Measure.comap_zero]

end

end

open scoped ProbabilityTheory

/-! # Chapman–Kolmogorov for the literal zero extension

No endpoint identity is asserted for exterior starts. Composition is preserved
because every nonzero intermediate transition stays inside the interval.
-/

/-! # Position-translation covariance of the zero extension

Position translation does not alter interval membership of velocity. Thus it
commutes with inclusion and preserves both interior and zero exterior fibers.
-/

/-- Inclusion of interval states commutes with position translation. -/
theorem intervalStateInclusion_shift {a c} σ z
    p :
    evolutionStateShift (wholeSpace 1) (fun _ => 0) σ z
      (intervalStateInclusion σ p) =
      intervalStateInclusion σ
        (evolutionStateShift (PDE.oneDimensionalAxisBox a c) stationary σ z p) := rfl

/-! # First marginals of the zero extension

The adapter agrees at interior starts and vanishes at exterior starts.
-/

section
variable {a c : ℝ} (hJ : MeasurableSet (PDE.oneDimensionalAxisBox a c))
include hJ

variable (K : MovingFiberKernel (PDE.oneDimensionalAxisBox a c) stationary) (σ τ : ℝ)
  (hστ : σ ≤ τ)

/-- Whole-space scalar queries inside the interval recover the original first marginal. -/
theorem intervalExtension_first_inside (v : PDE.oneDimensionalAxisBox a c) :
    (intervalExtension hJ K).firstMarginal (wholeSpaceQuery σ τ hστ v.1 0) =
      K.firstMarginal (movingQuery σ τ hστ v.1 0
        (by simpa only [movingDomain_stationary] using v.2)) := by
  unfold MovingFiberKernel.firstMarginal
  rw [ProbabilityTheory.Kernel.fst_apply, ProbabilityTheory.Kernel.fst_apply]
  congr 1
  change intervalExtensionMaster hJ K (intervalQueryInclusion
    (movingQuery σ τ hστ v.1 0
      (by simpa only [movingDomain_stationary] using v.2))) = _
  exact intervalExtensionMaster_inside hJ K _

/-- Whole-space first marginals vanish when the starting velocity is exterior. -/
theorem intervalExtension_first_outside v
    (hv : v ∉ PDE.oneDimensionalAxisBox a c) :
    (intervalExtension hJ K).firstMarginal (wholeSpaceQuery σ τ hστ v 0) = 0 := by
  unfold MovingFiberKernel.firstMarginal
  rw [ProbabilityTheory.Kernel.fst_apply]
  change Measure.map Prod.fst (intervalExtensionMaster hJ K
    (wholeSpaceQuery σ τ hστ v 0)) = 0
  rw [intervalExtensionMaster_outside hJ K _ hv, Measure.map_zero]

end

open HypoellipticAleksandrov.Parabolic
open HypoellipticAleksandrov.KineticAleksandrov.Green
open scoped ENNReal

/-! # Occupation estimates on the zero-extension carrier

Ambient initial measures are pulled back to the interval subtype. The constructed
interval density is extended by zero, preserving every occupation norm bound.
-/

/-- The proved interval occupation constants also bound its zero-extension carrier. -/
theorem intervalExtension_occupation
    lam Lam (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ C,
    ∀ m Lb, 0 < m → m ≤ Lb →
    ∀ a c (_hac : a < c) B b,
    SourceSetting lam Lam m Lb (PDE.oneDimensionalAxisBox a c) B b →
    ∀ hJ
      S
      K,
    RealizesTerminalEvolution (PDE.oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) b S K → OccupationBoundedBy (intervalExtension hJ K) C := by
  obtain ⟨C, hC, hocc⟩ := interval_occupation lam Lam hlam hlamLam
  refine ⟨C, ?_⟩
  intro m Lb hm hmLb a c hac B b hs hJ S K hr
  refine ⟨fun γ hγ1 hγ2 => hC γ hγ1 (by norm_num [slabGamma0] at hγ2; exact hγ2), ?_⟩
  intro ρ _ σ T hT
  let ρj : Measure (PDE.oneDimensionalAxisBox a c) := Measure.comap Subtype.val ρ
  have hρj :
    (Measure.comap (Subtype.val : PDE.oneDimensionalAxisBox a c → PDE.Vec 1) ρ) univ ≤
    ρ univ := by
    rw [(MeasurableEmbedding.subtype_coe hJ).comap_apply]
    exact measure_mono (subset_univ _)
  have : IsFiniteMeasure ρj := ⟨hρj.trans_lt (measure_lt_top ρ univ)⟩
  obtain ⟨g, hgm, hg0, hchar, hb⟩ :=
    hocc m Lb hm hmLb a c hac B b hs hJ S K hr σ T hT ρj
  have hp := (interval_evolution_clauses hac B b hs hJ S K hr).2.1
  let U := Ioo 0 T ×ˢ PDE.oneDimensionalAxisBox a c
  let gw := U.indicator g
  have hU : MeasurableSet U := measurableSet_Ioo.prod hJ
  have hUR : U ⊆ Ioo 0 T ×ˢ univ := prod_mono Subset.rfl (subset_univ _)
  refine ⟨gw, ⟨hgm.indicator hU, (fun p => by
    by_cases hp : p ∈ U
    · simpa [gw, indicator_of_mem hp] using hg0 p
    · simp [gw, indicator_of_notMem hp, le_refl]), ?_⟩, ?_⟩
  · intro φ
    have hfun : (fun p => φ p * gw p) = U.indicator (fun p => φ p * g p) := by
      funext p
      by_cases hp : p ∈ U <;> simp [gw, hp]
    rw [hfun, integral_indicator hU, Measure.restrict_restrict_of_subset hUR, hchar]
    let F := fun v =>
      ∫ t : ElapsedTime (ENNReal.ofReal T), ∫ w, φ (t.1, w)
        ∂(intervalExtension hJ K).firstMarginal
          (wholeSpaceQuery σ (σ + t.1) (le_add_of_nonneg_right t.2.1.le) v 0)
        ∂elapsedVolume (ENNReal.ofReal T)
    have hFzero : ∀ v, v ∉ PDE.oneDimensionalAxisBox a c → F v = 0 := by
      intro v hv
      dsimp [F]
      simp_rw [intervalExtension_first_outside hJ K σ _ _ v hv]
      simp
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hFzero,
      ← integral_subtype_comap hJ F]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun v => ?_
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun t => ?_
    dsimp only
    rw [intervalExtension_first_inside,
      interval_firstMarginal_eq_parabolic hJ K B hp]
  · intro γ hγ1 hγ2
    have hγ2' := by norm_num [slabGamma0] at hγ2; exact hγ2
    obtain ⟨hgLp, hgBound⟩ := hb γ hγ1 hγ2'
    have hnorm : eLpNorm gw (ENNReal.ofReal γ)
        (volume.restrict (Ioo 0 T ×ˢ univ)) =
        eLpNorm g (ENNReal.ofReal γ) (volume.restrict U) := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hU,
        Measure.restrict_restrict_of_subset hUR]
    refine ⟨by
      change _ < ⊤
      rw [hnorm]
      exact hgLp.eLpNorm_lt_top, ?_⟩
    have hbd : eLpNorm gw (ENNReal.ofReal γ)
        (volume.restrict (Ioo 0 T ×ˢ univ)) ≤
        ENNReal.ofReal (C γ * (ρ univ).toReal * T ^ slabBeta 1 γ) := by
      rw [hnorm]
      have hβ : slabBeta 1 γ = 3 / (2 * γ) - 1 / 2 := by
        norm_num [slabBeta]
      rw [hβ, ENNReal.ofReal_mul (mul_nonneg (hC γ hγ1 hγ2') ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul (hC γ hγ1 hγ2'),
        ENNReal.ofReal_toReal (measure_ne_top ρ univ)]
      exact hgBound.trans (mul_le_mul'
        (mul_le_mul' le_rfl hρj) le_rfl)
    simpa only [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (hC γ hγ1 hγ2') ENNReal.toReal_nonneg)
      (Real.rpow_nonneg hT.le _))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd

/-! # Fourier decay on the zero-extension carrier

Interior Fourier measures are unchanged. Exterior ones vanish. Thus the proved
interval killing and frequency decay apply on the full ambient starting carrier.
-/

/-- Interior Fourier measures of the carrier adapter are exactly the interval Fourier measures. -/
theorem intervalExtension_fourier_inside {a c}
    hJ
    K
    σ τ hστ ξ (v : PDE.oneDimensionalAxisBox a c) :
    fourierKernel (intervalExtension hJ K) σ τ hστ ξ v.1 =
      intervalFourierKernel K σ τ hστ ξ v := by
  have he : (intervalExtension hJ K).master (wholeSpaceQuery σ τ hστ v.1 0) =
      K.master (movingQuery σ τ hστ v.1 0
        (by simp)) := by
    change intervalExtensionMaster hJ K (intervalQueryInclusion
      (movingQuery σ τ hστ v.1 0
        (by simpa only [movingDomain_stationary] using v.2))) = _
    exact intervalExtensionMaster_inside hJ K _
  apply VectorMeasure.ext
  intro E hE
  rw [fourierKernel_spec _ _ _ _ _ _ E hE,
    intervalFourierKernel_spec _ _ _ _ _ _ E hE, he]
  rfl

open scoped NNReal

/-! # Evolved variation domination and the killed half-time bound -/

end HypoellipticAleksandrov.KineticAleksandrov.Interval

/-! # Slab domination retaining the killing factor

The shared occupation and evolved-measure proof is applied to its constructed
half-time variation bound, retaining the additional exponential killing factor.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Interval
open MeasureTheory Set
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open HypoellipticAleksandrov.KineticAleksandrov.Green
open scoped ENNReal NNReal ProbabilityTheory
variable {d : ℕ} (K : MovingFiberKernel (wholeSpace d) (fun _ => (0 : PDE.Vec d)))

/-- Occupation domination bounds the Fourier density while retaining the half-time
killing and frequency factor. The half-time premise is discharged by the proved decay. -/
theorem killed_slab_fourier_density_bound (hd : 0 < d)
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K)
    (hcomp : K.HasComposition MeasurableSet.univ)
    Cocc (hocc : OccupationBoundedBy K Cocc)
    Cdec cdec (hCdec : 0 < Cdec)  σ₀
    μ
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d)) (hΓ : IsGreenMeasure K σ₀ ⊤ μ Γ)
    {T : ℝ} (hT : 0 < T) ξ k (hk : Integrable k (slabBase d T))
    (hkE : ∀ E, MeasurableSet E →
      ∫ y in E, k y ∂slabBase d T =
        ∫ p in {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T},
          Complex.exp (-((PDE.vecDot ξ p.2.2) * Complex.I)) ∂Γ)
    (hhalf : (halfMeasure K σ₀ T hT.le μ ξ).variation univ ≤
      μ univ * ENNReal.ofReal (Cdec * Real.exp
        (-(cdec * (T / 2) * (1 + PDE.vecEuclideanNorm ξ ^ ((2 : ℝ) / 3)))))) :
    ∀ γ, 1 ≤ γ → γ ≤ slabGamma0 d →
      eLpNorm k (ENNReal.ofReal γ) (slabBase d T) ≤
        ENNReal.ofReal (Cocc γ * Cdec * 2 ^ slabBeta d γ) * μ univ *
          ENNReal.ofReal (T ^ slabBeta d γ) *
          ENNReal.ofReal (Real.exp
            (-((cdec / 2) * T * (1 + PDE.vecEuclideanNorm ξ ^ ((2 : ℝ) / 3))))) := by
  intro γ hγ1 hγ2
  have hρfin : IsFiniteMeasure (halfMeasure K σ₀ T hT.le μ ξ).variation :=
    HypoellipticAleksandrov.KineticAleksandrov.Green.evolved_variation_finite μ _ _ _ (measurable_halfPhase ξ _) (norm_halfPhase ξ _)
  obtain ⟨gξ, hgξ, hnorm⟩ := hocc.2 (halfMeasure K σ₀ T hT.le μ ξ).variation (σ₀ + T / 2)
    (3 * T / 2) (by positivity)
  have hkae := slab_fourier_ae_bound K hcov hcomp σ₀ μ Γ hΓ hT ξ gξ hgξ (by
    have := (hnorm 1 le_rfl (one_le_slabGamma0 hd)).1
    rw [ENNReal.ofReal_one] at this
    exact memLp_one_iff_integrable.1 this) k hk hkE
  obtain ⟨hmem, hbd⟩ := hnorm γ hγ1 hγ2
  have hC0 := hocc.1 γ hγ1 hγ2
  have h1 : eLpNorm k (ENNReal.ofReal γ) (slabBase d T) ≤
      eLpNorm (fun y => ENNReal.ofReal (gξ (slabShift d (T / 2) y))) (ENNReal.ofReal γ)
        (slabBase d T) := by
    refine eLpNorm_mono_enorm_ae hk.aestronglyMeasurable ?_
    filter_upwards [hkae] with y hy
    rwa [enorm_eq_self]
  -- step 2: the occupation bound
  set Cn : ℝ := Cocc γ * ((halfMeasure K σ₀ T hT.le μ ξ).variation univ).toReal *
    (3 * T / 2) ^ slabBeta d γ with hCn
  have h2 := eLpNorm_slabShift_le gξ hgξ.1 hgξ.2.1 (T / 2) T (3 * T / 2) γ Cn hT.le
    (by linarith) (by linarith) (by
      rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal hbd)
  -- step 3: arithmetic
  set E : ℝ := Real.exp (-(cdec / 2 * T * (1 + PDE.vecEuclideanNorm ξ ^ ((2 : ℝ) / 3)))) with hE
  have hmass := hhalf
  refine h1.trans (h2.trans ?_)
  refine (ENNReal.ofReal_le_ofReal
    (fourier_bound_arith _ _ _ _ _ _ _ hC0 hCdec.le ENNReal.toReal_nonneg (Real.exp_pos _).le hT
      (slabBeta_nonneg hd hγ1 hγ2) (by
      have hexp : Real.exp (-(cdec * (T / 2) * (1 + PDE.vecEuclideanNorm ξ ^ ((2 : ℝ) / 3)))) = E :=
        by
        rw [hE]; congr 1; ring
      rw [hexp] at hmass
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top) hmass
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this))).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC0 hCdec.le) (Real.rpow_nonneg (by norm_num) _)), ENNReal.ofReal_toReal (measure_ne_top _ _)]

end HypoellipticAleksandrov.KineticAleksandrov.Interval

namespace HypoellipticAleksandrov.KineticAleksandrov.Interval

open MeasureTheory Set
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open HypoellipticAleksandrov.KineticAleksandrov.Green
open scoped ENNReal NNReal ProbabilityTheory

/-! # Joint slab Fourier densities with killing retained

The shared measurable density construction and frequency scaling are reused.
The evolved initial mass supplies the extra exponential factor in both estimates.
-/

/-- Shared slab reconstruction inputs with the half-time killing factor retained. -/
theorem killed_slab_fourier_of_bounds {d} (hd : 0 < d)
    K
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0) MeasurableSet.univ K)
    (hcomp : K.HasComposition MeasurableSet.univ)
    Cocc (hocc : OccupationBoundedBy K Cocc)
    Cdec cdec (hCdec : 0 < Cdec) (hcdec : 0 < cdec)
    (hdec : ∀ σ τ hστ ξ v,
      totalVariationNorm (fourierKernel K σ τ hστ ξ v) ≤
        ENNReal.ofReal (Cdec * Real.exp (-cdec * (τ - σ) *
          (1 + PDE.vecEuclideanNorm ξ ^ ((2 : ℝ) / 3)))))
    σ₀ μ
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier d)) (hΓ : IsGreenMeasure K σ₀ ⊤ μ Γ)
    {T} (hT : 0 < T) :
    ∃ g, Measurable g ∧
      (slabMeasure d T Γ).fst = (slabBase d T).withDensity g ∧
      (∀ γ, 1 ≤ γ → γ ≤ slabGamma0 d →
        eLpNorm g (ENNReal.ofReal γ) (slabBase d T) ≤
          (slabConstant' d Cocc Cdec cdec γ) * μ univ *
            ENNReal.ofReal (T ^ slabBeta d γ)) ∧
      ∃ f, Measurable (Function.uncurry f) ∧
      (∀ ξ, Integrable (f ξ) (slabBase d T) ∧
        ∀ E, MeasurableSet E →
          ∫ y in E, f ξ y ∂slabBase d T =
            ∫ p in {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T},
              Complex.exp (-((PDE.vecDot ξ p.2.2) * Complex.I)) ∂Γ) ∧
      ∀ γ, 1 ≤ γ → γ ≤ slabGamma0 d →
        (∀ ξ, eLpNorm (f ξ) (ENNReal.ofReal γ) (slabBase d T) ≤
          (slabConstant' d Cocc Cdec cdec γ) * μ univ *
            ENNReal.ofReal (T ^ slabBeta d γ) * ENNReal.ofReal (Real.exp
              (-((cdec / 2) * T * (1 + PDE.vecEuclideanNorm ξ ^ ((2 : ℝ) / 3)))))) ∧
        ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
            ∫⁻ ξ, eLpNorm (f ξ) (ENNReal.ofReal γ) (slabBase d T) ≤
          (slabConstant' d Cocc Cdec cdec γ) * μ univ *
            ENNReal.ofReal (T ^ (slabBeta d γ - 3 * d / 2)) *
            ENNReal.ofReal (Real.exp (-((cdec / 2) * T))) := by
  obtain ⟨g, hgm, hgE, hgnorm⟩ := slab_marginal_density hd K hcov Cocc hocc σ₀ μ Γ hΓ hT
  have hΓfin : IsFiniteMeasure (Γ.restrict (slabSet T)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (green_slab_le K σ₀ μ Γ hΓ hT).trans_lt
      (ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top)
  obtain ⟨kf, hkm, hkf⟩ := exists_measurable_fourier_family hd hT Γ g hgE
  have hk :=
    fun ξ => killed_slab_fourier_density_bound K hd hcov hcomp Cocc hocc
      Cdec cdec hCdec σ₀ μ Γ hΓ hT ξ (kf ξ) (hkf ξ).1 (hkf ξ).2
      (by
        unfold halfMeasure
        refine evolved_variation_le μ _ _ _ (measurable_halfPhase ξ _) (norm_halfPhase ξ _)
          (measurable_halfVelocity _) _ (fun x => ?_)
        refine (fibreMeasure_variation_le K hcov σ₀ _ (le_halfTime σ₀ T hT.le) ξ x).trans ?_
        have he : σ₀ + T / 2 - σ₀ = T / 2 := by ring
        simpa only [he, neg_mul] using hdec σ₀ (σ₀ + T / 2) (le_halfTime σ₀ T hT.le) ξ x.1.1)
  have hCγ : ∀ γ, 1 ≤ γ → γ ≤ slabGamma0 d →
      (slabConstant' d Cocc Cdec cdec γ) = ENNReal.ofReal (Cocc γ * slabK1 d Cdec cdec γ) :=
    fun _ _ _ => rfl
  have hAeq : ∫⁻ ζ, decayProfile d (cdec / 2) ζ = ENNReal.ofReal (slabFreqConstant d (cdec / 2)) :=
    (ENNReal.ofReal_toReal (lintegral_decayProfile_lt_top hd (by linarith)).ne).symm
  have hA0 : 0 ≤ slabFreqConstant d (cdec / 2) := ENNReal.toReal_nonneg
  set M : ℝ := (μ univ).toReal with hMdef
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hq0 : 0 ≤ ((2 * Real.pi) ^ d)⁻¹ := by positivity
  have hF1 := one_le_slabK1_factor (d := d) hCdec cdec
  have hF2 : Cdec ≤ (1 + Cdec) * (1 + ((2 * Real.pi) ^ d)⁻¹ * slabFreqConstant d (cdec / 2)) := by
    nlinarith [mul_nonneg hq0 hA0]
  have hK1 : ∀ γ, slabK1 d Cdec cdec γ =
      (2 : ℝ) ^ slabBeta d γ * ((1 + Cdec) *
        (1 + ((2 * Real.pi) ^ d)⁻¹ * slabFreqConstant d (cdec / 2))) := fun γ => by
    unfold slabK1; ring
  have hfam :
      (∀ ξ, Integrable (kf ξ) (slabBase d T) ∧
        ∀ E, MeasurableSet E →
          ∫ y in E, kf ξ y ∂slabBase d T =
            ∫ p in {p : GreenCarrier d | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T},
              Complex.exp (-((PDE.vecDot ξ p.2.2) * Complex.I)) ∂Γ) ∧
      ∀ γ, 1 ≤ γ → γ ≤ slabGamma0 d →
        (∀ ξ, eLpNorm (kf ξ) (ENNReal.ofReal γ) (slabBase d T) ≤
          (slabConstant' d Cocc Cdec cdec γ) * μ univ *
            ENNReal.ofReal (T ^ slabBeta d γ) * ENNReal.ofReal (Real.exp
              (-(cdec / 2 * T * (1 + PDE.vecEuclideanNorm ξ ^ ((2 : ℝ) / 3)))))) ∧
        ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
            ∫⁻ ξ, eLpNorm (kf ξ) (ENNReal.ofReal γ) (slabBase d T) ≤
          (slabConstant' d Cocc Cdec cdec γ) * μ univ *
            ENNReal.ofReal (T ^ (slabBeta d γ - 3 * (d : ℝ) / 2)) *
            ENNReal.ofReal (Real.exp (-(cdec / 2 * T))) := by
    refine ⟨fun ξ => ⟨(hkf ξ).1, (hkf ξ).2⟩, fun γ h1 h2 => ⟨fun ξ => ?_, ?_⟩⟩
    · have hC0 := hocc.1 γ h1 h2
      refine (hk ξ γ h1 h2).trans ?_
      rw [hCγ γ h1 h2]
      refine mul_le_mul' (mul_le_mul' (mul_le_mul' ?_ le_rfl) le_rfl) le_rfl
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hK1]
      nlinarith [mul_nonneg hC0 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (slabBeta d γ)), mul_nonneg hC0 hCdec.le]
    · have hC0 := hocc.1 γ h1 h2
      have h2b := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (slabBeta d γ)
      have ht1 : 0 ≤ T ^ slabBeta d γ := Real.rpow_nonneg hT.le _
      have ht2 : 0 ≤ T ^ (-(3 * (d : ℝ) / 2)) := Real.rpow_nonneg hT.le _
      let Q := ENNReal.ofReal (Real.exp (-(cdec / 2 * T)))
      have hsplit (ξ : PDE.Vec d) : ENNReal.ofReal (Real.exp
          (-(cdec / 2 * T * (1 + PDE.vecEuclideanNorm ξ ^ ((2 : ℝ) / 3))))) =
          Q * ENNReal.ofReal (Real.exp
            (-(cdec / 2 * T * PDE.vecEuclideanNorm ξ ^ ((2 : ℝ) / 3)))) := by
        rw [show -(cdec / 2 * T * (1 + PDE.vecEuclideanNorm ξ ^ ((2 : ℝ) / 3))) =
          -(cdec / 2 * T) + -(cdec / 2 * T * PDE.vecEuclideanNorm ξ ^ ((2 : ℝ) / 3))
            by ring, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      set D : ℝ≥0∞ := ENNReal.ofReal (Cocc γ * Cdec * (2 : ℝ) ^ slabBeta d γ) * μ univ *
        ENNReal.ofReal (T ^ slabBeta d γ) * Q with hD
      have hDtop : D ≠ ⊤ := by
        exact ENNReal.mul_ne_top
          (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (measure_ne_top _ _)) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
      calc ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
            ∫⁻ ξ, eLpNorm (kf ξ) (ENNReal.ofReal γ) (slabBase d T)
          ≤ ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
            ∫⁻ ξ : PDE.Vec d, D * ENNReal.ofReal (Real.exp
              (-(cdec / 2 * T * PDE.vecEuclideanNorm ξ ^ ((2 : ℝ) / 3)))) :=
            mul_le_mul' le_rfl (lintegral_mono (fun ξ => by
              have h := hk ξ γ h1 h2
              rw [hsplit] at h
              simpa only [hD, mul_assoc] using h))
        _ = ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
            (D * (ENNReal.ofReal (T ^ (-(3 * (d : ℝ) / 2))) *
              ENNReal.ofReal (slabFreqConstant d (cdec / 2)))) := by
            rw [lintegral_const_mul' D _ hDtop, lintegral_decayProfile_scaling d (cdec / 2) T hT, hAeq]
        _ ≤ _ := by
            rw [hCγ γ h1 h2, hD, (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm]
            have hrp : T ^ (slabBeta d γ - 3 * (d : ℝ) / 2) =
                T ^ slabBeta d γ * T ^ (-(3 * (d : ℝ) / 2)) := by
              rw [← Real.rpow_add hT, sub_eq_add_neg]
            rw [hrp]
            convert mul_le_mul' (freq_ennreal (Cocc γ) Cdec (2 ^ slabBeta d γ) M (T ^
              slabBeta d γ)
              (T ^ (-(3 * (d : ℝ) / 2))) (slabFreqConstant d (cdec / 2)) (((2 * Real.pi) ^ d)⁻¹)
              (slabK1 d Cdec cdec γ) _ hC0 hCdec.le h2b hM0 ht1 ht2 hA0 hq0
              rfl rfl) le_rfl using 1; ring
  refine ⟨g, hgm, slabMeasure_fst T Γ g hgE, fun γ h1 h2 => ?_, kf, hkm, hfam⟩
  · refine (hgnorm γ h1 h2).trans ?_
    rw [hCγ γ h1 h2]
    refine mul_le_mul' (mul_le_mul' ?_ le_rfl) le_rfl
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hK1]
    nlinarith [mul_nonneg (hocc.1 γ h1 h2) (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (slabBeta d γ))]

open HypoellipticAleksandrov
open HypoellipticAleksandrov.KineticAleksandrov.Decay

/-! # The interval Green measure on the zero-extension carrier

The measure itself is unchanged. Only the initial-state measure is pushed forward
under the literal inclusion of the interval fiber.
-/

/-! # The interval slab Fourier theorem

Occupation, killing and frequency decay are discharged by their proved interval
lemmas. The only hypotheses are the explicit analytic inputs.
-/

/-- The scalar slab exponent is the literal exponent in case I. -/
theorem interval_slab_beta γ : slabBeta 1 γ = 3 / (2 * γ) - 1 / 2 := by
  norm_num [slabBeta]

/-- Integrating frequencies gives the scalar slab height exponent. -/
theorem interval_slab_height_exponent γ :
    slabBeta 1 γ - 3 * 1 / 2 = 3 / (2 * γ) - 2 := by
  rw [interval_slab_beta]
  ring

/-- Uniform interval slab Fourier densities, with both killing and frequency decay. -/
theorem interval_slab_fourier
    lam Lam m Lb length (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hm : 0 < m) (hmLb : m ≤ Lb) (hlength : 0 < length) :
    ∃ C : ℝ → ℝ≥0, ∃ k, 0 < k ∧
    ∀ a c (_hac : a < c) B b,
    SourceSetting lam Lam m Lb (PDE.oneDimensionalAxisBox a c) B b →
    ∀ hJ
      S
      K,
    RealizesTerminalEvolution (PDE.oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) b S K →
    c - a = length → ∀ σ T, 0 < T →
    ∀ μ
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier 1)), IsGreenMeasure K σ ⊤ μ Γ →
    ∃ g, Measurable g ∧
      (slabMeasure 1 T Γ).fst = (slabBase 1 T).withDensity g ∧
      (∀ γ, 1 ≤ γ → γ ≤ 2 → eLpNorm g (ENNReal.ofReal γ) (slabBase 1 T) ≤
        (C γ) * μ univ * ENNReal.ofReal (T ^ (3 / (2 * γ) - 1 / 2))) ∧
      ∃ f, Measurable (Function.uncurry f) ∧
      (∀ ξ, Integrable (f ξ) (slabBase 1 T) ∧
        ∀ E, MeasurableSet E → ∫ y in E, f ξ y ∂slabBase 1 T =
          ∫ p in {p : GreenCarrier 1 | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T},
            Complex.exp (-((PDE.vecDot ξ p.2.2) * Complex.I)) ∂Γ) ∧
      ∀ γ, 1 ≤ γ → γ ≤ 2 →
        (∀ ξ, eLpNorm (f ξ) (ENNReal.ofReal γ) (slabBase 1 T) ≤
          (C γ) * μ univ * ENNReal.ofReal (T ^ (3 / (2 * γ) - 1 / 2) *
            Real.exp (-k * T * (1 + PDE.vecEuclideanNorm ξ ^ ((2 : ℝ) / 3))))) ∧
        ENNReal.ofReal ((2 * Real.pi)⁻¹) *
            ∫⁻ ξ, eLpNorm (f ξ) (ENNReal.ofReal γ) (slabBase 1 T) ≤
          (C γ) * μ univ *
            ENNReal.ofReal (T ^ (3 / (2 * γ) - 2) * Real.exp (-k * T)) := by
  obtain ⟨Co, hoc⟩ := intervalExtension_occupation lam Lam hlam hlamLam
  obtain ⟨C, k, hCd, hkd, hdec⟩ := interval_fourier_decay lam Lam m Lb length
    hlam hlamLam hm hmLb hlength
  let Cd := C
  let kd := k
  have hdec : ∀ a c (_hac : a < c) B b, SourceSetting lam Lam m Lb (PDE.oneDimensionalAxisBox a c) B b → ∀ hJ S K, RealizesTerminalEvolution (PDE.oneDimensionalAxisBox a c) stationary hJ (zIndependentCoefficient B) b S K → c - a = length → ∀ σ τ hστ ξ v, totalVariationNorm (fourierKernel (intervalExtension hJ K) σ τ hστ ξ v) ≤ ENNReal.ofReal (Cd * Real.exp (-kd * (τ - σ) * (1 + PDE.vecEuclideanNorm ξ ^ ((2 : ℝ) / 3)))) := by
    intro a c hac B b hs hJ S K hr hlen σ τ hστ ξ v
    by_cases hv : v ∈ PDE.oneDimensionalAxisBox a c
    · rw [intervalExtension_fourier_inside hJ K σ τ hστ ξ ⟨v, hv⟩]
      have h := hdec a c hac B b hs hJ S K hr hlen σ τ hστ v ξ
        (by simpa using hv) _
        (intervalFourierKernel_spec K σ τ hστ ξ ⟨v, hv⟩)
      rw [← ENNReal.ofReal_toReal
        (show totalVariationNorm (intervalFourierKernel K σ τ hστ ξ ⟨v, hv⟩) ≠ ⊤ from
          ne_top_of_le_ne_top ENNReal.one_ne_top
            (intervalFourierKernel_totalVariation_le_one K σ τ hστ ξ ⟨v, hv⟩))]
      exact ENNReal.ofReal_le_ofReal h
    · rw [show fourierKernel (intervalExtension hJ K) σ τ hστ ξ v = 0 from by
          have he : (intervalExtension hJ K).master (wholeSpaceQuery σ τ hστ v 0) = 0 :=
            intervalExtensionMaster_outside hJ K _ hv
          apply VectorMeasure.ext
          intro E hE
          rw [fourierKernel_spec _ _ _ _ _ _ E hE, he]
          simp]
      simp [totalVariationNorm]
  refine ⟨slabConstant' 1 Co Cd kd, kd / 2, div_pos hkd (by norm_num), ?_⟩
  intro a c hac B b hs hJ S K hr hlen σ T hT μ _ Γ hΓ
  let Kw := intervalExtension hJ K
  let μw := μ.map (intervalStateInclusion σ)
  obtain ⟨g, hgm, hgE, hgb, f, hfm, hfE, hfb⟩ := killed_slab_fourier_of_bounds
    (by norm_num) Kw (by
        intro σ τ hστ z p
        by_cases hp : p.1.1 ∈ PDE.oneDimensionalAxisBox a c
        · let pj : EvolutionState (PDE.oneDimensionalAxisBox a c) stationary σ :=
            ⟨p.1, by simpa [evolutionStateSet] using hp⟩
          have he : intervalStateInclusion σ pj = p := Subtype.ext rfl
          rw [← he, intervalStateInclusion_shift, intervalExtension_fiber_inside,
            intervalExtension_fiber_inside,
            Measure.map_map (measurable_evolutionStateShift _ _ τ z)
              (measurable_intervalStateInclusion τ),
            ← (interval_evolution_clauses hac B b hs hJ S K hr).2.2 σ τ hστ z pj,
            Measure.map_map (measurable_intervalStateInclusion τ)
              (measurable_evolutionStateShift _ _ τ z)]
          rfl
        · have hs : (evolutionStateShift (wholeSpace 1) (fun _ => (0 : PDE.Vec 1)) σ z p).1.1
              ∉ PDE.oneDimensionalAxisBox a c := hp
          rw [intervalExtension_fiber_outside hJ K σ τ hστ p hp,
            intervalExtension_fiber_outside hJ K σ τ hστ _ hs, Measure.map_zero]) (by
          intro σ r τ hσr hrτ
          apply ProbabilityTheory.Kernel.ext
          intro p
          apply Measure.ext
          intro A hA
          by_cases hp : p.1.1 ∈ PDE.oneDimensionalAxisBox a c
          · have he : intervalStateInclusion σ
              ⟨p.1, by simpa [evolutionStateSet] using hp⟩ = p := Subtype.ext rfl
            rw [← he, intervalExtension_fiber_inside,
              Measure.map_apply (measurable_intervalStateInclusion τ) hA,
              hr.2.2.2 σ r τ hσr hrτ,
              ProbabilityTheory.Kernel.comp_apply' _ _ _
                (hA.preimage (measurable_intervalStateInclusion τ)),
              ProbabilityTheory.Kernel.comp_apply' _ _ _ hA,
              intervalExtension_fiber_inside,
              lintegral_map
                (((intervalExtension hJ K).fiberKernel intervalWholeSpace_measurable r τ
                  hrτ).measurable_coe hA)
                (measurable_intervalStateInclusion r)]
            apply lintegral_congr_ae
            refine Filter.Eventually.of_forall fun w => ?_
            dsimp only
            rw [intervalExtension_fiber_inside,
              Measure.map_apply (measurable_intervalStateInclusion τ) hA]
          · rw [intervalExtension_fiber_outside hJ K σ τ (hσr.trans hrτ) p hp,
              ProbabilityTheory.Kernel.comp_apply' _ _ _ hA,
              intervalExtension_fiber_outside hJ K σ r hσr p hp]
            simp) Co (hoc m Lb hm hmLb a c hac B b hs hJ S K hr)
    Cd kd hCd hkd (hdec a c hac B b hs hJ S K hr hlen) σ μw Γ
      (by
        intro F hF
        let Kw := intervalExtension hJ K
        have : ProbabilityTheory.IsFiniteKernel (elapsedKernel Kw σ ⊤) := by
          unfold elapsedKernel
          infer_instance
        have hf : Measurable (fun q :
            (EvolutionState (wholeSpace 1) (fun _ => (0 : PDE.Vec 1)) σ × ElapsedTime ⊤) ×
              EvolutionAmbientState 1 => F (q.1.2, q.2)) := hF.comp (by fun_prop)
        have hi : Measurable (fun q =>
            ∫⁻ w, F (q.2, w) ∂elapsedKernel Kw σ ⊤ q) :=
          hf.lintegral_kernel_prod_right'
        have hm : Measurable (fun p =>
            ∫⁻ t : ElapsedTime ⊤, ∫⁻ w, F (t, w) ∂Kw.master (elapsedQuery σ p t)
              ∂elapsedVolume ⊤) := hi.lintegral_prod_right'
        rw [lintegral_map hm (measurable_intervalStateInclusion σ), hΓ F hF]
        apply lintegral_congr_ae
        refine Filter.Eventually.of_forall fun p => ?_
        apply lintegral_congr_ae
        refine Filter.Eventually.of_forall fun t => ?_
        change _ =
          ∫⁻ w, F (t, w) ∂intervalExtensionMaster hJ K
            (intervalQueryInclusion (elapsedQuery σ p t))
        rw [intervalExtensionMaster_inside]) hT
  have hM : μw univ = μ univ := by
    rw [Measure.map_apply (measurable_intervalStateInclusion σ) MeasurableSet.univ,
      preimage_univ]
  refine ⟨g, hgm, hgE, ?_, f, hfm, hfE, ?_⟩
  · intro γ hγ1 hγ2
    simpa only [hM, interval_slab_beta] using hgb γ hγ1 (by norm_num [slabGamma0]; exact hγ2)
  · intro γ hγ1 hγ2
    obtain ⟨hf, hfreq⟩ := hfb γ hγ1 (by norm_num [slabGamma0]; exact hγ2)
    constructor
    · intro ξ
      have h := hf ξ
      rw [hM, interval_slab_beta] at h
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _)]
      simpa only [neg_mul, mul_assoc] using h
    · rw [hM, Nat.cast_one, interval_slab_height_exponent] at hfreq
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _)]
      simpa only [pow_one, neg_mul, mul_assoc] using hfreq

/-! # Reconstruction on an interval slab retaining exponential killing -/

/-- Reconstruction arithmetic retains the killing factor raised to `q-1`. -/
theorem killed_slab_arith a b M {T k q}
    (hT : 0 < T) (hq : 1 < q) (hq2 : q < 2) :
    (a * M * ENNReal.ofReal
        (T ^ (slabBeta 1 (slabGamma 1 q) - 3 / 2) * Real.exp (-k * T))) ^ (q - 1) *
      (b * M * ENNReal.ofReal (T ^ slabBeta 1 (slabQ1 1 q))) =
    ((a ^ (q - 1) * b : ℝ≥0)) * M ^ q *
      ENNReal.ofReal (T ^ (3 - 2 * q) * Real.exp (-(k * (q - 1)) * T)) := by
  have he := slab_exponent (d := 1) hq (by norm_num; exact hq2)
  norm_num only [Nat.cast_one, mul_one] at he
  have he' : (q - 1) * (slabBeta 1 (slabGamma 1 q) - 3 / 2) +
      slabBeta 1 (slabQ1 1 q) = 3 - 2 * q := by linarith
  have hq0 : 0 ≤ q - 1 := by linarith
  let X := (a : ℝ≥0∞) * M *
    ENNReal.ofReal (T ^ (slabBeta 1 (slabGamma 1 q) - 3 / 2))
  let Y := b * M * ENNReal.ofReal (T ^ slabBeta 1 (slabQ1 1 q))
  let E := ENNReal.ofReal (Real.exp (-k * T))
  calc
    _ = (X * E) ^ (q - 1) * Y := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _)]
      congr 2
      ring
    _ = X ^ (q - 1) * Y * E ^ (q - 1) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0]
      ring
    _ = _ := by
      rw [slab_arith a b M hT hq he', ENNReal.ofReal_rpow_of_nonneg
        (Real.exp_pos _).le hq0, ← Real.exp_mul,
        ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _)]
      ring

/-! # The interval slab density theorem

Occupation, killing and frequency decay are discharged by their proved interval
lemmas. The only hypotheses are the explicit analytic inputs.
-/

/-- Uniform interval slab density with exponential killing. -/
theorem interval_slab_density
    lam Lam m Lb length (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hm : 0 < m) (hmLb : m ≤ Lb) (hlength : 0 < length)
    (q : ℝ) (hq : 1 < q) (hq2 : q < 2) :
    ∃ C k, 0 < C ∧ 0 < k ∧
    ∀ a c (_hac : a < c) B b,
    SourceSetting lam Lam m Lb (PDE.oneDimensionalAxisBox a c) B b →
    ∀ hJ
      S
      K,
    RealizesTerminalEvolution (PDE.oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) b S K →
    c - a = length → ∀ σ T, 0 < T →
    ∀ μ
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier 1)), IsGreenMeasure K σ ⊤ μ Γ →
    ∃ G, Measurable G ∧
      Γ.restrict (slabSet T) = ((greenLebesgue 1).restrict (slabSet T)).withDensity G ∧
      ∫⁻ p in slabSet T, G p ^ q ∂greenLebesgue 1 ≤
        ENNReal.ofReal C * μ univ ^ q *
          ENNReal.ofReal (T ^ (3 - 2 * q) * Real.exp (-k * T)) := by
  obtain ⟨C, k, hk, hfourier⟩ := interval_slab_fourier
    lam Lam m Lb length hlam hlamLam hm hmLb hlength
  refine ⟨(slabConstant 1 q C) + 1, k * (q - 1),
    by positivity, mul_pos hk (by linarith), ?_⟩
  intro a c hac B b hs hJ S K hr hlen σ T hT μ _ Γ hΓ
  obtain ⟨g, hgm, hgE, hgb, f, _hfm, hf, hfb⟩ :=
    hfourier a c hac B b hs hJ S K hr hlen σ T hT μ Γ hΓ
  have hqd : q < 1 + 1 / ((1 : ℕ) : ℝ) := by norm_num; exact hq2
  have hγ2 := by
    have := (slab_q_lt_gamma hq hqd).2.le
    norm_num [slabGamma0] at this
    exact this
  have hgnorm : ∀ r, 1 ≤ r → r ≤ slabGamma0 1 →
        eLpNorm g (ENNReal.ofReal r) (slabBase 1 T) ≤
        C r * μ univ * ENNReal.ofReal (T ^ slabBeta 1 r) := fun r h1 h2 => by
    have h2' := by norm_num [slabGamma0] at h2; exact h2
    simpa only [interval_slab_beta] using hgb r h1 h2'
  have hheight : ENNReal.ofReal ((2 * Real.pi)⁻¹) *
        ∫⁻ ξ, eLpNorm (f ξ) (ENNReal.ofReal (slabGamma 1 q)) (slabBase 1 T) ≤
        C (slabGamma 1 q) * μ univ * ENNReal.ofReal
          (T ^ (slabBeta 1 (slabGamma 1 q) - 3 / 2) * Real.exp (-k * T)) := by
    have he : slabBeta 1 (slabGamma 1 q) - 3 / 2 =
        3 / (2 * slabGamma 1 q) - 2 := by rw [interval_slab_beta]; ring
    simpa only [he] using
      (hfb (slabGamma 1 q) (slab_gamma_one_lt hq hqd).le hγ2).2
  have hqd : q < 1 + 1 / ((1 : ℕ) : ℝ) := by norm_num; exact hq2
  obtain ⟨hqγ, hγ0⟩ := slab_q_lt_gamma hq hqd
  obtain ⟨hq1a, hq1b⟩ := slab_q1_bounds hq hqd
  have hMfin : μ univ < ⊤ := measure_lt_top μ _
  have : IsFiniteMeasure (slabMeasure 1 T Γ) := ⟨by
    rw [slabMeasure_univ]
    exact (green_slab_le K σ μ Γ hΓ hT).trans_lt
      (ENNReal.mul_lt_top hMfin ENNReal.ofReal_lt_top)⟩
  have hgn := hgnorm (slabQ1 1 q) hq1a hq1b
  obtain ⟨G', hG'm, hΓG', hbd, -⟩ := Reconstruction.reconstruction
    (slabMeasure 1 T Γ) hgm.aemeasurable hgE hq hqγ (slab_hq₁ hq hqd)
      (hgn.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hMfin)
        ENNReal.ofReal_lt_top)) f
    (fun ξ => ⟨(hf ξ).1, slabMeasure_fourier T Γ ξ (f ξ) (hf ξ).2⟩) (by
      simpa only [pow_one] using hheight.trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hMfin)
          ENNReal.ofReal_lt_top))
  let G := fun p => G' (slabRegroup 1 p)
  have hbd : ∫⁻ p in slabSet T, G p ^ q ∂greenLebesgue 1 ≤ slabConstant 1 q C * μ univ ^ q * ENNReal.ofReal (T ^ (3 - 2 * q) * Real.exp (-(k * (q - 1)) * T)) := by
    calc ∫⁻ p in slabSet T, G' (slabRegroup 1 p) ^ q ∂greenLebesgue 1
        = ∫⁻ y, G' y ^ q ∂(slabBase 1 T).prod volume :=
          (measurePreserving_slabRegroup 1 T).lintegral_comp_emb
            (slabRegroup 1).measurableEmbedding (G' · ^ q)
      _ ≤ _ := hbd
      _ ≤ ((C (slabGamma 1 q)) * μ univ * ENNReal.ofReal
            (T ^ (slabBeta 1 (slabGamma 1 q) - 3 / 2) * Real.exp (-k * T))) ^ (q - 1) *
          ((C (slabQ1 1 q)) * μ univ *
            ENNReal.ofReal (T ^ slabBeta 1 (slabQ1 1 q))) := by
          apply mul_le_mul' (ENNReal.rpow_le_rpow _ (by linarith)) hgn
          simpa only [pow_one] using hheight
      _ = _ := killed_slab_arith _ _ _ hT hq hq2
  refine ⟨G, (hG'm.comp (slabRegroup 1).measurable), (eq_withDensity_of_map_eq (slabRegroup 1) (measurePreserving_slabRegroup 1 T) hΓG'), hbd.trans ?_⟩
  apply mul_le_mul' (mul_le_mul' ?_ le_rfl) le_rfl
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end HypoellipticAleksandrov.KineticAleksandrov.Interval
