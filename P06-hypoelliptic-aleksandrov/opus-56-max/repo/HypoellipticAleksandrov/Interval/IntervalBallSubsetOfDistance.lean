module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Occupation.ElapsedQuery
public import HypoellipticAleksandrov.Occupation.GreenPhase
public import HypoellipticAleksandrov.Green.AeEnormLeOfSetIntegralEnormLe
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Autonomous.DensityClockStrip
public import HypoellipticAleksandrov.Autonomous.IntervalExtensionCovariance
public import HypoellipticAleksandrov.Evolution.IsOpenEvolutionPastOpenCylinder
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic.Linarith
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import HypoellipticAleksandrov.Decay.Deriv2IntervalHeatSpace
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import HypoellipticAleksandrov.Evolution.KineticAffineScalingPointPointInv
public import HypoellipticAleksandrov.Evolution.TerminalKernelDomainDominationOfMasterEq
public import HypoellipticAleksandrov.Occupation.HasLineDerivAtZIndepSpatial
public import HypoellipticAleksandrov.Occupation.VariationLeRemainderAddOfCancellation
public import HypoellipticAleksandrov.Decay.Kphysical
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Topology.Algebra.Support
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Measure.Prod
public import HypoellipticAleksandrov.Decay.RetentionProfile
public import HypoellipticAleksandrov.Decay.InfinityBarrier
public import HypoellipticAleksandrov.Decay.VecDotSmulRight
public import HypoellipticAleksandrov.Decay.FourierKernelComposition

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal ProbabilityTheory NNReal MatrixOrder Topology

namespace KineticAleksandrovChallenge

/-- An interval Green measure satisfies the adapted whole-carrier characterization. -/
theorem intervalExtension_isGreenMeasure {a c : ℝ}
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (σ : ℝ) (μ : Measure (EvolutionState (oneDimensionalAxisBox a c) stationary σ))
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier 1)) (hΓ : IsGreenMeasure K σ ⊤ μ Γ) :
    IsGreenMeasure (intervalExtension hJ K) σ ⊤ (μ.map (intervalStateInclusion σ)) Γ := by
  intro F hF
  let Kw := intervalExtension hJ K
  have : ProbabilityTheory.IsFiniteKernel (elapsedKernel Kw σ ⊤) := by
    unfold elapsedKernel
    infer_instance
  have hf : Measurable (fun q :
      (EvolutionState (wholeSpace 1) (fun _ => (0 : Vec 1)) σ × ElapsedTime ⊤) ×
        EvolutionAmbientState 1 => F (q.1.2, q.2)) := hF.comp (by fun_prop)
  have hi : Measurable (fun q :
      EvolutionState (wholeSpace 1) (fun _ => (0 : Vec 1)) σ × ElapsedTime ⊤ =>
      ∫⁻ w, F (q.2, w) ∂elapsedKernel Kw σ ⊤ q) :=
    hf.lintegral_kernel_prod_right'
  have hm : Measurable (fun p :
      EvolutionState (wholeSpace 1) (fun _ => (0 : Vec 1)) σ =>
      ∫⁻ t : ElapsedTime ⊤, ∫⁻ w, F (t, w) ∂Kw.master (elapsedQuery σ p t)
        ∂elapsedVolume ⊤) := hi.lintegral_prod_right'
  rw [lintegral_map hm (measurable_intervalStateInclusion σ), hΓ F hF]
  apply lintegral_congr_ae
  refine Filter.Eventually.of_forall fun p => ?_
  apply lintegral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  change (∫⁻ w, F (t, w) ∂K.master (elapsedQuery σ p t)) =
    ∫⁻ w, F (t, w) ∂intervalExtensionMaster hJ K
      (intervalQueryInclusion (elapsedQuery σ p t))
  rw [intervalExtensionMaster_inside]

/-- The ambient velocity marginal is exactly the derived scalar parabolic measure. -/
theorem interval_firstMarginal_eq_parabolic {a c : ℝ}
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (B : CoefficientField 1)
    (hp : HasParabolicMarginalBundle (oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) K)
    (σ τ : ℝ) (hστ : σ ≤ τ) (v z : Vec 1)
    (hv : v ∈ movingDomain (oneDimensionalAxisBox a c) stationary σ) :
    K.firstMarginal (movingQuery σ τ hστ v z hv) =
      P K hJ (scalarQuery σ τ hστ v hv) := by
  obtain ⟨Q, hfirst, _⟩ := hp (fun _ _ _ _ => rfl)
  have hmap := K.map_fiberFirstMarginal_eq_firstMarginal hJ σ τ hστ
    (evolutionStateOfPosition (oneDimensionalAxisBox a c) stationary σ ⟨v, hv⟩ z)
  rw [← hfirst σ τ hστ ⟨v, hv⟩ z] at hmap
  exact hmap.symm

/-- The finite-horizon occupation measure, with time and velocity in source order. -/
def intervalOccupationMeasure {a c : ℝ} (σ T : ℝ) (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
  (ρ : Measure (oneDimensionalAxisBox a c)) :
    Measure (TimeVelocity 1) :=
  ((ρ.prod (elapsedVolume (ENNReal.ofReal T))).compProd (intervalOccupationKernel σ T K)).map
    (fun q => (q.1.2.1, q.2))

/-- Finite positive elapsed horizons carry finite Lebesgue measure. -/
theorem intervalElapsedVolume_finite (T : ℝ) (hT : 0 < T) : IsFiniteMeasure (elapsedVolume (ENNReal.ofReal T)) :=
  ⟨by rw [elapsedVolume_univ T hT]; exact ENNReal.ofReal_lt_top⟩

/-- Projected occupation integration is the full iterated first-marginal characterization. -/
theorem integral_intervalOccupationMeasure {a c : ℝ} (σ T : ℝ) (hT : 0 < T) (K : MovingFiberKernel (oneDimensionalAxisBox a c)
  stationary) (ρ : Measure (oneDimensionalAxisBox a c))
    [IsFiniteMeasure ρ] (φ : TimeVelocity 1 → ℝ) (hφ : Measurable φ)
    (hφb : ∃ M : ℝ, ∀ q, |φ q| ≤ M) :
    (∫ q, φ q ∂intervalOccupationMeasure σ T K ρ) =
      ∫ v, ∫ τ : ElapsedTime (ENNReal.ofReal T),
        ∫ w, φ (τ.1, w) ∂K.firstMarginal
          (movingQuery σ (σ + τ.1) (le_add_of_nonneg_right τ.2.1.le) v.1 0
            (by simpa only [movingDomain_stationary] using v.2))
        ∂elapsedVolume (ENNReal.ofReal T) ∂ρ := by
  have := intervalElapsedVolume_finite T hT
  obtain ⟨M, hM⟩ := hφb
  let ψ : ((oneDimensionalAxisBox a c) × ElapsedTime (ENNReal.ofReal T)) × Vec 1 → ℝ :=
    fun q => φ (q.1.2.1, q.2)
  have hψ : Measurable ψ := hφ.comp (by fun_prop)
  have hi : Integrable ψ ((ρ.prod (elapsedVolume (ENNReal.ofReal T))).compProd
      (intervalOccupationKernel σ T K)) :=
    (integrable_const M).mono' hψ.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => by simpa only [Real.norm_eq_abs] using hM _)
  rw [intervalOccupationMeasure, integral_map (by fun_prop) hφ.aestronglyMeasurable]
  change (∫ q, ψ q ∂_) = _
  rw [Measure.integral_compProd hi]
  exact (integral_prod _ hi.integral_compProd).trans (by
    simp only [ProbabilityTheory.Kernel.prodMkLeft_apply, intervalOccupationKernel,
      ProbabilityTheory.Kernel.comap_apply, ψ])

/-- Set evaluation of the projected occupation measure is the iterated kernel action. -/
theorem intervalOccupationMeasure_apply {a c : ℝ} (σ T : ℝ)
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (ρ : Measure (oneDimensionalAxisBox a c)) [IsFiniteMeasure ρ]
    (A : Set (TimeVelocity 1)) (hA : MeasurableSet A) :
    intervalOccupationMeasure σ T K ρ A =
      ∫⁻ v, ∫⁻ t ,
        intervalOccupationKernel σ T K (v, t) {w | (t.1, w) ∈ A}
          ∂elapsedVolume (ENNReal.ofReal T) ∂ρ := by
  rw [intervalOccupationMeasure, Measure.map_apply (by fun_prop) hA,
    Measure.compProd_apply (hA.preimage (by fun_prop))]
  exact lintegral_prod _
    ((ProbabilityTheory.Kernel.measurable_kernel_prodMk_left
       (hA.preimage (by fun_prop))).aemeasurable)

/-- The occupation measure is concentrated in the open time-interval product. -/
theorem intervalOccupationMeasure_compl_region {a c : ℝ} (σ T : ℝ) (hT : 0 < T)
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (ρ : Measure (oneDimensionalAxisBox a c)) [IsFiniteMeasure ρ] :
    intervalOccupationMeasure σ T K ρ
      (Ioo (0 : ℝ) T ×ˢ oneDimensionalAxisBox a c)ᶜ = 0 := by
  rw [intervalOccupationMeasure_apply σ T K ρ _ (measurableSet_Ioo.prod hJ).compl]
  apply lintegral_eq_zero_of_ae_eq_zero
  refine Filter.Eventually.of_forall fun v => ?_
  apply lintegral_eq_zero_of_ae_eq_zero
  refine Filter.Eventually.of_forall fun t => ?_
  have ht : t.1 < T := (ENNReal.ofReal_lt_ofReal_iff hT).mp t.2.2
  have he : {w : Vec 1 | (t.1, w) ∈
      (Ioo (0 : ℝ) T ×ˢ oneDimensionalAxisBox a c)ᶜ} =
        (oneDimensionalAxisBox a c)ᶜ := by
    ext w
    simp only [mem_ofPred_eq, mem_compl_iff, mem_prod, mem_Ioo,
      t.2.1, ht, true_and]
  dsimp only
  rw [he]
  let q : EvolutionQuery (oneDimensionalAxisBox a c) stationary := movingQuery σ (σ + t.1)
    (le_add_of_nonneg_right t.2.1.le) v.1 0
    (by simpa only [movingDomain_stationary] using v.2)
  change K.firstMarginal q _ = 0
  have hpre : MeasurableSet {p : EvolutionAmbientState 1 |
      p.1 ∈ (oneDimensionalAxisBox a c)ᶜ} := hJ.compl.preimage measurable_fst
  rw [K.firstMarginal_apply q _ hJ.compl, ← K.terminal_support q,
    Measure.restrict_apply hpre]
  have he' : {p : EvolutionAmbientState 1 | p.1 ∈
      (oneDimensionalAxisBox a c)ᶜ} ∩
      evolutionStateSet (oneDimensionalAxisBox a c) stationary q.1.2.1 = ∅ := by
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq, mem_compl_iff, evolutionStateSet,
      movingDomain_stationary, mem_prod, mem_univ, and_true,
      not_and_self, mem_empty_iff_false]
  rw [he', measure_empty]

/-- A finite measure below a real density has a smaller real density, with no larger norms. -/
theorem density_of_le_withDensity {X : Type*} [MeasurableSpace X] (m ν : Measure X) [SigmaFinite m] [IsFiniteMeasure ν] (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hle : ν ≤ m.withDensity (fun x => ENNReal.ofReal (f x))) :
    ∃ g : X → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x) ∧
      ν = m.withDensity (fun x => ENNReal.ofReal (g x)) ∧ (∀ᵐ x ∂m, ‖g x‖ ≤ ‖f x‖) ∧
      (∀ φ : X → ℝ, (∫ x, φ x * g x ∂m) = ∫ x, φ x ∂ν) := by
  have hac : ν ≪ m := hle.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  refine ⟨fun x => (ν.rnDeriv m x).toReal, (Measure.measurable_rnDeriv ν m).ennreal_toReal,
    fun _ => ENNReal.toReal_nonneg, ?_, ?_,
    fun φ => by simpa only [mul_comm] using integral_toReal_rnDeriv_mul hac (f := φ)⟩
  · conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν m hac]
    exact withDensity_congr_ae ((Measure.rnDeriv_lt_top ν m).mono fun x hx =>
      (ENNReal.ofReal_toReal hx.ne).symm)
  · have hrle : ν.rnDeriv m ≤ᵐ[m] fun x => ENNReal.ofReal (f x) := by
      apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀
        (Measure.measurable_rnDeriv ν m).aemeasurable
      intro E hE _
      have h := hle E
      rwa [← Measure.withDensity_rnDeriv_eq ν m hac, withDensity_apply _ hE,
        withDensity_apply _ hE] at h
    filter_upwards [hrle] with x hx
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg (hf0 x)]
    exact ENNReal.toReal_le_of_le_ofReal (hf0 x) hx

lemma lintegral_elapsed_finite (S : ℝ) (hS : 0 < S) (F : ℝ → ℝ≥0∞) :
    ∫⁻ τ : ElapsedTime (ENNReal.ofReal S), F τ.1 ∂elapsedVolume (ENNReal.ofReal S) =
      ∫⁻ t in Ioo 0 S, F t := by
  have h := lintegral_subtype_comap (μ := (volume : Measure ℝ))
    (measurableSet_elapsedTime (ENNReal.ofReal S)) F
  refine Eq.trans h ?_
  rw [elapsed_finite_set S hS]

/-- Positive elapsed time puts the entire occupation measure in the open finite slab. -/
theorem intervalOccupationMeasure_compl_slab {a c : ℝ} (σ T : ℝ) (hT : 0 < T) (K : MovingFiberKernel (oneDimensionalAxisBox a
  c) stationary) (ρ : Measure (oneDimensionalAxisBox a c)) :
    intervalOccupationMeasure σ T K ρ (Ioo (0 : ℝ) T ×ˢ univ)ᶜ = 0 := by
  rw [intervalOccupationMeasure, Measure.map_apply (by fun_prop)
    ((measurableSet_Ioo.prod MeasurableSet.univ).compl)]
  have he : (fun q : ((oneDimensionalAxisBox a c) × ElapsedTime (ENNReal.ofReal T)) × Vec
    1 =>
      (q.1.2.1, q.2)) ⁻¹'
      (Ioo (0 : ℝ) T ×ˢ univ)ᶜ = ∅ := by
    ext q
    simp only [mem_preimage, mem_compl_iff, mem_prod, mem_Ioo, mem_univ, and_true,
      mem_empty_iff_false, iff_false, not_not]
    exact ⟨q.1.2.2.1, ((ENNReal.ofReal_lt_ofReal_iff hT).mp q.1.2.2.2)⟩
  rw [he, measure_empty]

/-- Domination on an interior time slab transfers a whole-space occupation density. -/
theorem intervalOccupationMeasure_le_density {a c lam Lam : ℝ}
    (hac : a < c) (B : CoefficientField 1) (hB : IsSectionTwoCoefficient lam Lam B)
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (hp : HasParabolicMarginalBundle (oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) K)
    (Kw : MovingFiberKernel (wholeSpace 1) (fun _ => 0))
    (hpw : HasParabolicMarginalBundle (wholeSpace 1) (fun _ => 0)
      MeasurableSet.univ (zIndependentCoefficient B) Kw)
    (σ T : ℝ) (hT : 0 < T) (ρ : Measure (oneDimensionalAxisBox a c))
    [IsFiniteMeasure ρ] (g : TimeVelocity 1 → ℝ)
    (hg : SlabOccupationDensity Kw σ T (ρ.map Subtype.val) g)
    (hgi : Integrable g (volume.restrict (Ioo 0 T ×ˢ univ))) :
    intervalOccupationMeasure σ T K ρ ≤
      (volume.restrict (Ioo 0 T ×ˢ univ)).withDensity
        (fun p => ENNReal.ofReal (g p)) := by
  let R : Set (TimeVelocity 1) := Ioo 0 T ×ˢ univ
  have hs :=
    Measure.restrict_eq_self_of_ae_mem (by
      rw [ae_iff]; exact intervalOccupationMeasure_compl_slab σ T hT K ρ)
  have hsub : ∀ A , MeasurableSet A → A ⊆ R →
      intervalOccupationMeasure σ T K ρ A ≤
        ∫⁻ p in A, ENNReal.ofReal (g p) := by
    intro A hA hAR
    have hm : Measurable (fun v : Vec 1 =>
        ∫⁻ t in Ioo 0 T, occupationKernel Kw σ t v {w | (t, w) ∈ A}) :=
      ((measurable_occupationKernel_section Kw σ hA).comp measurable_swap).lintegral_prod_right'
    rw [occupation_set_identity Kw σ T hT (ρ.map Subtype.val) g hg hgi hA hAR,
      lintegral_map hm measurable_subtype_coe]
    rw [intervalOccupationMeasure_apply σ T K ρ A hA]
    apply lintegral_mono
    intro v
    dsimp only
    rw [← lintegral_elapsed_finite T hT]
    apply lintegral_mono
    intro t
    have hst : σ < σ + t.1 := lt_add_of_pos_right _ t.2.1
    have hv : v.1 ∈ movingDomain (oneDimensionalAxisBox a c) stationary σ := by
      simp
    -- The scalar interval transition is dominated by the whole-space scalar transition.
    have interval_parabolic_le_whole : P K hJ (scalarQuery σ (σ + ↑t) hst.le v.1 hv) ≤
          Kw.firstMarginal (wholeSpaceQuery σ (σ + ↑t) hst.le v.1 0) := by
      let ν := P K hJ (scalarQuery σ (σ + ↑t) hst.le v.1 hv)
      have : IsFiniteMeasure ν := by
        dsimp only [ν]
        rw [← interval_firstMarginal_eq_parabolic hJ K B hp σ (σ + ↑t) hst.le v.1 0 hv]
        infer_instance
      have : IsFiniteMeasure (Kw.firstMarginal (wholeSpaceQuery σ (σ + ↑t) hst.le v.1 0)) := by
        refine ⟨?_⟩
        simp

      have hcompl : ν (oneDimensionalAxisBox a c)ᶜ = 0 := by
        change (Measure.map Subtype.val
          (parabolicMarginalKernel K hJ σ (σ + ↑t) hst.le ⟨v.1, hv⟩)) _ = 0
        rw [Measure.map_apply measurable_subtype_coe hJ.compl]
        have he : (Subtype.val : EvolutionPosition (oneDimensionalAxisBox a c)
            stationary (σ + ↑t) → Vec 1) ⁻¹' (oneDimensionalAxisBox a c)ᶜ = ∅ := by
          ext w
          aesop
        rw [he, measure_empty]
      -- Nonnegative smooth interior tests have smaller interval transition integral.
      exact measure_le_of_smooth_integral_le
        (isOpen_of_isAdmissibleEvolutionDomain (interval_admissible hac)) (Measure.restrict_eq_self_of_ae_mem (by
          assumption))
        (fun φ hφs hφc hφJ hφ0 => by
            obtain ⟨M, hM⟩ := hφs.continuous.bounded_above_of_compact_support hφc
            let F : BoundedBorel (Vec 1) :=
              ⟨φ, hφs.continuous.measurable, ⟨max M 0, le_max_right _ _, fun w =>
                (show |φ w| ≤ M from by simpa using hM w).trans
                  (le_max_left _ _)⟩⟩
            obtain ⟨Q, _, _, _, _, _, hrepr, _, _, _, hsolve⟩ := hp (fun _ _ _ _ => rfl)
            obtain ⟨Qw, hfirstw, _, hposw, _, _, hreprw, _, _, _, hsolvew⟩ :=
              hpw (fun _ _ _ _ => rfl)
            obtain ⟨V, hV, heval, _⟩ := hsolve (σ + ↑t) F
              ⟨hφs, hφc, by simpa using hφJ⟩
            obtain ⟨U, hU, hevalw, _⟩ := hsolvew (σ + ↑t) F
              ⟨hφs, hφc, fun _ _ => by simp only [movingDomain_wholeSpace, mem_univ]⟩
            have hUn : ∀ p , p.1 ≤ (σ + ↑t) → 0 ≤ U p := by
              intro p ht
              rw [hevalw p.1 ht ⟨p.2, by simp only [movingDomain_wholeSpace, mem_univ]⟩]
              exact hposw p.1 (σ + ↑t) ht (terminalPositionDatum F) (fun w => hφ0 w.1) _
            have hcmp := interval_terminal_comparison hac hst hB.1 B hB F V U hV
              (hU.2.1.mono fun p hp => ⟨hp.1.2, by
                simp only [movingDomain_wholeSpace, closure_univ, mem_univ]⟩)
              (fun p hp => (hU.2.2.1 p ⟨hp.1.2, by
                simp only [movingDomain_wholeSpace, mem_univ]⟩).contDiffAt
                (by
                  simpa only [scalarPastOpenCylinder, movingDomain_wholeSpace, mem_univ,
                    and_true, preimage, Iio, mem_ofPred_eq] using
                    (isOpen_Iio.preimage continuous_fst).mem_nhds hp.1.2)
                |>.of_le (by norm_num))
              (fun p hp => (hU.2.2.2.1 p ⟨hp.1.2, by
                simp only [movingDomain_wholeSpace, mem_univ]⟩).le)
              (fun w _ => (hU.2.2.2.2.1 ((σ + ↑t), w) ⟨rfl, by
                simp only [movingDomain_wholeSpace, closure_univ, mem_univ]⟩).ge)
              (fun p hp => hUn p hp.1.2) v.1 (subset_closure (by
                simpa using hv))
            rw [heval σ hst.le ⟨v.1, hv⟩, hrepr] at hcmp
            rw [hevalw σ hst.le ⟨v.1, by simp only [movingDomain_wholeSpace, mem_univ]⟩, hreprw] at hcmp
            have hi := integral_map (μ := parabolicMarginalKernel K hJ σ (σ + ↑t) hst.le ⟨v.1, hv⟩)
              measurable_subtype_coe.aemeasurable hφs.continuous.measurable.aestronglyMeasurable
            have hiw := integral_map (μ := parabolicMarginalKernel Kw MeasurableSet.univ σ (σ + ↑t)
                hst.le ⟨v.1, by simp only [movingDomain_wholeSpace, mem_univ]⟩)
              measurable_subtype_coe.aemeasurable hφs.continuous.measurable.aestronglyMeasurable
            change (∫ w, φ w ∂Measure.map Subtype.val
              (parabolicMarginalKernel K hJ σ (σ + ↑t) hst.le ⟨v.1, hv⟩)) ≤ _
            rw [hi]
            have hmap := Kw.map_fiberFirstMarginal_eq_firstMarginal MeasurableSet.univ σ (σ + ↑t)
              hst.le (evolutionStateOfPosition (wholeSpace 1) (fun _ => 0) σ
                ⟨v.1, by simp only [movingDomain_wholeSpace, mem_univ]⟩ 0)
            have hfirstw' := hfirstw σ (σ + ↑t) hst.le
              ⟨v.1, by simp only [movingDomain_wholeSpace, mem_univ]⟩ 0
            rw [← hfirstw'] at hmap
            change (∫ w, φ w.1 ∂parabolicMarginalKernel K hJ σ (σ + ↑t) hst.le ⟨v.1, hv⟩) ≤
              ∫ w, φ w ∂Kw.firstMarginal
                (evolutionQueryOfState (wholeSpace 1) (fun _ => 0) σ (σ + ↑t) hst.le
                  (evolutionStateOfPosition (wholeSpace 1) (fun _ => 0) σ
                    ⟨v.1, by simp only [movingDomain_wholeSpace, mem_univ]⟩ 0))
            rw [← hmap, hiw]
            exact hcmp)
    have ht := interval_parabolic_le_whole
    change K.firstMarginal (movingQuery σ (σ + t.1) hst.le v.1 0 hv) _ ≤ _
    rw [interval_firstMarginal_eq_parabolic hJ K B hp σ (σ + t.1) hst.le v.1 0 hv]
    dsimp only
    rw [occupationKernel_of_nonneg Kw σ t.1 t.2.1.le]
    gcongr
  apply Measure.le_iff.2
  intro A hA
  rw [← hs, Measure.restrict_apply hA, withDensity_apply _ hA]
  calc
    _ ≤ ∫⁻ p in A ∩ R, ENNReal.ofReal (g p) :=
      hsub _ (hA.inter (measurableSet_Ioo.prod MeasurableSet.univ)) inter_subset_right
    _ = _ := by rw [Measure.restrict_restrict hA]

/-- Whole-space scalar queries inside the interval recover the original first marginal. -/
theorem intervalExtension_first_inside {a c : ℝ}
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (σ τ : ℝ) (hστ : σ ≤ τ) (v : oneDimensionalAxisBox a c) :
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
theorem intervalExtension_first_outside {a c : ℝ}
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (σ τ : ℝ) (hστ : σ ≤ τ) (v : Vec 1)
    (hv : v ∉ oneDimensionalAxisBox a c) :
    (intervalExtension hJ K).firstMarginal (wholeSpaceQuery σ τ hστ v 0) = 0 := by
  unfold MovingFiberKernel.firstMarginal
  rw [ProbabilityTheory.Kernel.fst_apply]
  change Measure.map Prod.fst (intervalExtensionMaster hJ K
    (wholeSpaceQuery σ τ hστ v 0)) = 0
  rw [intervalExtensionMaster_outside hJ K _ hv, Measure.map_zero]

/-- The proved interval occupation constants also bound its zero-extension carrier. -/
theorem intervalExtension_occupation
    (lam Lam : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ C ,
    ∀ m Lb, 0 < m → m ≤ Lb →
    ∀ a c (_hac : a < c) B b,
    SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b →
    ∀ hJ
      S
      K,
    RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) b S K → OccupationBoundedBy (intervalExtension hJ K) C := by
  -- Interval occupation has a common density with constants independent of interval length.
  obtain ⟨C, hC, hocc⟩ : ∃ C : ℝ → ℝ, (∀ γ , 1 ≤ γ → γ ≤ 2 → 0 ≤ C γ) ∧
      ∀ m Lb, 0 < m → m ≤ Lb →
      ∀ a c (_hac : a < c) B b,
      SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b →
      ∀ hJ
        S
        K,
      RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary hJ
        (zIndependentCoefficient B) b S K →
      ∀ σ T, 0 < T →
      ∀ (ρ : Measure (oneDimensionalAxisBox a c)) [IsFiniteMeasure ρ],
      ∃ g : TimeVelocity 1 → ℝ, Measurable g ∧ (∀ p, 0 ≤ g p) ∧
        (∀ φ : BoundedBorel (TimeVelocity 1),
          (∫ p, φ p * g p ∂volume.restrict (Ioo 0 T ×ˢ oneDimensionalAxisBox a c)) =
          ∫ v, ∫ t , ∫ w, φ (t.1, w)
            ∂P K hJ (scalarQuery σ (σ + t.1) (le_add_of_nonneg_right t.2.1.le) v.1
              (by simpa using v.2))
            ∂elapsedVolume (ENNReal.ofReal T) ∂ρ) ∧
        ∀ γ , 1 ≤ γ → γ ≤ 2 →
          MemLp g (ENNReal.ofReal γ)
            (volume.restrict (Ioo 0 T ×ˢ oneDimensionalAxisBox a c)) ∧
          eLpNorm g (ENNReal.ofReal γ)
            (volume.restrict (Ioo 0 T ×ˢ oneDimensionalAxisBox a c)) ≤
            ENNReal.ofReal (C γ) * ρ univ * ENNReal.ofReal (T ^ (3 / (2 * γ) - 1 / 2)) := by
    obtain ⟨C, hC, hocc⟩ := occupation (d := 1) (by norm_num)
      lam Lam hlam hlamLam
    refine ⟨C, fun γ hγ1 hγ2 => hC γ hγ1 (by norm_num; exact hγ2), ?_⟩
    intro m Lb _hm _hmLb a c hac B b hs hJ S K hr σ T hT ρ _
    have hp := (interval_evolution_clauses hac B b hs hJ S K hr).2.1
    have hsetting : SourceSetting lam Lam 1 1 (univ : Set (Vec 1)) B (identityDrift 1) :=
      ⟨hs.1, identityDrift_smooth 1, zero_lt_one, le_rfl, identityDrift_bounds 1,
        Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    obtain ⟨Sw, Kw, hrw, _, hpw, _⟩ :=
      exists_unitBlock_evolution
        (by norm_num) lam Lam 1 1 univ B (identityDrift 1) hsetting
        (wholeSpace 1) (fun _ => 0) (wholeSpace_admissible 1) (zeroCurve_piecewiseC1 1)
    obtain ⟨gw, hgw, hgwLp⟩ := hocc B hs.1 Sw Kw hrw hpw (ρ.map Subtype.val) σ T hT
    have hgwi :=
      memLp_one_iff_integrable.1 (by simpa using (hgwLp 1 le_rfl (by norm_num)).1)
    have hgwSlab :=
      (isOccupationDensity_iff_slabOccupationDensity Kw σ T (ρ.map Subtype.val) gw).mp hgw
    have hdom := intervalOccupationMeasure_le_density hac B hs.1 hJ K hp Kw hpw
      σ T hT ρ gw hgwSlab hgwi
    let U := Ioo 0 T ×ˢ oneDimensionalAxisBox a c
    have hU : MeasurableSet U := measurableSet_Ioo.prod hJ
    have hνU :=
      Measure.restrict_eq_self_of_ae_mem (by
        rw [ae_iff]; exact intervalOccupationMeasure_compl_region σ T hT hJ K ρ)
    have hdomU : intervalOccupationMeasure σ T K ρ ≤
        (volume.restrict U).withDensity (fun p => ENNReal.ofReal (gw p)) := by
      have h := Measure.restrict_mono_measure hdom U
      rw [hνU, restrict_withDensity hU, Measure.restrict_restrict_of_subset
        (prod_mono Subset.rfl (subset_univ _))] at h
      exact h
    -- The projected occupation measure is finite for finite initial measures.
    have intervalOccupationMeasure_finite : IsFiniteMeasure (intervalOccupationMeasure σ T K ρ) := by
      have := intervalElapsedVolume_finite T hT
      unfold intervalOccupationMeasure
      infer_instance
    have := intervalOccupationMeasure_finite
    obtain ⟨g, hgm, hg0, -, hnorm, hpair⟩ := density_of_le_withDensity
      (volume.restrict U) (intervalOccupationMeasure σ T K ρ) gw hgw.2.1 hdomU
    refine ⟨g, hgm, hg0, ?_, ?_⟩
    · intro φ
      rw [hpair φ]
      obtain ⟨M, _, hM⟩ := φ.exists_bound
      rw [integral_intervalOccupationMeasure σ T hT K ρ φ φ.measurable ⟨M, hM⟩]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun v => ?_
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun t => ?_
      dsimp only
      rw [interval_firstMarginal_eq_parabolic hJ K B hp σ (σ + t.1)
        (le_add_of_nonneg_right t.2.1.le) v.1 0]
    · intro γ hγ1 hγ2
      have hw := hgwLp γ hγ1 (by norm_num; exact hγ2)
      have hmeasure : volume.restrict U ≤ volume.restrict (Ioo (0 : ℝ) T ×ˢ univ) :=
        Measure.restrict_mono_set _ (prod_mono Subset.rfl (subset_univ _))
      have hgwU := hw.1.mono_measure hmeasure
      have hgLp := hgwU.mono hgm.aestronglyMeasurable hnorm
      refine ⟨hgLp, ?_⟩
      have hle : eLpNorm g (ENNReal.ofReal γ) (volume.restrict U) ≤
          eLpNorm gw (ENNReal.ofReal γ) (volume.restrict (Ioo (0 : ℝ) T ×ˢ univ)) :=
        (eLpNorm_mono_ae hgm.aestronglyMeasurable hnorm).trans
          (eLpNorm_mono_measure gw hmeasure)
      have hbound : eLpNorm gw (ENNReal.ofReal γ)
          (volume.restrict (Ioo 0 T ×ˢ univ)) ≤
          ENNReal.ofReal (C γ * (ρ univ).toReal * T ^ (3 / (2 * γ) - 1 / 2)) := by
        apply (ENNReal.toReal_le_toReal hw.1.eLpNorm_ne_top ENNReal.ofReal_ne_top).mp
        have hpos : 0 ≤ C γ * (ρ univ).toReal * T ^ (3 / (2 * γ) - 1 / 2) := mul_nonneg (mul_nonneg (hC γ hγ1 (by norm_num; exact hγ2))
            ENNReal.toReal_nonneg) (Real.rpow_nonneg hT.le _)
        rw [ENNReal.toReal_ofReal hpos]
        have hm : (ρ.map Subtype.val) univ = ρ univ :=
          Measure.map_apply measurable_subtype_coe MeasurableSet.univ |>.trans (by
            rw [preimage_univ])
        simpa only [occupationLpNorm, occupationBeta, Nat.cast_one, hm,
          show (1 : ℝ) + 2 = 3 from by norm_num] using hw.2
      apply hle.trans
      convert hbound using 1
      rw [ENNReal.ofReal_mul (mul_nonneg (hC γ hγ1 (by norm_num; exact hγ2))
        ENNReal.toReal_nonneg), ENNReal.ofReal_mul (hC γ hγ1 (by norm_num; exact hγ2)),
        ENNReal.ofReal_toReal (measure_ne_top ρ univ)]
  refine ⟨C, ?_⟩
  intro m Lb hm hmLb a c hac B b hs hJ S K hr
  refine ⟨fun γ hγ1 hγ2 => hC γ hγ1 (by norm_num [slabGamma0] at hγ2; exact hγ2), ?_⟩
  intro ρ _ σ T hT
  let ρj : Measure (oneDimensionalAxisBox a c) := Measure.comap Subtype.val ρ
  -- Pulling an ambient finite measure back to the actual interval cannot increase mass.
  have intervalInitial_comap_mass_le : (Measure.comap (Subtype.val : oneDimensionalAxisBox a c → Vec 1) ρ) univ ≤
        ρ univ := by
    rw [(MeasurableEmbedding.subtype_coe hJ).comap_apply ρ univ]
    exact measure_mono (subset_univ _)
  have hρj := intervalInitial_comap_mass_le
  have : IsFiniteMeasure ρj := ⟨hρj.trans_lt (measure_lt_top ρ univ)⟩
  obtain ⟨g, hgm, hg0, hchar, hb⟩ :=
    hocc m Lb hm hmLb a c hac B b hs hJ S K hr σ T hT ρj
  have hp := (interval_evolution_clauses hac B b hs hJ S K hr).2.1
  let U := Ioo 0 T ×ˢ oneDimensionalAxisBox a c
  let gw := U.indicator g
  have hU : MeasurableSet U := measurableSet_Ioo.prod hJ
  have hUR : U ⊆ Ioo (0 : ℝ) T ×ˢ univ := prod_mono Subset.rfl (subset_univ _)
  have hgw := hgm.indicator hU
  have hgw0 : ∀ p, 0 ≤ gw p := fun p => by
    by_cases hp : p ∈ U
    · simpa only [gw, indicator_of_mem hp] using hg0 p
    · simp only [gw, indicator_of_notMem hp, le_refl]
  refine ⟨gw, ⟨hgw, hgw0, ?_⟩, ?_⟩
  · intro φ
    have hfun : (fun p => φ p * gw p) = U.indicator (fun p => φ p * g p) := by
      funext p
      by_cases hp : p ∈ U <;> simp [gw, hp]
    rw [hfun, integral_indicator hU, Measure.restrict_restrict_of_subset hUR, hchar φ]
    let F := fun v =>
      ∫ t , ∫ w, φ (t.1, w)
        ∂(intervalExtension hJ K).firstMarginal
          (wholeSpaceQuery σ (σ + t.1) (le_add_of_nonneg_right t.2.1.le) v 0)
        ∂elapsedVolume (ENNReal.ofReal T)
    have hFzero : ∀ v, v ∉ oneDimensionalAxisBox a c → F v = 0 := by
      intro v hv
      dsimp only [F]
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
    have hγ2' : γ ≤ 2 := by norm_num [slabGamma0] at hγ2; exact hγ2
    obtain ⟨hgLp, hgBound⟩ := hb γ hγ1 hγ2'
    have hnorm : eLpNorm gw (ENNReal.ofReal γ)
        (volume.restrict (Ioo 0 T ×ˢ univ)) =
        eLpNorm g (ENNReal.ofReal γ) (volume.restrict U) := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hU,
        Measure.restrict_restrict_of_subset hUR]
    have hgwLp : MemLp gw (ENNReal.ofReal γ)
        (volume.restrict (Ioo 0 T ×ˢ univ)) := by
      change eLpNorm gw _ _ < ⊤
      rw [hnorm]
      exact hgLp.eLpNorm_lt_top
    refine ⟨hgwLp, ?_⟩
    have hbd : eLpNorm gw (ENNReal.ofReal γ)
        (volume.restrict (Ioo 0 T ×ˢ univ)) ≤
        ENNReal.ofReal (C γ * (ρ univ).toReal * T ^ slabBeta 1 γ) := by
      rw [hnorm]
      have hB := hgBound.trans (mul_le_mul'
        (mul_le_mul' le_rfl hρj) le_rfl)
      have hβ : slabBeta 1 γ = 3 / (2 * γ) - 1 / 2 := by
        norm_num [slabBeta]
      rw [hβ, ENNReal.ofReal_mul (mul_nonneg (hC γ hγ1 hγ2') ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul (hC γ hγ1 hγ2'),
        ENNReal.ofReal_toReal (measure_ne_top ρ univ)]
      exact hB
    have hpos : 0 ≤ C γ * (ρ univ).toReal * T ^ slabBeta 1 γ :=
      mul_nonneg (mul_nonneg (hC γ hγ1 hγ2') ENNReal.toReal_nonneg)
        (Real.rpow_nonneg hT.le _)
    simpa only [ENNReal.toReal_ofReal hpos] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd

/-- Every Fourier mode inherits the scalar killing rate, including zero frequency. -/
theorem interval_fourier_killing_decay
    (lam Lam m Lb length : ℝ) (hlam : 0 < lam) (hlength : 0 < length) :
    ∃ C k , 0 < C ∧ 0 < k ∧
      ∀ a c (_hac : a < c) B b,
      SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b →
      ∀ hJ
      S
      K,
      RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary hJ
        (zIndependentCoefficient B) b S K →
      c - a = length → ∀ σ τ hστ ξ
      v,
      TV (intervalFourierKernel K σ τ hστ ξ v) ≤ C * Real.exp (-k * (τ - σ)) := by
  obtain ⟨C, k, hC, hk, hmass⟩ := interval_mass_decay
    lam Lam m Lb length hlam hlength
  refine ⟨C, k, hC, hk, ?_⟩
  intro a c hac B b hs hJ S K hr hlen σ τ hστ ξ v
  exact (interval_fourier_tv_le_mass hJ K B (interval_evolution_clauses hac B b hs hJ S K hr).2.1 σ τ hστ v.1 0 ξ
    (by simp) _
    (intervalFourierKernel_spec K σ τ hστ ξ v)).trans
    (hmass a c hac B b hs hJ S K hr hlen σ τ hστ v)

/-- Rescaled diffused domain, without a default outside the domain. -/
def scaledDomain {d : ℕ} (D : Set (Vec d)) (v₀ : Vec d) (r : {r : ℝ // 0 < r}) :
    Set (Vec d) := {Y | v₀ + r.1 • Y ∈ D}

/-- The affine preimage of an interval, with no fallback outside that domain. -/
theorem scaledDomain_interval (a c : ℝ) (v₀ : Vec 1) (r : {r // 0 < r}) :
    scaledDomain (oneDimensionalAxisBox a c) v₀ r =
      oneDimensionalAxisBox ((a - v₀ 0) / r.1) ((c - v₀ 0) / r.1) := by
  ext Y
  simp [scaledDomain, vecOneCoordinate, smul_eq_mul]
  rw [div_lt_iff₀ r.2, lt_div_iff₀ r.2]
  grind

/-- Rescaled endpoints remain strictly ordered. -/
theorem scaled_interval_endpoints {a c : ℝ} (hac : a < c)
    (v₀ : Vec 1) (r : {r // 0 < r}) :
    (a - v₀ 0) / r.1 < (c - v₀ 0) / r.1 :=
  (div_lt_div_iff_of_pos_right r.2).2 (sub_lt_sub_right hac _)

/-- Admissibility of the rescaled interval. -/
theorem scaled_interval_admissible {a c : ℝ} (hac : a < c)
    (v₀ : Vec 1) (r : {r // 0 < r}) :
    IsAdmissibleEvolutionDomain (scaledDomain (oneDimensionalAxisBox a c) v₀ r) := by
  rw [scaledDomain_interval]
  exact interval_admissible (scaled_interval_endpoints hac v₀ r)

/-- The source kinetic affine map carries the rescaled stationary interval to the original. -/
theorem mapsDomain_interval (a c σ₀ : ℝ) (v₀ z₀ : Vec 1)
    (b : Vec 1 → Vec 1) (r : {r // 0 < r}) :
    (KineticAffineScaling.ofRadius σ₀ v₀ z₀ b r).MapsDomain
      (oneDimensionalAxisBox a c) stationary
      (scaledDomain (oneDimensionalAxisBox a c) v₀ r) stationary := by
  intro τ
  ext Y
  simp [movingDomain, stationary, mem_preimage, scaledDomain]
  rfl

/-- A ball fits whenever both endpoint distances exceed its radius. -/
theorem interval_ball_subset_of_distance {a c R : ℝ} (hR : 0 < R) (v : Vec 1)
    (hd : R < min (v 0 - a) (c - v 0)) :
    euclideanBall v R ⊆ oneDimensionalAxisBox a c := by
  intro w hw
  rw [mem_oneDimensionalAxisBox_iff]
  rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hR,
    vecEuclideanNorm_vec_one] at hw
  have hh := abs_lt.mp hw
  simp [vecOneCoordinate]
  simp at hh
  grind

end KineticAleksandrovChallenge
