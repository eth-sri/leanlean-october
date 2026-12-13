module

public import HypoellipticAleksandrov.KineticAleksandrov.Interval.KillingComparison
public import HypoellipticAleksandrov.KineticAleksandrov.Occupation.OccupationScalingTime
public import HypoellipticAleksandrov.KineticAleksandrov.Green.SlabFourierMarginal
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import HypoellipticAleksandrov.KineticAleksandrov.Scaling.Radius
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.WeakCompactLocal

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Interval
open PDE
open MeasureTheory Set

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic HypoellipticAleksandrov.KineticAleksandrov.SectionTwo HypoellipticAleksandrov.KineticAleksandrov.Decay HypoellipticAleksandrov.KineticAleksandrov.Occupation
/-- Nonnegative smooth interior tests have smaller interval transition integral. -/
theorem interval_scalar_test_le_whole {a c lam Lam σ τ : ℝ}
    (hac : a < c) (hστ : σ < τ) (B : CoefficientField 1)
    (hB : IsSectionTwoCoefficient lam Lam B)
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (hp : HasParabolicMarginalBundle (oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) K)
    (Kw : MovingFiberKernel (wholeSpace 1) (fun _ => (0 : Vec 1)))
    (hpw : HasParabolicMarginalBundle (wholeSpace 1) (fun _ => (0 : Vec 1)) MeasurableSet.univ
      (zIndependentCoefficient B) Kw)
    (φ : Vec 1 → ℝ) (hφs : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφJ : tsupport φ ⊆ oneDimensionalAxisBox a c)
    (hφ0 : ∀ v, 0 ≤ φ v) (v : Vec 1)
    (hv : v ∈ movingDomain (oneDimensionalAxisBox a c) stationary σ) :
    (∫ w, φ w ∂P K hJ (scalarQuery σ τ hστ.le v hv)) ≤
      ∫ w, φ w ∂Kw.firstMarginal (wholeSpaceQuery σ τ hστ.le v 0) := by
  obtain ⟨M, hM⟩ := hφs.continuous.bounded_above_of_compact_support hφc
  let F : BoundedBorel (Vec 1) :=
    ⟨φ, hφs.continuous.measurable, ⟨max M 0, le_max_right _ _, fun w =>
      (show |φ w| ≤ M from by simpa only [Real.norm_eq_abs] using hM w).trans
        (le_max_left _ _)⟩⟩
  obtain ⟨Q, _, _, _, _, _, hrepr, _, _, _, hsolve⟩ := hp (fun _ _ _ _ => rfl)
  obtain ⟨Qw, hfirstw, _, hposw, _, _, hreprw, _, _, _, hsolvew⟩ :=
    hpw (fun _ _ _ _ => rfl)
  obtain ⟨V, hV, heval, _⟩ := hsolve τ F
    ⟨hφs, hφc, by simpa only [movingDomain_stationary] using hφJ⟩
  obtain ⟨U, hU, hevalw, _⟩ := hsolvew τ F
    ⟨hφs, hφc, fun _ _ => by simp only [movingDomain_wholeSpace, mem_univ]⟩
  have hUn : ∀ p : TimeVelocity 1, p.1 ≤ τ → 0 ≤ U p := by
    intro p ht
    rw [hevalw p.1 ht ⟨p.2, by simp only [movingDomain_wholeSpace, mem_univ]⟩]
    exact hposw p.1 τ ht (terminalPositionDatum F) (fun w => hφ0 w.1) _
  have hcmp := interval_terminal_comparison hac hστ hB.1 B hB F V U hV
    (hU.2.1.mono fun p hp => ⟨hp.1.2, by
      simp only [movingDomain_wholeSpace, closure_univ, mem_univ]⟩)
    (fun p hp => (hU.2.2.1 p ⟨hp.1.2, by
      simp only [movingDomain_wholeSpace, mem_univ]⟩).contDiffAt
      (by
        simpa only [ParabolicProbe.scalarPastOpenCylinder, movingDomain_wholeSpace, mem_univ,
          and_true, preimage, Iio, mem_ofPred_eq] using
          (isOpen_Iio.preimage continuous_fst).mem_nhds hp.1.2)
      |>.of_le (by norm_num))
    (fun p hp => (hU.2.2.2.1 p ⟨hp.1.2, by
      simp only [movingDomain_wholeSpace, mem_univ]⟩).le)
    (fun w _ => (hU.2.2.2.2.1 (τ, w) ⟨rfl, by
      simp only [movingDomain_wholeSpace, closure_univ, mem_univ]⟩).ge)
    (fun p hp => hUn p hp.1.2) v (subset_closure (by
      simpa only [movingDomain_stationary] using hv))
  rw [heval σ hστ.le ⟨v, hv⟩, hrepr] at hcmp
  rw [hevalw σ hστ.le ⟨v, by simp only [movingDomain_wholeSpace, mem_univ]⟩, hreprw] at hcmp
  have hi := integral_map (μ := parabolicMarginalKernel K hJ σ τ hστ.le ⟨v, hv⟩)
    measurable_subtype_coe.aemeasurable hφs.continuous.measurable.aestronglyMeasurable
  have hiw := integral_map (μ := parabolicMarginalKernel Kw MeasurableSet.univ σ τ
      hστ.le ⟨v, by simp only [movingDomain_wholeSpace, mem_univ]⟩)
    measurable_subtype_coe.aemeasurable hφs.continuous.measurable.aestronglyMeasurable
  change (∫ w, φ w ∂Measure.map Subtype.val
    (parabolicMarginalKernel K hJ σ τ hστ.le ⟨v, hv⟩)) ≤ _
  rw [hi]
  have hmap := Kw.map_fiberFirstMarginal_eq_firstMarginal MeasurableSet.univ σ τ
    hστ.le (evolutionStateOfPosition (wholeSpace 1) (fun _ => (0 : Vec 1)) σ
      ⟨v, by simp only [movingDomain_wholeSpace, mem_univ]⟩ 0)
  have hfirstw' := hfirstw σ τ hστ.le
    ⟨v, by simp only [movingDomain_wholeSpace, mem_univ]⟩ 0
  rw [← hfirstw'] at hmap
  change (∫ w, φ w.1 ∂parabolicMarginalKernel K hJ σ τ hστ.le ⟨v, hv⟩) ≤
    ∫ w, φ w ∂Kw.firstMarginal
      (evolutionQueryOfState (wholeSpace 1) (fun _ => (0 : Vec 1)) σ τ hστ.le
        (evolutionStateOfPosition (wholeSpace 1) (fun _ => (0 : Vec 1)) σ
          ⟨v, by simp only [movingDomain_wholeSpace, mem_univ]⟩ 0))
  rw [← hmap, hiw]
  exact hcmp
end

section
open SectionTwo HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic HypoellipticAleksandrov.KineticAleksandrov.Decay
open scoped ENNReal ProbabilityTheory
variable {a c : ℝ}
variable (σ T : ℝ) (hT : 0 < T)

include hT in
/-- Finite positive elapsed horizons carry finite Lebesgue measure. -/
theorem intervalElapsedVolume_finite : IsFiniteMeasure (elapsedVolume (ENNReal.ofReal T)) :=
  ⟨by rw [elapsedVolume_univ T hT]; exact ENNReal.ofReal_lt_top⟩

/-- Pull back the first marginal along the literal finite-horizon occupation queries. -/
def intervalOccupationKernel (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary) :
    ProbabilityTheory.Kernel ((oneDimensionalAxisBox a c) × ElapsedTime (ENNReal.ofReal T))
      (Vec 1) :=
  K.firstMarginal.comap (fun q => movingQuery σ (σ + q.2.1) (le_add_of_nonneg_right q.2.2.1.le)
    q.1.1 0
    (by simpa only [movingDomain_stationary] using q.1.2)) (by
    apply Measurable.subtype_mk
    change Measurable (fun q : (oneDimensionalAxisBox a c) × ElapsedTime (ENNReal.ofReal T) =>
      (σ, (σ + q.2.1, (q.1.1, 0))))
    fun_prop)

/-- The pulled-back velocity kernel is finite. -/
instance intervalOccupationKernel_finite (K : MovingFiberKernel (oneDimensionalAxisBox a c)
  stationary) :
    ProbabilityTheory.IsFiniteKernel (intervalOccupationKernel σ T K) := by
  unfold intervalOccupationKernel MovingFiberKernel.firstMarginal
  infer_instance

/-- The finite-horizon occupation measure, with time and velocity in source order. -/
def intervalOccupationMeasure (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
  (ρ : Measure (oneDimensionalAxisBox a c)) :
    Measure (TimeVelocity 1) :=
  ((ρ.prod (elapsedVolume (ENNReal.ofReal T))).compProd (intervalOccupationKernel σ T K)).map
    (fun q => (q.1.2.1, q.2))

include hT in
/-- The projected occupation measure is finite for finite initial measures. -/
theorem intervalOccupationMeasure_finite (K : MovingFiberKernel (oneDimensionalAxisBox a c)
  stationary) (ρ : Measure (oneDimensionalAxisBox a c))
    [IsFiniteMeasure ρ] : IsFiniteMeasure (intervalOccupationMeasure σ T K ρ) := by
  have := intervalElapsedVolume_finite T hT
  unfold intervalOccupationMeasure
  infer_instance

include hT in
/-- Positive elapsed time puts the entire occupation measure in the open finite slab. -/
theorem intervalOccupationMeasure_compl_slab (K : MovingFiberKernel (oneDimensionalAxisBox a
  c) stationary) (ρ : Measure (oneDimensionalAxisBox a c)) :
    intervalOccupationMeasure σ T K ρ (Ioo (0 : ℝ) T ×ˢ univ)ᶜ = 0 := by
  rw [intervalOccupationMeasure, Measure.map_apply (by fun_prop)
    ((measurableSet_Ioo.prod MeasurableSet.univ).compl)]
  have he : (fun q : ((oneDimensionalAxisBox a c) × ElapsedTime (ENNReal.ofReal T)) × Vec
    1 =>
      (q.1.2.1, q.2)) ⁻¹'
      (Ioo (0 : ℝ) T ×ˢ univ)ᶜ = ∅ := by
    ext q
    simp
    exact ⟨q.1.2.2.1, ((ENNReal.ofReal_lt_ofReal_iff hT).mp q.1.2.2.2)⟩
  rw [he, measure_empty]

include hT in
/-- Projected occupation integration is the full iterated first-marginal characterization. -/
theorem integral_intervalOccupationMeasure (K : MovingFiberKernel (oneDimensionalAxisBox a c)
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
  rw [Measure.integral_compProd hi]
  exact (integral_prod _ hi.integral_compProd).trans (by
    simp only [ProbabilityTheory.Kernel.prodMkLeft_apply, intervalOccupationKernel,
      ProbabilityTheory.Kernel.comap_apply, ψ])

/-- Set evaluation of the projected occupation measure is the iterated kernel action. -/
theorem intervalOccupationMeasure_apply
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (ρ : Measure (oneDimensionalAxisBox a c)) [IsFiniteMeasure ρ]
    (A : Set (TimeVelocity 1)) (hA : MeasurableSet A) :
    intervalOccupationMeasure σ T K ρ A =
      ∫⁻ v, ∫⁻ t : ElapsedTime (ENNReal.ofReal T),
        intervalOccupationKernel σ T K (v, t) {w | (t.1, w) ∈ A}
          ∂elapsedVolume (ENNReal.ofReal T) ∂ρ := by
  rw [intervalOccupationMeasure, Measure.map_apply (by fun_prop) hA,
    Measure.compProd_apply (hA.preimage (by fun_prop))]
  exact lintegral_prod _
    ((ProbabilityTheory.Kernel.measurable_kernel_prodMk_left
      (κ := intervalOccupationKernel σ T K) (hA.preimage (by fun_prop))).aemeasurable)

include hT in
/-- The occupation measure is concentrated in the open time-interval product. -/
theorem intervalOccupationMeasure_compl_region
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
  have ht := (ENNReal.ofReal_lt_ofReal_iff hT).mp t.2.2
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
end

section
open Filter
open scoped ENNReal
/-- A finite measure dominated by a real density has a smaller real density. -/
theorem exists_real_density_of_le_withDensity {X : Type*} [MeasurableSpace X]
    (m ν : Measure X) [SigmaFinite m] [IsFiniteMeasure ν]
    (f : X → ℝ) (_hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hle : ν ≤ m.withDensity (fun x => ENNReal.ofReal (f x))) :
    ∃ g : X → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x) ∧ Integrable g m ∧
      (∀ᵐ x ∂m, g x ≤ f x) ∧
      (∀ φ : X → ℝ, (∫ x, φ x * g x ∂m) = ∫ x, φ x ∂ν) := by
  have hac := hle.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  let g := fun x => (ν.rnDeriv m x).toReal
  have hrle : ∀ᵐ x ∂m, ν.rnDeriv m x ≤ ENNReal.ofReal (f x) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀
      (Measure.measurable_rnDeriv ν m).aemeasurable
    intro E hE _
    have h := Measure.le_iff.1 hle E hE
    rw [← Measure.withDensity_rnDeriv_eq ν m hac, withDensity_apply _ hE,
      withDensity_apply _ hE] at h
    exact h
  refine ⟨g, (Measure.measurable_rnDeriv ν m).ennreal_toReal,
    fun _ => ENNReal.toReal_nonneg, ?_, ?_, ?_⟩
  · simpa only [integrableOn_univ] using
      Measure.integrableOn_toReal_rnDeriv (μ := ν) (ν := m) (measure_ne_top ν univ)
  · filter_upwards [hrle] with x hx
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq
      (ENNReal.toReal_ofReal (hf0 x))
  · intro φ
    simpa only [mul_comm] using integral_toReal_rnDeriv_mul hac (f := φ)
end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic HypoellipticAleksandrov.KineticAleksandrov.SectionTwo HypoellipticAleksandrov.KineticAleksandrov.Decay
/-- The scalar interval transition is dominated by the whole-space scalar transition. -/
theorem interval_parabolic_le_whole {a c lam Lam σ τ : ℝ}
    (hac : a < c) (hστ : σ < τ) (B : CoefficientField 1)
    (hB : IsSectionTwoCoefficient lam Lam B)
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (hp : HasParabolicMarginalBundle (oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) K)
    (Kw : MovingFiberKernel (wholeSpace 1) (fun _ => (0 : Vec 1)))
    (hpw : HasParabolicMarginalBundle (wholeSpace 1) (fun _ => (0 : Vec 1)) MeasurableSet.univ
      (zIndependentCoefficient B) Kw)
    (v : Vec 1)
    (hv : v ∈ movingDomain (oneDimensionalAxisBox a c) stationary σ) :
    P K hJ (scalarQuery σ τ hστ.le v hv) ≤
      Kw.firstMarginal (wholeSpaceQuery σ τ hστ.le v 0) := by
  let ν := P K hJ (scalarQuery σ τ hστ.le v hv)
  have : IsFiniteMeasure ν := by
    dsimp only [ν]
    rw [← interval_firstMarginal_eq_parabolic hJ K B hp σ τ hστ.le v 0 hv]
    unfold MovingFiberKernel.firstMarginal
    infer_instance
  have : IsFiniteMeasure (Kw.firstMarginal (wholeSpaceQuery σ τ hστ.le v 0)) := by
    refine ⟨?_⟩
    rw [Kw.firstMarginal_apply _ _ MeasurableSet.univ]
    simp

  have hcompl : ν (oneDimensionalAxisBox a c)ᶜ = 0 := by
    change (Measure.map Subtype.val
      (parabolicMarginalKernel K hJ σ τ hστ.le ⟨v, hv⟩)) _ = 0
    rw [Measure.map_apply measurable_subtype_coe hJ.compl]
    have he : (Subtype.val : EvolutionPosition (oneDimensionalAxisBox a c)
        stationary τ → Vec 1) ⁻¹' (oneDimensionalAxisBox a c)ᶜ = ∅ := by
      ext w
      simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
      simpa only [movingDomain_stationary] using w.2
    rw [he, measure_empty]
  have hs : ν.restrict (oneDimensionalAxisBox a c) = ν :=
    Measure.restrict_eq_self_of_ae_mem (by
      rw [ae_iff]; exact hcompl)
  exact HypoellipticAleksandrov.KineticAleksandrov.measure_le_of_smooth_integral_le
    (isOpen_of_isAdmissibleEvolutionDomain (interval_admissible hac)) hs
    (fun φ hφs hφc hφJ hφ0 => interval_scalar_test_le_whole hac hστ B hB
      hJ K hp Kw hpw φ hφs hφc hφJ hφ0 v hv)
end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic HypoellipticAleksandrov.KineticAleksandrov.SectionTwo HypoellipticAleksandrov.KineticAleksandrov.Decay HypoellipticAleksandrov.KineticAleksandrov.Green
/-- Domination on an interior time slab transfers a whole-space occupation density. -/
theorem intervalOccupationMeasure_le_density {a c lam Lam : ℝ}
    (hac : a < c) (B : CoefficientField 1) (hB : IsSectionTwoCoefficient lam Lam B)
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (hp : HasParabolicMarginalBundle (oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) K)
    (Kw : MovingFiberKernel (wholeSpace 1) (fun _ => (0 : Vec 1)))
    (hpw : HasParabolicMarginalBundle (wholeSpace 1) (fun _ => (0 : Vec 1))
      MeasurableSet.univ (zIndependentCoefficient B) Kw)
    (σ T : ℝ) (hT : 0 < T) (ρ : Measure (oneDimensionalAxisBox a c))
    [IsFiniteMeasure ρ] (g : TimeVelocity 1 → ℝ)
    (hg : SlabOccupationDensity Kw σ T (ρ.map Subtype.val) g)
    (hgi : Integrable g (volume.restrict (Ioo (0 : ℝ) T ×ˢ univ))) :
    intervalOccupationMeasure σ T K ρ ≤
      (volume.restrict (Ioo (0 : ℝ) T ×ˢ univ)).withDensity
        (fun p => ENNReal.ofReal (g p)) := by
  let R : Set (TimeVelocity 1) := Ioo 0 T ×ˢ univ
  have hR : MeasurableSet R := measurableSet_Ioo.prod MeasurableSet.univ
  have hs : (intervalOccupationMeasure σ T K ρ).restrict R =
      intervalOccupationMeasure σ T K ρ :=
    Measure.restrict_eq_self_of_ae_mem (by
      rw [ae_iff]; exact intervalOccupationMeasure_compl_slab σ T hT K ρ)
  have hsub : ∀ A : Set (TimeVelocity 1), MeasurableSet A → A ⊆ R →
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
      simpa only [movingDomain_stationary] using v.2
    have ht := interval_parabolic_le_whole hac hst B hB hJ K hp Kw hpw v.1 hv
    have he := interval_firstMarginal_eq_parabolic hJ K B hp σ (σ + t.1) hst.le v.1 0 hv
    change K.firstMarginal (movingQuery σ (σ + t.1) hst.le v.1 0 hv) _ ≤ _
    rw [he]
    dsimp only
    rw [occupationKernel_of_nonneg Kw σ t.1 t.2.1.le]
    exact Measure.le_iff'.1 ht _
  apply Measure.le_iff.2
  intro A hA
  rw [← hs, Measure.restrict_apply hA, withDensity_apply _ hA]
  calc
    _ ≤ ∫⁻ p in A ∩ R, ENNReal.ofReal (g p) :=
      hsub _ (hA.inter hR) inter_subset_right
    _ = _ := by rw [Measure.restrict_restrict hA]
end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic HypoellipticAleksandrov.KineticAleksandrov.SectionTwo HypoellipticAleksandrov.KineticAleksandrov.Decay HypoellipticAleksandrov.KineticAleksandrov.Scaling
/-- The affine preimage of an interval, with no fallback outside that domain. -/
theorem scaledDomain_interval (a c : ℝ) (v₀ : Vec 1) (r : {r : ℝ // 0 < r}) :
    scaledDomain (oneDimensionalAxisBox a c) v₀ r =
      oneDimensionalAxisBox ((a - v₀ 0) / r.1) ((c - v₀ 0) / r.1) := by
  ext Y
  simp only [scaledDomain, mem_ofPred_eq, mem_oneDimensionalAxisBox_iff,
    vecOneCoordinate, mem_Ioo, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [div_lt_iff₀ r.2, lt_div_iff₀ r.2]
  constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]

section
variable {a c : ℝ} (hac : a < c) (v₀ : Vec 1) (r : {r : ℝ // 0 < r})
include hac

/-- Rescaled endpoints remain strictly ordered. -/
theorem scaled_interval_endpoints :
    (a - v₀ 0) / r.1 < (c - v₀ 0) / r.1 :=
  (div_lt_div_iff_of_pos_right r.2).2 (sub_lt_sub_right hac _)

/-- Admissibility of the rescaled interval. -/
theorem scaled_interval_admissible :
    IsAdmissibleEvolutionDomain (scaledDomain (oneDimensionalAxisBox a c) v₀ r) := by
  rw [scaledDomain_interval]
  exact interval_admissible (scaled_interval_endpoints hac v₀ r)

end

/-- Source setting and all constants are preserved under interval scaling. -/
theorem scaled_interval_setting (lam Lam m Lb a c σ₀ : ℝ) (hac : a < c)
    (B : CoefficientField 1) (b : Vec 1 → Vec 1)
    (hs : SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b)
    (v₀ : Vec 1) (r : {r : ℝ // 0 < r}) :
    SourceSetting lam Lam m Lb (scaledDomain (oneDimensionalAxisBox a c) v₀ r)
      (scaledCoefficient B σ₀ v₀ r) (scaledDrift b v₀ r) := by
  rw [scaledDomain_interval]
  exact sourceSetting_interval (scaled_interval_endpoints hac v₀ r) _ _
    (scaledCoefficient_sectionTwo lam Lam B hs.1 σ₀ v₀ r)
    (scaledDrift_smooth b v₀ r hs.2.1) hs.2.2.1 hs.2.2.2.1
    (scaledDrift_transportBounds b v₀ r hs.2.2.2.2.1)

/-- The source kinetic affine map carries the rescaled stationary interval to the original. -/
theorem mapsDomain_interval (a c σ₀ : ℝ) (v₀ z₀ : Vec 1)
    (b : Vec 1 → Vec 1) (r : {r : ℝ // 0 < r}) :
    (KineticAffineScaling.ofRadius σ₀ v₀ z₀ b r).MapsDomain
      (oneDimensionalAxisBox a c) stationary
      (scaledDomain (oneDimensionalAxisBox a c) v₀ r) stationary := by
  intro τ
  ext Y
  simp only [movingDomain, stationary, mem_translateSet_iff_sub_mem,
    sub_zero, mem_preimage, scaledDomain, mem_ofPred_eq]
  rfl

/-- The rescaled interval realization is the affine pushforward of the original realization. -/
theorem realizes_ofRadius_interval (a c σ₀ : ℝ) (hac : a < c)
    (v₀ z₀ : Vec 1) (b : Vec 1 → Vec 1) (r : {r : ℝ // 0 < r})
    {B : CoefficientField 1}
    {S : TerminalOperatorFamily (oneDimensionalAxisBox a c) stationary}
    {K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary}
    (hreal : RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary
      (measurableSet_of_isAdmissibleEvolutionDomain (interval_admissible hac))
      (zIndependentCoefficient B) b S K) :
    let hmap := mapsDomain_interval a c σ₀ v₀ z₀ b r
    let hJr := measurableSet_of_isAdmissibleEvolutionDomain
      (scaled_interval_admissible hac v₀ r)
    RealizesTerminalEvolution (scaledDomain (oneDimensionalAxisBox a c) v₀ r)
      stationary hJr (zIndependentCoefficient (scaledCoefficient B σ₀ v₀ r))
      (scaledDrift b v₀ r)
      (fiberOperator (KineticAffineScaling.pushKernel hmap K) hJr)
      (KineticAffineScaling.pushKernel hmap K) := by
  have h := KineticAffineScaling.realizes_pushKernel
    (mapsDomain_interval a c σ₀ v₀ z₀ b r)
    (isOpen_of_isAdmissibleEvolutionDomain (interval_admissible hac)) continuous_const
    (measurableSet_of_isAdmissibleEvolutionDomain (scaled_interval_admissible hac v₀ r)) hreal
  rw [KineticAffineScaling.ofRadius_coefficient, KineticAffineScaling.ofRadius_drift] at h
  exact h

/-- Fourier affine image and exact total-variation equality on the rescaled interval. -/
theorem realizes_ofRadius_interval_fourier_tv (a c σ₀ : ℝ) (hac : a < c)
    (v₀ z₀ : Vec 1) (b : Vec 1 → Vec 1) (r : {r : ℝ // 0 < r})
    {B : CoefficientField 1}
    {S : TerminalOperatorFamily (oneDimensionalAxisBox a c) stationary}
    {K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary}
    (hreal : RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary
      (measurableSet_of_isAdmissibleEvolutionDomain (interval_admissible hac))
      (zIndependentCoefficient B) b S K)
    {S' : TerminalOperatorFamily (scaledDomain (oneDimensionalAxisBox a c) v₀ r)
      stationary}
    {K' : MovingFiberKernel (scaledDomain (oneDimensionalAxisBox a c) v₀ r) stationary}
    (hreal' : RealizesTerminalEvolution (scaledDomain (oneDimensionalAxisBox a c) v₀ r)
      stationary (measurableSet_of_isAdmissibleEvolutionDomain
        (scaled_interval_admissible hac v₀ r))
      (zIndependentCoefficient (scaledCoefficient B σ₀ v₀ r)) (scaledDrift b v₀ r) S' K')
    (q' : EvolutionQuery (scaledDomain (oneDimensionalAxisBox a c) v₀ r) stationary)
    (ξ : Vec 1) (ν ν' : ComplexMeasure (Vec 1))
    (hν : IsFourierProjection K (KineticAffineScaling.queryMap
      (mapsDomain_interval a c σ₀ v₀ z₀ b r) q') ξ ν)
    (hν' : IsFourierProjection K' q' (r.1 ^ 3 • ξ) ν') :
    (∀ E : Set (Vec 1), MeasurableSet E →
      ν E = Complex.exp (-Complex.I *
        ((r.1 ^ 2 * (q'.1.2.1 - q'.1.1) * vecDot ξ (b v₀) : ℝ) : ℂ)) *
        ν' ((fun Y : Vec 1 => v₀ + r.1 • Y) ⁻¹' E)) ∧
      totalVariationNorm ν = totalVariationNorm ν' := by
  have hreal'' : RealizesTerminalEvolution (scaledDomain (oneDimensionalAxisBox a c) v₀ r)
      stationary (measurableSet_of_isAdmissibleEvolutionDomain
        (scaled_interval_admissible hac v₀ r))
      ((KineticAffineScaling.ofRadius σ₀ v₀ z₀ b r).coefficient (zIndependentCoefficient B))
      ((KineticAffineScaling.ofRadius σ₀ v₀ z₀ b r).drift b) S' K' := by
    rwa [KineticAffineScaling.ofRadius_coefficient, KineticAffineScaling.ofRadius_drift]
  exact KineticAffineScaling.realizes_fourier_tv _ (interval_admissible hac)
    (zeroCurve_piecewiseC1 1) (scaled_interval_admissible hac v₀ r)
    hreal hreal'' q' ξ ν ν' hν hν'
end

end HypoellipticAleksandrov.KineticAleksandrov.Interval
