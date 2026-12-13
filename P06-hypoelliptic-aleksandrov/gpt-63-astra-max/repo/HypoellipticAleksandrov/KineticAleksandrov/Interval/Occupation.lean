module

public import HypoellipticAleksandrov.KineticAleksandrov.Interval.KillingTests
public import HypoellipticAleksandrov.KineticAleksandrov.Occupation.Occupation

/-! # Interval Fourier measure support and domination by the parabolic marginal -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Interval

open Set MeasureTheory HypoellipticAleksandrov
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open HypoellipticAleksandrov.KineticAleksandrov.Decay

/-- The ambient velocity marginal is exactly the derived scalar parabolic measure. -/
theorem interval_firstMarginal_eq_parabolic {a c}
    hJ
    K
    B
    (hp : HasParabolicMarginalBundle (PDE.oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) K)
    σ τ hστ v z
    hv :
    K.firstMarginal (movingQuery σ τ hστ v z hv) =
      P K hJ (scalarQuery σ τ hστ v hv) := by
  obtain ⟨Q, hfirst, _⟩ := hp (fun _ _ _ _ => rfl)
  have hmap := K.map_fiberFirstMarginal_eq_firstMarginal hJ σ τ hστ
    (evolutionStateOfPosition (PDE.oneDimensionalAxisBox a c) stationary σ ⟨v, hv⟩ z)
  rw [← hfirst] at hmap
  exact hmap.symm

end HypoellipticAleksandrov.KineticAleksandrov.Interval

/-!
# The projected finite-horizon interval occupation measure

This is the velocity marginal of the Section 2 product-kernel Green construction,
with initial state `(v,0)` and positive elapsed times strictly below `T`. Its
bounded-test integral retains the actual interval subtype of starting velocities.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Interval

open MeasureTheory Set SectionTwo
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open scoped ENNReal ProbabilityTheory

open HypoellipticAleksandrov.KineticAleksandrov.Decay

variable {a c : ℝ}
variable (σ T : ℝ) (hT : 0 < T)

include hT in
/-- Finite positive elapsed horizons carry finite Lebesgue measure. -/
theorem intervalElapsedVolume_finite : IsFiniteMeasure (elapsedVolume (ENNReal.ofReal T)) :=
  ⟨by rw [elapsedVolume_univ T hT]; exact ENNReal.ofReal_lt_top⟩

/-- Pull back the first marginal along the literal finite-horizon occupation queries. -/
def intervalOccupationKernel (K : MovingFiberKernel (PDE.oneDimensionalAxisBox a c) stationary) :
    ProbabilityTheory.Kernel ((PDE.oneDimensionalAxisBox a c) × ElapsedTime (ENNReal.ofReal T))
      (PDE.Vec 1) :=
  K.firstMarginal.comap (fun q => movingQuery σ (σ + q.2.1) (le_add_of_nonneg_right q.2.2.1.le)
    q.1.1 0
    (by simpa only [movingDomain_stationary] using q.1.2)) (by
    apply Measurable.subtype_mk
    change Measurable (fun q : (PDE.oneDimensionalAxisBox a c) × ElapsedTime (ENNReal.ofReal T) =>
      (σ, (σ + q.2.1, (q.1.1, 0))))
    fun_prop)

/-- The pulled-back velocity kernel is finite. -/
instance intervalOccupationKernel_finite (K : MovingFiberKernel (PDE.oneDimensionalAxisBox a c)
  stationary) :
    ProbabilityTheory.IsFiniteKernel (intervalOccupationKernel σ T K) := by
  unfold intervalOccupationKernel MovingFiberKernel.firstMarginal
  infer_instance

/-- The finite-horizon occupation measure, with time and velocity in source order. -/
def intervalOccupationMeasure (K : MovingFiberKernel (PDE.oneDimensionalAxisBox a c) stationary)
  (ρ : Measure (PDE.oneDimensionalAxisBox a c)) :
    Measure (TimeVelocity 1) :=
  ((ρ.prod (elapsedVolume (ENNReal.ofReal T))).compProd (intervalOccupationKernel σ T K)).map
    (fun q => (q.1.2.1, q.2))

include hT in
/-- The projected occupation measure is finite for finite initial measures. -/
theorem intervalOccupationMeasure_finite (K : MovingFiberKernel (PDE.oneDimensionalAxisBox a c)
  stationary) (ρ : Measure (PDE.oneDimensionalAxisBox a c))
    [IsFiniteMeasure ρ] : IsFiniteMeasure (intervalOccupationMeasure σ T K ρ) := by
  have := intervalElapsedVolume_finite T hT
  unfold intervalOccupationMeasure
  infer_instance

include hT in
/-- Positive elapsed time puts the entire occupation measure in the open finite slab. -/
theorem intervalOccupationMeasure_compl_slab (K : MovingFiberKernel (PDE.oneDimensionalAxisBox a
  c) stationary) (ρ : Measure (PDE.oneDimensionalAxisBox a c)) :
    intervalOccupationMeasure σ T K ρ (Ioo (0 : ℝ) T ×ˢ univ)ᶜ = 0 := by
  rw [intervalOccupationMeasure, Measure.map_apply (by fun_prop)
    ((measurableSet_Ioo.prod MeasurableSet.univ).compl)]
  have he : (fun q : ((PDE.oneDimensionalAxisBox a c) × ElapsedTime (ENNReal.ofReal T)) × PDE.Vec
    1 =>
      (q.1.2.1, q.2)) ⁻¹'
      (Ioo (0 : ℝ) T ×ˢ univ)ᶜ = ∅ := by
    ext q
    simp only [mem_preimage, mem_compl_iff, mem_prod, mem_Ioo, mem_univ, and_true,
      mem_empty_iff_false, iff_false, not_not]
    exact ⟨q.1.2.2.1, ((ENNReal.ofReal_lt_ofReal_iff hT).mp q.1.2.2.2)⟩
  rw [he, measure_empty]

include hT in
/-- Projected occupation integration is the full iterated first-marginal characterization. -/
theorem integral_intervalOccupationMeasure (K : MovingFiberKernel (PDE.oneDimensionalAxisBox a c)
  stationary) (ρ : Measure (PDE.oneDimensionalAxisBox a c))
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
  let ψ : ((PDE.oneDimensionalAxisBox a c) × ElapsedTime (ENNReal.ofReal T)) × PDE.Vec 1 → ℝ :=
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
theorem intervalOccupationMeasure_apply
    K
    (ρ : Measure (PDE.oneDimensionalAxisBox a c)) [IsFiniteMeasure ρ]
    A (hA : MeasurableSet A) :
    intervalOccupationMeasure σ T K ρ A =
      ∫⁻ v, ∫⁻ t : ElapsedTime (ENNReal.ofReal T),
        intervalOccupationKernel σ T K (v, t) {w | (t.1, w) ∈ A}
          ∂elapsedVolume (ENNReal.ofReal T) ∂ρ := by
  rw [intervalOccupationMeasure, Measure.map_apply (by fun_prop) hA,
    Measure.compProd_apply (hA.preimage (by fun_prop))]
  exact lintegral_prod _
    (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left
      (κ := intervalOccupationKernel σ T K) (hA.preimage (by fun_prop))).aemeasurable

include hT in
/-- The occupation measure is concentrated in the open time-interval product. -/
theorem intervalOccupationMeasure_compl_region
    (hJ : MeasurableSet (PDE.oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (PDE.oneDimensionalAxisBox a c) stationary)
    (ρ : Measure (PDE.oneDimensionalAxisBox a c)) [IsFiniteMeasure ρ] :
    intervalOccupationMeasure σ T K ρ
      (Ioo (0 : ℝ) T ×ˢ PDE.oneDimensionalAxisBox a c)ᶜ = 0 := by
  rw [intervalOccupationMeasure_apply σ T K ρ _ (measurableSet_Ioo.prod hJ).compl]
  apply lintegral_eq_zero_of_ae_eq_zero
  refine Filter.Eventually.of_forall fun v => ?_
  apply lintegral_eq_zero_of_ae_eq_zero
  refine Filter.Eventually.of_forall fun t => ?_
  have ht : t.1 < T := (ENNReal.ofReal_lt_ofReal_iff hT).mp t.2.2
  have he : {w : PDE.Vec 1 | (t.1, w) ∈
      (Ioo (0 : ℝ) T ×ˢ PDE.oneDimensionalAxisBox a c)ᶜ} =
        (PDE.oneDimensionalAxisBox a c)ᶜ := by
    ext w
    simp only [mem_ofPred_eq, mem_compl_iff, mem_prod, mem_Ioo,
      t.2.1, ht, true_and]
  dsimp only
  rw [he]
  let q : EvolutionQuery (PDE.oneDimensionalAxisBox a c) stationary := movingQuery σ (σ + t.1)
    (le_add_of_nonneg_right t.2.1.le) v.1 0
    (by simpa only [movingDomain_stationary] using v.2)
  change K.firstMarginal q _ = 0
  have hpre : MeasurableSet {p : EvolutionAmbientState 1 |
      p.1 ∈ (PDE.oneDimensionalAxisBox a c)ᶜ} := hJ.compl.preimage measurable_fst
  rw [K.firstMarginal_apply q _ hJ.compl, ← K.terminal_support q,
    Measure.restrict_apply hpre]
  have he' : {p : EvolutionAmbientState 1 | p.1 ∈
      (PDE.oneDimensionalAxisBox a c)ᶜ} ∩
      evolutionStateSet (PDE.oneDimensionalAxisBox a c) stationary q.1.2.1 = ∅ := by
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq, mem_compl_iff, evolutionStateSet,
      movingDomain_stationary, mem_prod, mem_univ, and_true,
      not_and_self, mem_empty_iff_false]
  rw [he', measure_empty]

end HypoellipticAleksandrov.KineticAleksandrov.Interval

namespace HypoellipticAleksandrov.KineticAleksandrov.Interval

open Set MeasureTheory HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open HypoellipticAleksandrov.KineticAleksandrov.Decay
open HypoellipticAleksandrov.KineticAleksandrov.Occupation

/-! # Scalar comparison with the whole-space evolution

The scalar equation is independent of the kinetic drift. This comparison preserves
its coefficient field and does not identify two different kinetic drift fields.
-/

/-- Nonnegative smooth interior tests have smaller interval transition integral. -/
theorem interval_scalar_test_le_whole {a c lam Lam σ τ : ℝ}
    (hac : a < c) (hστ : σ < τ) B
    (hB : IsSectionTwoCoefficient lam Lam B)
    hJ
    K
    (hp : HasParabolicMarginalBundle (PDE.oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) K)
    Kw
    (hpw : HasParabolicMarginalBundle (wholeSpace 1) (fun _ => 0) MeasurableSet.univ
      (zIndependentCoefficient B) Kw)
    (φ : PDE.Vec 1 → ℝ) (hφs : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφJ : tsupport φ ⊆ PDE.oneDimensionalAxisBox a c)
    (hφ0 : ∀ v, 0 ≤ φ v) v
    hv :
    (∫ w, φ w ∂P K hJ (scalarQuery σ τ hστ.le v hv)) ≤
      ∫ w, φ w ∂Kw.firstMarginal (wholeSpaceQuery σ τ hστ.le v 0) := by
  obtain ⟨M, hM⟩ := hφs.continuous.bounded_above_of_compact_support hφc
  let F : BoundedBorel (PDE.Vec 1) :=
    ⟨φ, hφs.continuous.measurable, ⟨max M 0, le_max_right _ _, fun w =>
      (show |φ w| ≤ M from by exact hM w).trans
        (le_max_left _ _)⟩⟩
  obtain ⟨Q, _, _, _, _, _, hrepr, _, _, _, hsolve⟩ := hp (fun _ _ _ _ => rfl)
  obtain ⟨Qw, hfirstw, _, hposw, _, _, hreprw, _, _, _, hsolvew⟩ :=
    hpw (fun _ _ _ _ => rfl)
  obtain ⟨V, hV, heval, _⟩ := hsolve τ F
    ⟨hφs, hφc, by simpa using hφJ⟩
  obtain ⟨U, hU, hevalw, _⟩ := hsolvew τ F
    ⟨hφs, hφc, fun _ _ => by simp only [movingDomain_wholeSpace, mem_univ]⟩
  have hUn : ∀ p, p.1 ≤ τ → 0 ≤ U p := by
    intro p ht
    rw [hevalw p.1 ht ⟨p.2, by simp only [movingDomain_wholeSpace, mem_univ]⟩]
    exact hposw p.1 τ ht (terminalPositionDatum F) (hφ0 ·.1) _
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
      simpa using hv))
  rw [heval σ hστ.le ⟨v, hv⟩, hrepr] at hcmp
  rw [hevalw σ hστ.le ⟨v, by simp only [movingDomain_wholeSpace, mem_univ]⟩, hreprw] at hcmp
  have hiw := integral_map (μ := parabolicMarginalKernel Kw MeasurableSet.univ σ τ
      hστ.le ⟨v, by simp only [movingDomain_wholeSpace, mem_univ]⟩)
    measurable_subtype_coe.aemeasurable hφs.continuous.measurable.aestronglyMeasurable
  change (∫ w, φ w ∂Measure.map Subtype.val
    (parabolicMarginalKernel K hJ σ τ hστ.le ⟨v, hv⟩)) ≤ _
  rw [integral_map (μ := parabolicMarginalKernel K hJ σ τ hστ.le ⟨v, hv⟩)
    measurable_subtype_coe.aemeasurable hφs.continuous.measurable.aestronglyMeasurable]
  have hmap := Kw.map_fiberFirstMarginal_eq_firstMarginal MeasurableSet.univ σ τ
    hστ.le (evolutionStateOfPosition (wholeSpace 1) (fun _ => 0) σ
      ⟨v, by simp only [movingDomain_wholeSpace, mem_univ]⟩ 0)
  rw [← hfirstw σ τ hστ.le
    ⟨v, by simp only [movingDomain_wholeSpace, mem_univ]⟩ 0] at hmap
  change (∫ w, φ w.1 ∂parabolicMarginalKernel K hJ σ τ hστ.le ⟨v, hv⟩) ≤
    ∫ w, φ w ∂Kw.firstMarginal
      (evolutionQueryOfState (wholeSpace 1) (fun _ => 0) σ τ hστ.le
        (evolutionStateOfPosition (wholeSpace 1) (fun _ => 0) σ
          ⟨v, by simp only [movingDomain_wholeSpace, mem_univ]⟩ 0))
  rw [← hmap, hiw]
  exact hcmp

/-! # Domination of the killed scalar transition measure

Smooth terminal comparison and interior support imply domination as measures.
-/

open Filter
open scoped ENNReal

/-! # A dominated positive measure has a dominated real density

This measure-theoretic lemma transfers all occupation exponents at once from a
whole-space density to the killed interval occupation measure.
-/

/-- A finite measure dominated by a real density has a smaller real density. -/
theorem exists_real_density_of_le_withDensity {X} [MeasurableSpace X]
    (m ν : Measure X) [SigmaFinite m] [IsFiniteMeasure ν]
    f (_hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hle : ν ≤ m.withDensity (fun x => ENNReal.ofReal (f x))) :
    ∃ g, Measurable g ∧ (∀ x, 0 ≤ g x) ∧ Integrable g m ∧
      (∀ᵐ x ∂m, g x ≤ f x) ∧
      (∀ φ : X → ℝ, (∫ x, φ x * g x ∂m) = ∫ x, φ x ∂ν) := by
  have hac := hle.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  have hrle : ∀ᵐ x ∂m, ν.rnDeriv m x ≤ ENNReal.ofReal (f x) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀
      (Measure.measurable_rnDeriv ν m).aemeasurable
    intro E hE _
    have h := Measure.le_iff.1 hle E hE
    rw [← Measure.withDensity_rnDeriv_eq ν m hac, withDensity_apply _ hE,
      withDensity_apply _ hE] at h
    exact h
  refine ⟨fun x => (ν.rnDeriv m x).toReal, (Measure.measurable_rnDeriv ν m).ennreal_toReal,
    fun _ => ENNReal.toReal_nonneg, ?_, ?_, ?_⟩
  · simpa using
      Measure.integrableOn_toReal_rnDeriv (ν := m) (measure_ne_top ν univ)
  · filter_upwards [hrle] with x hx
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq
      (ENNReal.toReal_ofReal (hf0 x))
  · intro φ
    simpa [mul_comm] using integral_toReal_rnDeriv_mul hac (f := φ)

open HypoellipticAleksandrov.KineticAleksandrov.Green

/-! # Transfer of whole-space occupation density to the interval

Positive kernel domination is integrated over the actual interval initial measure
and elapsed Lebesgue measure. No occupation estimate is assumed for the interval.
-/

/-! # The bounded-interval occupation theorem

The scalar maximum principle dominates killed interval transitions by the
whole-space scalar evolution. Its proved occupation density supplies all exponents;
Radon–Nikodym domination retains a common density and the same structural constants.
-/

/-- Interval occupation has a common density with constants independent of interval length. -/
theorem interval_occupation
    lam Lam (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ C : ℝ → ℝ, (∀ γ, 1 ≤ γ → γ ≤ 2 → 0 ≤ C γ) ∧
    ∀ m Lb, 0 < m → m ≤ Lb →
    ∀ a c (_hac : a < c) B b,
    SourceSetting lam Lam m Lb (PDE.oneDimensionalAxisBox a c) B b →
    ∀ hJ
      S
      K,
    RealizesTerminalEvolution (PDE.oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) b S K →
    ∀ σ T, 0 < T →
    ∀ (ρ : Measure (PDE.oneDimensionalAxisBox a c)) [IsFiniteMeasure ρ],
    ∃ g : TimeVelocity 1 → ℝ, Measurable g ∧ (∀ p, 0 ≤ g p) ∧
      (∀ φ : BoundedBorel (TimeVelocity 1),
        (∫ p, φ p * g p ∂volume.restrict (Ioo 0 T ×ˢ PDE.oneDimensionalAxisBox a c)) =
        ∫ v, ∫ t : ElapsedTime (ENNReal.ofReal T), ∫ w, φ (t.1, w)
          ∂P K hJ (scalarQuery σ (σ + t.1) (le_add_of_nonneg_right t.2.1.le) v.1
            (by simpa only [movingDomain_stationary] using v.2))
          ∂elapsedVolume (ENNReal.ofReal T) ∂ρ) ∧
      ∀ γ, 1 ≤ γ → γ ≤ 2 →
        MemLp g (ENNReal.ofReal γ)
          (volume.restrict (Ioo 0 T ×ˢ PDE.oneDimensionalAxisBox a c)) ∧
        eLpNorm g (ENNReal.ofReal γ)
          (volume.restrict (Ioo 0 T ×ˢ PDE.oneDimensionalAxisBox a c)) ≤
          ENNReal.ofReal (C γ) * ρ univ * ENNReal.ofReal (T ^ (3 / (2 * γ) - 1 / 2)) := by
  obtain ⟨C, hC, hocc⟩ := occupation (d := 1) (by norm_num)
    lam Lam hlam hlamLam
  refine ⟨C, fun γ hγ1 hγ2 => hC γ hγ1 (by norm_num; exact hγ2), ?_⟩
  intro m Lb _hm _hmLb a c hac B b hs hJ S K hr σ T hT ρ _
  have hp := (interval_evolution_clauses hac B b hs hJ S K hr).2.1
  obtain ⟨Sw, Kw, hrw, _, hpw, _⟩ :=
    exists_unitBlock_evolution exists_terminalEvolution_of_classical
      (by norm_num) lam Lam 1 1 univ B (identityDrift 1)
        ⟨hs.1, identityDrift_smooth 1, zero_lt_one, le_rfl, identityDrift_bounds 1,
          Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
      (wholeSpace 1) (fun _ => 0) (wholeSpace_admissible 1) (zeroCurve_piecewiseC1 1)
  obtain ⟨gw, hgw, hgwLp⟩ := hocc B hs.1 Sw Kw hrw hpw (ρ.map Subtype.val) σ T hT
  have hdom :
    intervalOccupationMeasure σ T K ρ ≤
    (volume.restrict (Ioo 0 T ×ˢ univ)).withDensity
      (fun p => ENNReal.ofReal (gw p)) := by
    let R : Set (TimeVelocity 1) := Ioo 0 T ×ˢ univ
    have hR : MeasurableSet R := measurableSet_Ioo.prod MeasurableSet.univ
    have hsub : ∀ A : Set (TimeVelocity 1), MeasurableSet A → A ⊆ R →
        intervalOccupationMeasure σ T K ρ A ≤
          ∫⁻ p in A, ENNReal.ofReal (gw p) := by
      intro A hA hAR
      have hm : Measurable (∫⁻ t in Ioo 0 T, occupationKernel Kw σ t · {w | (t, w) ∈ A}) :=
        ((measurable_occupationKernel_section Kw σ hA).comp measurable_swap).lintegral_prod_right'
      rw [occupation_set_identity Kw σ T hT (ρ.map Subtype.val) gw ((isOccupationDensity_iff_slabOccupationDensity Kw σ T (ρ.map Subtype.val) gw).mp hgw)
        (memLp_one_iff_integrable.1 (by simpa using (hgwLp 1 le_rfl (by norm_num)).1)) hA hAR,
        lintegral_map hm measurable_subtype_coe]
      rw [intervalOccupationMeasure_apply σ T K ρ A hA]
      apply lintegral_mono
      intro v
      dsimp only
      rw [← lintegral_elapsed_finite T hT]
      apply lintegral_mono
      intro t
      have hst : σ < σ + t.1 := lt_add_of_pos_right _ t.2.1
      have hv : v.1 ∈ movingDomain (PDE.oneDimensionalAxisBox a c) stationary σ := by simp
      change K.firstMarginal (movingQuery σ (σ + t.1) hst.le v.1 0 hv) _ ≤ _
      rw [interval_firstMarginal_eq_parabolic hJ K B hp σ (σ + t.1) hst.le v.1 0 hv]
      dsimp only
      rw [occupationKernel_of_nonneg Kw σ t.1 t.2.1.le]
      exact Measure.le_iff'.1 (by
          let τ := σ + ↑t
          let ν := P K hJ (scalarQuery σ τ hst.le v.1 hv)
          have : IsFiniteMeasure ν := by infer_instance
          have : IsFiniteMeasure (Kw.firstMarginal (wholeSpaceQuery σ τ hst.le v.1 0)) := by
            refine ⟨?_⟩
            simp

          have hcompl : ν (PDE.oneDimensionalAxisBox a c)ᶜ = 0 := by
            change (Measure.map Subtype.val
              (parabolicMarginalKernel K hJ σ τ hst.le ⟨v.1, hv⟩)) _ = 0
            rw [Measure.map_apply measurable_subtype_coe hJ.compl]
            have he : (Subtype.val : EvolutionPosition (PDE.oneDimensionalAxisBox a c)
                stationary τ → PDE.Vec 1) ⁻¹' (PDE.oneDimensionalAxisBox a c)ᶜ = ∅ := by
              ext w
              simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
              simpa using w.2
            rw [he, measure_empty]
          exact HypoellipticAleksandrov.KineticAleksandrov.measure_le_of_smooth_integral_le
            (isOpen_of_isAdmissibleEvolutionDomain (interval_admissible hac))
              (Measure.restrict_eq_self_of_ae_mem hcompl)
            (fun φ hφs hφc hφJ hφ0 => interval_scalar_test_le_whole hac hst B hs.1
              hJ K hp Kw hpw φ hφs hφc hφJ hφ0 v.1 hv)) _
    apply Measure.le_iff.2
    intro A hA
    rw [← Measure.restrict_eq_self_of_ae_mem (intervalOccupationMeasure_compl_slab σ T hT K ρ), Measure.restrict_apply hA, withDensity_apply _ hA]
    calc
      _ ≤ ∫⁻ p in A ∩ R, ENNReal.ofReal (gw p) :=
        hsub _ (hA.inter hR) inter_subset_right
      _ = _ := by rw [Measure.restrict_restrict hA]
  let U := Ioo 0 T ×ˢ PDE.oneDimensionalAxisBox a c
  have hU : MeasurableSet U := measurableSet_Ioo.prod hJ
  have hνU :=
    Measure.restrict_eq_self_of_ae_mem (by
      rw [ae_iff]; exact intervalOccupationMeasure_compl_region σ T hT hJ K ρ)
  have hdomU : intervalOccupationMeasure σ T K ρ ≤
      (volume.restrict U).withDensity (fun p => ENNReal.ofReal (gw p)) := by
    have h := Measure.restrict_mono_measure hdom U
    rw [hνU, restrict_withDensity hU, Measure.restrict_restrict_of_subset
      (show U ⊆ Ioo 0 T ×ˢ univ from prod_mono Subset.rfl (subset_univ _))] at h
    exact h
  have := intervalOccupationMeasure_finite σ T hT K ρ
  obtain ⟨g, hgm, hg0, _hgi, hgle, hpair⟩ := exists_real_density_of_le_withDensity
    (volume.restrict U) (intervalOccupationMeasure σ T K ρ) gw hgw.1 hgw.2.1 hdomU
  refine ⟨g, hgm, hg0, ?_, ?_⟩
  · intro φ
    rw [hpair]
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
    have hmeasure : volume.restrict U ≤ volume.restrict (Ioo 0 T ×ˢ univ) :=
      Measure.restrict_mono_set _ (prod_mono Subset.rfl (subset_univ _))
    have hnorm : ∀ᵐ p ∂volume.restrict U, ‖g p‖ ≤ ‖gw p‖ := by
      filter_upwards [hgle] with p hp
      simpa [Real.norm_of_nonneg (hg0 p), Real.norm_of_nonneg (hgw.2.1 p)] using hp
    refine ⟨((hw.1.mono_measure hmeasure).mono hgm.aestronglyMeasurable hnorm), ?_⟩
    have hbound := by
      apply (ENNReal.toReal_le_toReal hw.1.eLpNorm_ne_top ENNReal.ofReal_ne_top).mp
      have hpos : 0 ≤ C γ * (ρ univ).toReal * T ^ (3 / (2 * γ) - 1 / 2) :=
        mul_nonneg (mul_nonneg (hC γ hγ1 (by norm_num; exact hγ2))
          ENNReal.toReal_nonneg) (Real.rpow_nonneg hT.le _)
      rw [ENNReal.toReal_ofReal hpos]
      simpa [occupationLpNorm, occupationBeta, Nat.cast_one,
        (Measure.map_apply measurable_subtype_coe MeasurableSet.univ |>.trans rfl), show (1 : ℝ) + 2 = 3 from by norm_num] using hw.2
    apply ((eLpNorm_mono_ae hgm.aestronglyMeasurable hnorm).trans
      (eLpNorm_mono_measure gw hmeasure)).trans
    convert hbound using 1
    rw [ENNReal.ofReal_mul (mul_nonneg (hC γ hγ1 (by norm_num; exact hγ2))
      ENNReal.toReal_nonneg), ENNReal.ofReal_mul (hC γ hγ1 (by norm_num; exact hγ2)),
      ENNReal.ofReal_toReal (measure_ne_top ρ univ)]

end HypoellipticAleksandrov.KineticAleksandrov.Interval
