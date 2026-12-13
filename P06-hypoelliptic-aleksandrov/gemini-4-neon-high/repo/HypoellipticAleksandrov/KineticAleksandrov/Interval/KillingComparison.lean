module

public import HypoellipticAleksandrov.KineticAleksandrov.Decay.UnitBlockEvolution
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.Assembly
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.FourierKernelsVariation
public import HypoellipticAleksandrov.KineticAleksandrov.Decay.MinorantScaling
public import HypoellipticAleksandrov.KineticAleksandrov.Decay.FrequencyBlocksRadius
public import HypoellipticAleksandrov.KineticAleksandrov.Decay.MaxPrinciple
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ComparisonCompact
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Interval
open PDE
open HypoellipticAleksandrov HypoellipticAleksandrov.KineticAleksandrov.Decay HypoellipticAleksandrov.KineticAleksandrov.SectionTwo MeasureTheory Set

variable {a c : ℝ}

section
open HypoellipticAleksandrov.Parabolic
/-- Every nonempty bounded open interval is an admissible evolution domain. -/
theorem interval_admissible (hac : a < c) :
    IsAdmissibleEvolutionDomain (oneDimensionalAxisBox a c) :=
  Or.inr (Or.inr ⟨rfl, a, c, hac, rfl⟩)

/-- Literal case-I geometry; the transport conditions are in `SourceSetting`. -/
theorem sourceCase_interval (hac : a < c)
    (b : Vec 1 → Vec 1) (m Lb : ℝ) :
    SourceCase (oneDimensionalAxisBox a c) b m Lb :=
  Or.inr ⟨rfl, a, c, hac, rfl⟩

/-- Assemble the source interval setting from exactly its coefficient and transport data. -/
theorem sourceSetting_interval {a c lam Lam m Lb : ℝ} (hac : a < c)
    (B : CoefficientField 1) (b : Vec 1 → Vec 1)
    (hB : IsSectionTwoCoefficient lam Lam B) (hb : IsSmoothDrift b)
    (hm : 0 < m) (hmLb : m ≤ Lb) (htransport : HasTransportBounds m Lb b) :
    SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b :=
  ⟨hB, hb, hm, hmLb, htransport, sourceCase_interval hac b m Lb⟩

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) (lam Lam m Lb a c : ℝ)
include hH hLE

/-- The interval source coefficients supply evolution on every admitted moving domain.
Only Hörmander's theorem and Lieberman's Theorem 5.14 are assumed; no evolution theorem is. -/
theorem exists_interval_setting_evolution (B : CoefficientField 1) (b : Vec 1 → Vec 1)
    (hs : SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b)
    (Ω : Set (Vec 1)) (γ : ℝ → Vec 1)
    (hΩ : IsAdmissibleEvolutionDomain Ω) (hγ : IsContinuousPiecewiseC1 γ) :
    ∃ (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ),
      RealizesTerminalEvolution Ω γ (measurableSet_of_isAdmissibleEvolutionDomain hΩ)
        (zIndependentCoefficient B) b S K ∧
      IsDomainMonotoneEvolution Ω γ (zIndependentCoefficient B) b K ∧
      HasParabolicMarginalBundle Ω γ (measurableSet_of_isAdmissibleEvolutionDomain hΩ)
        (zIndependentCoefficient B) K ∧
      IsTranslationCovariantEvolution Ω γ
        (measurableSet_of_isAdmissibleEvolutionDomain hΩ) K := by
  exact exists_unitBlock_evolution (exists_terminalEvolution_of_classical hLE hH)
    (by norm_num) lam Lam m Lb (oneDimensionalAxisBox a c) B b hs Ω γ hΩ hγ

/-- Stationary interval evolution with all its structural clauses on the same kernel. -/
theorem exists_interval_evolution (hac : a < c)
    (B : CoefficientField 1) (b : Vec 1 → Vec 1)
    (hs : SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b) :
    ∃ (S : TerminalOperatorFamily (oneDimensionalAxisBox a c) stationary)
      (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary),
      RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary
        (measurableSet_of_isAdmissibleEvolutionDomain (interval_admissible hac))
        (zIndependentCoefficient B) b S K ∧
      IsDomainMonotoneEvolution (oneDimensionalAxisBox a c) stationary
        (zIndependentCoefficient B) b K ∧
      HasParabolicMarginalBundle (oneDimensionalAxisBox a c) stationary
        (measurableSet_of_isAdmissibleEvolutionDomain (interval_admissible hac))
        (zIndependentCoefficient B) K ∧
      IsTranslationCovariantEvolution (oneDimensionalAxisBox a c) stationary
        (measurableSet_of_isAdmissibleEvolutionDomain (interval_admissible hac)) K := by
  exact exists_interval_setting_evolution hH hLE lam Lam m Lb a c B b hs
    (oneDimensionalAxisBox a c) stationary (interval_admissible hac)
    (zeroCurve_piecewiseC1 1)
end

end

/-- The clauses hold for every kernel realizing the same interval problem. -/
theorem interval_evolution_clauses
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam m Lb a c : ℝ} (hac : a < c)
    (B : CoefficientField 1) (b : Vec 1 → Vec 1)
    (hs : SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b)
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (S : TerminalOperatorFamily (oneDimensionalAxisBox a c) stationary)
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (hr : RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) b S K) :
    IsDomainMonotoneEvolution (oneDimensionalAxisBox a c) stationary
      (zIndependentCoefficient B) b K ∧
    HasParabolicMarginalBundle (oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) K ∧
    IsTranslationCovariantEvolution (oneDimensionalAxisBox a c) stationary hJ K := by
  obtain ⟨S₀, K₀, hr₀, hm, hp, hc⟩ :=
    exists_interval_evolution hH hLE lam Lam m Lb a c hac B b hs
  have hK := (terminalEvolution_unique (oneDimensionalAxisBox a c) stationary
    (interval_admissible hac) (zIndependentCoefficient B) b S S₀ K K₀ hr hr₀).2
  subst K₀
  exact ⟨hm, hp, hc⟩

section
variable {a c : ℝ}

/-- The displacement Fourier measure, with initial position zero and velocity in `J`. -/
def intervalFourierKernel
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ : Vec 1)
    (v : oneDimensionalAxisBox a c) : ComplexMeasure (Vec 1) :=
  fourierProjection K (movingQuery σ τ hστ v.1 0
    (by simpa only [movingDomain_stationary] using v.2)) ξ

/-- Characterization by the same ambient master measure and Fourier phase. -/
theorem intervalFourierKernel_spec
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ : Vec 1)
    (v : oneDimensionalAxisBox a c) :
    IsFourierProjection K (movingQuery σ τ hστ v.1 0
      (by simpa only [movingDomain_stationary] using v.2)) ξ
      (intervalFourierKernel K σ τ hστ ξ v) :=
  fourierProjection_spec K _ ξ

/-- The interval kernel is Borel in its starting velocity. -/
theorem measurable_intervalFourierKernel_apply
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ : Vec 1)
    (E : Set (Vec 1)) (hE : MeasurableSet E) :
    Measurable (fun v => intervalFourierKernel K σ τ hστ ξ v E) := by
  exact (measurable_fourierProjection_apply K ξ E hE).comp
    ((measurable_const.prodMk (measurable_const.prodMk
      (measurable_subtype_coe.prodMk measurable_const))).subtype_mk)

/-- Extend the killed interval Fourier kernel by the zero measure outside the interval. -/
def intervalFourierKernelZero
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ : Vec 1) :
    Vec 1 → ComplexMeasure (Vec 1) :=
  Function.extend Subtype.val (intervalFourierKernel K σ τ hστ ξ) (fun _ => 0)

/-- The zero extension agrees with the actual kernel at every interval velocity. -/
theorem intervalFourierKernelZero_coe
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ : Vec 1)
    (v : oneDimensionalAxisBox a c) :
    intervalFourierKernelZero K σ τ hστ ξ v.1 =
      intervalFourierKernel K σ τ hστ ξ v :=
  Subtype.val_injective.extend_apply _ _ v

/-- Outside the interval the extension is the zero measure. -/
theorem intervalFourierKernelZero_of_notMem
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ v : Vec 1)
    (hv : v ∉ oneDimensionalAxisBox a c) :
    intervalFourierKernelZero K σ τ hστ ξ v = 0 := by
  exact Function.extend_apply' _ _ v (by
    rintro ⟨w, rfl⟩
    exact hv w.2)

/-- The killed Fourier kernel is a contraction. -/
theorem intervalFourierKernel_totalVariation_le_one
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ : Vec 1)
    (v : oneDimensionalAxisBox a c) :
    totalVariationNorm (intervalFourierKernel K σ τ hστ ξ v) ≤ 1 :=
  fourierProjection_totalVariation_le_one K _ ξ _
    (intervalFourierKernel_spec K σ τ hστ ξ v)

/-- At zero frequency the kernel is exactly its positive velocity marginal. -/
theorem intervalFourierKernel_zero
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (σ τ : ℝ) (hστ : σ ≤ τ) (v : oneDimensionalAxisBox a c) :
    intervalFourierKernel K σ τ hστ 0 v =
      (K.firstMarginal (movingQuery σ τ hστ v.1 0
        (by simpa only [movingDomain_stationary] using v.2))).withDensityᵥ
          (fun _ => (1 : ℂ)) :=
  fourierProjection_zero_measure K _ _ (intervalFourierKernel_spec K σ τ hστ 0 v)

/-- Covariance removes the initial position on the interval, without changing its geometry. -/
theorem intervalFourierKernel_eq_startingPosition
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (hc : IsTranslationCovariantEvolution (oneDimensionalAxisBox a c) stationary hJ K)
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ : Vec 1)
    (v : oneDimensionalAxisBox a c) (z : Vec 1) :
    fourierProjection K (movingQuery σ τ hστ v.1 z
      (by simpa only [movingDomain_stationary] using v.2)) ξ =
      intervalFourierKernel K σ τ hστ ξ v := by
  let p : EvolutionState (oneDimensionalAxisBox a c) stationary σ :=
    ⟨(v.1, 0), by exact ⟨by simpa only [movingDomain_stationary] using v.2, mem_univ _⟩⟩
  have hq : evolutionQueryOfState (oneDimensionalAxisBox a c) stationary σ τ hστ
      (evolutionStateShift (oneDimensionalAxisBox a c) stationary σ z p) =
      movingQuery σ τ hστ v.1 z
        (by simpa only [movingDomain_stationary] using v.2) := by
    apply Subtype.ext
    simp only [evolutionQueryOfState, evolutionStateShift, evolutionAmbientStateShift,
      movingQuery, p, zero_add]
  have ht := fourierProjection_translation hJ K hc σ τ hστ p z ξ
  rw [hq] at ht
  exact ht
end

section
variable {a c : ℝ}

/-- Evaluations of the killed zero extension are measurable on ambient velocity space. -/
theorem measurable_intervalFourierKernelZero_apply
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ : Vec 1)
    (E : Set (Vec 1)) (hE : MeasurableSet E) :
    Measurable (fun v => intervalFourierKernelZero K σ τ hστ ξ v E) := by
  have hm := (MeasurableEmbedding.subtype_coe hJ).measurable_extend
    (measurable_intervalFourierKernel_apply K σ τ hστ ξ E hE)
    (measurable_const (a := (0 : ℂ)))
  convert hm using 1
  funext v
  by_cases hv : v ∈ oneDimensionalAxisBox a c
  · have he := Subtype.val_injective.extend_apply
      (fun w => intervalFourierKernel K σ τ hστ ξ w E) (fun _ => (0 : ℂ)) ⟨v, hv⟩
    exact (congrArg (fun ν : ComplexMeasure (Vec 1) => ν E)
      (intervalFourierKernelZero_coe K σ τ hστ ξ ⟨v, hv⟩)).trans he.symm
  · rw [intervalFourierKernelZero_of_notMem K σ τ hστ ξ v hv]
    exact (Function.extend_apply'
      (f := (Subtype.val : oneDimensionalAxisBox a c → Vec 1))
      (fun w => intervalFourierKernel K σ τ hστ ξ w E) (fun _ => (0 : ℂ)) v
      (by rintro ⟨w, rfl⟩; exact hv w.2)).symm

/-- Every interval Fourier kernel evaluation has norm at most one. -/
theorem intervalFourierKernel_apply_norm_le_one
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ : Vec 1)
    (v : oneDimensionalAxisBox a c) (E : Set (Vec 1)) :
    ‖intervalFourierKernel K σ τ hστ ξ v E‖ ≤ 1 := by
  have he :=
    (measure_mono (subset_univ E)).trans
      (intervalFourierKernel_totalVariation_le_one K σ τ hστ ξ v)
  have hn := VectorMeasure.norm_measure_le_variation
    (μ := intervalFourierKernel K σ τ hστ ξ v) (ne_of_lt (he.trans_lt ENNReal.one_lt_top))
  exact hn.trans (by simpa only [Measure.real, ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top he)

/-- The zero extension retains the uniform evaluation bound. -/
theorem intervalFourierKernelZero_apply_norm_le_one
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ v : Vec 1) (E : Set (Vec 1)) :
    ‖intervalFourierKernelZero K σ τ hστ ξ v E‖ ≤ 1 := by
  by_cases hv : v ∈ oneDimensionalAxisBox a c
  · exact (intervalFourierKernelZero_coe K σ τ hστ ξ ⟨v, hv⟩ ▸
      intervalFourierKernel_apply_norm_le_one K σ τ hστ ξ ⟨v, hv⟩ E)
  · rw [intervalFourierKernelZero_of_notMem K σ τ hστ ξ v hv]
    simp

/-- Chapman--Kolmogorov on an interval, integrating the killed zero extension. -/
theorem intervalFourierKernel_composition
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (hcomp : K.HasComposition hJ)
    (hcov : IsTranslationCovariantEvolution (oneDimensionalAxisBox a c) stationary hJ K)
    (σ r τ : ℝ) (hσr : σ ≤ r) (hrτ : r ≤ τ) (ξ : Vec 1)
    (v : oneDimensionalAxisBox a c) (E : Set (Vec 1)) (hE : MeasurableSet E) :
    intervalFourierKernel K σ τ (hσr.trans hrτ) ξ v E =
      ∫ᵛ v', intervalFourierKernelZero K r τ hrτ ξ v' E
        ∂[ContinuousLinearMap.mul ℝ ℂ; intervalFourierKernel K σ r hσr ξ v] := by
  let p : EvolutionState (oneDimensionalAxisBox a c) stationary σ :=
    ⟨(v.1, 0), ⟨by simpa only [movingDomain_stationary] using v.2, mem_univ _⟩⟩
  let f := fun v' => intervalFourierKernelZero K r τ hrτ ξ v' E
  let g := (E ×ˢ univ).indicator (fourierPhase ξ (0 : Vec 1))
  have hf := measurable_intervalFourierKernelZero_apply K hJ r τ hrτ ξ E hE
  have hg := (continuous_fourierPhase ξ 0).measurable.indicator
    (hE.prod MeasurableSet.univ)
  have hgb : ∃ C : ℝ, ∀ w, ‖g w‖ ≤ C := by
    refine ⟨1, fun w => ?_⟩
    by_cases hw : w ∈ E ×ˢ univ
    · simpa only [g, indicator_of_mem hw] using (norm_fourierPhase ξ 0 w).le
    · simp only [g, indicator_of_notMem hw, norm_zero, zero_le_one]
  have hfb : ∃ C : ℝ, ∀ v', ‖f v'‖ ≤ C :=
    ⟨1, fun v' => intervalFourierKernelZero_apply_norm_le_one K r τ hrτ ξ v' E⟩
  rw [fourierProjection_integral_complex K _ ξ _
    (intervalFourierKernel_spec K σ r hσr ξ v) f hf hfb]
  change _ = ∫ w, f w.1 * fourierPhase ξ 0 w
    ∂K.master (evolutionQueryOfState (oneDimensionalAxisBox a c)
      stationary σ r hσr p)
  rw [intervalFourierKernel_spec K σ τ (hσr.trans hrτ) ξ v E hE,
    ← integral_indicator (hE.prod MeasurableSet.univ)]
  change (∫ w, g w ∂K.master
    (evolutionQueryOfState (oneDimensionalAxisBox a c)
      stationary σ τ (hσr.trans hrτ) p)) = _
  rw [master_integral_composition K hJ hcomp σ r τ hσr hrτ p g hg hgb,
    master_integral_eq_fiber K hJ σ r hσr p
      (fun w => f w.1 * fourierPhase ξ 0 w)
      ((hf.comp measurable_fst).mul (continuous_fourierPhase ξ 0).measurable)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro w
  let wv : oneDimensionalAxisBox a c :=
    ⟨w.1.1, by simpa only [movingDomain_stationary] using w.2.1⟩
  have he := intervalFourierKernelZero_coe K r τ hrτ ξ wv
  change (∫ w', g w' ∂K.master
    (movingQuery r τ hrτ wv.1 w.1.2
      (by simpa only [movingDomain_stationary] using wv.2))) =
    intervalFourierKernelZero K r τ hrτ ξ wv.1 E * fourierPhase ξ 0 w.1
  rw [he, ← intervalFourierKernel_eq_startingPosition K hJ hcov r τ hrτ ξ wv w.1.2,
    fourierProjection_spec K _ ξ E hE,
    ← integral_indicator (hE.prod MeasurableSet.univ), ← integral_mul_const]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro w'
  by_cases hw' : w'.1 ∈ E
  · simp only [g, indicator_of_mem (show w' ∈ E ×ˢ univ from ⟨hw', mem_univ _⟩)]
    rw [fourierPhase_factor ξ 0 w.1 w', mul_comm]
    rfl
  · simp only [g, indicator_of_notMem
      (show w' ∉ E ×ˢ univ from fun hw => hw' hw.1), zero_mul]
end

/-- The ambient velocity marginal is exactly the derived scalar parabolic measure. -/
theorem interval_firstMarginal_eq_parabolic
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

section
open scoped ENNReal ProbabilityTheory
/-- Temporal Fourier composition contracts total variation by the largest terminal norm. -/
theorem intervalFourierKernel_totalVariation_composition
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (hcomp : K.HasComposition hJ)
    (hcov : IsTranslationCovariantEvolution (oneDimensionalAxisBox a c) stationary hJ K)
    (σ r τ : ℝ) (hσr : σ ≤ r) (hrτ : r ≤ τ) (ξ : Vec 1) (v : oneDimensionalAxisBox a c) :
    totalVariationNorm (intervalFourierKernel K σ τ (hσr.trans hrτ) ξ v) ≤
      totalVariationNorm (intervalFourierKernel K σ r hσr ξ v) *
        ⨆ v' : oneDimensionalAxisBox a c,
          totalVariationNorm (intervalFourierKernel K r τ hrτ ξ v') := by
  classical
  let ν := intervalFourierKernel K σ r hσr ξ v
  let ν' := intervalFourierKernel K σ τ (hσr.trans hrτ) ξ v
  let C := ⨆ v' : oneDimensionalAxisBox a c,
    totalVariationNorm (intervalFourierKernel K r τ hrτ ξ v')
  have hB : ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal
      (LinearMap.mkContinuous₂_norm_le (LinearMap.mul ℝ ℂ) zero_le_one
        (fun x y => by simpa only [LinearMap.mul_apply', one_mul] using norm_mul_le x y))).trans_eq
      ENNReal.ofReal_one
  by_contra hn
  have hlt := lt_of_not_ge hn
  obtain ⟨P, _, hPd, hPm, hPgt⟩ :=
    VectorMeasure.exists_lt_sum_of_lt_variation ν' MeasurableSet.univ hlt
  have hsum : ∑ E ∈ P, ‖ν' E‖ₑ ≤ totalVariationNorm ν * C := by
    calc
      _ ≤ ∑ E ∈ P, ∫⁻ v', ‖intervalFourierKernelZero K r τ hrτ ξ v' E‖ₑ ∂ν.variation := by
        apply Finset.sum_le_sum
        intro E hEP
        rw [intervalFourierKernel_composition K hJ hcomp hcov σ r τ hσr hrτ ξ v E (hPm E hEP)]
        exact (VectorMeasure.enorm_integral_le_lintegral_enorm).trans
          (by
            simpa only [one_mul] using
              (mul_le_mul' hB (le_refl
                (∫⁻ v', ‖intervalFourierKernelZero K r τ hrτ ξ v' E‖ₑ ∂ν.variation))))
      _ = ∫⁻ v', ∑ E ∈ P, ‖intervalFourierKernelZero K r τ hrτ ξ v' E‖ₑ ∂ν.variation := by
        rw [lintegral_finsetSum P (fun E hEP =>
          (measurable_intervalFourierKernelZero_apply K hJ r τ hrτ ξ E (hPm E hEP)).enorm)]
      _ ≤ ∫⁻ v', C ∂ν.variation := by
        apply lintegral_mono
        intro v'
        change (∑ E ∈ P, ‖intervalFourierKernelZero K r τ hrτ ξ v' E‖ₑ) ≤ C
        by_cases hv' : v' ∈ oneDimensionalAxisBox a c
        · rw [intervalFourierKernelZero_coe K r τ hrτ ξ ⟨v', hv'⟩]
          exact (VectorMeasure.le_variation (intervalFourierKernel K r τ hrτ ξ ⟨v', hv'⟩)
            MeasurableSet.univ (fun E _ => subset_univ E) hPd).trans
            (le_iSup (fun x => totalVariationNorm (intervalFourierKernel K r τ hrτ ξ x))
              ⟨v', hv'⟩)
        · simp only [intervalFourierKernelZero_of_notMem K r τ hrτ ξ v' hv',
            zero_apply, enorm_zero, Finset.sum_const_zero, zero_le]
      _ = totalVariationNorm ν * C := by
        rw [lintegral_const, mul_comm]
  exact (not_lt_of_ge hsum) hPgt
end

section
open scoped ENNReal
/-- Each full block contributes its contraction; the leftover interval contributes at most one. -/
theorem interval_natural_block_iteration {a b : ℝ}
    (K : MovingFiberKernel (oneDimensionalAxisBox a b) stationary)
    (hJ : MeasurableSet (oneDimensionalAxisBox a b))
    (hcomp : K.HasComposition hJ)
    (hcov : IsTranslationCovariantEvolution (oneDimensionalAxisBox a b) stationary hJ K)
    (ξ : Vec 1) {T c : ℝ} (hT : 0 < T) (_hc : 0 ≤ c)
    (hstep : ∀ (s : ℝ) (v : oneDimensionalAxisBox a b),
      totalVariationNorm (intervalFourierKernel K s (s + T) (le_add_of_nonneg_right hT.le) ξ v) ≤
        ENNReal.ofReal c) (k : ℕ) (σ τ : ℝ) (hστ : σ ≤ τ)
    (hk : (k : ℝ) * T ≤ τ - σ) (v : oneDimensionalAxisBox a b) :
    totalVariationNorm (intervalFourierKernel K σ τ hστ ξ v) ≤ ENNReal.ofReal c ^ k := by
  induction k generalizing σ τ v with
  | zero => simpa only [pow_zero] using intervalFourierKernel_totalVariation_le_one K σ τ hστ ξ v
  | succ k ih =>
    let r := σ + T
    have hσr : σ ≤ r := le_add_of_nonneg_right hT.le
    have hrτ : r ≤ τ := by
      have hn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [Nat.cast_succ] at hk
      nlinarith only [hk, hT, hn]
    have hremain : (k : ℝ) * T ≤ τ - r := by
      rw [Nat.cast_succ] at hk
      dsimp [r]
      linarith only [hk]
    have htail :=
      iSup_le fun w => ih r τ hrτ hremain w
    calc
      _ ≤ totalVariationNorm (intervalFourierKernel K σ r hσr ξ v) *
          ⨆ w : oneDimensionalAxisBox a b,
            totalVariationNorm (intervalFourierKernel K r τ hrτ ξ w) :=
        intervalFourierKernel_totalVariation_composition K hJ hcomp hcov σ r τ hσr hrτ ξ v
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal c ^ k := mul_le_mul' (hstep σ v) htail
      _ = ENNReal.ofReal c ^ (k + 1) := by rw [pow_succ, mul_comm]
end

section
open HypoellipticAleksandrov.Parabolic
section
variable {d : ℕ} (B : CoefficientField d)

private theorem lifted_operator
    (b : Vec d → Vec d) (V : TimeVelocity d → ℝ) (p : KineticPoint d) :
    transportedForwardOperator (zIndependentCoefficient B) b
      (fun q => V (q.time, q.position)) p = scalarParabolicOperator B 0 V
        (p.time, p.position) := by
  unfold transportedForwardOperator scalarParabolicOperator kineticTimeDerivative
    diffusedHessian scalarTimeDerivative scalarSpatialHessian kineticVelocityGradient
    scalarSpatialGradient kineticPositionGradient
  simp [classicalGradient, vecDot]

private theorem scalar_difference_operator
    (U V : TimeVelocity d → ℝ) (p : TimeVelocity d)
    (hUt : DifferentiableAt ℝ (fun t => U (t, p.2)) p.1)
    (hVt : DifferentiableAt ℝ (fun t => V (t, p.2)) p.1)
    (hUy : ContDiffAt ℝ 2 (fun y => U (p.1, y)) p.2)
    (hVy : ContDiffAt ℝ 2 (fun y => V (p.1, y)) p.2) :
    scalarParabolicOperator B 0 (fun q => U q - V q) p =
      scalarParabolicOperator B 0 U p - scalarParabolicOperator B 0 V p := by
  have htime := deriv_fun_sub hUt hVt
  have hhess : scalarSpatialHessian (fun q => U q - V q) p =
      scalarSpatialHessian U p - scalarSpatialHessian V p := by
    have hneg := sliceHessian_const_mul (-1) hVy
    have hadd := sliceHessian_add hUy ((contDiffAt_const (c := (-1 : ℝ))).mul hVy)
    have heq : (fun y => U (p.1, y) - V (p.1, y)) =
        (fun y => U (p.1, y) + (-1) * V (p.1, y)) := by
      funext y
      ring
    change sliceHessian (fun y => U (p.1, y) - V (p.1, y)) p.2 = _
    rw [heq, hadd, hneg]
    simp only [neg_one_smul, sub_eq_add_neg]
    rfl
  unfold scalarParabolicOperator scalarTimeDerivative
  rw [htime, hhess]
  simp only [matrixContraction, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib,
    Pi.zero_apply, vecDot, zero_mul, Finset.sum_const_zero, add_zero]
  ring


end

/-- A smooth supersolution dominates the supplied scalar terminal solution on an interval. -/
theorem interval_terminal_comparison {a c lam Lam σ τ : ℝ}
    (hac : a < c) (hστ : σ < τ) (hlam : 0 < lam)
    (B : CoefficientField 1) (hB : IsSectionTwoCoefficient lam Lam B)
    (F : BoundedBorel (Vec 1)) (V U : TimeVelocity 1 → ℝ)
    (hV : ParabolicProbe.IsClassicalScalarTerminalSolution (oneDimensionalAxisBox a c)
      stationary (zIndependentCoefficient B) τ F V)
    (hUc : ContinuousOn U (scalarParabolicClosedCylinder σ τ
      (oneDimensionalAxisBox a c)))
    (hUj : ∀ p ∈ scalarParabolicOpenCylinder σ τ (oneDimensionalAxisBox a c),
      ContDiffAt ℝ 2 U p)
    (hUs : ∀ p ∈ scalarParabolicOpenCylinder σ τ (oneDimensionalAxisBox a c),
      scalarParabolicOperator B 0 U p ≤ 0)
    (hterm : ∀ v ∈ closure (oneDimensionalAxisBox a c), F v ≤ U (τ, v))
    (hlat : ∀ p ∈ scalarParabolicLateralFace σ τ (oneDimensionalAxisBox a c),
      0 ≤ U p) :
    ∀ v ∈ closure (oneDimensionalAxisBox a c), V (σ, v) ≤ U (σ, v) := by
  let J := oneDimensionalAxisBox a c
  let W : KineticPoint 1 → ℝ := fun p => V (p.time, p.position) - U (p.time, p.position)
  let r := ![σ, τ]
  have hr : StrictMono r := (Fin.strictMono_iff_lt_succ).mpr (by
    intro i
    have hi := Fin.eq_zero i
    subst i
    exact hστ)
  have hopen : IsOpen (ParabolicProbe.scalarPastOpenCylinder J stationary τ) := by
    have he : ParabolicProbe.scalarPastOpenCylinder J stationary τ = Iio τ ×ˢ J := by
      ext p
      simp only [ParabolicProbe.scalarPastOpenCylinder, mem_ofPred_eq,
        movingDomain_stationary, mem_prod, mem_Iio]
    rw [he]
    exact isOpen_Iio.prod (isOpen_of_isAdmissibleEvolutionDomain (interval_admissible hac))
  have hVc := hV.2.1
  have hVj : ∀ p ∈ scalarParabolicOpenCylinder σ τ J, ContDiffAt ℝ 2 V p := by
    intro p hp
    have hm : p ∈ ParabolicProbe.scalarPastOpenCylinder J stationary τ :=
      ⟨hp.1.2, by simpa only [movingDomain_stationary] using hp.2⟩
    exact ((hV.2.2.1 p hm).contDiffAt (hopen.mem_nhds hm)).of_le (by norm_num)
  have hmax : ∀ p ∈ maximumClosedTube J stationary σ τ, W p ≤ 0 := by
    apply movingDomain_maximumPrinciple (B := zIndependentCoefficient B)
      (drift := fun _ => 0) (Or.inr ⟨rfl, a, c, hac, rfl⟩) 0 r hr
    · exact continuous_const.continuousOn
    · have hc := hVc.comp (continuous_time.prodMk continuous_position).continuousOn
        (fun (p : KineticPoint 1)
          (hp : p ∈ maximumClosedTube J stationary σ τ) => ⟨hp.1.2, hp.2⟩)
      exact hc.sub (hUc.comp (continuous_time.prodMk continuous_position).continuousOn
        (fun (p : KineticPoint 1)
          (hp : p ∈ maximumClosedTube J stationary σ τ) =>
          ⟨hp.1, by simpa only [movingDomain_stationary] using hp.2⟩))
    · exact Or.inl (fun p _ z => rfl)
    · intro i p hp
      have hi := Fin.eq_zero i
      subst i
      have hm : (p.time, p.position) ∈ scalarParabolicOpenCylinder σ τ J :=
        ⟨hp.1, by simpa only [movingDomain_stationary] using hp.2⟩
      have hv := hVj _ hm
      have hu := hUj _ hm
      exact ⟨(hv.differentiableAt (by norm_num)).comp p.time (by fun_prop) |>.sub
        ((hu.differentiableAt (by norm_num)).comp p.time (by fun_prop)),
        (hv.comp p.position (contDiffAt_const.prodMk contDiffAt_id)).sub
          (hu.comp p.position (contDiffAt_const.prodMk contDiffAt_id)),
        differentiableAt_const (V (p.time, p.position) - U (p.time, p.position))⟩
    · intro i p hp
      exact (posDef_of_loewner_lower hlam (hB.2.2.2.2.1 p.time p.position)).posSemidef
    · intro i p hp
      have hi := Fin.eq_zero i
      subst i
      have hm : (p.time, p.position) ∈ scalarParabolicOpenCylinder σ τ J :=
        ⟨hp.1, by simpa only [movingDomain_stationary] using hp.2⟩
      have hv := hVj _ hm
      have hu := hUj _ hm
      change 0 ≤ transportedForwardOperator (zIndependentCoefficient B) (fun _ => 0)
        (fun q => V (q.time, q.position) - U (q.time, q.position)) p
      rw [lifted_operator B (fun _ => 0) (fun q => V q - U q) p,
        scalar_difference_operator B V U (p.time, p.position)
        ((hv.differentiableAt (by norm_num)).comp p.time (by fun_prop))
        ((hu.differentiableAt (by norm_num)).comp p.time (by fun_prop))
        (hv.comp p.position (contDiffAt_const.prodMk contDiffAt_id))
        (hu.comp p.position (contDiffAt_const.prodMk contDiffAt_id))]
      have hsol := hV.2.2.2.1 (p.time, p.position)
        ⟨hp.1.2, hp.2⟩
      change scalarParabolicOperator B 0 V (p.time, p.position) = 0 at hsol
      rw [hsol, zero_sub]
      exact neg_nonneg.mpr (hUs _ hm)
    · intro p hp hpt
      have hptτ : p.time = τ := hpt
      have ht := hV.2.2.2.2.1 (p.time, p.position)
        ⟨hptτ, by simpa only [movingDomain_stationary] using hp.2⟩
      change V (p.time, p.position) - U (p.time, p.position) ≤ 0
      rw [ht]
      apply sub_nonpos.mpr
      rw [hpt]
      exact hterm _ (by simpa only [movingDomain_stationary] using hp.2)
    · intro p hp hfront
      have ht := hV.2.2.2.2.2 (p.time, p.position) ⟨hp.1.2, hfront⟩
      change V (p.time, p.position) - U (p.time, p.position) ≤ 0
      rw [ht, zero_sub]
      exact neg_nonpos.mpr (hlat _ ⟨hp.1, by
        simpa only [movingDomain_stationary] using hfront⟩)
  intro v hv
  have he := hmax ⟨σ, v, 0⟩ ⟨⟨le_rfl, hστ.le⟩, by
    simpa only [movingDomain_stationary] using hv⟩
  exact sub_nonpos.mp he
end

end HypoellipticAleksandrov.KineticAleksandrov.Interval
