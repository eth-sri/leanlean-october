module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.DifferentiableAtDiffusionField
public import HypoellipticAleksandrov.Occupation.HasLineDerivAtZIndepSpatial
public import HypoellipticAleksandrov.Evolution.IntegralRegularizedAdjointOfJets
public import HypoellipticAleksandrov.Occupation.PotentialEqIntegralIoi
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import HypoellipticAleksandrov.Decay.ComparisonClosureForwardCylinderEq
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Decay.RetentionProfile
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.KineticAffineScalingPointPointInv
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Topology.Compactness.SigmaCompact

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology MatrixOrder ENNReal ProbabilityTheory Pointwise Convolution

namespace KineticAleksandrovChallenge

/-- **The weak equation of the Duhamel potential.**  For every smooth compactly supported test
`ψ` with support in the preimage of `U₀`, `∫ W Lop^* ψ = -∫ g ψ`. -/
theorem parabolicDuhamel_weak_identity {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) {B : CoefficientField d}
    (hΩa : IsAdmissibleEvolutionDomain Ω) (hγ : Continuous γ)
    (hP : HasParabolicMarginalBundle Ω γ
      (measurableSet_of_isAdmissibleEvolutionDomain hΩa) (zIndependentCoefficient B) K)
    (hB : IsSmoothFullKineticCoefficient (zIndependentCoefficient B))
    (hBs : IsSymmetricFullKineticCoefficient (zIndependentCoefficient B))
    {b : Vec d → Vec d} (hb : IsSmoothDrift b)
    (g : TimeVelocity d → ℝ) (hgn : ∀ p, 0 ≤ g p) (hgs : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgc : HasCompactSupport g) (T : ℝ) (hgU : tsupport g ⊆ duhamelFiber Ω γ T)
    {ψ : EvolutionVec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ evolutionToTimeVelocity d ⁻¹' duhamelFiber Ω γ T) :
    (∫ x, parabolicDuhamelPotential K (measurableSet_of_isAdmissibleEvolutionDomain hΩa) T g
        (evolutionToTimeVelocity d x) *
        transportedAdjoint (zIndependentCoefficient B) b ψ x) =
      -∫ x, g (evolutionToTimeVelocity d x) * ψ x := by
  have hΩ := measurableSet_of_isAdmissibleEvolutionDomain hΩa
  obtain ⟨a, b₀, hab⟩ := exists_time_range g hgc
  obtain ⟨C, hC⟩ := hgs.continuous.bounded_above_of_compact_support hgc
  have hgb p : g p ≤ C := (le_abs_self _).trans (by simpa using hC p)
  have hC0 : 0 ≤ C := (hgn (0, 0)).trans (hgb _)
  have hg r : Measurable fun v : Vec d => g (r, v) :=
    hgs.continuous.measurable.comp (measurable_const.prodMk measurable_id)
  have hO := isOpen_duhamelFiber (isOpen_of_isAdmissibleEvolutionDomain hΩa) hγ
  have hQ := (evolutionToTimeVelocity d).continuous
  choose V hVc hVs hVe hVt hVi using slice_regularity K hΩa hP g hgs hgc T hgU
  have h := weak_identity_of_slices hB hBs hb ((hO T).preimage hQ)
    (I := fun x r => parabolicDuhamelIntegrand K hΩ g (evolutionToTimeVelocity d x) r)
    (g := g ∘ evolutionToTimeVelocity d) (hgs.continuous.comp hQ)
    ((measurable_parabolicDuhamelIntegrand K hΩ hγ g hgs.continuous.measurable).comp
      ((hQ.measurable.comp measurable_fst).prodMk measurable_snd))
    hC0 (fun x r => by
      rw [abs_of_nonneg (parabolicDuhamelIntegrand_nonneg K hΩ g hg hgn _ r)]
      exact parabolicDuhamelIntegrand_le K hΩ g hg hgn C hgb _ r)
    (fun r hr x => parabolicDuhamelIntegrand_eq_zero_of_slice K hΩ g hg _ _ (hab _ hr))
    (fun r => ⟨V r ∘ evolutionToTimeVelocity d, ((hVs r).of_le (by simp)).comp
      (evolutionToTimeVelocity d).contDiff.contDiffOn fun x hx => ⟨hx.2, hx.1.2⟩, fun x hx => ?_⟩)
    (fun r w hp => ?_) hψ hc hψs
  · simpa only [potential_eq_integral_Ioi K g hg T hgU, evolutionToTimeVelocity_apply,
      Function.comp_apply] using h
  · have hx' : evolutionToTimeVelocity d x ∈ sliceOpenCylinder Ω γ r := ⟨hx.2, hx.1.2⟩
    exact ⟨(transportedOperator_zIndep B b (((hVs r).contDiffAt ((hO r).mem_nhds hx')).of_le
      (by simp))).trans (hVe r _ hx'), hVi r _ ⟨hx'.1.le, subset_closure hx'.2⟩⟩
  · simp only [evolutionToTimeVelocity_packQ, mem_preimage, Function.comp_apply] at hp ⊢
    have hm : Continuous fun t : ℝ => (t, w.1) := by fun_prop
    have hev : ∀ᶠ t in 𝓝[<] r, (t, w.1) ∈ sliceClosedCylinder Ω γ r := by
      filter_upwards [(hm.continuousAt.eventually ((hO T).mem_nhds hp)).filter_mono
        nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht2
      exact ⟨le_of_lt ht2, subset_closure ht.2⟩
    have h1 := (hVc r _ ⟨le_rfl, subset_closure hp.2⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(hm.tendsto r).mono_left nhdsWithin_le_nhds, hev⟩)
    rw [hVt r w.1 (subset_closure hp.2)] at h1
    exact h1.congr' (hev.mono fun t ht => (hVi r _ ht).symm)

/-- The lift `(σ, v) ↦ (σ, v, 0)` is smooth. -/
theorem contDiff_zeroLift {d : ℕ} : ContDiff ℝ (⊤ : ℕ∞) (fun p : TimeVelocity d =>
    packPoint p.1 p.2 0) := by
  have : (fun p : TimeVelocity d => packPoint p.1 p.2 0) =
      (evolutionProdCLE d).symm ∘ (fun p => (p.1, (p.2, 0))) := by
    rfl
  rw [this]
  fun_prop

/-- **Parabolic Duhamel lemma** (Lemma 2.3), without the transport data. -/
theorem parabolic_duhamel {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (hΩ : IsAdmissibleEvolutionDomain Ω) (hγ : IsContinuousPiecewiseC1 γ) {lam Lam : ℝ}
    {B : CoefficientField d} (hB : IsSectionTwoCoefficient lam Lam B)
    (K : MovingFiberKernel Ω γ)
    (hP : HasParabolicMarginalBundle Ω γ
      (measurableSet_of_isAdmissibleEvolutionDomain hΩ) (zIndependentCoefficient B) K)
    (T : ℝ) (g : TimeVelocity d → ℝ) (hg0 : ∀ p, 0 ≤ g p) (hgs : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgc : HasCompactSupport g)
    (hgU : tsupport g ⊆ {p | p.1 < T ∧ p.2 ∈ movingDomain Ω γ p.1}) :
    ContDiffOn ℝ (⊤ : ℕ∞)
        (parabolicDuhamelPotential K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) T g)
        {p | p.1 < T ∧ p.2 ∈ movingDomain Ω γ p.1} ∧
      (∀ p ∈ {p | p.1 < T ∧ p.2 ∈ movingDomain Ω γ p.1},
        0 ≤ parabolicDuhamelPotential K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) T g p ∧
        parabolicDuhamelPotential K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) T g p ≤
          (T - p.1) * ⨆ q, g q) ∧
      (∀ p ∈ {p | p.1 < T ∧ p.2 ∈ movingDomain Ω γ p.1},
        scalarParabolicOperator B (fun _ _ => 0)
          (parabolicDuhamelPotential K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) T g)
          p = -g p) ∧
      ContinuousOn
        (parabolicDuhamelPotential K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) T g)
        {p | p.1 ≤ T ∧ p.2 ∈ closure (movingDomain Ω γ p.1)} ∧
      (∀ p , p.1 = T →
        parabolicDuhamelPotential K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) T g p = 0) ∧
      (∀ p , p.2 ∈ frontier (movingDomain Ω γ p.1) →
        parabolicDuhamelPotential K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) T g p =
          0) := by
  have hΩm := measurableSet_of_isAdmissibleEvolutionDomain hΩ
  have hγc := hγ.1
  -- **Smoothness and the source equation.**  Under Hörmander's theorem (`hH`), the Duhamel
  -- potential is smooth in `U₀` and satisfies `∂_σ W + B : D_v² W = -g` there.
  obtain ⟨hsm, hsymm, hell⟩ := sectionTwoCoefficient_fullBounds lam Lam B hB
  have hO := isOpen_duhamelFiber (isOpen_of_isAdmissibleEvolutionDomain hΩ) hγc T
  have hWc := (continuousOn_parabolicDuhamel K hΩ hγc hP g hg0 hgs hgc T hgU).mono
    (duhamelFiber_subset_closedFiber T)
  obtain ⟨hs, he⟩ := contDiffOn_of_weak hB.1 hsm hsymm hell (identityDrift_smooth d) one_pos
    (identityDrift_bounds d).2 (hO.preimage (evolutionToTimeVelocity d).continuous)
    (u := parabolicDuhamelPotential K hΩm T g ∘ evolutionToTimeVelocity d)
    (f := fun x => -g (evolutionToTimeVelocity d x))
    (hWc.comp (evolutionToTimeVelocity d).continuous.continuousOn fun _ h => h)
    (hgs.comp (evolutionToTimeVelocity d).contDiff).neg.contDiffOn fun ψ hψ hc hs => by
      simpa only [Function.comp_apply, neg_mul, integral_neg] using parabolicDuhamel_weak_identity K hΩ hγc hP hsm hsymm
        (identityDrift_smooth d) g hg0 hgs hgc T hgU hψ hc hs
  have hι (p : TimeVelocity d) : evolutionToTimeVelocity d (packPoint p.1 p.2 (0 : Vec d)) = p := by
    simp
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) (parabolicDuhamelPotential K hΩm T g) (duhamelFiber Ω γ T) :=
    (hs.comp contDiff_zeroLift.contDiffOn fun p hp => by
      rwa [mem_preimage, hι]).congr fun p _ => by rw [Function.comp_apply, Function.comp_apply, hι]
  have heq p (hp : p ∈ duhamelFiber Ω γ T) : scalarParabolicOperator B (fun _ _ => 0)
      (parabolicDuhamelPotential K hΩm T g) p = -g p := by
    have h := he (packPoint p.1 p.2 0) (by rwa [mem_preimage, hι])
    rw [transportedOperator_zIndep B _ (by
      rw [hι]; exact (hsmooth.contDiffAt (hO.mem_nhds hp)).of_le (by simp)), hι] at h
    exact h
  have hg : ∀ r, Measurable (fun v : Vec d => g (r, v)) := fun r =>
    hgs.continuous.measurable.comp (measurable_const.prodMk measurable_id)
  obtain ⟨C, hC⟩ := hgs.continuous.bounded_above_of_compact_support hgc
  have hbdd : BddAbove (range g) := ⟨C, by
    rintro _ ⟨p, rfl⟩
    exact (le_abs_self _).trans (by simp_all)⟩
  have hgb := le_ciSup hbdd
  refine ⟨hsmooth, fun p hp => ⟨parabolicDuhamelPotential_nonneg K hΩm T g hg hg0 p,
    parabolicDuhamelPotential_le K hΩm T g hg hg0 _ hgb p hp.1.le⟩, heq,
    continuousOn_parabolicDuhamel K hΩ hγc hP g hg0 hgs hgc T hgU,
    fun p hp => parabolicDuhamelPotential_eq_zero_of_terminal_le K hΩm T g p hp.ge,
    fun p hp => parabolicDuhamelPotential_eq_zero_of_not_mem K hΩm T g p ?_⟩
  rw [(isOpen_movingDomain_of_isAdmissibleEvolutionDomain γ hΩ p.1).frontier_eq] at hp
  exact hp.2

/-- **Proposition 4.2.** -/
theorem occupation_potential {d : ℕ} {lam Lam : ℝ}
    {B : CoefficientField d} (hB : IsSectionTwoCoefficient lam Lam B)
    (K : MovingFiberKernel (wholeSpace d) (fun _ => 0))
    (hP : HasParabolicMarginalBundle (wholeSpace d) (fun _ => 0)
      (measurableSet_of_isAdmissibleEvolutionDomain (wholeSpace_admissible d))
      (zIndependentCoefficient B) K)
    (F : TimeVelocity d → ℝ) (hF0 : ∀ p, 0 ≤ F p) (hFs : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFc : HasCompactSupport F) (hFsupp : tsupport F ⊆ Ioo 0 1 ×ˢ univ) :
    (∀ p, 0 ≤ parabolicDuhamelPotential K
        (measurableSet_of_isAdmissibleEvolutionDomain (wholeSpace_admissible d)) 1 F p) ∧
      BddAbove ((parabolicDuhamelPotential K
        (measurableSet_of_isAdmissibleEvolutionDomain (wholeSpace_admissible d)) 1 F) ''
          (Icc 0 1 ×ˢ univ)) ∧
      (∀ v, parabolicDuhamelPotential K
        (measurableSet_of_isAdmissibleEvolutionDomain (wholeSpace_admissible d)) 1 F (1, v) = 0) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (parabolicDuhamelPotential K
        (measurableSet_of_isAdmissibleEvolutionDomain (wholeSpace_admissible d)) 1 F)
        {p | p.1 < 1} ∧
      ∀ p , p.1 < 1 →
        scalarParabolicOperator B (fun _ _ => 0) (parabolicDuhamelPotential K
          (measurableSet_of_isAdmissibleEvolutionDomain (wholeSpace_admissible d)) 1 F) p =
          -F p := by
  have hΩ := wholeSpace_admissible d
  have hU : tsupport F ⊆ {p | p.1 < 1 ∧
      p.2 ∈ movingDomain (wholeSpace d) (fun _ => 0) p.1} := by
    intro p hp
    have := hFsupp hp
    exact ⟨this.1.2, by rw [movingDomain_wholeSpace]; exact mem_univ _⟩
  obtain ⟨hsm, -, heq, -, -, -⟩ := parabolic_duhamel hΩ (zeroCurve_piecewiseC1 d) hB K hP 1 F hF0 hFs hFc hU
  have hΩm := measurableSet_of_isAdmissibleEvolutionDomain hΩ
  have hg : ∀ r, Measurable (fun v : Vec d => F (r, v)) := fun r =>
    hFs.continuous.measurable.comp (measurable_const.prodMk measurable_id)
  obtain ⟨C, hC⟩ := hFs.continuous.bounded_above_of_compact_support hFc
  have hgb := le_ciSup ⟨C, by
    rintro _ ⟨p, rfl⟩
    exact (le_abs_self _).trans (by simpa using hC p)⟩
  have hle : ∀ p , p.1 ∈ Icc 0 1 →
      parabolicDuhamelPotential K hΩm 1 F p ≤ ⨆ q, F q := by
    intro p hp
    refine (parabolicDuhamelPotential_le K hΩm 1 F hg hF0 _ hgb p hp.2).trans ?_
    exact mul_le_of_le_one_left ((hF0 (0, 0)).trans (hgb _)) (by grind)
  refine ⟨parabolicDuhamelPotential_nonneg K hΩm 1 F hg hF0, ?_,
    fun v => parabolicDuhamelPotential_eq_zero_of_terminal_le K hΩm 1 F (1, v) le_rfl, ?_, ?_⟩
  · exact ⟨⨆ q, F q, by
      rintro _ ⟨p, hp, rfl⟩
      grind⟩
  · exact hsm.mono fun p hp => ⟨hp, by rw [movingDomain_wholeSpace]; exact mem_univ _⟩
  · intro p hp
    exact heq p ⟨hp, by rw [movingDomain_wholeSpace]; exact mem_univ _⟩

/-- Raising the real `L^p` norm to the exponent recovers the integral of the
`p`th power. -/
theorem toReal_eLpNorm_ofReal_rpow_eq_integral_rpow_norm
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p =
      ∫ x, ‖f x‖ ^ p ∂μ := by
  -- For a positive finite real exponent, the real value of `eLpNorm` is the
  -- usual integral-power expression.
  have toReal_eLpNorm_ofReal_eq_integral_rpow_norm_rpow_inv : (eLpNorm f (ENNReal.ofReal p) μ).toReal =
        (∫ x, ‖f x‖ ^ p ∂μ) ^ (1 / p : ℝ) := by
    have hp0 : ENNReal.ofReal p ≠ 0 := by
      intro hzero
      exact (not_le_of_gt hp) (ENNReal.ofReal_eq_zero.mp hzero)
    have hpReal : (ENNReal.ofReal p).toReal = p :=
      ENNReal.toReal_ofReal hp.le
    rw [hf.eLpNorm_eq_integral_rpow_norm hp0 ENNReal.ofReal_ne_top]
    have hnonneg :
        0 ≤
          (∫ x, ‖f x‖ ^ (ENNReal.ofReal p).toReal ∂μ) ^
            ((ENNReal.ofReal p).toReal)⁻¹ := by
      positivity
    rw [ENNReal.toReal_ofReal hnonneg, hpReal]
    simp only [one_div]
  rw [toReal_eLpNorm_ofReal_eq_integral_rpow_norm_rpow_inv]
  have hintegralNonneg :
      0 ≤ ∫ x, ‖f x‖ ^ p ∂μ :=
    integral_nonneg_of_ae <|
      Filter.Eventually.of_forall fun x =>
        Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_mul hintegralNonneg]
  have hpNe : p ≠ 0 :=
    hp.ne'
  rw [show (1 / p : ℝ) * p = 1 by field_simp [hpNe]]
  simp only [Real.rpow_one]

/-- The sum of two measures finite on compacts is finite on compacts. -/
theorem finiteOnCompacts_add {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (ν μ : Measure E) [IsFiniteMeasureOnCompacts ν]
    [IsFiniteMeasureOnCompacts μ] : IsFiniteMeasureOnCompacts (ν + μ) := by
  constructor
  intro K hK
  rw [Measure.add_apply]
  exact ENNReal.add_lt_top.2 ⟨hK.measure_lt_top, hK.measure_lt_top⟩

/-- The extended-real `L^p` seminorm is continuous along `L^p`-convergent
families when `p ≥ 1` and the limiting seminorm is finite. -/
theorem tendsto_eLpNorm_of_tendsto_sub {ι α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p) {F : ι → α → E} {f : α → E} {l : Filter ι} (hfin : eLpNorm f p μ ≠ ⊤) (h :
      Tendsto
        (fun i => eLpNorm (F i - f) p μ)
        l (𝓝 0)):
    Tendsto
      (fun i => eLpNorm (F i) p μ)
      l (𝓝 (eLpNorm f p μ)) := by
  have hupper :
      ∀ i,
        eLpNorm (F i) p μ ≤
          eLpNorm f p μ + eLpNorm (F i - f) p μ := by
    intro i
    have heq : F i = f + (F i - f) := by
      simp
    calc
      eLpNorm (F i) p μ =
          eLpNorm (f + (F i - f)) p μ :=
        congrArg (fun g => eLpNorm g p μ) heq
      _ ≤
          _ :=
        eLpNorm_add_le hp
  have hlower :
      ∀ i,
        eLpNorm f p μ - eLpNorm (F i - f) p μ ≤
          eLpNorm (F i) p μ := by
    intro i
    rw [tsub_le_iff_right]
    calc
      eLpNorm f p μ =
          eLpNorm (F i + (f - F i)) p μ := by
        simp
      _ ≤
          _ :=
        eLpNorm_add_le hp
      _ =
          eLpNorm (F i) p μ +
            eLpNorm (F i - f) p μ := by
        rw [eLpNorm_sub_comm]
  refine
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      
      
      ?_ ?_ hlower hupper
  · simpa using ENNReal.Tendsto.sub
        tendsto_const_nhds
        h (Or.inl hfin)
  · simpa using Tendsto.const_add (eLpNorm f p μ) h

open Metric in
/-- A compact set inside an open set carries a smooth `[0,1]`-valued cutoff equal to `1` on
the set and vanishing off a thickening whose double still lies in the open set. -/
theorem exists_smooth_cutoff_between {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ ε₀ , 0 < ε₀ ∧ cthickening (2 * ε₀) K ⊆ U ∧
      ∃ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
        (∀ z ∈ K, χ z = 1) ∧ ∀ z, z ∉ cthickening ε₀ K → χ z = 0 := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  refine ⟨δ / 2, half_pos hδ, by grind, ?_⟩
  obtain ⟨χ, hχ, hrange, hzero, hone⟩ :=
    exists_contDiff_zero_iff_one_iff_of_isClosed isOpen_thickening.isClosed_compl hK.isClosed (disjoint_compl_left_iff.2 (self_subset_thickening (half_pos hδ) K))
  refine ⟨χ, hχ, fun z => hrange (mem_range_self z), fun z hz => (hone z).1 hz, fun z hz => ?_⟩
  refine (hzero z).1 ?_
  exact fun hz' => hz (thickening_subset_cthickening _ _ hz')

open Metric in
/-- Smooth, compactly supported, nonnegative majorants with sharp `Lᵖ` control.

The construction is: smooth cutoff `χ` equal to `1` on `K`, mollify `χ h`, add the uniform
mollification error times `χ`. The error is controlled in `Lᵖ` by the finite measure of a
compact thickening of `K` inside `U`. -/
theorem exists_smooth_majorant_eLpNorm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {h F : E → ℝ} (hcont : ContinuousOn h U) (hnn : ∀ z ∈ U, 0 ≤ h z)
    (hF : ∀ᵐ z ∂(μ.restrict U), h z ≤ F z)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      (∀ z, 0 ≤ g z) ∧ (∀ z ∈ K, h z ≤ g z) ∧
      eLpNorm g p (μ.restrict U) ≤ eLpNorm F p (μ.restrict U) + ENNReal.ofReal ε := by
  obtain ⟨ε₀, hε₀, hS2U, χ, hχ, hχ01, hχK, hχ0⟩ := exists_smooth_cutoff_between hU hK hKU
  have hS1c : IsCompact (cthickening ε₀ K) := hK.cthickening
  have hS2c : IsCompact (cthickening (2 * ε₀) K) := hK.cthickening
  have hS1S2 : cthickening ε₀ K ⊆ cthickening (2 * ε₀) K :=
    cthickening_mono (by linarith) K
  have hS1U := hS1S2.trans hS2U
  set H := fun z => χ z * h z with hHdef
  have hH0 : ∀ z, z ∉ cthickening ε₀ K → H z = 0 := fun z hz => by simp [hHdef, hχ0 z hz]
  have hHnn : ∀ z, 0 ≤ H z := by
    intro z
    by_cases hz : z ∈ U
    · exact mul_nonneg (hχ01 z).1 (hnn z hz)
    · rw [hH0 z (fun h' => hz (hS1U h'))]
  have hHcont : Continuous H := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ U
    · exact hχ.continuous.continuousAt.mul (hcont.continuousAt (hU.mem_nhds hz))
    · have hnhds :=
        isClosed_cthickening.isOpen_compl.mem_nhds fun h' => hz (hS1U h')
      have hev : H =ᶠ[nhds z] fun _ => 0 := by
        filter_upwards [hnhds] with w hw
        exact hH0 w hw
      exact continuousAt_const.congr hev.symm
  have hHc := HasCompactSupport.intro hS1c hH0
  set m := μ (cthickening (2 * ε₀) K) ^ (1 / p.toReal) with hm
  have hmt : m ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hS2c.measure_lt_top.ne
  set η := ε / (2 * (m.toReal + 1)) with hηdef
  have hMpos : 0 < 2 * (m.toReal + 1) := by positivity
  have hη := div_pos hε hMpos
  obtain ⟨ψ, hψ, hψ0, hψH, hψS⟩ : ∃ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ z, 0 ≤ ψ z) ∧ (∀ z, |ψ z - H z| ≤ (ε / (2 * (m.toReal + 1)))) ∧
          ∀ z, z ∉ cthickening ε₀ (cthickening ε₀ K) → ψ z = 0 := by
      obtain ⟨δ', hδ', hu⟩ := Metric.uniformContinuous_iff.1
        (hHc.uniformContinuous_of_continuous hHcont) (ε / (2 * (m.toReal + 1))) hη
      set rad := min ε₀ δ' with hrad
      have hrad_pos := lt_min hε₀ hδ'
      let φ : ContDiffBump (0 : E) := ⟨rad / 2, rad, half_pos hrad_pos, half_lt_self hrad_pos⟩
      refine ⟨φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] H, ?_, ?_, ?_, ?_⟩
      · exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
          hHcont.locallyIntegrable
      · intro z
        rw [convolution_def]
        refine integral_nonneg fun t => ?_
        simp
        exact mul_nonneg (φ.nonneg_normed t) (hHnn _)
      · intro z
        have := φ.dist_normed_convolution_le (μ := μ) (x₀ := z)
          hHcont.aestronglyMeasurable (fun x hx => (hu (lt_of_lt_of_le (mem_ball.1 hx)
            (min_le_right _ _))).le)
        simpa [Real.dist_eq] using this
      · intro z hz
        by_contra hne
        obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.1 (support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ)
            hne)
        rw [φ.support_normed_eq] at ha
        have hbS : b ∈ (cthickening ε₀ K) := by
          by_contra hbS
          simp_all
        refine hz (mem_cthickening_of_dist_le _ b ε₀ (cthickening ε₀ K) hbS ?_)
        have : ‖a‖ < rad := by simpa using ha
        rw [dist_add_self_left] at *
        grind
  have hS1S2' : cthickening ε₀ (cthickening ε₀ K) ⊆ cthickening (2 * ε₀) K := by
    refine (cthickening_cthickening_subset hε₀.le hε₀.le K).trans ?_
    rw [two_mul]
  have hψS2 : ∀ z, z ∉ cthickening (2 * ε₀) K → ψ z = 0 :=
    fun z hz => hψS z fun h' => hz (hS1S2' h')
  have hχS2 : ∀ z, z ∉ cthickening (2 * ε₀) K → χ z = 0 :=
    fun z hz => hχ0 z fun h' => hz (hS1S2 h')
  have hHS2 : ∀ z, z ∉ cthickening (2 * ε₀) K → H z = 0 :=
    fun z hz => hH0 z fun h' => hz (hS1S2 h')
  have hgS2 : ∀ z, z ∉ cthickening (2 * ε₀) K → ψ z + η * χ z = 0 :=
    fun z hz => by rw [hψS2 z hz, hχS2 z hz]; ring
  have hgc := HasCompactSupport.intro hS2c hgS2
  have hts : tsupport (fun z => ψ z + η * χ z) ⊆ U := by
    refine (closure_minimal ?_ isClosed_cthickening).trans hS2U
    intro z hz
    by_contra hz'
    exact hz (hgS2 z hz')
  refine ⟨fun z => ψ z + η * χ z, ContDiff.add hψ (contDiff_const.mul hχ), hgc, hts,
    fun z => add_nonneg (hψ0 z) (mul_nonneg hη.le (hχ01 z).1), ?_, ?_⟩
  · intro z hz
    have h1 : H z = h z := by simp [hHdef, hχK z hz]
    have h2 := (abs_le.1 (hψH z)).1
    have h3 := hχK z hz
    show h z ≤ ψ z + η * χ z
    rw [h3, ← h1]
    linarith
  · set G := fun z => (ψ z - H z) + η * χ z with hG
    have hGcont : Continuous G :=
      ((hψ.continuous.sub hHcont).add (continuous_const.mul hχ.continuous))
    have hsplit : (fun z => ψ z + η * χ z) = H + G := by
      funext z
      simp
      ring
    have hGbd : ∀ z, ‖G z‖ ≤ (cthickening (2 * ε₀) K).indicator (fun _ => 2 * η) z := by
      intro z
      by_cases hz : z ∈ cthickening (2 * ε₀) K
      · rw [indicator_of_mem hz, Real.norm_eq_abs]
        have h1 := hψH z
        have h2 : |η * χ z| ≤ η := by
          rw [abs_of_nonneg (mul_nonneg hη.le (hχ01 z).1)]
          exact mul_le_of_le_one_right hη.le (hχ01 z).2
        calc |G z| ≤ |ψ z - H z| + |η * χ z| := abs_add_le _ _
          _ ≤ 2 * η := by linarith
      · rw [indicator_of_notMem hz]
        have : G z = 0 := by
          simp only [hG, hψS2 z hz, hχS2 z hz, hHS2 z hz]
          ring
        simp [this]
    have hS2m : MeasurableSet (cthickening (2 * ε₀) K) := isClosed_cthickening.measurableSet
    have hGn : eLpNorm G p (μ.restrict U) ≤ ENNReal.ofReal ε := by
      calc eLpNorm G p (μ.restrict U)
          ≤ eLpNorm ((cthickening (2 * ε₀) K).indicator fun _ => 2 * η) p (μ.restrict U) :=
            eLpNorm_mono_ae_real hGcont.aestronglyMeasurable (Filter.Eventually.of_forall hGbd)
        _ = ‖(2 * η)‖ₑ * (μ.restrict U) (cthickening (2 * ε₀) K) ^ (1 / p.toReal) :=
            eLpNorm_indicator_const hS2m.nullMeasurableSet (zero_lt_one.trans_le hp).ne' hpt
        _ = ENNReal.ofReal (2 * η) * m := by
            rw [Measure.restrict_eq_self _ hS2U, Real.enorm_eq_ofReal (by positivity)]
        _ = ENNReal.ofReal (2 * η * m.toReal) := by
            rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * η), ENNReal.ofReal_toReal hmt]
        _ ≤ ENNReal.ofReal ε := by
            refine ENNReal.ofReal_le_ofReal ?_
            have : 2 * η * (m.toReal + 1) = ε := by
              rw [hηdef]
              field_simp
            nlinarith [this, hη]
    have hHn : eLpNorm H p (μ.restrict U) ≤ eLpNorm F p (μ.restrict U) := by
      refine eLpNorm_mono_ae_real hHcont.aestronglyMeasurable ?_
      filter_upwards [hF, ae_restrict_mem hU.measurableSet] with z hzF hzU
      rw [Real.norm_eq_abs, abs_of_nonneg (hHnn z)]
      calc H z = χ z * h z := rfl
        _ ≤ h z := mul_le_of_le_one_left (hnn z hzU) (hχ01 z).2
        _ ≤ F z := hzF
    rw [hsplit]
    calc eLpNorm (H + G) p (μ.restrict U)
        ≤ eLpNorm H p (μ.restrict U) + eLpNorm G p (μ.restrict U) := eLpNorm_add_le hp
      _ ≤ eLpNorm F p (μ.restrict U) + ENNReal.ofReal ε := add_le_add hHn hGn

/-- Positive smooth-test bounds extend sharply to continuous compactly supported tests. -/
theorem integral_le_of_smooth_tests {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ν μ : Measure E) [ν.IsAddHaarMeasure]
    [IsFiniteMeasure μ] {U : Set E} (hU : IsOpen U) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) {C : ℝ} (hC : 0 ≤ C)
    (htest : ∀ f , ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      tsupport f ⊆ U → (∀ x, 0 ≤ f x) →
      (∫ x, f x ∂μ) ≤ C * (eLpNorm f p (ν.restrict U)).toReal)
    {f : E → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ U) (hf0 : ∀ x, 0 ≤ f x) :
    (∫ x, f x ∂μ) ≤ C * (eLpNorm f p (ν.restrict U)).toReal := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hδ : 0 < ε / (C + 1) := div_pos hε (by positivity)
  obtain ⟨g, hgs, hgc, hgU, hg0, hfg, hgn⟩ : ∃ g : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
          (∀ z, 0 ≤ g z) ∧ (∀ z ∈ (tsupport f), f z ≤ g z) ∧
          (eLpNorm g p (ν.restrict U)).toReal ≤ (eLpNorm f p (ν.restrict U)).toReal + (ε / (C + 1)) := by
      obtain ⟨g, hg1, hg2, hg3, hg4, hg5, hg6⟩ :=
        exists_smooth_majorant_eLpNorm_le ν hU hfc hfs hf.continuousOn (fun x x_1 => hf0 x) (Eventually.of_forall fun x => le_rfl) hp hpt hδ
      refine ⟨g, hg1, hg2, hg3, hg4, hg5, ?_⟩
      calc (eLpNorm g p (ν.restrict U)).toReal
          ≤ (eLpNorm f p (ν.restrict U) + ENNReal.ofReal (ε / (C + 1))).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨(hf.memLp_of_hasCompactSupport hfc).eLpNorm_ne_top, ENNReal.ofReal_ne_top⟩) hg6
        _ = (eLpNorm f p (ν.restrict U)).toReal + (ε / (C + 1)) := by
            rw [ENNReal.toReal_add (hf.memLp_of_hasCompactSupport hfc).eLpNorm_ne_top ENNReal.ofReal_ne_top,
              ENNReal.toReal_ofReal hδ.le]
  have hfg' : ∀ x, f x ≤ g x := by
    intro x
    by_cases hx : x ∈ tsupport f
    · grind
    · rw [image_eq_zero_of_notMem_tsupport hx]
      exact hg0 x
  calc
    (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ :=
      integral_mono (hf.integrable_of_hasCompactSupport hfc)
        (hgs.continuous.integrable_of_hasCompactSupport hgc) hfg'
    _ ≤ _ := htest g hgs hgc hgU hg0
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left hgn hC
    _ ≤ C * (eLpNorm f p (ν.restrict U)).toReal + ε := by
      have hmul : C * (ε / (C + 1)) ≤ ε := by
        rw [← mul_div_assoc]
        exact (div_le_iff₀ (by positivity)).2 (by nlinarith)
      nlinarith

/-- Positive smooth-test bounds control the absolute integral of signed continuous tests. -/
theorem abs_integral_le_of_smooth_tests {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ν μ : Measure E) [ν.IsAddHaarMeasure]
    [IsFiniteMeasure μ] {U : Set E} (hU : IsOpen U) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) {C : ℝ} (hC : 0 ≤ C)
    (htest : ∀ f , ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      tsupport f ⊆ U → (∀ x, 0 ≤ f x) →
      (∫ x, f x ∂μ) ≤ C * (eLpNorm f p (ν.restrict U)).toReal)
    {f : E → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ U) :
    |∫ x, f x ∂μ| ≤ C * (eLpNorm f p (ν.restrict U)).toReal := by
  have hb := integral_le_of_smooth_tests ν μ hU hp hpt hC htest
    hf.abs hfc.norm ((closure_mono (fun x hx => by
      simp_all)).trans hfs) (fun x => abs_nonneg (f x))
  have hn : eLpNorm (fun x => |f x|) p (ν.restrict U) =
      eLpNorm f p (ν.restrict U) := by
    simpa using eLpNorm_norm f hf.aestronglyMeasurable
  rw [hn] at hb
  have hi : |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ := by
    simpa using norm_integral_le_integral_norm f
  exact hi.trans hb

open Metric in
/-- A compactly supported `Lp` function admits continuous approximants supported inside `U`. -/
theorem exists_continuous_test_approximation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (η : Measure E)
    [η.Regular] {p : ℝ≥0∞} (hpt : p ≠ ⊤)
    {f : E → ℝ} (hfp : MemLp f p η) {K U : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) (hfK : Function.support f ⊆ K)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : E → ℝ, Continuous g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      eLpNorm (g - f) p η ≤ ε := by
  obtain ⟨χ, hs, hc, hχU, h01, h1⟩ : ∃ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
        tsupport χ ⊆ U ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ ∀ x ∈ K, χ x = 1 := by
    obtain ⟨δ, hδ, hdouble, χ, hs, h01, h1, h0⟩ := exists_smooth_cutoff_between hU hK hKU
    have hcompact : IsCompact (cthickening δ K) := hK.cthickening
    have hc : HasCompactSupport χ := HasCompactSupport.intro hcompact h0
    have hsupport : tsupport χ ⊆ cthickening δ K := by
      exact closure_minimal (fun x hx => by
        by_contra hn
        exact hx (h0 x hn)) isClosed_cthickening
    refine ⟨χ, hs, hc, hsupport.trans ?_, h01, h1⟩
    exact (cthickening_mono (by linarith) K).trans hdouble
  obtain ⟨a, _hac, han, ha, _hap⟩ :=
    hfp.exists_hasCompactSupport_eLpNorm_sub_le hpt hε
  refine ⟨fun x => χ x * a x, hs.continuous.mul ha, hc.mul_right,
    tsupport_mul_subset_left.trans hχU, ?_⟩
  have heq : (fun x => χ x * a x) - f = fun x => χ x * (a x - f x) := by
    funext x
    by_cases hx : f x = 0
    · simp_all
    simp_all
  rw [heq]
  refine (eLpNorm_mono_ae (g := a - f)
    (hs.continuous.aestronglyMeasurable.mul (ha.aestronglyMeasurable.sub
      hfp.aestronglyMeasurable)) (Filter.Eventually.of_forall fun x => ?_)).trans ?_
  · change ‖χ x * (a x - f x)‖ ≤ ‖a x - f x‖
    rw [norm_mul, Real.norm_of_nonneg (h01 x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (h01 x).2
  · simpa [eLpNorm_sub_comm] using han

open Metric in
/-- Finite-measure `Lp` convergence, for `p ≥ 1`, implies `L¹` convergence. -/
theorem tendsto_eLpNorm_one_of_finite {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {F : ℕ → E → ℝ} {f : E → ℝ}
    (hmeas : ∀ n, AEStronglyMeasurable (F n - f) μ)
    (h : Filter.Tendsto (fun n => eLpNorm (F n - f) p μ)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => eLpNorm (F n - f) 1 μ) Filter.atTop (nhds 0) := by
  let a := μ univ ^ (1 - 1 / p.toReal)
  have ha : a ≠ ⊤ := by
    apply ENNReal.rpow_ne_top_of_nonneg
    · have hpReal : 0 ≤ p.toReal := ENNReal.toReal_nonneg
      by_cases hpt : p = ⊤
      · simp [hpt]
      · have hpr : 1 ≤ p.toReal := by
          simpa using ENNReal.toReal_mono hpt hp
        have hi : 1 / p.toReal ≤ 1 := by
          exact (div_le_one (by linarith)).2 hpr
        linarith
    · exact measure_ne_top μ univ
  have ht := ENNReal.Tendsto.mul_const h (Or.inr ha)
  rw [zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Filter.Eventually.of_forall fun _ => bot_le) ?_
  exact Filter.Eventually.of_forall fun n => by
    simpa [a] using eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp (hmeas n)

end KineticAleksandrovChallenge
