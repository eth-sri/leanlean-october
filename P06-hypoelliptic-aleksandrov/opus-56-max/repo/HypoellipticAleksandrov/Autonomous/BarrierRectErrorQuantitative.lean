module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Evolution.DifferentiableAtDiffusionField
public import HypoellipticAleksandrov.Evolution.IntegralRegularizedAdjointOfJets
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Autonomous.DensityClockStrip
public import HypoellipticAleksandrov.Decay.Kphysical
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor
public import HypoellipticAleksandrov.Reconstruction.BoundedSourceTestSupport
public import HypoellipticAleksandrov.Autonomous.FiniteIntervalUnionMemComponentIndex
public import HypoellipticAleksandrov.Decay.Deriv2IntervalHeatSpace
public import HypoellipticAleksandrov.Evolution.KineticAffineScalingPointPointInv
public import HypoellipticAleksandrov.Evolution.IsOpenEvolutionPastOpenCylinder
public import HypoellipticAleksandrov.Autonomous.BoundedSourceHomogeneousL2Space
public import HypoellipticAleksandrov.Evolution.IntegralTransportedAdjointContDiffOn
public import HypoellipticAleksandrov.Green.GreenPotentials
public import HypoellipticAleksandrov.Autonomous.ReconstructionIntervalAbsLe
public import HypoellipticAleksandrov.Reconstruction.ContinuousOnDuhamelPotentialBoundedSigned
public import HypoellipticAleksandrov.Holder.CovarianceDet
public import HypoellipticAleksandrov.Autonomous.BellmanDvvSmul
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Constructions
public import HypoellipticAleksandrov.Autonomous.PositionConvolutionVelocityHasDerivAt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal Classical ProbabilityTheory MatrixOrder

namespace KineticAleksandrovChallenge

/-- A C² test with a bounded terminal error obeys the same error bound against
its actual signed Green potential. No Green identity is taken as a premise. -/
theorem fullspace_green_terminal_error {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E) (T : ℝ) (u g : Point → ℝ) (hu : ContDiffOn ℝ 2 (u ∘ evolutionHomeomorph 1)
      (evolutionHomeomorph 1 ⁻¹'
        evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T)) (huc : ContinuousOn u
      (evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) T)) (hg : Measurable g) (Cu M : ℝ) (hM : 0 ≤ M) (hub : ∀ p, p.time ≤ T → |u p| ≤ Cu) (hgb : ∀ p, |g p| ≤ M) (hgz : ∀ p, T ≤ p.time → g p = 0) (δ : ℝ) (hut : ∀ p, p.time = T → |u p| ≤ δ) (hop : ∀ p, p.time < T →
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) u p = -g p) (p₀ : Point) (hp₀ : p₀.time < T): |duhamelPotential E.2 T g p₀ - u p₀| ≤ δ := by
  let D := evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T
  let U := evolutionHomeomorph 1 ⁻¹' D
  let W := duhamelPotential E.2 T g
  let v := fun p => W p - u p
  have hD : IsOpen D := isOpen_duhamelCylinder
    (isOpen_of_isAdmissibleEvolutionDomain autonomousWholeDomain_admissible)
    continuous_const T
  have hU := hD.preimage (evolutionHomeomorph 1).continuous
  -- A C² test satisfies the weak equation for its actual kinetic operator.
  have c2_isWeakTransportedSolution : IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) (⇑(evolutionHomeomorph 1) ⁻¹' D) (u ∘ ⇑(evolutionHomeomorph 1))
        (transportedOperator (evolutionCoefficient A.a) (identityDrift 1) (u ∘ ⇑(evolutionHomeomorph 1))) := by
    refine ⟨hu.continuousOn.locallyIntegrableOn hU.measurableSet, ?_⟩
    intro ψ hψ hc hs
    exact integral_transportedAdjoint_contDiffOn hU (evolutionCoefficient_smooth A)
      (evolutionCoefficient_symmetric A.a) (identityDrift_smooth 1) hu ψ hψ hc hs
  have huw := c2_isWeakTransportedSolution
  have hue : IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) U
      (u ∘ evolutionHomeomorph 1) ((fun p => -g p) ∘ evolutionHomeomorph 1) := by
    refine ⟨huw.1, ?_⟩
    intro ψ hψ hc hs
    rw [huw.2 ψ hψ hc hs]
    apply setIntegral_congr_fun hU.measurableSet
    intro x hx
    dsimp
    rw [transportedOperator_comp
       ((hu.contDiffAt (hU.mem_nhds hx)).of_le (by simp)), hop _ hx.1]
  have hvw := weak_same_source_sub A ((isWeakTransportedSolution_comp_iff _ _ _ _ _).2 (duhamel_bounded_isKineticWeakTransportedSolution
    autonomousWholeDomain_admissible autonomousWholeDomain_measurable continuous_const
    (evolutionCoefficient A.a) (identityDrift 1) E.1 E.2 hE
    (evolutionCoefficient_smooth A) (evolutionCoefficient_symmetric A.a)
    (identityDrift_smooth 1) g hg M hM hgb T)) hue
  have hvc := (continuousOn_duhamelPotential_bounded_signed autonomousWholeDomain_admissible
      autonomousWholeDomain_measurable continuous_const (evolutionCoefficient A.a)
      (identityDrift 1) E.1 E.2 hE (evolutionCoefficient_smooth A)
      (evolutionCoefficient_symmetric A.a) (identityDrift_smooth 1)
      lam Lam 1 A.hlam one_pos (evolutionCoefficient_bounds A) (identityDrift_bounds 1).2
      T g hg M hM hgb (by
        intro p hp
        apply hgz p
        by_contra hn
        exact hp ⟨lt_of_not_ge hn, by
          change p.position ∈ movingDomain (wholeSpace 1) (fun _ => 0) p.time
          rw [movingDomain_wholeSpace]; trivial⟩)).sub (huc.mono (fun _ hp => ⟨hp.1.le, subset_closure hp.2⟩))
  have hvs : ContDiffOn ℝ (⊤ : ℕ∞) (v ∘ evolutionHomeomorph 1) U :=
    homogeneous_weak_contDiffOn A hU hvw
      (hvc.comp (evolutionHomeomorph 1).continuous.continuousOn (fun _ hx => hx))
  have hvr (p : Point) (hp : p ∈ D) :=
    reconstruction_slice_regular_of_contDiffOn hD hvs p hp
  have hvop (p : Point) (hp : p ∈ D) :
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) v p = 0 := by
    have hx : (evolutionHomeomorph 1).symm p ∈ U := by
      aesop
    have he := (operator_eq_of_smooth_weak hU (evolutionCoefficient_smooth A)
    (evolutionCoefficient_symmetric A.a) (identityDrift_smooth 1) hvs
    continuousOn_const hvw) _ hx
    rw [transportedOperator_comp ((hvs.contDiffAt (hU.mem_nhds hx)).of_le (by simp))] at he
    simpa using he
  have hclosed : ContinuousOn v
      (evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) T) := by
    intro p hp
    by_cases ht : p.time = T
    · exact ((continuousAt_duhamelPotential_terminal E.2 g M hM hgb T p ht).continuousWithinAt.sub
        (huc p hp))
    · apply (hvc p ⟨lt_of_le_of_ne hp.1 ht, ?_⟩).continuousAt
        (hD.mem_nhds ⟨lt_of_le_of_ne hp.1 ht, ?_⟩) |>.continuousWithinAt
      all_goals
        change p.position ∈ movingDomain (wholeSpace 1) (fun _ => 0) p.time
        rw [movingDomain_wholeSpace]; trivial
  have hvterm (p : Point) (ht : p.time = T) : |v p| ≤ δ := by
    dsimp [v, W]
    rw [duhamelPotential_eq_zero_of_terminal_le E.2 T g p ht.ge, zero_sub, abs_neg]
    exact hut p ht
  have hbound (p : Point) (hp : p ∈ movingClosedSlab autonomousWholeDomain
      (fun _ => 0) p₀.time T) : |v p| ≤ (T - p₀.time) * M + Cu := by
    calc
      |duhamelPotential E.2 T g p - u p| ≤
          |duhamelPotential E.2 T g p| + |u p| := abs_sub _ _
      _ ≤ _ := add_le_add (abs_duhamelPotential_le_abs_time E.2 g M hM hgb p T) (hub p hp.2.1)
      _ ≤ (T - p₀.time) * M + Cu := by
        rw [abs_of_nonneg (sub_nonneg.mpr hp.2.1)]
        exact add_le_add (mul_le_mul_of_nonneg_right (by linarith [hp.1]) hM) le_rfl
  have hcmp (f : Point → ℝ) (hfc : ContinuousOn f
      (evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) T))
      (hfr : ∀ p ∈ D, IsSliceRegularAt f p)
      (hfo : ∀ p ∈ D, transportedForwardOperator (evolutionCoefficient A.a)
        (identityDrift 1) f p = 0)
      (hft : ∀ p, p.time = T → f p ≤ δ)
      (hfb : ∀ p ∈ movingClosedSlab autonomousWholeDomain (fun _ => 0) p₀.time T,
        |f p| ≤ (T - p₀.time) * M + Cu) : f p₀ ≤ δ := by
    apply sub_nonpos.mp
    exact (growth_comparison
      (isOpen_of_isAdmissibleEvolutionDomain autonomousWholeDomain_admissible)
      continuous_const A.hlam (evolutionCoefficient_bounds A) (identityDrift_bounds 1).1
      (le_refl 0) zero_le_one
      ⟨_, fun p hp => sub_le_sub_right ((le_abs_self _).trans (hfb p hp)) δ⟩
      ((hfc.sub continuousOn_const).mono (fun _ hp => ⟨hp.2.1, hp.2.2⟩))
      (fun p hp => (hfr p ⟨hp.2.1, hp.2.2⟩).sub (IsSliceRegularAt.const δ p))
      (fun p hp => by
        rw [viscousTransportedOperator_sub (hfr p ⟨hp.2.1, hp.2.2⟩)
          (IsSliceRegularAt.const δ p), viscousTransportedOperator_const,
          viscousTransportedOperator_zero, hfo p ⟨hp.2.1, hp.2.2⟩]
        norm_num)
      (fun p _ ht => sub_nonpos.mpr (hft p ht))
      (fun p _ hf => by
        change p.position ∈ frontier (movingDomain (wholeSpace 1) (fun _ => 0) p.time) at hf
        rw [movingDomain_wholeSpace, frontier_univ] at hf
        exact False.elim hf)) p₀ ⟨le_rfl, hp₀.le, by
      change p₀.position ∈ closure (movingDomain (wholeSpace 1) (fun _ => 0) p₀.time)
      rw [movingDomain_wholeSpace, closure_univ]; trivial⟩
  have h2 := hcmp (fun p => -v p) hclosed.neg (fun p hp => (hvr p hp).neg)
    (fun p hp => by
      have hh := viscousTransportedOperator_const_mul
        (B := evolutionCoefficient A.a) (b := identityDrift 1) (ε := 0) (-1) (hvr p hp)
      rw [viscousTransportedOperator_zero, viscousTransportedOperator_zero,
        hvop p hp, mul_zero] at hh
      simpa using hh)
    (fun p ht => (neg_le_abs _).trans (hvterm p ht))
    (fun p hp => by rw [abs_neg]; exact hbound p hp)
  exact abs_le.mpr ⟨by linarith, hcmp v hclosed hvr hvop (fun p ht => (le_abs_self _).trans (hvterm p ht)) hbound⟩

/-- The actual signed Green potential of a smooth test is its value minus its
actual terminal-kernel value. The forcing is its literal kinetic operator. -/
theorem fullspace_green_terminal_error_smooth_datum {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E) (T : ℝ) (f : Point → ℝ) (hf : ContDiff ℝ 2 (f ∘ evolutionHomeomorph 1)) (Cf M : ℝ) (hM : 0 ≤ M) (hfb : ∀ p, |f p| ≤ Cf) (hLf : ∀ p, |transportedForwardOperator (evolutionCoefficient A.a)
      (identityDrift 1) f p| ≤ M) (F : BoundedBorel (EvolutionAmbientState 1)) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (δ : ℝ) (hFt : ∀ p, p.time = T → |f p - F (p.position, p.velocity)| ≤ δ) (p : Point) (hp : p.time < T):
    |duhamelPotential E.2 T
      ((evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T).indicator
        (fun q => -transportedForwardOperator (evolutionCoefficient A.a)
          (identityDrift 1) f q)) p -
      (f p - ∫ x, F x ∂E.2.master
        (wholeSpaceQuery p.time T hp.le p.position p.velocity))| ≤ δ := by
  obtain ⟨u, hu, hr⟩ := fullspace_bounded_smooth_solution A E hE T F hF
  let D := evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T
  let g := D.indicator (fun q => -transportedForwardOperator (evolutionCoefficient A.a)
    (identityDrift 1) f q)
  have hD : IsOpen D := isOpen_duhamelCylinder
    (isOpen_of_isAdmissibleEvolutionDomain autonomousWholeDomain_admissible)
    continuous_const T
  have hus : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ evolutionHomeomorph 1)
      (evolutionHomeomorph 1 ⁻¹' D) := by
    apply contDiffOn_comp_evolutionHomeomorph_iff.mpr
    rw [← evolutionPastInteriorRaw_eq_image]
    exact hu.2.2.1
  have hfc : Continuous f := by
    have he : f = (f ∘ evolutionHomeomorph 1) ∘ (evolutionHomeomorph 1).symm := by
      funext q; simp
    rw [he]
    exact hf.continuous.comp (evolutionHomeomorph 1).symm.continuous
  have hL : Continuous (transportedForwardOperator (evolutionCoefficient A.a)
      (identityDrift 1) f) := by
    convert ((continuous_transportedOperator_c2 A hf).comp
      (evolutionHomeomorph 1).symm.continuous) using 1
    funext q
    rw [Function.comp_apply,
      transportedOperator_comp hf.contDiffAt, Homeomorph.apply_symm_apply]
  have hgb (q : Point) : |g q| ≤ M := by
    by_cases hq : q ∈ D
    · simpa only [g, indicator_of_mem hq, abs_neg] using hLf q
    · simp only [g, indicator_of_notMem hq, abs_zero]; exact hM
  obtain ⟨Cu, -, hCu⟩ := hu.1
  have hwhole (q : Point) :
      q.position ∈ closure (movingDomain autonomousWholeDomain (fun _ => 0) q.time) := by
    change q.position ∈ closure (movingDomain (wholeSpace 1) (fun _ => 0) q.time)
    rw [movingDomain_wholeSpace, closure_univ]; trivial
  have hreg (q : Point) (hq : q ∈ D) :=
    IsSliceRegularAt.of_contDiffAt (by
      have hh := hf.contDiffAt.comp (q.time, q.position, q.velocity)
        (evolutionProdCLE 1).symm.contDiff.contDiffAt
      have he : (fun x => (f ∘ evolutionHomeomorph 1) ((evolutionProdCLE 1).symm x)) =
          rawLift f := by
        funext x
        simp [evolutionHomeomorph, rawLift, KineticPoint.homeomorphProd,
          KineticPoint.isometryEquivProd, KineticPoint.equivProd]
        rfl
      change ContDiffAt ℝ 2
        (fun x => (f ∘ evolutionHomeomorph 1) ((evolutionProdCLE 1).symm x))
        (q.time, q.position, q.velocity) at hh
      rwa [he] at hh)
  have hureg (q : Point) (hq : q ∈ D) :=
    reconstruction_slice_regular_of_contDiffOn hD hus q hq
  have hgreen := fullspace_green_terminal_error A E hE T (fun q => f q - u q) g
    (hf.contDiffOn.sub (hus.of_le (by simp))) (hfc.continuousOn.sub hu.2.1) (hL.neg.measurable.indicator hD.measurableSet) (Cf + Cu) M hM
    (fun q hq => (abs_sub _ _).trans
      (add_le_add (hfb q) (hCu q ⟨hq, hwhole q⟩))) hgb
    (fun q hq => indicator_of_notMem (fun hh => (not_lt_of_ge hq) hh.1) _)
    δ (fun q hq => by
      rw [hu.2.2.2.2.1 q ⟨hq, by tauto⟩]
      exact hFt q hq)
    (fun q hq => by
      have hqd : q ∈ D := ⟨hq, by
        change q.position ∈ movingDomain (wholeSpace 1) (fun _ => 0) q.time
        rw [movingDomain_wholeSpace]; trivial⟩
      rw [← viscousTransportedOperator_zero,
        viscousTransportedOperator_sub (hreg q hqd) (hureg q hqd),
        viscousTransportedOperator_zero, viscousTransportedOperator_zero,
        hu.2.2.2.1 q hqd, sub_zero]
      dsimp only [g]
      rw [indicator_of_mem hqd, neg_neg]) p hp
  have hrepr := hr (wholeSpaceQuery p.time T hp.le p.position p.velocity) rfl
  change u p = _ at hrepr
  rwa [hrepr] at hgreen

/-- A bounded C² test with uniformly continuous terminal datum obeys the exact actual
Green identity. Smoothness of the terminal datum is discharged by uniform approximation. -/
theorem fullspace_green_terminal_c2 {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E) (T : ℝ) (f : Point → ℝ) (hf : ContDiff ℝ 2 (f ∘ evolutionHomeomorph 1)) (Cf M : ℝ) (hM : 0 ≤ M) (hfb : ∀ p, |f p| ≤ Cf) (hLf : ∀ p, |transportedForwardOperator (evolutionCoefficient A.a)
      (identityDrift 1) f p| ≤ M) (F : BoundedBorel (EvolutionAmbientState 1)) (hF : UniformContinuous F) (hFt : ∀ p, p.time = T → f p = F (p.position, p.velocity)) (p : Point) (hp : p.time < T):
    duhamelPotential E.2 T
      ((evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T).indicator
        (fun q => -transportedForwardOperator (evolutionCoefficient A.a)
          (identityDrift 1) f q)) p =
      f p - ∫ x, F x ∂E.2.master
        (wholeSpaceQuery p.time T hp.le p.position p.velocity) := by
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hεp (n : ℕ) : 0 < ε n := by positivity
  have hε1 (n : ℕ) : ε n ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose G hGs hGa using fun n => hF.exists_contDiff_dist_le (hεp n)
  obtain ⟨C, hC, hCb⟩ := F.exists_bound
  have hGb (n : ℕ) (x : EvolutionAmbientState 1) : |G n x| ≤ C + 1 := by
    have hh := hGa n x
    rw [Real.dist_eq] at hh
    grind
  let Fn (n : ℕ) : BoundedBorel (EvolutionAmbientState 1) :=
    ⟨G n, (hGs n).continuous.measurable,
      ⟨C + 1, by positivity, hGb n⟩⟩
  let μ := E.2.master (wholeSpaceQuery p.time T hp.le p.position p.velocity)
  have : IsFiniteMeasure μ := ⟨(E.2.mass_le_one _).trans_lt ENNReal.one_lt_top⟩
  have hGl (x : EvolutionAmbientState 1) : Tendsto (fun n => G n x) atTop (𝓝 (F x)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hεlim
    rw [Real.norm_eq_abs]
    simpa [Real.dist_eq] using (hGa n x).le
  have hIl : Tendsto (fun n => ∫ x, Fn n x ∂μ) atTop (𝓝 (∫ x, F x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C + 1)
      (fun n => (Fn n).measurable.aestronglyMeasurable) (integrable_const _)
    · aesop
    · exact Eventually.of_forall hGl
  let V := duhamelPotential E.2 T
    ((evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T).indicator
      (fun q => -transportedForwardOperator (evolutionCoefficient A.a)
        (identityDrift 1) f q)) p
  have herr (n : ℕ) : |V - (f p - ∫ x, Fn n x ∂μ)| ≤ ε n := by
    apply fullspace_green_terminal_error_smooth_datum A E hE T f hf
      Cf M hM hfb hLf (Fn n) (hGs n) (ε n) ?_ p hp
    intro q hq
    rw [hFt q hq, abs_sub_comm]
    exact (hGa n _).le
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_tendsto_of_tendsto' ((tendsto_const_nhds.sub
      (tendsto_const_nhds.sub hIl)).abs) hεlim herr))

/-- Compact C² spatial tests obey the actual full-space Green identity.
Size and operator bounds are derived, and no Green identity is assumed. -/
theorem fullspace_green_spatial_compact_c2 {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E) (T : ℝ) (F : BoundedBorel (EvolutionAmbientState 1)) (hF : ContDiff ℝ 2 F) (hc : HasCompactSupport F) (p : Point) (hp : p.time < T):
    duhamelPotential E.2 T
      ((evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T).indicator
        (fun q => -transportedForwardOperator (evolutionCoefficient A.a)
          (identityDrift 1) (fun q => F (q.position, q.velocity)) q)) p =
      F (p.position, p.velocity) - ∫ x, F x ∂E.2.master
        (wholeSpaceQuery p.time T hp.le p.position p.velocity) := by
  let f := fun q : Point => F (q.position, q.velocity)
  let π := fun x => (diffusedCoord 1 x, transportedCoord 1 x)
  let fraw := fun x => F (π x)
  have hfraw := hF.comp
    ((diffusedCoord 1).contDiff.prodMk (transportedCoord 1).contDiff)
  have hfeq : f ∘ evolutionHomeomorph 1 = fraw := by
    rfl
  let H := fun x : EvolutionAmbientState 1 =>
    transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) f ⟨0, x.1, x.2⟩
  obtain ⟨hHc, hHk⟩ := compact_spatial_generator A F hF hc
  have hstation (q : Point) :
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) f q =
        H (q.position, q.velocity) := by
    have ht (z : Point) : kineticTimeDerivative f z = 0 := deriv_const z.time (F (z.position, z.velocity))
    dsimp only [H]
    rw [transportedForwardOperator_apply, transportedForwardOperator_apply, ht, ht]
    rfl
  obtain ⟨M, hMb⟩ := hHc.bounded_above_of_compact_support hHk
  obtain ⟨C, -, hCb⟩ := F.exists_bound
  exact fullspace_green_terminal_c2 A E hE T f
    (by rw [hfeq]; exact hfraw) C (max M 0) (le_max_right _ _) (fun q => hCb _)
    (fun q => by
      rw [hstation]
      exact (hMb _).trans (le_max_left _ _)) F (hc.uniformContinuous_of_continuous hF.continuous)
    (fun _ _ => rfl) p hp

/-- An integrable stationary test has the actual occupation measure as its Duhamel integral. -/
theorem duhamelPotential_physical_occupation (E : FullSpaceEvolution) (z : Z) (T : ℝ)
    (g : Z → ℝ) (hg : Measurable g)
    (hgi : Integrable g (physicalOccupationMeasure E z T)) :
    duhamelPotential E.2 T
      ((evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T).indicator
        (fun q => g (nativeToXV (q.position, q.velocity))))
      ⟨0, fun _ => z.2, fun _ => z.1⟩ =
      ∫ w, g w ∂physicalOccupationMeasure E z T := by
  -- Integrable signed occupation tests equal the actual iterated kernel integral.
  have physicalOccupationMeasure_integral : (∫ w, g w ∂physicalOccupationMeasure E z T) =
        ∫ t in Ioc 0 T, ∫ w, g w ∂kernelXV E (Real.toNNReal t) z := by
    rw [physicalOccupationMeasure, Measure.comp_eq_comp_const_apply] at hgi ⊢
    simpa [Kernel.const_apply, physicalElapsedKernel, Kernel.coe_mk] using
      ProbabilityTheory.Kernel.integral_comp hgi
  -- Stationary Duhamel potentials are literal iterated physical kernel integrals.
  have duhamelPotential_physical : duhamelPotential E.2 T
        ((evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T).indicator
          (fun q => g (nativeToXV (q.position, q.velocity))))
        ⟨0, fun _ => z.2, fun _ => z.1⟩ =
        ∫ t in Ioc 0 T, ∫ w, g w ∂kernelXV E (Real.toNNReal t) z := by
    apply setIntegral_congr_ae measurableSet_Ioc
    filter_upwards [volume.ae_ne T] with t ht hmem
    -- On the open source time interval, the stationary source integral is the physical kernel
    -- action.
    rw [duhamelIntegrand, dite_eq_left ⟨hmem.1.le, by simp [movingDomain, autonomousWholeDomain,
      translateSet]⟩, duhamelSourceIntegral]
    rw [kernelXV, integral_map nativeToXV_measurable.aemeasurable hg.aestronglyMeasurable]
    have hq : ⟨(0, (t, ((fun _ => z.2), (fun _ => z.1)))),
        hmem.1.le, by simp [movingDomain, autonomousWholeDomain, translateSet], by trivial⟩ =
        wholeQuery (Real.toNNReal t) z := by
      apply Subtype.ext
      simp [wholeQuery, wholeSpaceQuery, Real.coe_toNNReal t hmem.1.le]
    rw [← hq]
    apply integral_congr_ae
    filter_upwards with w
    rw [indicator_of_mem]
    exact ⟨(lt_of_le_of_ne hmem.2 ht), by simp [movingDomain, autonomousWholeDomain]⟩
  rw [duhamelPotential_physical,
    ← physicalOccupationMeasure_integral]

/-- Compact physical C² tests satisfy the actual occupation Green identity.
The source term and terminal kernel use the same explicit native-to-physical exchange. -/
theorem fullspace_physical_green_compact_c2 {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E) (f : Z → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (z : Z) (T : NNReal) (hT : 0 < (T : ℝ)):
    (∫ w, physicalSpatialOperator A.a f w ∂physicalOccupationMeasure E z T) =
      (∫ w, f w ∂kernelXV E T z) - f z := by
  let F := physicalCompactDatum f hf.continuous hc
  have hh := fullspace_green_spatial_compact_c2 A E hE T F
    (physicalCompactDatum_contDiff f hf hc) (physicalCompactDatum_hasCompactSupport f _ hc)
    ⟨0, fun _ => z.2, fun _ => z.1⟩ hT
  have heSource :
      ((evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T).indicator
        (fun q => -transportedForwardOperator (evolutionCoefficient A.a)
          (identityDrift 1) (fun q => F (q.position, q.velocity)) q)) =
      ((evolutionPastOpenCylinder autonomousWholeDomain (fun _ => 0) T).indicator
        (fun q => -physicalSpatialOperator A.a f (nativeToXV (q.position, q.velocity)))) := by
    congr 1
    funext q
    exact congrArg Neg.neg (physicalSpatialOperator_eq_native A.a f q)
  rw [heSource, duhamelPotential_physical_occupation E z T
    (fun w => -physicalSpatialOperator A.a f w) (physicalSpatialOperator_continuous_compact A f hf hc).1.measurable.neg (physicalSpatialOperator_occupation_integrable A f hf hc E z T).neg,
    integral_neg] at hh
  have heTerminal := integral_map nativeToXV_measurable.aemeasurable
    (hf.continuous.measurable.aestronglyMeasurable (μ := kernelXV E T z))
  change (∫ w, f w ∂kernelXV E T z) =
    ∫ x, f (nativeToXV x) ∂E.2.master (wholeQuery T z) at heTerminal
  change -(∫ w, physicalSpatialOperator A.a f w ∂physicalOccupationMeasure E z T) =
    f z - ∫ x, f (nativeToXV x) ∂E.2.master (wholeQuery T z) at hh
  linarith

/-- The two scalar derivative bounds are fixed before any coefficient or spatial scale. -/
theorem barrierCutoff_derivative_bounds : ∃ D1 D2 , 0 ≤ D1 ∧ 0 ≤ D2 ∧
    (∀ x, |deriv barrierCutoff x| ≤ D1) ∧
    (∀ x, |deriv (deriv barrierCutoff) x| ≤ D2) := by
  obtain ⟨_, D1, D2, _, hD1, hD2, _, h1, h2⟩ := barrier_kernel_uniform_bounds
    barrierCutoff (barrierCutoff_contDiff.of_le (by simp)) barrierCutoffBump.hasCompactSupport
  grind

/-- The cutoff and both actual derivatives vanish outside its outer interval. -/
theorem barrierCutoff_zero_jets {x : ℝ} (hx : 2 < |x|) :
    barrierCutoff x = 0 ∧ deriv barrierCutoff x = 0 ∧
      deriv (deriv barrierCutoff) x = 0 := by
  have hn : x ∉ tsupport barrierCutoff := by
    rw [barrierCutoff, barrierCutoffBump.tsupport_eq]
    aesop
  exact ⟨image_eq_zero_of_notMem_tsupport hn, deriv_of_notMem_tsupport hn,
    deriv_of_notMem_tsupport (fun h => hn (tsupport_deriv_subset h))⟩

/-- Multiplication by the literal kinetic rectangle produces a compact physical test. -/
theorem barrierRectCutoff_hasCompactSupport (Y R : ℝ) (hR : 0 < R) (f : ℝ × ℝ → ℝ) :
    HasCompactSupport (fun z => barrierRectCutoff Y R z * f z) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := Y - 2 * R ^ 3) (b := Y + 2 * R ^ 3)).prod
      (isCompact_Icc ))
  intro z hz
  by_contra hn
  have hlarge : 2 < |(z.1 - Y) / R ^ 3| ∨ 2 < |z.2 / R| := by
    by_contra hh
    push Not at hh
    apply hn
    have hxb := abs_le.mp ((div_le_iff₀ (pow_pos hR 3)).mp
      (by simpa [abs_div, abs_of_pos (pow_pos hR 3)] using hh.1))
    exact ⟨⟨by linarith, by linarith⟩, abs_le.mp ((div_le_iff₀ hR).mp
      (by simpa [abs_div, abs_of_pos hR] using hh.2))⟩
  apply hz
  rcases hlarge with hx | hv
  · simp [barrierRectCutoff, (barrierCutoff_zero_jets hx).1, zero_mul]
  · simp [barrierRectCutoff, (barrierCutoff_zero_jets hv).1, mul_zero]

/-- The literal rectangular cutoff preserves joint C² regularity. -/
theorem barrierRectCutoff_contDiff (Y R : ℝ) (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (fun z => barrierRectCutoff Y R z * f z) := by
  have hc : ContDiff ℝ 2 barrierCutoff := barrierCutoff_contDiff.of_le (by simp)
  exact ((hc.comp ((contDiff_fst.sub contDiff_const).div_const (R ^ 3))).mul
    (hc.comp (contDiff_snd.div_const R))).mul hf

/-- Product of scalar position and velocity cutoffs with a physical test function. -/
def spatialCutoffTest (chi psi : ℝ → ℝ) (phi : Point → ℝ) (p : Point) : ℝ :=
  chi (p.position 0)*psi (p.velocity 0)*phi p

/-- Scalar second-derivative Leibniz rule for C² factors. -/
theorem second_deriv_product (f g : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (v : ℝ) :
    deriv (deriv (fun w => f w*g w)) v =
      deriv (deriv f) v*g v+2*deriv f v*deriv g v+f v*deriv (deriv g) v := by
  have hd := hf.differentiable (by norm_num)
  have he := hg.differentiable (by norm_num)
  have heq : deriv (fun w => f w*g w) =
      fun w => deriv f w*g w+f w*deriv g w := by
    funext w
    exact deriv_fun_mul (hd w) (he w)
  have h₁ : DifferentiableAt ℝ (fun w => deriv f w*g w) v :=
    (hf.differentiable_deriv_two v).mul (he v)
  have h₂ : DifferentiableAt ℝ (fun w => f w*deriv g w) v :=
    (hd v).mul (hg.differentiable_deriv_two v)
  rw [heq, deriv_fun_add h₁ h₂,
    deriv_fun_mul (hf.differentiable_deriv_two v) (he v),
    deriv_fun_mul (hd v) (hg.differentiable_deriv_two v)]
  ring

/-- Exact physical cutoff product rule, with only the actual slice regularity. -/
theorem spatialCutoffTest_operator (a : ℝ → ℝ → ℝ) (chi psi : ℝ → ℝ)
    (hchi : ContDiff ℝ 2 chi) (hpsi : ContDiff ℝ 2 psi)
    (phi : Point → ℝ) (p : Point)
    (ht : DifferentiableAt ℝ (fun t => phi ⟨t, p.position, p.velocity⟩) p.time)
    (hx : DifferentiableAt ℝ (fun x => phi ⟨p.time, fun _ => x, p.velocity⟩)
      (p.position 0))
    (hv : ContDiff ℝ 2 (fun v => phi ⟨p.time, p.position, fun _ => v⟩)) :
    forwardScalarOperator a (spatialCutoffTest chi psi phi) p =
      chi (p.position 0)*psi (p.velocity 0)*forwardScalarOperator a phi p+
      p.velocity 0*deriv chi (p.position 0)*psi (p.velocity 0)*phi p+
      a (p.position 0) (p.velocity 0)*chi (p.position 0)*
        deriv (deriv psi) (p.velocity 0)*phi p+
      2*a (p.position 0) (p.velocity 0)*chi (p.position 0)*deriv psi (p.velocity 0)*
        kineticVelocityGradient phi p 0 := by
  have hc := hchi.differentiable (by norm_num)
  have htime : kineticTimeDerivative (spatialCutoffTest chi psi phi) p =
      chi (p.position 0)*psi (p.velocity 0)*kineticTimeDerivative phi p := by
    change deriv (fun t => (chi (p.position 0)*psi (p.velocity 0))*
      phi ⟨t, p.position, p.velocity⟩) p.time = _
    exact deriv_const_mul _ ht
  have hposition : kineticPositionGradient (spatialCutoffTest chi psi phi) p 0 =
      deriv chi (p.position 0)*psi (p.velocity 0)*phi p+
        chi (p.position 0)*psi (p.velocity 0)*kineticPositionGradient phi p 0 := by
    rw [kineticPositionGradient_scalar, kineticPositionGradient_scalar]
    change deriv (fun x => (chi x*psi (p.velocity 0))*
      phi ⟨p.time, fun _ => x, p.velocity⟩) (p.position 0) = _
    rw [deriv_fun_mul ((hc _).mul_const _) hx, deriv_mul_const (hc _) _]
    have he : phi ⟨p.time, fun _ => p.position 0, p.velocity⟩ = phi p := by
      congr 1
      ext i
      · rfl
      · rw [Fin.eq_zero i]
      · rfl
    simp_all
  have hvelocity : kineticVelocityHessian (spatialCutoffTest chi psi phi) p 0 0 =
      chi (p.position 0)*
        (deriv (deriv psi) (p.velocity 0)*phi p+
          2*deriv psi (p.velocity 0)*kineticVelocityGradient phi p 0+
          psi (p.velocity 0)*kineticVelocityHessian phi p 0 0) := by
    rw [kineticVelocityHessian_scalar, kineticVelocityHessian_scalar,
      kineticVelocityGradient_scalar]
    have he : (fun v => spatialCutoffTest chi psi phi
        ⟨p.time, p.position, fun _ => v⟩) =
        fun v => chi (p.position 0)*(psi v*phi ⟨p.time, p.position, fun _ => v⟩) := by
      funext v
      dsimp [spatialCutoffTest]
      ring
    rw [he, deriv_const_mul_field', deriv_const_mul_field,
      second_deriv_product psi _ hpsi hv]
    have he' : phi ⟨p.time, p.position, fun _ => p.velocity 0⟩ = phi p := by
      congr 1
      ext i
      · rfl
      · rfl
      · rw [Fin.eq_zero i]
    simp_all
  dsimp [forwardScalarOperator]
  grind

/-- The second derivative has the exact inverse-square radius factor. -/
theorem scaledScalarCutoff_second_deriv (chi : ℝ → ℝ) (hchi : ContDiff ℝ 2 chi)
    {R : ℝ} (hR : R ≠ 0) (s : ℝ) :
    deriv (deriv (scaledScalarCutoff chi R)) s = deriv (deriv chi) (s/R)/R^2 := by
  have he : deriv (scaledScalarCutoff chi R) = fun t => deriv chi (t/R)/R := by
    funext t
    exact scaledScalarCutoff_deriv chi hchi R t
  rw [he]
  have hd : deriv (fun t => deriv chi (t/R)/R) s =
      (deriv (deriv chi) (s/R)*(1/R))/R := by
    simpa using (((hchi.differentiable_deriv_two (s/R)).hasDerivAt.comp s ((hasDerivAt_id s).div_const R)).div_const R).deriv
  grind

/-- Centering the position cutoff changes no derivative scale. -/
theorem barrier_position_cutoff_deriv (Y R x : ℝ) :
    deriv (fun X => barrierCutoff ((X - Y) / R ^ 3)) x =
      deriv barrierCutoff ((x - Y) / R ^ 3) / R ^ 3 := by
  simpa [div_eq_mul_inv, Function.comp_def, id_eq] using ((barrierCutoff_contDiff.differentiable (by simp) ((x - Y) / R ^ 3)).hasDerivAt.comp x (((hasDerivAt_id x).sub_const Y).div_const (R ^ 3))).deriv

/-- The literal error is exactly the generator product rule for a joint C² physical test. -/
theorem barrierRectError_eq_operator (a : ℝ → ℝ → ℝ) (f : Z → ℝ)
    (hf : ContDiff ℝ 2 f) (Y R : ℝ) (hR : 0 < R) (z : Z) :
    physicalSpatialOperator a (fun w => barrierRectCutoff Y R w * f w) z =
      barrierRectCutoff Y R z * physicalSpatialOperator a f z + barrierRectError a f Y R z := by
  let chi := fun X => barrierCutoff ((X - Y) / R ^ 3)
  let psi := scaledScalarCutoff barrierCutoff R
  let Phi := fun p : Point => f (p.position 0, p.velocity 0)
  let p : Point := ⟨0, fun _ => z.1, fun _ => z.2⟩
  have hc : ContDiff ℝ 2 barrierCutoff := barrierCutoff_contDiff.of_le (by simp)
  have ht : DifferentiableAt ℝ (fun t => Phi ⟨t, p.position, p.velocity⟩) p.time := by
    change DifferentiableAt ℝ (fun _ => f z) 0
    exact differentiableAt_const _
  -- Scalar rescaling preserves C² regularity.
  have hh := spatialCutoffTest_operator a chi psi (hc.comp ((contDiff_id.sub contDiff_const).div_const _)) (hc.comp (contDiff_id.div_const R)) Phi p ht ((hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) z.1) (hf.comp (contDiff_const.prodMk contDiff_id))
  have he : spatialCutoffTest chi psi Phi =
      fun q : Point => (fun w => barrierRectCutoff Y R w * f w)
        (q.position 0, q.velocity 0) := rfl
  rw [he, ← physicalSpatialOperator_eq_forward a
    (fun w => barrierRectCutoff Y R w * f w) p] at hh
  rw [← physicalSpatialOperator_eq_forward a f p, kineticVelocityGradient_scalar] at hh
  rw [barrier_position_cutoff_deriv, scaledScalarCutoff_second_deriv _ hc hR.ne',
    scaledScalarCutoff_deriv _ hc] at hh
  simpa [psi, barrierRectCutoff, barrierRectError, scaledScalarCutoff, Prod.mk.eta,
    add_assoc] using hh

/-- Bound the three product-error terms from scalar cutoff and barrier bounds. -/
theorem cutoff_error_abs_le (a Lam v chi psi dx dv dvv phi phiv DX DV DVV B0 B1 : ℝ)
    (ha : 0 ≤ a) (haL : a ≤ Lam) (hc : |chi| ≤ 1) (hp : |psi| ≤ 1)
    (hx : |dx| ≤ DX) (hv : |dv| ≤ DV) (hvv : |dvv| ≤ DVV)
    (hb : |phi| ≤ B0) (hbv : |phiv| ≤ B1) :
    |v*dx*psi*phi+a*chi*dvv*phi+2*a*chi*dv*phiv| ≤
      |v| *DX*B0+Lam*DVV*B0+2*Lam*DV*B1 := by
  have hDX := (abs_nonneg dx).trans hx
  have hDV := (abs_nonneg dv).trans hv
  have hDVV := (abs_nonneg dvv).trans hvv
  have hLam := ha.trans haL
  have ha' : |a| ≤ Lam := by grind
  have h₁ : |v*dx*psi*phi| ≤ |v| *DX*B0 := by
    simp
    calc
      _ ≤ |v| *DX*1*B0 := by gcongr
      _ = _ := by ring
  have h₂ : |a*chi*dvv*phi| ≤ Lam*DVV*B0 := by
    simp
    calc
      _ ≤ Lam*1*DVV*B0 := by gcongr
      _ = _ := by ring
  have h₃ : |2*a*chi*dv*phiv| ≤ 2*Lam*DV*B1 := by
    simp
    calc
      _ ≤ 2*Lam*1*DV*B1 := by gcongr
      _ = _ := by ring
  grind

/-- The actual cutoff error vanishes outside the same physical rectangle. -/
theorem barrierRectError_zero_outside (a : ℝ → ℝ → ℝ) (f : Z → ℝ) (Y R : ℝ) (z : Z)
    (hz : 2 < |(z.1 - Y) / R ^ 3| ∨ 2 < |z.2 / R|) :
    barrierRectError a f Y R z = 0 := by
  rcases hz with hx | hv
  · obtain ⟨h0, h1, _⟩ := barrierCutoff_zero_jets hx
    simp [barrierRectError, h0, h1, zero_div, mul_zero, zero_mul, add_zero]
  · obtain ⟨h0, h1, h2⟩ := barrierCutoff_zero_jets hv
    simp [barrierRectError, h0, h1, h2, zero_div, mul_zero, zero_mul, add_zero]

/-- The three actual errors have an explicit uniform inverse-radius bound.
Only the coefficient value, the coordinate modulus and the actual first velocity jet enter. -/
theorem barrierRectError_quantitative (a : ℝ → ℝ → ℝ) (f : Z → ℝ)
    (Lam alpha D Bv D1 D2 Y R : ℝ)
    (hLam : 0 ≤ Lam) (ha : 0 ≤ alpha) (ha1 : alpha ≤ 1)
    (hD : 0 ≤ D) (hBv : 0 ≤ Bv) (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2)
    (hm : ∀ z w , |f z - f w| ≤
      D * (|z.1 - w.1| ^ (alpha / 3) + |z.2 - w.2| ^ alpha))
    (hbv : ∀ z : Z, |deriv (fun v => f (z.1, v)) z.2| ≤ Bv)
    (hb1 : ∀ x, |deriv barrierCutoff x| ≤ D1)
    (hb2 : ∀ x, |deriv (deriv barrierCutoff) x| ≤ D2)
    (hR : 1 ≤ R) (z : Z) (haz : 0 ≤ a z.1 z.2) (haL : a z.1 z.2 ≤ Lam) :
    |barrierRectError a f Y R z| ≤
      ((2 * D1 + Lam * D2) * (|f (Y, 0)| + 4 * D) + 2 * Lam * D1 * Bv) / R := by
  have hR0 := lt_of_lt_of_le zero_lt_one hR
  by_cases hx : |(z.1 - Y) / R ^ 3| ≤ 2
  swap
  · rw [barrierRectError_zero_outside a f Y R z (Or.inl (lt_of_not_ge hx)), abs_zero]
    positivity
  by_cases hv : |z.2 / R| ≤ 2
  swap
  · rw [barrierRectError_zero_outside a f Y R z (Or.inr (lt_of_not_ge hv)), abs_zero]
    positivity
  have hvp := (div_le_iff₀ hR0).mp
    (by simpa [abs_div, abs_of_pos hR0] using hv)
  let B := |f (Y, 0)| + 4 * D
  have hχ (x : ℝ) : |barrierCutoff x| ≤ 1 := by
    rw [abs_of_nonneg (barrierCutoff_bounds x).1]
    exact (barrierCutoff_bounds x).2
  have hdx : |deriv barrierCutoff ((z.1 - Y) / R ^ 3) / R ^ 3| ≤ D1 / R ^ 3 := by
    rw [abs_div, abs_of_pos (pow_pos hR0 3)]
    exact div_le_div_of_nonneg_right (hb1 _) (pow_nonneg hR0.le 3)
  have hdv : |deriv barrierCutoff (z.2 / R) / R| ≤ D1 / R := by
    rw [abs_div, abs_of_pos hR0]
    exact div_le_div_of_nonneg_right (hb1 _) hR0.le
  have hdvv : |deriv (deriv barrierCutoff) (z.2 / R) / R ^ 2| ≤ D2 / R ^ 2 := by
    rw [abs_div, abs_of_pos (pow_pos hR0 2)]
    exact div_le_div_of_nonneg_right (hb2 _) (pow_nonneg hR0.le 2)
  -- A coordinate modulus gives a linear majorant on the kinetic rectangle.
  -- The barrier degree is sublinear, so this bound is sufficient for errors of order R⁻¹.
  have hh := cutoff_error_abs_le (a z.1 z.2) Lam z.2
    (barrierCutoff ((z.1 - Y) / R ^ 3)) (barrierCutoff (z.2 / R))
    (deriv barrierCutoff ((z.1 - Y) / R ^ 3) / R ^ 3)
    (deriv barrierCutoff (z.2 / R) / R) (deriv (deriv barrierCutoff) (z.2 / R) / R ^ 2)
    (f z) (deriv (fun v => f (z.1, v)) z.2) (D1 / R ^ 3) (D1 / R) (D2 / R ^ 2)
    (B * R) Bv haz haL (hχ _) (hχ _) hdx hdv hdvv (by
        have hh := hm z (Y, 0)
        simp at hh
        -- The homogeneous position power on a cutoff rectangle is at most twice the radius.
        have hpx := by
          have he : ((2 * R) ^ 3) ^ (alpha / 3) = (2 * R) ^ alpha := by
            rw [← Real.rpow_natCast_mul (by positivity)]
            congr 1
            ring
          exact ((Real.rpow_le_rpow (abs_nonneg (z.1 - Y)) (((div_le_iff₀ (pow_pos hR0 3)).mp
          (by simpa [abs_div, abs_of_pos (pow_pos hR0 3)] using hx)).trans (by grind)) (by linarith)).trans_eq he).trans
            (Real.rpow_le_self_of_one_le (by linarith) ha1)
        -- The velocity power on a cutoff rectangle is at most twice the radius.
        have hpv := (Real.rpow_le_rpow (abs_nonneg (z.2)) hvp ha).trans
            (Real.rpow_le_self_of_one_le (by linarith) ha1)
        have hbound : |f z - f (Y, 0)| ≤ D * (4 * R) :=
          hh.trans (mul_le_mul_of_nonneg_left (by linarith) hD)
        have hcenter : |f (Y, 0)| ≤ |f (Y, 0)| * R := by
          simpa using mul_le_mul_of_nonneg_left hR (abs_nonneg (f (Y, 0)))
        grind) (hbv z)
  apply hh.trans
  calc
    _ ≤ (2 * R) * (D1 / R ^ 3) * (B * R) + Lam * (D2 / R ^ 2) * (B * R) +
        2 * Lam * (D1 / R) * Bv := by gcongr
    _ = _ := by dsimp only [B]; field_simp

end KineticAleksandrovChallenge
