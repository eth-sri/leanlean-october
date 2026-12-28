module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Evolution.KineticAffineScalingPointPointInv
public import HypoellipticAleksandrov.Occupation.VariationLeRemainderAddOfCancellation
public import HypoellipticAleksandrov.Decay.InfinityBarrier
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Decay.StationaryPhaseLocalization
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.FieldSimp
public import Mathlib.MeasureTheory.Measure.Module
public import HypoellipticAleksandrov.Decay.VecDotMulVecLowerOfLoewner
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import HypoellipticAleksandrov.Evolution.IsOpenEvolutionPastOpenCylinder
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.Separation.Regular
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Tactic
public import HypoellipticAleksandrov.Holder.StackRelativePath
public import HypoellipticAleksandrov.Evolution.DifferentiableAtDiffusionField
public import HypoellipticAleksandrov.Decay.RetentionProfile
public import HypoellipticAleksandrov.Decay.ComparisonClosureForwardCylinderEq
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology NNReal MatrixOrder BigOperators Convolution ENNReal

namespace KineticAleksandrovChallenge

/-- The two actual corridor phases remain in quarter-width strips after continuation. -/
theorem block_continued_phase_error {d : ℕ} (lam Lam m Lb Cstar σ : ℝ) (D : Set (Vec d)) (B : CoefficientField d) (b : Vec d → Vec d) (hsetting : SourceSetting lam Lam m Lb D B b) (ξ v0 z0 : Vec d) (hξ : vecNormSq ξ = 1) (γ1 γ2 : ℝ → Vec d) (hγ1 : IsContinuousPiecewiseC1 γ1) (hγ2 : IsContinuousPiecewiseC1 γ2) (hphase : phaseCenter ξ b γ2 σ (σ + blockL0 m) -
      phaseCenter ξ b γ1 σ (σ + blockL0 m) = Real.pi) (S1 : TerminalOperatorFamily (euclideanBall 0 (blockEta m Lb)) γ1) (K1 : MovingFiberKernel (euclideanBall 0 (blockEta m Lb)) γ1) (S2 : TerminalOperatorFamily (euclideanBall 0 (blockEta m Lb)) γ2) (K2 : MovingFiberKernel (euclideanBall 0 (blockEta m Lb)) γ2) (S0 : TerminalOperatorFamily (euclideanBall v0 (4 * blockRho Lb)) stationary) (K0 : MovingFiberKernel (euclideanBall v0 (4 * blockRho Lb)) stationary) (hreal1 : RealizesTerminalEvolution (euclideanBall 0 (blockEta m Lb)) γ1
      (isOpen_euclideanBall 0 (blockEta m Lb)).measurableSet
      (zIndependentCoefficient B) b S1 K1) (hreal2 : RealizesTerminalEvolution (euclideanBall 0 (blockEta m Lb)) γ2
      (isOpen_euclideanBall 0 (blockEta m Lb)).measurableSet
      (zIndependentCoefficient B) b S2 K2) (hreal0 : RealizesTerminalEvolution (euclideanBall v0 (4 * blockRho Lb)) stationary
      (isOpen_euclideanBall v0 (4 * blockRho Lb)).measurableSet
      (zIndependentCoefficient B) b S0 K0) (q1 : EvolutionQuery (euclideanBall 0 (blockEta m Lb)) γ1) (q2 : EvolutionQuery (euclideanBall 0 (blockEta m Lb)) γ2) (hq1 : q1.1 = (σ, σ + blockL0 m, v0, z0)) (hq2 : q2.1 = (σ, σ + blockL0 m, v0, z0)) (R1 R2 : Measure (EvolutionState
      (euclideanBall v0 (4 * blockRho Lb)) stationary (σ + blockL0 m))) [IsFiniteMeasure R1] [IsFiniteMeasure R2] (hR1 : Measure.map Subtype.val R1 =
      ENNReal.ofReal (blockMass Cstar m Lb / (2 * (K1.master q1).real univ)) • K1.master q1) (hR2 : Measure.map Subtype.val R2 =
      ENNReal.ofReal (blockMass Cstar m Lb / (2 * (K2.master q2).real univ)) • K2.master q2) (hsT : σ + blockL0 m ≤ σ + blockTime m Lb) (E1 E2 F1 F2 : Measure (EvolutionAmbientState d)) (hE1 : ∀ A, MeasurableSet A → E1 A =
      ∫⁻ p, K0.master (movingQuery (σ + blockL0 m) (σ + blockTime m Lb)
        hsT p.1.1 p.1.2 p.2.1) A ∂ R1) (hE2 : ∀ A, MeasurableSet A → E2 A =
      ∫⁻ p, K0.master (movingQuery (σ + blockL0 m) (σ + blockTime m Lb)
        hsT p.1.1 p.1.2 p.2.1) A ∂ R2) (hF1 : F1 ≤ E1) (hF2 : F2 ≤ E2):
    let Φ1 := phaseCenter ξ b γ1 σ (σ + blockL0 m) +
      4 * blockRho Lb ^ 2 * vecDot ξ (b v0)
    let Φ2 := phaseCenter ξ b γ2 σ (σ + blockL0 m) +
      4 * blockRho Lb ^ 2 * vecDot ξ (b v0)
    Φ2 - Φ1 = Real.pi ∧
    (∀ᵐ x ∂E1, |phaseCoordinate ξ z0 x - Φ1| ≤ 1 / 4) ∧
    (∀ᵐ x ∂E2, |phaseCoordinate ξ z0 x - Φ2| ≤ 1 / 4) ∧
    (∀ᵐ x ∂F1, |phaseCoordinate ξ z0 x - Φ1| ≤ 1 / 4) ∧
    (∀ᵐ x ∂F2, |phaseCoordinate ξ z0 x - Φ2| ≤ 1 / 4) := by
  have hm := hsetting.2.2.1
  have hLb := hm.trans_le hsetting.2.2.2.1
  have hστ : σ ≤ σ + blockL0 m := le_add_of_nonneg_right (blockL0_pos hm).le
  have hsmall := add_le_add (Lb_mul_blockEta_mul_blockL0_le hm hLb)
    (sixteen_Lb_mul_blockRho_pow_three_le hLb)
  have hbound (γ : ℝ → Vec d) (hγ : IsContinuousPiecewiseC1 γ)
      (S : TerminalOperatorFamily (euclideanBall 0 (blockEta m Lb)) γ)
      (K : MovingFiberKernel (euclideanBall 0 (blockEta m Lb)) γ)
      (hreal : RealizesTerminalEvolution (euclideanBall 0 (blockEta m Lb)) γ
        (isOpen_euclideanBall 0 (blockEta m Lb)).measurableSet
        (zIndependentCoefficient B) b S K)
      (q : EvolutionQuery (euclideanBall 0 (blockEta m Lb)) γ)
      (hq : q.1 = (σ, σ + blockL0 m, v0, z0))
      (R : Measure (EvolutionState (euclideanBall v0 (4 * blockRho Lb))
        stationary (σ + blockL0 m))) [IsFiniteMeasure R]
      (hR : R.map Subtype.val =
        ENNReal.ofReal (blockMass Cstar m Lb / (2 * (K.master q).real univ)) • K.master q)
      (E : Measure (EvolutionAmbientState d))
      (hE : ∀ A, MeasurableSet A → E A =
        ∫⁻ p, K0.master (movingQuery (σ + blockL0 m) (σ + blockTime m Lb)
          hsT p.1.1 p.1.2 p.2.1) A ∂ R) :
      ∀ᵐ x ∂E, |phaseCoordinate ξ z0 x -
        (phaseCenter ξ b γ σ (σ + blockL0 m) +
          4 * blockRho Lb ^ 2 * vecDot ξ (b v0))| ≤ 1 / 4 := by
    have hv : v0 ∈ movingDomain (euclideanBall 0 (blockEta m Lb)) γ σ := by
      simpa [hq] using q.2.2.1
    have hq' : q = movingQuery σ (σ + blockL0 m) hστ v0 z0 hv := Subtype.ext hq
    have hphase := phase_localization d lam Lam m Lb D B b
      hsetting σ (σ + blockL0 m) (blockEta m Lb) 0 γ (blockEta_pos hm hLb) hγ.1 S K hreal ξ z0 v0 hξ hστ hv
    simp only [zero_add] at hphase
    rw [← hq'] at hphase
    have hRphase : ∀ᵐ p ∂ R, |phaseCoordinate ξ z0 p.1 -
        phaseCenter ξ b γ σ (σ + blockL0 m)| ≤ Lb * blockEta m Lb * blockL0 m := by
      have h := Measure.ae_smul_measure hphase
        (ENNReal.ofReal (blockMass Cstar m Lb / (2 * (K.master q).real univ)))
      rw [← hR] at h
      simpa using ae_of_ae_map measurable_subtype_coe.aemeasurable h
    have hKphase : ∀ᵐ p ∂ R, ∀ᵐ x ∂continuationKernel K0 hsT p,
        |phaseCoordinate ξ p.1.2 x -
          (4 * blockRho Lb ^ 2 * vecDot ξ (b v0))| ≤
            16 * Lb * blockRho Lb ^ 3 := by
      apply Filter.Eventually.of_forall
      intro p
      have hp := phase_localization d lam Lam m Lb D B b hsetting
        (σ + blockL0 m) (σ + blockTime m Lb) (4 * blockRho Lb) v0 stationary
        (mul_pos (by norm_num) (blockRho_pos hLb)) continuous_const S0 K0 hreal0 ξ p.1.2 p.1.1 hξ hsT p.2.1
      simp only [stationary, add_zero] at hp
      have hc : phaseCenter ξ b (fun _ => v0) (σ + blockL0 m)
          (σ + blockTime m Lb) = 4 * blockRho Lb ^ 2 * vecDot ξ (b v0) := by
        unfold phaseCenter blockTime
        simp
      rw [hc] at hp
      have he : Lb * (4 * blockRho Lb) *
          (σ + blockTime m Lb - (σ + blockL0 m)) = 16 * Lb * blockRho Lb ^ 3 := by
        unfold blockTime
        ring
      rw [he] at hp; exact hp
    exact (continuation_phase_support Subtype.val ξ z0
      (phaseCenter ξ b γ σ (σ + blockL0 m))
      (4 * blockRho Lb ^ 2 * vecDot ξ (b v0))
      (Lb * blockEta m Lb * blockL0 m) (16 * Lb * blockRho Lb ^ 3)
      R (continuationKernel K0 hsT) hRphase hKphase E hE).mono (fun x hx => hx.trans (by linarith))
  have he1 := hbound γ1 hγ1 S1 K1 hreal1 q1 hq1 R1 hR1 E1 hE1
  have he2 := hbound γ2 hγ2 S2 K2 hreal2 q2 hq2 R2 hR2 E2 hE2
  exact ⟨by linarith, he1, he2, he1.filter_mono (ae_mono hF1), he2.filter_mono (ae_mono hF2)⟩

theorem master_mass_eq_marginal_mass {d : ℕ} {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (hΩ : MeasurableSet Ω) (K : MovingFiberKernel Ω γ)
    (σ τ : ℝ) (hστ : σ ≤ τ) (v z : Vec d) (hv : v ∈ movingDomain Ω γ σ)
    (hfirst : (parabolicMarginalKernel K hΩ σ τ hστ) ⟨v, hv⟩ =
      (K.fiberFirstMarginal hΩ σ τ hστ) (evolutionStateOfPosition Ω γ σ ⟨v, hv⟩ z)) :
    (parabolicMarginalKernel K hΩ σ τ hστ ⟨v, hv⟩) univ =
      K.master (movingQuery σ τ hστ v z hv) univ := by
  have hmap := K.map_fiberFirstMarginal_eq_firstMarginal hΩ σ τ hστ
    (evolutionStateOfPosition Ω γ σ ⟨v, hv⟩ z)
  rw [← hfirst] at hmap
  have hq : evolutionQueryOfState Ω γ σ τ hστ
      (evolutionStateOfPosition Ω γ σ ⟨v, hv⟩ z) = movingQuery σ τ hστ v z hv := rfl
  rw [hq] at hmap
  have h := congrArg (fun μ => μ univ) hmap
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    MovingFiberKernel.firstMarginal, ProbabilityTheory.Kernel.fst_apply,
    Measure.map_apply measurable_fst MeasurableSet.univ] at h
  simpa using h

theorem prelimit_of_partition {d N : ℕ} (hN : 3 ≤ N)
    (lam Lam s H ρ : ℝ) (hs : 0 < s) (hsρ : s < ρ)
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hc : 0 < barrierC d N lam Lam)
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (γ : ℝ → Vec d) (hγ : Continuous γ)
    (n : ℕ) (r : Fin (n + 2) → ℝ) (hr : StrictMono r)
    (hγpieces : ∀ i : Fin (n + 1), ContDiffOn ℝ 1 γ (Icc (r i.castSucc) (r i.succ)))
    (hspd : HasCurveSpeedOn H γ (r 0) (r (Fin.last (n + 1))))
    (K : MovingFiberKernel (euclideanBall 0 ρ) γ)
    (hpar : HasParabolicMarginalBundle (euclideanBall 0 ρ) γ
      (isOpen_euclideanBall 0 ρ).measurableSet (zIndependentCoefficient B) K)
    (z : Vec d)
    (hv : γ (r 0) ∈ movingDomain (euclideanBall 0 ρ) γ (r 0)) :
    ENNReal.ofReal (Real.exp (-barrierRate d N lam Lam s H *
      (r (Fin.last (n + 1)) - r 0))) ≤
      K.master (movingQuery (r 0) (r (Fin.last (n + 1)))
        (hr.monotone (Fin.zero_le _)) (γ (r 0)) z hv) univ := by
  let τ := r (Fin.last (n + 1))
  have hC := isCompact_euclideanClosedBall (γ τ) hs.le
  have hopen := isOpen_movingDomain (isOpen_euclideanBall 0 ρ) (γ := γ) τ
  have hsub : euclideanClosedBall (γ τ) s ⊆
      movingDomain (euclideanBall 0 ρ) γ τ := by
    intro y hy
    have hball := euclideanClosedBall_subset_euclideanBall hs.le hsρ hy
    rw [mem_movingDomain_euclideanBall_iff]
    simpa only [add_zero, euclideanBall, euclideanSqDist,
      Set.mem_ofPred_eq] using hball
  obtain ⟨φ, hφ, hφc, hφsupp, hφbound, hφone⟩ := exists_smooth_cutoff hC hopen hsub
  let F : BoundedBorel (Vec d) :=
    ⟨φ, hφ.continuous.measurable, ⟨1, zero_le_one, fun y => by
      rw [abs_of_nonneg (hφbound y).1]
      exact (hφbound y).2⟩⟩
  obtain ⟨Q, hfirst, _hQid, _hQpos, _hQsub, _hQcomp, hrepr,
    _hmeas, _hend, _hcomp, hsolve⟩ := hpar (fun _ _ _ _ => rfl)
  obtain ⟨V, hV, hVeval, _hunique⟩ := hsolve τ F ⟨hφ, hφc, hφsupp⟩
  have hdom : ∀ y, barrier N s (y - γ τ) ≤ F y := by
    intro y
    by_cases hy : y - γ τ ∈ euclideanBall 0 s
    · have hc : y ∈ euclideanClosedBall (γ τ) s := by
        change vecNormSq (y - γ τ) ≤ s ^ 2
        change vecNormSq (y - γ τ - 0) < s ^ 2 at hy
        simpa using hy.le
      change barrier N s (y - γ τ) ≤ φ y
      rw [hφone y hc]
      exact ((retention_polynomial_barrier hN s hs).2.1 _).2
    · rw [(retention_polynomial_barrier hN s hs).2.2.2.2 _ hy |>.1]
      exact (hφbound y).1
  have hcenter := comparison_at_center hN lam Lam s H ρ hs hsρ hlam hlamLam hc
    B hB γ hγ n r hr hγpieces hspd F V hV hdom
  have heval := hVeval (r 0) (hr.monotone (Fin.zero_le _)) ⟨γ (r 0), hv⟩
  rw [hrepr] at heval
  rw [heval] at hcenter
  apply (ENNReal.ofReal_le_ofReal hcenter).trans
  have hint := integral_le_measure (μ := parabolicMarginalKernel K
      (isOpen_euclideanBall 0 ρ).measurableSet (r 0) τ
        (hr.monotone (Fin.zero_le _)) ⟨γ (r 0), hv⟩)
     
    (fun y _ => (hφbound y.1).2) (fun y hy => (hy (mem_univ y)).elim)
  rw [master_mass_eq_marginal_mass (isOpen_euclideanBall 0 ρ).measurableSet
    K (r 0) τ (hr.monotone (Fin.zero_le _)) (γ (r 0)) z hv
      (hfirst _ _ _ _ z)] at hint
  exact hint

/-- The source prelimit retention bound for the original supplied curve. -/
theorem moving_ball_retention_prelimit_of_curve (d : ℕ) (lam Lam : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam):
      ∀ m Lb D B
        b, SourceSetting lam Lam m Lb D B b →
      ∀ σ τ H ρ (γ : ℝ → Vec d), σ ≤ τ → 0 < ρ →
        IsContinuousPiecewiseC1 γ → HasCurveSpeedOn H γ σ τ →
        (∀ r ∈ Icc σ τ, euclideanBall (γ r) ρ ⊆ D) →
      ∀ S
        K,
        RealizesTerminalEvolution (euclideanBall 0 ρ) γ
          (isOpen_euclideanBall 0 ρ).measurableSet (zIndependentCoefficient B) b S K →
        HasParabolicMarginalBundle (euclideanBall 0 ρ) γ
          (isOpen_euclideanBall 0 ρ).measurableSet (zIndependentCoefficient B) K →
      ∀ z, ∀ hστ
        hv,
      ∀ N, 3 ≤ N → 2 * (N - 1 : ℕ) * lam > d * Lam →
      ∀ s, 0 < s → s < ρ →
        ENNReal.ofReal (Real.exp (-barrierRate d N lam Lam s H * (τ - σ))) ≤
          K.master (movingQuery σ τ hστ (γ σ) z hv) univ := by
  intro m Lb D B b hsetting σ τ H ρ γ hστ hρ hpc hspd hfit S K hreal hpar
    z hστ' hv N hN hchoice s hs hsρ
  by_cases heq : σ = τ
  · subst τ
    have endpoint_master_mass : K.master (movingQuery σ σ le_rfl (γ σ) z hv) univ = 1 := by
      obtain ⟨_Q, hfirst, _hQid, _hQpos, _hQsub, _hQcomp, _hrepr,
        _hmeas, hend, _hcomp, _hsolve⟩ := hpar (fun _ _ _ _ => rfl)
      rw [← master_mass_eq_marginal_mass (isOpen_euclideanBall 0 ρ).measurableSet K σ σ le_rfl (γ σ) z hv
        (hfirst σ σ le_rfl ⟨(γ σ), hv⟩ z), hend σ]
      simp
    rw [endpoint_master_mass]
    simp
  · obtain ⟨n, r, hr, hr0, hrlast, hpieces⟩ := hpc.2 σ τ (lt_of_le_of_ne hστ heq)
    have hspd' : HasCurveSpeedOn H γ (r 0) (r (Fin.last (n + 1))) := by
      simp_all
    have hv' : γ (r 0) ∈ movingDomain (euclideanBall 0 ρ) γ (r 0) := by
      simp_all
    simpa [hr0, hrlast] using prelimit_of_partition hN lam Lam s H ρ hs hsρ hlam hlamLam
      (by
          have hNp : 0 < (N : ℝ) := by positivity
          have hp := mul_pos hNp
            (sub_pos.mpr hchoice)
          unfold barrierC
          linarith) B hsetting.1 γ hpc.1 n r hr
      hpieces hspd' K hpar z hv'

/-- Passing the interior radius to the tube radius gives the exact source limiting rate. -/
theorem moving_ball_retention_at_radius_of_curve (d : ℕ) (lam Lam : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam):
      ∀ m Lb D B
        b, SourceSetting lam Lam m Lb D B b →
      ∀ σ τ H ρ (γ : ℝ → Vec d), σ ≤ τ → 0 < ρ →
        IsContinuousPiecewiseC1 γ → HasCurveSpeedOn H γ σ τ →
        (∀ r ∈ Icc σ τ, euclideanBall (γ r) ρ ⊆ D) →
      ∀ S
        K,
        RealizesTerminalEvolution (euclideanBall 0 ρ) γ
          (isOpen_euclideanBall 0 ρ).measurableSet (zIndependentCoefficient B) b S K →
        HasParabolicMarginalBundle (euclideanBall 0 ρ) γ
          (isOpen_euclideanBall 0 ρ).measurableSet (zIndependentCoefficient B) K →
      ∀ z, ∀ hστ
        hv,
      ∀ N, 3 ≤ N → 2 * (N - 1 : ℕ) * lam > d * Lam →
        ENNReal.ofReal (Real.exp (-barrierRate d N lam Lam ρ H * (τ - σ))) ≤
          K.master (movingQuery σ τ hστ (γ σ) z hv) univ := by
  intro m Lb D B b hsetting σ τ H ρ γ hστ hρ hpc hspd hfit S K hreal hpar
    z hστ' hv N hN hchoice
  have hcont : ContinuousAt
      (fun s => Real.exp (-barrierRate d N lam Lam s H * (τ - σ))) ρ := by
    unfold barrierRate
    fun_prop (disch := positivity)
  apply le_of_tendsto (ENNReal.tendsto_ofReal (hcont.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[<] ρ ≤ 𝓝 ρ)))
  filter_upwards [((lt_mem_nhds hρ).filter_mono nhdsWithin_le_nhds), self_mem_nhdsWithin] with s hs hsρ
  exact (moving_ball_retention_prelimit_of_curve d lam Lam hlam hlamLam
    m Lb D B b hsetting σ τ H ρ γ hστ hρ hpc hspd hfit S K hreal hpar
    z hστ' hv N hN hchoice) s hs hsρ

/-- The source moving-ball retention estimate for the supplied joint evolution. -/
theorem moving_ball_retention_of_curve (d : ℕ) (hd : 1 ≤ d)
    (lam Lam : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ C , 0 < C ∧
      ∀ m Lb D B
        b, SourceSetting lam Lam m Lb D B b →
      ∀ σ τ H ρ (γ : ℝ → Vec d), σ ≤ τ → 0 < ρ →
        IsContinuousPiecewiseC1 γ → HasCurveSpeedOn H γ σ τ →
        (∀ r ∈ Icc σ τ, euclideanBall (γ r) ρ ⊆ D) →
      ∀ S
        K,
        RealizesTerminalEvolution (euclideanBall 0 ρ) γ
          (isOpen_euclideanBall 0 ρ).measurableSet (zIndependentCoefficient B) b S K →
        HasParabolicMarginalBundle (euclideanBall 0 ρ) γ
          (isOpen_euclideanBall 0 ρ).measurableSet (zIndependentCoefficient B) K →
      ∀ z, ∀ hστ
        hv,
        ENNReal.ofReal (Real.exp (-C * (ρ⁻¹ ^ 2 + H ^ 2) * (τ - σ))) ≤
          K.master (movingQuery σ τ hστ (γ σ) z hv)
            (euclideanBall (γ τ) ρ ×ˢ univ) := by
  obtain ⟨N, hN, hchoice, hc⟩ := exists_retention_barrier_order d hd lam Lam hlam hlamLam
  let C := 2 * N * d * Lam + N ^ 2 / barrierC d N lam Lam
  have hLam := hlam.trans_le hlamLam
  have hC : 0 < C := by positivity
  refine ⟨C, hC, ?_⟩
  intro m Lb D B b hsetting σ τ H ρ γ hστ hρ hpc hspd hfit S K hreal hpar z hστ' hv
  have hlimit := moving_ball_retention_at_radius_of_curve d lam Lam hlam hlamLam
    m Lb D B b hsetting σ τ H ρ γ hστ hρ hpc hspd hfit S K hreal hpar z hστ' hv
    N hN hchoice
  -- The explicit retention rate has the stated structural upper bound.
  have retention_rate_uniform : barrierRate d N lam Lam ρ H ≤
        (2 * N * d * Lam + (N : ℝ) ^ 2 / barrierC d N lam Lam) * (ρ⁻¹ ^ 2 + H ^ 2) := by
    have _hN := hN
    have _hρ := hρ
    have hLam : 0 ≤ Lam := (hlam.trans_le hlamLam).le
    have hA : 0 ≤ 2 * (N : ℝ) * d * Lam := by positivity
    have hB : 0 ≤ (N : ℝ) ^ 2 / barrierC d N lam Lam := by positivity
    have h1 : 0 ≤ (2 * (N : ℝ) * d * Lam) * H ^ 2 := mul_nonneg hA (sq_nonneg H)
    have h2 : 0 ≤ ((N : ℝ) ^ 2 / barrierC d N lam Lam) * ρ⁻¹ ^ 2 :=
      mul_nonneg hB (sq_nonneg _)
    unfold barrierRate
    simp only [div_eq_mul_inv, inv_pow] at h1 h2 ⊢
    nlinarith only [h1, h2]
  have hrate := retention_rate_uniform
  have hexp : Real.exp (-C * (ρ⁻¹ ^ 2 + H ^ 2) * (τ - σ)) ≤
      Real.exp (-barrierRate d N lam Lam ρ H * (τ - σ)) := by
    apply Real.exp_le_exp.mpr
    have ht := mul_le_mul_of_nonneg_right hrate (sub_nonneg.mpr hστ)
    convert neg_le_neg ht using 1 <;> ring
  have hmass := by
    have h := congrArg (fun μ => μ univ)
      (K.terminal_support (movingQuery σ τ hστ' (γ σ) z hv))
    rw [Measure.restrict_apply MeasurableSet.univ] at h
    simpa using h
  have hdomain : movingDomain (euclideanBall 0 ρ) γ τ =
      euclideanBall (γ τ) ρ := by
    ext v
    rw [mem_movingDomain_euclideanBall_iff]
    simp only [add_zero, euclideanBall, euclideanSqDist, mem_ofPred_eq]
  change K.master (movingQuery σ τ hστ' (γ σ) z hv)
    (movingDomain (euclideanBall 0 ρ) γ τ ×ˢ univ) = _ at hmass
  rw [hdomain] at hmass
  rw [hmass]
  exact (ENNReal.ofReal_le_ofReal hexp).trans hlimit

theorem normalized_half_mass {d : ℕ}
    (μ : Measure (EvolutionAmbientState d)) [IsFiniteMeasure μ]
    (a : ℝ) (ha : 0 < a) (hμ : a ≤ μ.real univ) :
    (ENNReal.ofReal (a / (2 * μ.real univ)) • μ).real univ = a / 2 ∧
    ENNReal.ofReal (a / (2 * μ.real univ)) • μ ≤ ENNReal.ofReal (1 / 2) • μ := by
  have hp := ha.trans_le hμ
  constructor
  · rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by positivity)]
    field_simp
  · have hcoef : ENNReal.ofReal (a / (2 * μ.real univ)) ≤
        ENNReal.ofReal (1 / 2) := by
      apply ENNReal.ofReal_le_ofReal
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    intro A
    gcongr

/-- The retained source corridors normalize to half the uniform mass floor and
are jointly dominated by the supplied full-domain evolution. -/
theorem corridors_retained_dominated (d : ℕ) (hd : 1 ≤ d)
    (lam Lam : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ Cstar , 0 < Cstar ∧
      ∀ m Lb σ D B
        b, SourceSetting lam Lam m Lb D B b →
      ∀ SD KD
        hD,
        RealizesTerminalEvolution D stationary hD (zIndependentCoefficient B) b SD KD →
        IsDomainMonotoneEvolution D stationary (zIndependentCoefficient B) b KD →
      ∀ γ1 γ2 (v0 z0 : Vec d),
        IsContinuousPiecewiseC1 γ1 → IsContinuousPiecewiseC1 γ2 →
        γ1 σ = v0 → γ2 σ = v0 → γ1 (σ + blockL0 m) = v0 → γ2 (σ + blockL0 m) = v0 →
        HasCurveSpeedOn (1 / 2) γ1 σ (σ + blockL0 m) →
        HasCurveSpeedOn (1 / 2) γ2 σ (σ + blockL0 m) →
        (∀ r, euclideanBall (γ1 r) (blockEta m Lb) ⊆ D) →
        (∀ r, euclideanBall (γ2 r) (blockEta m Lb) ⊆ D) →
      ∀ S1
        K1
        S2
        K2,
        RealizesTerminalEvolution (euclideanBall 0 (blockEta m Lb)) γ1
          (isOpen_euclideanBall 0 (blockEta m Lb)).measurableSet
          (zIndependentCoefficient B) b S1 K1 →
        RealizesTerminalEvolution (euclideanBall 0 (blockEta m Lb)) γ2
          (isOpen_euclideanBall 0 (blockEta m Lb)).measurableSet
          (zIndependentCoefficient B) b S2 K2 →
        HasParabolicMarginalBundle (euclideanBall 0 (blockEta m Lb)) γ1
          (isOpen_euclideanBall 0 (blockEta m Lb)).measurableSet
          (zIndependentCoefficient B) K1 →
        HasParabolicMarginalBundle (euclideanBall 0 (blockEta m Lb)) γ2
          (isOpen_euclideanBall 0 (blockEta m Lb)).measurableSet
          (zIndependentCoefficient B) K2 →
      ∀ (q1 : EvolutionQuery (euclideanBall 0 (blockEta m Lb)) γ1)
        (q2 : EvolutionQuery (euclideanBall 0 (blockEta m Lb)) γ2)
        (qD : EvolutionQuery D stationary),
        q1.1 = (σ, σ + blockL0 m, v0, z0) →
        q2.1 = (σ, σ + blockL0 m, v0, z0) → qD.1 = (σ, σ + blockL0 m, v0, z0) →
        let μ1 := K1.master q1
        let μ2 := K2.master q2
        let m0 := blockMass Cstar m Lb
        let R1 := ENNReal.ofReal (m0 / (2 * μ1.real univ)) • μ1
        let R2 := ENNReal.ofReal (m0 / (2 * μ2.real univ)) • μ2
        m0 ≤ μ1.real univ ∧ μ1.real univ ≤ 1 ∧
        m0 ≤ μ2.real univ ∧ μ2.real univ ≤ 1 ∧
        μ1 ((euclideanBall v0 (blockEta m Lb) ×ˢ univ)ᶜ) = 0 ∧
        μ2 ((euclideanBall v0 (blockEta m Lb) ×ˢ univ)ᶜ) = 0 ∧
        R1.real univ = m0 / 2 ∧ R2.real univ = m0 / 2 ∧ R1 + R2 ≤ KD.master qD := by
  obtain ⟨Cstar, hCstar, hret⟩ := moving_ball_retention_of_curve d hd lam Lam hlam hlamLam
  refine ⟨Cstar, hCstar, ?_⟩
  intro m Lb σ D B b hsetting SD KD hD hrealD hmono γ1 γ2 v0 z0
    hγ1 hγ2 hstart1 hstart2 hend1 hend2 hspeed1 hspeed2 hfit1 hfit2
    S1 K1 S2 K2 hreal1 hreal2 hpar1 hpar2 q1 q2 qD hq1 hq2 hqD
  have hm := hsetting.2.2.1
  have hLb := hm.trans_le hsetting.2.2.2.1
  have hη := blockEta_pos hm hLb
  have htime : σ ≤ σ + blockL0 m := le_add_of_nonneg_right (blockL0_pos hm).le
  have hball (γ : ℝ → Vec d) (hs : γ σ = v0) :
      v0 ∈ movingDomain (euclideanBall 0 (blockEta m Lb)) γ σ := by
    rw [mem_movingDomain_euclideanBall_iff, hs]
    simp only [add_zero, sub_self, vecNormSq, vecDot, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero]
    exact sq_pos_of_pos hη
  have hq1' : q1 = movingQuery σ (σ + blockL0 m) htime v0 z0 (hball γ1 hstart1) :=
    Subtype.ext hq1
  have hq2' : q2 = movingQuery σ (σ + blockL0 m) htime v0 z0 (hball γ2 hstart2) :=
    Subtype.ext hq2
  have hmass1 := hret m Lb D B b hsetting σ (σ + blockL0 m) (1 / 2)
    (blockEta m Lb) γ1 htime hη hγ1 hspeed1 (fun r _ => hfit1 r)
    S1 K1 hreal1 hpar1 z0 htime (by simpa only [hstart1] using hball γ1 hstart1)
  have hmass2 := hret m Lb D B b hsetting σ (σ + blockL0 m) (1 / 2)
    (blockEta m Lb) γ2 htime hη hγ2 hspeed2 (fun r _ => hfit2 r)
    S2 K2 hreal2 hpar2 z0 htime (by simpa only [hstart2] using hball γ2 hstart2)
  have hfloor1 : blockMass Cstar m Lb ≤ (K1.master q1).real univ := by
    have hmass : ENNReal.ofReal (Real.exp (-Cstar *
        ((blockEta m Lb)⁻¹ ^ 2 + (1 / 2) ^ 2) * (σ + blockL0 m - σ))) ≤
        K1.master q1 (euclideanBall v0 (blockEta m Lb) ×ˢ univ) := by
      simpa only [hq1', hstart1, hend1] using hmass1
    have h := hmass.trans (measure_mono (subset_univ _))
    have hf : IsFiniteMeasure (K1.master q1) :=
      ⟨(K1.mass_le_one q1).trans_lt ENNReal.one_lt_top⟩
    have hh := ENNReal.toReal_mono (measure_ne_top _ _) h
    simpa only [measureReal_def, blockMass, add_sub_cancel_left, one_div, div_pow,
      one_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
      show (2 : ℝ)⁻¹ ^ 2 = 4⁻¹ by norm_num,
      ENNReal.toReal_ofReal (Real.exp_pos _).le] using hh
  have hfloor2 : blockMass Cstar m Lb ≤ (K2.master q2).real univ := by
    have hmass : ENNReal.ofReal (Real.exp (-Cstar *
        ((blockEta m Lb)⁻¹ ^ 2 + (1 / 2) ^ 2) * (σ + blockL0 m - σ))) ≤
        K2.master q2 (euclideanBall v0 (blockEta m Lb) ×ˢ univ) := by
      simpa only [hq2', hstart2, hend2] using hmass2
    have h := hmass.trans (measure_mono (subset_univ _))
    have hf : IsFiniteMeasure (K2.master q2) :=
      ⟨(K2.mass_le_one q2).trans_lt ENNReal.one_lt_top⟩
    have hh := ENNReal.toReal_mono (measure_ne_top _ _) h
    simpa only [measureReal_def, blockMass, add_sub_cancel_left, one_div, div_pow,
      one_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
      show (2 : ℝ)⁻¹ ^ 2 = 4⁻¹ by norm_num,
      ENNReal.toReal_ofReal (Real.exp_pos _).le] using hh
  have hsub (γ : ℝ → Vec d)
      (hfit : ∀ r, euclideanBall (γ r) (blockEta m Lb) ⊆ D) :
      ∀ r, movingDomain (euclideanBall 0 (blockEta m Lb)) γ r ⊆
        movingDomain D stationary r := by
    intro r v hv
    rw [mem_movingDomain_euclideanBall_iff] at hv
    apply (mem_movingDomain_iff).mpr
    simpa only [stationary, sub_zero] using hfit r (by
      simpa only [add_zero, euclideanBall, euclideanSqDist,
        mem_ofPred_eq] using hv)
  have hadm : IsAdmissibleEvolutionDomain (euclideanBall (0 : Vec d)
      (blockEta m Lb)) := Or.inr (Or.inl ⟨0, blockEta m Lb, hη, rfl⟩)
  have hdom1 := domainMonotone_of_realizes (zIndependentCoefficient B) b KD hmono
    _ γ1 hadm hγ1 (hsub γ1 hfit1) S1 K1 hreal1 q1
  have hdom2 := domainMonotone_of_realizes (zIndependentCoefficient B) b KD hmono
    _ γ2 hadm hγ2 (hsub γ2 hfit2) S2 K2 hreal2 q2
  have hlarge1 : largeQueryOfSmall (hsub γ1 hfit1) q1 = qD :=
    Subtype.ext (hq1.trans hqD.symm)
  have hlarge2 : largeQueryOfSmall (hsub γ2 hfit2) q2 = qD :=
    Subtype.ext (hq2.trans hqD.symm)
  rw [hlarge1] at hdom1
  rw [hlarge2] at hdom2
  have hf1 : IsFiniteMeasure (K1.master q1) :=
    ⟨(K1.mass_le_one q1).trans_lt ENNReal.one_lt_top⟩
  have hf2 : IsFiniteMeasure (K2.master q2) :=
    ⟨(K2.mass_le_one q2).trans_lt ENNReal.one_lt_top⟩
  have hnorm1 := normalized_half_mass (K1.master q1) (blockMass Cstar m Lb)
    (Real.exp_pos _) hfloor1
  have hnorm2 := normalized_half_mass (K2.master q2) (blockMass Cstar m Lb)
    (Real.exp_pos _) hfloor2
  have hsupp (γ : ℝ → Vec d) (K : MovingFiberKernel
      (euclideanBall 0 (blockEta m Lb)) γ) (q : EvolutionQuery
      (euclideanBall 0 (blockEta m Lb)) γ)
      (hq : q.1 = (σ, σ + blockL0 m, v0, z0)) (hend : γ (σ + blockL0 m) = v0) :
      K.master q (euclideanBall v0 (blockEta m Lb) ×ˢ univ)ᶜ = 0 := by
    have he : evolutionStateSet (euclideanBall 0 (blockEta m Lb)) γ q.1.2.1 =
        euclideanBall v0 (blockEta m Lb) ×ˢ univ := by
      simp only [evolutionStateSet, hq]
      congr 1
      ext v
      rw [mem_movingDomain_euclideanBall_iff, hend]
      simp only [add_zero, euclideanBall, euclideanSqDist, mem_ofPred_eq]
    have hr := K.terminal_support q
    rw [he] at hr
    rw [← hr, Measure.restrict_apply
      ((isOpen_euclideanBall v0 (blockEta m Lb)).measurableSet.prod
        MeasurableSet.univ).compl, compl_inter_self, measure_empty]
  refine ⟨hfloor1, ?_, hfloor2, ?_, hsupp γ1 K1 q1 hq1 hend1,
    hsupp γ2 K2 q2 hq2 hend2, hnorm1.1, hnorm2.1, ?_⟩
  · simpa only [measureReal_def, ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (K1.mass_le_one q1)
  · simpa only [measureReal_def, ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (K2.mass_le_one q2)
  · calc
      _ ≤ ENNReal.ofReal (1 / 2) • KD.master qD +
          ENNReal.ofReal (1 / 2) • KD.master qD :=
        add_le_add (hnorm1.2.trans (fun A => by
          simpa using
            mul_le_mul_right (hdom1 A) (ENNReal.ofReal (1 / 2))))
          (hnorm2.2.trans (fun A => by
          simpa using
            mul_le_mul_right (hdom2 A) (ENNReal.ofReal (1 / 2))))
      _ = KD.master qD := by
        rw [← add_smul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num

theorem two_le_blockL0 {m : ℝ} (hm : 0 < m) : 2 ≤ blockL0 m := by
  unfold blockL0
  have : 0 < 2 * Real.pi / m := by positivity
  linarith

/-- The tent profile extended by `0` outside `[0, L₀]`, the source's constant extension. -/
noncomputable def tentPulse (L0 t : ℝ) : ℝ := tent L0 (max 0 (min L0 t))

theorem continuous_tent (L0 : ℝ) : Continuous (tent L0) := by
  unfold tent; fun_prop

theorem continuous_tentPulse (L0 : ℝ) : Continuous (tentPulse L0) := (continuous_tent L0).comp (by fun_prop)

/-- The source drift gap `Δ(α) = ∫₀^{L₀} ξ · (b(v₀ + α 𝖿(t) ξ) - b(v₀)) dt`. -/
noncomputable def driftGap {d : ℕ} (ξ v0 : Vec d) (b : Vec d → Vec d)
    (L0 α : ℝ) : ℝ :=
  ∫ t in 0..L0,
    (vecDot ξ (b (v0 + (α * tent L0 t) • ξ)) - vecDot ξ (b v0))

/-- Continuity and affine/`C¹` behaviour between consecutive breakpoints give a continuous
piecewise `C¹` curve in the sense of `IsContinuousPiecewiseC1`. -/
theorem isContinuousPiecewiseC1_of_breakpoints {n : ℕ} (γ : ℝ → Vec n)
    (hγ : Continuous γ) (S : Finset ℝ)
    (hS : ∀ x y, x < y → (∀ s ∈ S, ¬ (x < s ∧ s < y)) → ContDiffOn ℝ 1 γ (Icc x y)) :
    IsContinuousPiecewiseC1 γ := by
  refine ⟨hγ, fun a b hab => ?_⟩
  -- A finite set of breakpoints cuts every compact interval into finitely many consecutive
  -- pieces with no breakpoint in the interior of a piece.
  obtain ⟨N, t, ht, h0, hl, hno⟩ : ∃ (N : ℕ) (t : Fin (N + 2) → ℝ), StrictMono t ∧ t 0 = a ∧ t (Fin.last (N + 1)) = b ∧
        ∀ i : Fin (N + 1), ∀ s ∈ S, ¬ (t i.castSucc < s ∧ s < t i.succ) := by
    classical
    set T := insert a (insert b (S.filter fun s => a < s ∧ s < b)) with hT
    have hmemT : ∀ x, x ∈ T ↔ x = a ∨ x = b ∨ (x ∈ S ∧ a < x ∧ x < b) := by
      grind
    have hcard : 2 ≤ T.card := by
      grind
    obtain ⟨N, hN⟩ : ∃ N, T.card = N + 2 := ⟨T.card - 2, by omega⟩
    let t := T.orderEmbOfFin hN
    have hmem := Finset.orderEmbOfFin_mem T hN
    have hbd : ∀ i, a ≤ t i ∧ t i ≤ b := by
      grind
    have hsurj : ∀ x ∈ T, ∃ j, t j = x := by
      intro x hx
      have : x ∈ Set.range t := by
        aesop
      exact this
    refine ⟨N, t, t.strictMono, ?_, ?_, ?_⟩
    · obtain ⟨j, hj⟩ := hsurj a ((hmemT _).2 (Or.inl rfl))
      apply le_antisymm
      · rw [← hj]; simp
      · exact (hbd 0).1
    · obtain ⟨j, hj⟩ := hsurj b ((hmemT _).2 (Or.inr (Or.inl rfl)))
      apply le_antisymm
      · grind
      · rw [← hj]; exact t.monotone (Fin.le_last _)
    · intro i s hs ⟨h1, h2⟩
      obtain ⟨j, hj⟩ := hsurj s ((hmemT _).2 (Or.inr (Or.inr
        ⟨hs, lt_of_le_of_lt (hbd _).1 h1, lt_of_lt_of_le h2 (hbd _).2⟩)))
      rw [← hj] at h1 h2
      have h1' := t.lt_iff_lt.1 h1
      have h2' := t.lt_iff_lt.1 h2
      grind
  tauto

/-- The line `r ↦ v₀ + h(r) ξ` with `h` `α`-Lipschitz has Euclidean speed at most `α`
wherever it is differentiable. -/
theorem speed_line_le {d : ℕ} (ξ v0 : Vec d) (hξ : vecNormSq ξ = 1) (h : ℝ → ℝ)
    (α : ℝ) (hα : 0 ≤ α) (hlip : ∀ r r', |h r - h r'| ≤ α * |r - r'|) (r : ℝ)
    (hdiff : DifferentiableAt ℝ (fun r => v0 + h r • ξ) r) :
    vecEuclideanNorm (deriv (fun r => v0 + h r • ξ) r) ≤ α := by
  have hhfun : h = fun r => dotCLM ξ (v0 + h r • ξ - v0) := by
    funext r
    simp
    have : vecDot ξ ξ = 1 := hξ
    grind
  have hhd : DifferentiableAt ℝ h r := by
    rw [hhfun]
    fun_prop
  have hL : LipschitzWith α.toNNReal h := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ hα]
    exact hlip x y
  have hbd : ‖deriv h r‖ ≤ α := by
    have := norm_deriv_le_of_lipschitz (x₀ := r) hL
    simpa [Real.coe_toNNReal _ hα] using this
  rw [((HasDerivAt.smul_const hhd.hasDerivAt ξ).const_add v0).deriv, vecEuclideanNorm_smul]
  have h1 : vecEuclideanNorm ξ = 1 := by
    unfold vecEuclideanNorm; rw [hξ, Real.sqrt_one]
  rw [h1]
  simpa using hbd

theorem tent_zero {L0 : ℝ} (h : 0 ≤ L0) : tent L0 0 = 0 := by
  simp [tent, h]

theorem tent_self {L0 : ℝ} (h : 0 ≤ L0) : tent L0 L0 = 0 := by
  simp [tent, h]

theorem tent_nonneg {L0 t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ L0) : 0 ≤ tent L0 t := le_min h0 (le_min zero_le_one (by linarith))

theorem tentPulse_nonneg {L0 : ℝ} (h : 0 ≤ L0) (t : ℝ) : 0 ≤ tentPulse L0 t :=
  tent_nonneg (le_max_left _ _) (max_le h (min_le_left _ _))

theorem tentPulse_le_one (L0 t : ℝ) : tentPulse L0 t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)

theorem abs_tent_sub_tent_le (L0 x y : ℝ) : |tent L0 x - tent L0 y| ≤ |x - y| := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl ?_)
  grind

theorem abs_tentPulse_sub_le (L0 x y : ℝ) : |tentPulse L0 x - tentPulse L0 y| ≤ |x - y| := by
  refine (abs_tent_sub_tent_le _ _ _).trans ?_
  grind

/-- Between consecutive breakpoints the clamped tent is affine. -/
theorem exists_affine_tentPulse {L0 : ℝ} (hL0 : 2 ≤ L0) (σ x y : ℝ)
    (h0 : ¬ (x < σ ∧ σ < y)) (h1 : ¬ (x < σ + 1 ∧ σ + 1 < y))
    (h2 : ¬ (x < σ + L0 - 1 ∧ σ + L0 - 1 < y)) (h3 : ¬ (x < σ + L0 ∧ σ + L0 < y)) :
    ∃ c e , ∀ r ∈ Icc x y, tentPulse L0 (r - σ) = c + e * r := by
  by_cases ha : x < σ
  · have hy : y ≤ σ := by by_contra hc; exact h0 ⟨ha, not_le.1 hc⟩
    refine ⟨0, 0, fun r hr => ?_⟩
    have := hr.2
    simp only [tentPulse, tent, min_def, max_def]
    split_ifs <;> linarith
  by_cases hb : x < σ + 1
  · have hy : y ≤ σ + 1 := by by_contra hc; exact h1 ⟨hb, not_le.1 hc⟩
    refine ⟨-σ, 1, fun r hr => ?_⟩
    have := hr.2
    have := hr.1
    simp only [tentPulse, tent, min_def, max_def]
    split_ifs <;> linarith
  by_cases hc : x < σ + L0 - 1
  · have hy : y ≤ σ + L0 - 1 := by by_contra hc'; exact h2 ⟨hc, not_le.1 hc'⟩
    refine ⟨1, 0, fun r hr => ?_⟩
    have := hr.2
    have := hr.1
    simp only [tentPulse, tent, min_def, max_def]
    split_ifs <;> linarith
  by_cases hd : x < σ + L0
  · have hy : y ≤ σ + L0 := by by_contra hc'; exact h3 ⟨hd, not_le.1 hc'⟩
    refine ⟨σ + L0, -1, fun r hr => ?_⟩
    have := hr.2
    have := hr.1
    simp only [tentPulse, tent, min_def, max_def]
    split_ifs <;> linarith
  · refine ⟨0, 0, fun r hr => ?_⟩
    have := hr.1
    simp only [tentPulse, tent, min_def, max_def]
    split_ifs <;> linarith

theorem driftGap_zero {d : ℕ} (ξ v0 : Vec d) (b : Vec d → Vec d) (L0 : ℝ) :
    driftGap ξ v0 b L0 0 = 0 := by
  simp [driftGap]

theorem continuous_vecDot_right {d : ℕ} (ξ : Vec d) : Continuous (vecDot ξ) := by
  have : vecDot ξ = dotCLM ξ := by aesop
  rw [this]; fun_prop

theorem continuous_driftGap {d : ℕ} (ξ v0 : Vec d) {b : Vec d → Vec d}
    (hb : Continuous b) (L0 : ℝ) : Continuous (driftGap ξ v0 b L0) := by
  have hc := continuous_tent L0
  have hp : Continuous fun p : ℝ × ℝ => v0 + (p.1 * tent L0 p.2) • ξ := by
    fun_prop
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
     ?_ 0 L0
  exact ((continuous_vecDot_right ξ).comp (hb.comp hp)).sub continuous_const

theorem integral_tent {L0 : ℝ} (hL0 : 2 ≤ L0) :
    ∫ t in 0..L0, tent L0 t = L0 - 1 := by
  have hi : ∀ a b, IntervalIntegrable (tent L0) MeasureTheory.volume a b :=
    fun a b => (continuous_tent L0).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 L0),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 1 (L0 - 1)) (hi (L0 - 1) L0)]
  have e1 : ∫ t in 0..1, tent L0 t = ∫ t in 0..1, t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    simp [tent, min_def]; grind
  have e2 : ∫ t in 1..(L0 - 1), tent L0 t = ∫ t in 1..(L0 - 1), 1 := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    simp [tent, min_def]; grind
  have e3 : ∫ t in (L0 - 1)..L0, tent L0 t = ∫ t in (L0 - 1)..L0, (L0 - t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    simp [tent, min_def]; grind
  have e4 : ∫ t in (L0 - 1)..L0, (L0 - t) = ∫ t in 0..1, t := by
    have := intervalIntegral.integral_comp_sub_left (fun x => x) (a := L0 - 1) (b := L0) L0
    simpa using this
  rw [e1, e2, e3, e4]
  simp
  ring

theorem vecDot_smul_right' {d : ℕ} (ξ w : Vec d) (c : ℝ) :
    vecDot ξ (c • w) = c * vecDot ξ w := by
  rw [← dotCLM_apply, map_smul, dotCLM_apply, smul_eq_mul]

end KineticAleksandrovChallenge
