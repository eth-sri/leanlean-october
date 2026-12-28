module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Decay.VecDotSmulRight
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import HypoellipticAleksandrov.Occupation.VariationLeRemainderAddOfCancellation
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Ring
public import HypoellipticAleksandrov.Decay.InfinityBarrier
public import HypoellipticAleksandrov.Holder.BarrierCutoffOne
public import HypoellipticAleksandrov.Evolution.KineticAffineScalingPointPointInv
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import HypoellipticAleksandrov.Decay.RetentionProfile
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import HypoellipticAleksandrov.Evolution.IsOpenEvolutionPastOpenCylinder

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal MatrixOrder Topology ProbabilityTheory

namespace KineticAleksandrovChallenge

/-- The pointwise coercivity increment: `ξ · (b(v₀ + a f ξ) - b(v₀)) ≥ m a f` for `a, f ≥ 0`. -/
theorem drift_increment_ge {d : ℕ} {m : ℝ} {b : Vec d → Vec d}
    (hb : IsSmoothDrift b) (hco : HasUnitDirectionDriftCoercivity m b)
    (ξ v0 : Vec d) (hξ : vecNormSq ξ = 1) {f α : ℝ} (hf : 0 ≤ f) (hα : 0 ≤ α) :
    m * α * f ≤ vecDot ξ (b (v0 + (α * f) • ξ)) - vecDot ξ (b v0) := by
  have h1 : vecEuclideanNorm ξ = 1 := by
    unfold vecEuclideanNorm; grind
  let k := fun a => vecDot ξ (b (v0 + (a * f) • ξ)) - m * a * f
  have hk : ∀ a, HasDerivAt k
      (vecDot ξ ((fderiv ℝ b (v0 + (a * f) • ξ)) ((1 * f) • ξ)) - m * 1 * f) a := by
    intro a
    convert (HasDerivAt.sub ((dotCLM ξ).hasFDerivAt.comp_hasDerivAt a (((hb.differentiable (by simp)) (v0 + (a * f) • ξ)).hasFDerivAt.comp_hasDerivAt a ((HasDerivAt.smul_const ((hasDerivAt_id a).mul_const f) ξ).const_add v0))) (((hasDerivAt_id a).const_mul m).mul_const f)) using 1
    · funext a; simp [k]
    · simp only [dotCLM_apply]
  have hmono : Monotone k := by
    refine monotone_of_deriv_nonneg (fun a => (hk a).differentiableAt) fun a => ?_
    rw [(hk a).deriv]
    have := hco (v0 + (a * f) • ξ) ξ h1
    rw [map_smul]
    simp [vecDot_smul_right']
    nlinarith
  have := hmono hα
  simp [k, zero_smul] at this
  linarith

theorem driftGap_ge {d : ℕ} {m : ℝ} {b : Vec d → Vec d}
    (hb : IsSmoothDrift b) (hco : HasUnitDirectionDriftCoercivity m b)
    (ξ v0 : Vec d) (hξ : vecNormSq ξ = 1) {L0 : ℝ} (hL0 : 2 ≤ L0) {α : ℝ}
    (hα : 0 ≤ α) : m * α * (L0 - 1) ≤ driftGap ξ v0 b L0 α := by
  have continuous_driftGap_integrand : Continuous fun t =>
        vecDot ξ (b (v0 + (α * tent L0 t) • ξ)) - vecDot ξ (b v0) := by
    have hc := continuous_tent L0
    exact ((continuous_vecDot_right ξ).comp (hb.continuous.comp (by fun_prop))).sub continuous_const
  have hcont := continuous_driftGap_integrand
  have hlow : Continuous fun t => m * α * tent L0 t := by
    have := continuous_tent L0; fun_prop
  have hmono := intervalIntegral.integral_mono_on (by linarith)
    (hlow.intervalIntegrable (μ := MeasureTheory.volume) 0 L0)
    (hcont.intervalIntegrable 0 L0)
    (fun t ht => drift_increment_ge hb hco ξ v0 hξ (tent_nonneg ht.1 ht.2) hα)
  rwa [intervalIntegral.integral_const_mul, integral_tent hL0] at hmono

theorem blockRho_le_one (Lb : ℝ) : blockRho Lb ≤ 1 := min_le_left _ _

theorem blockEta_le_quarter {m Lb : ℝ} : blockEta m Lb ≤ 1 / 4 := by
  have := blockRho_le_one Lb
  have := blockEta_le_rho_div_four m Lb
  linarith

/-- A tube of radius `η ≤ 1/4` around a point within Euclidean distance `1/2` of `v₀` lies in
the fitting ball `B_{R_*}(v₀)`. -/
theorem euclideanBall_subset_of_close {d : ℕ} {m Lb : ℝ} (hLb : 0 < Lb) (hm : 0 < m)
    {D : Set (Vec d)} {v0 c : Vec d}
    (hfit : euclideanBall v0 (blockOuter Lb) ⊆ D)
    (hc : vecEuclideanNorm (c - v0) ≤ 1 / 2) :
    euclideanBall c (blockEta m Lb) ⊆ D := by
  intro x hx
  have hη4 : blockEta m Lb ≤ 1 / 4 := blockEta_le_quarter
  have hρ := blockRho_pos hLb
  apply hfit
  rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by unfold blockOuter; positivity)]
  rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (blockEta_pos hm hLb)] at hx
  have hsplit : x - v0 = (x - c) + (c - v0) := by abel
  have h1 := vecEuclideanNorm_add_le (x - c) (c - v0)
  rw [← hsplit] at h1
  have : 1 ≤ blockOuter Lb := by unfold blockOuter; linarith
  linarith

/-- Proposition 3.9 and (3.17): two paths from `v₀` to `v₀` of speed at
most `1/2`, whose `ξ`-phase centers differ by exactly `π`, with tubes inside `D`. -/
theorem exists_opposite_paths {d : ℕ} (m Lb σ : ℝ) (hm : 0 < m) (hmLb : m ≤ Lb)
    (D : Set (Vec d)) (b : Vec d → Vec d)
    (hb : IsSmoothDrift b) (hbounds : HasTransportBounds m Lb b)
    (ξ v0 : Vec d) (hξ : vecNormSq ξ = 1)
    (hfit : euclideanBall v0 (blockOuter Lb) ⊆ D) :
    ∃ α , 0 < α ∧ α < 1 / 2 ∧
      let γ1 := fun _ => v0
      let γ2 := fun r =>
        v0 + (α * tent (blockL0 m) (max 0 (min (blockL0 m) (r - σ)))) • ξ
      IsContinuousPiecewiseC1 γ1 ∧ IsContinuousPiecewiseC1 γ2 ∧
      γ1 σ = v0 ∧ γ2 σ = v0 ∧
      γ1 (σ + blockL0 m) = v0 ∧ γ2 (σ + blockL0 m) = v0 ∧
      HasCurveSpeedOn (1 / 2) γ1 σ (σ + blockL0 m) ∧
      HasCurveSpeedOn (1 / 2) γ2 σ (σ + blockL0 m) ∧
      (∀ r ,
        euclideanBall (γ1 r) (blockEta m Lb) ⊆ D ∧
        euclideanBall (γ2 r) (blockEta m Lb) ⊆ D) ∧
      phaseCenter ξ b γ2 σ (σ + blockL0 m) -
        phaseCenter ξ b γ1 σ (σ + blockL0 m) = Real.pi := by
  have hLb := hm.trans_le hmLb
  have hL0 := two_le_blockL0 hm
  -- The source intermediate value step: `Δ(α) = π` for some `α ∈ (0, 1/2)`.
  obtain ⟨α, hα0, hα1, hΔ⟩ : ∃ α , 0 < α ∧ α < 1 / 2 ∧ driftGap ξ v0 b (blockL0 m) α = Real.pi := by
    have hge := driftGap_ge hb hbounds.2 ξ v0 hξ (two_le_blockL0 hm) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hval : m * (1 / 2) * (blockL0 m - 1) = (m + 2 * Real.pi) / 2 := by
      unfold blockL0; field_simp; ring
    rw [hval] at hge
    have hpi := Real.pi_pos
    have hmem : Real.pi ∈ Set.Ioo (driftGap ξ v0 b (blockL0 m) 0)
        (driftGap ξ v0 b (blockL0 m) (1 / 2)) := by
      rw [driftGap_zero]; constructor <;> linarith
    obtain ⟨α, hα, hαeq⟩ := intermediate_value_Ioo (by norm_num) ((continuous_driftGap ξ v0 hb.continuous (blockL0 m)).continuousOn
      ) hmem
    grind
  refine ⟨α, hα0, hα1, ?_⟩
  intro γ1 γ2
  set L0 := blockL0 m with hL0def
  have hγ2 : γ2 = fun r => v0 + (α * tentPulse L0 (r - σ)) • ξ := rfl
  have hγ2c : Continuous γ2 := by
    have h2 : Continuous fun r : ℝ => tentPulse L0 (r - σ) :=
      (continuous_tentPulse L0).comp (by fun_prop)
    rw [hγ2]; fun_prop
  -- piecewise C¹
  have hpc2 : IsContinuousPiecewiseC1 γ2 := by
    refine isContinuousPiecewiseC1_of_breakpoints γ2 hγ2c {σ, σ + 1, σ + L0 - 1, σ + L0}
      fun x y hxy hno => ?_
    obtain ⟨c, e, hce⟩ := exists_affine_tentPulse hL0 σ x y (hno σ (by simp)) (hno (σ + 1) (by simp)) (hno (σ + L0 - 1) (by simp)) (hno (σ + L0) (by simp))
    have hsm : ContDiff ℝ 1 fun r => v0 + (α * (c + e * r)) • ξ := by fun_prop
    refine hsm.contDiffOn.congr fun r hr => ?_
    simp_all
  have hp0 : tent L0 (max 0 (min L0 (σ - σ))) = 0 := by
    rw [sub_self, min_eq_right (by linarith), max_self]; exact tent_zero (by linarith)
  have hp1 : tent L0 (max 0 (min L0 (σ + L0 - σ))) = 0 := by
    rw [add_sub_cancel_left, min_self, max_eq_right (by linarith)]; exact tent_self (by linarith)
  have hlip : ∀ r r' , |α * tentPulse L0 (r - σ) - α * tentPulse L0 (r' - σ)| ≤
      α * |r - r'| := by
    intro r r'
    rw [← mul_sub, abs_mul, abs_of_pos hα0]
    refine mul_le_mul_of_nonneg_left ?_ hα0.le
    refine (abs_tentPulse_sub_le L0 _ _).trans ?_
    simp
  have hnorm0 : vecEuclideanNorm (0 : Vec d) = 0 := by
    unfold vecEuclideanNorm vecNormSq vecDot; simp
  have hdev : ∀ r, vecEuclideanNorm (γ2 r - v0) ≤ α := by
    intro r
    have : γ2 r - v0 = (α * tentPulse L0 (r - σ)) • ξ := by
      simp_all
    rw [this, vecEuclideanNorm_smul, (by unfold vecEuclideanNorm; grind : vecEuclideanNorm ξ = 1), mul_one, abs_of_nonneg (mul_nonneg hα0.le
      (tentPulse_nonneg (by linarith) _))]
    calc α * tentPulse L0 (r - σ) ≤ α * 1 :=
          mul_le_mul_of_nonneg_left (tentPulse_le_one _ _) hα0.le
      _ = α := mul_one α
  refine ⟨isContinuousPiecewiseC1_of_breakpoints γ1 continuous_const ∅ fun x y _ _ =>
      (contDiffOn_const ), hpc2, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · show v0 + (α * tent L0 (max 0 (min L0 (σ - σ)))) • ξ = v0
    simp_all
  · show v0 + (α * tent L0 (max 0 (min L0 (σ + L0 - σ)))) • ξ = v0
    simp_all
  · intro r _ hd
    have := deriv_const r v0
    grind
  · intro r _ hd
    have : vecEuclideanNorm (deriv γ2 r) ≤ α :=
      speed_line_le ξ v0 hξ (fun r => α * tentPulse L0 (r - σ)) α hα0.le hlip r hd
    linarith
  · intro r
    refine ⟨?_, ?_⟩
    · refine euclideanBall_subset_of_close hLb hm hfit ?_
      show vecEuclideanNorm (v0 - v0) ≤ 1 / 2
      simp_all
    · exact euclideanBall_subset_of_close hLb hm hfit ((hdev r).trans hα1.le)
  · have phaseCenter_sub_eq_driftGap : phaseCenter ξ b (fun r => v0 + (α * tent L0 (max 0 (min L0 (r - σ)))) • ξ) σ (σ + L0) -
          phaseCenter ξ b (fun _ => v0) σ (σ + L0) = driftGap ξ v0 b L0 α := by
      have hc := continuous_tentPulse L0
      have hA : Continuous fun r =>
          vecDot ξ (b (v0 + (α * tent L0 (max 0 (min L0 (r - σ)))) • ξ)) := by
        have hp : Continuous fun r => v0 + (α * tentPulse L0 (r - σ)) • ξ := by fun_prop
        exact (continuous_vecDot_right ξ).comp (hb.continuous.comp hp)
      unfold phaseCenter
      rw [← intervalIntegral.integral_sub (hA.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)]
      have := intervalIntegral.integral_comp_add_left
        (fun r => vecDot ξ (b (v0 + (α * tent L0 (max 0 (min L0 (r - σ)))) • ξ))
          - vecDot ξ (b v0)) (a := 0) (b := L0) σ
      rw [add_zero] at this
      rw [← this]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      grind
    rw [phaseCenter_sub_eq_driftGap]
    exact hΔ

/-- Two opposite phase paths give a uniform loss of total variation at unit frequency, on every
admissible velocity domain containing the block ball. -/
theorem interior_block (d : ℕ) (hd : 1 ≤ d)
    (lam Lam m Lb : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hm : 0 < m) (hmLb : m ≤ Lb) :
    ∃ δ , 0 < δ ∧ δ < 1 ∧ ∀ D (B : CoefficientField d) b,
      SourceSetting lam Lam m Lb D B b →
      ∀ hD
      S
      K,
      RealizesTerminalEvolution D stationary hD
        (zIndependentCoefficient B) b S K →
      IsDomainMonotoneEvolution D stationary
        (zIndependentCoefficient B) b K →
      HasParabolicMarginalBundle D stationary hD
        (zIndependentCoefficient B) K →
      ∀ ξ, vecNormSq ξ = 1 →
      ∀ σ v
      hv,
      euclideanBall v (blockOuter Lb) ⊆ D →
      ∀ hL ν,
      IsFourierProjection K (movingQuery σ (σ + blockTime m Lb) hL v 0 hv) ξ ν →
      TV ν ≤ 1 - δ := by
  have hLb := hm.trans_le hmLb
  obtain ⟨Cstar, hC, hcorr⟩ := corridors_retained_dominated d hd lam Lam hlam hlamLam
  obtain ⟨h, q0, hh, hq0, hcommon⟩ :=
    continued_common_minorant_trimming d hd lam Lam hlam hlamLam
  let δ0 := (3 / 4) * blockMass Cstar m Lb * h * q0
  have hδ0 : 0 < δ0 := by
    exact mul_pos (mul_pos (mul_pos (by norm_num)
      (Real.exp_pos _)) hh) hq0
  let δ := min δ0 (1 / 2)
  have hδ : 0 < δ := lt_min hδ0 (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro J B b hsetting hD S K hreal hmono hpar ξ hξ σ v hv hfit hL ν hν
  let ρ := blockRho Lb
  let η := blockEta m Lb
  let s := σ + blockL0 m
  let T := σ + blockTime m Lb
  let Ω := euclideanBall v (4 * ρ)
  have hρ := blockRho_pos hLb
  have hη := blockEta_pos hm hLb
  have hηρ : η < ρ := blockEta_lt_rho hLb
  have hστ : σ ≤ s := le_add_of_nonneg_right (blockL0_pos hm).le
  have hsT : s ≤ T := by
    dsimp only [s, T, blockTime]
    nlinarith only [sq_nonneg ρ]
  have hsmallfit : Ω ⊆ J :=
    (euclideanBall_mono (by positivity)
      (by dsimp [blockOuter]; linarith)).trans hfit
  have hvJ : v ∈ J := by simpa only [movingDomain_stationary] using hv
  obtain ⟨α, -, -, hpaths⟩ := exists_opposite_paths m Lb σ hm hmLb
    J b hsetting.2.1 hsetting.2.2.2.2.1 ξ v hξ hfit
  let γ1 : ℝ → Vec d := fun _ => v
  let γ2 := fun r =>
    v + (α * tent (blockL0 m) (max 0 (min (blockL0 m) (r - σ)))) • ξ
  obtain ⟨hγ1, hγ2, hstart1, hstart2, hend1, hend2,
    hspeed1, hspeed2, htube, hphase⟩ := hpaths
  change γ1 σ = v at hstart1
  change γ2 σ = v at hstart2
  have hadm : IsAdmissibleEvolutionDomain (euclideanBall (0 : Vec d) η) :=
    Or.inr (Or.inl ⟨0, η, hη, rfl⟩)
  have hΩadm : IsAdmissibleEvolutionDomain Ω :=
    Or.inr (Or.inl ⟨v, 4 * ρ, mul_pos (by norm_num) hρ, rfl⟩)
  obtain ⟨S1, K1, hreal1, -, hpar1, -⟩ :=
    exists_unitBlock_evolution hd lam Lam m Lb J B b hsetting _ γ1 hadm hγ1
  obtain ⟨S2, K2, hreal2, -, hpar2, -⟩ :=
    exists_unitBlock_evolution hd lam Lam m Lb J B b hsetting _ γ2 hadm hγ2
  obtain ⟨S0, K0, hreal0, hmono0, hpar0, -⟩ :=
    exists_unitBlock_evolution hd lam Lam m Lb J B b hsetting Ω stationary
      hΩadm (zeroCurve_piecewiseC1 d)
  have hv1 : v ∈ movingDomain (euclideanBall 0 η) γ1 σ := by
    rw [mem_movingDomain_euclideanBall_iff, hstart1]
    simp only [add_zero, sub_self, vecNormSq, vecDot, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero]
    exact sq_pos_of_pos hη
  have hv2 : v ∈ movingDomain (euclideanBall 0 η) γ2 σ := by
    rw [mem_movingDomain_euclideanBall_iff, hstart2]
    simp only [add_zero, sub_self, vecNormSq, vecDot, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero]
    exact sq_pos_of_pos hη
  let q1 := movingQuery σ s hστ v 0 hv1
  let q2 := movingQuery σ s hστ v 0 hv2
  let qD := movingQuery σ s hστ v 0 hv
  let qT := movingQuery σ T hL v 0 hv
  obtain ⟨-, -, -, -, hsupp1, hsupp2, hmass1, hmass2, hdom⟩ :=
    hcorr m Lb σ J B b hsetting S K hD hreal hmono γ1 γ2 v 0
      hγ1 hγ2 hstart1 hstart2 hend1 hend2 hspeed1 hspeed2
      (fun r => (htube r).1) (fun r => (htube r).2)
      S1 K1 S2 K2 hreal1 hreal2 hpar1 hpar2 q1 q2 qD rfl rfl rfl
  let μ1 := K1.master q1
  let μ2 := K2.master q2
  let N1 := ENNReal.ofReal (blockMass Cstar m Lb / (2 * μ1.real univ)) • μ1
  let N2 := ENNReal.ofReal (blockMass Cstar m Lb / (2 * μ2.real univ)) • μ2
  have hfN1 : IsFiniteMeasure N1 := by
    refine ⟨?_⟩
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ1 univ)
  have hfN2 : IsFiniteMeasure N2 := by
    refine ⟨?_⟩
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ2 univ)
  have hN1supp : N1 (euclideanBall v η ×ˢ univ)ᶜ = 0 := by
    rw [Measure.smul_apply, hsupp1, smul_zero]
  have hN2supp : N2 (euclideanBall v η ×ˢ univ)ᶜ = 0 := by
    rw [Measure.smul_apply, hsupp2, smul_zero]
  let R1 := N1.comap (Subtype.val : EvolutionState Ω stationary s → EvolutionAmbientState d)
  let R2 := N2.comap (Subtype.val : EvolutionState Ω stationary s → EvolutionAmbientState d)
  have hη4ρ : η ≤ 4 * ρ := by linarith only [hηρ, hρ]
  obtain ⟨hR1, hmR1, hsupport1⟩ := retained_ball_comap_properties v η (4 * ρ) s
    hη.le hη4ρ N1 hN1supp
  obtain ⟨hR2, hmR2, hsupport2⟩ := retained_ball_comap_properties v η (4 * ρ) s
    hη.le hη4ρ N2 hN2supp
  have hfR1 : IsFiniteMeasure R1 := inferInstance
  have hfR2 : IsFiniteMeasure R2 := inferInstance
  let E1 := continuedMeasure K0 hsT R1
  let E2 := continuedMeasure K0 hsT R2
  have hE1 : ∀ A, MeasurableSet A → E1 A =
      ∫⁻ p, K0.master (movingQuery s T hsT p.1.1 p.1.2 p.2.1) A ∂ R1 :=
    fun A hA => continuedMeasure_apply K0 hsT R1 hA
  have hE2 : ∀ A, MeasurableSet A → E2 A =
      ∫⁻ p, K0.master (movingQuery s T hsT p.1.1 p.1.2 p.2.1) A ∂ R2 :=
    fun A hA => continuedMeasure_apply K0 hsT R2 hA
  let M := K.master qT
  have hfM : IsFiniteMeasure M := ⟨(K.mass_le_one qT).trans_lt ENNReal.one_lt_top⟩
  have hcontinued : E1 + E2 ≤ M := by
    apply continued_measures_dominated J Ω hD (isOpen_euclideanBall v (4 * ρ)).measurableSet
      B b S K S0 K0 hreal hreal0 hmono hΩadm hsmallfit σ s T hστ hsT qD qT
      ⟨rfl, rfl⟩ rfl R1 R2 _ E1 E2 hE1 hE2
    rw [hR1, hR2]
    exact hdom
  have hs : s = T - 4 * ρ ^ 2 := by dsimp only [s, T, blockTime]; ring
  have ha : 0 < blockMass Cstar m Lb / 2 := div_pos (Real.exp_pos _) (by norm_num)
  have hvΩ : v ∈ movingDomain Ω stationary (T - ρ ^ 2) := by
    rw [movingDomain_stationary]
    change vecNormSq (v - v) < (4 * ρ) ^ 2
    simpa only [sub_self, vecNormSq, vecDot, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero] using sq_pos_of_pos (mul_pos (by norm_num) hρ)
  let qlate := scalarQuery (T - ρ ^ 2) T (sub_le_self _ (sq_nonneg ρ)) v hvΩ
  obtain ⟨-, -, hfloor, F1, F2, hF1, hF2, hFsum, hmap1, hmap2⟩ :=
    hcommon m Lb J B b hsetting v ρ T hvJ hρ hsmallfit
      S0 K0 hreal0 hpar0 hmono0 s (blockMass Cstar m Lb / 2) η hs hsT ha hη hηρ
      R1 R2 hfR1 hfR2 (hmR1.trans hmass1) (hmR2.trans hmass2) hsupport1 hsupport2
      E1 E2 M hfM hE1 hE2 hcontinued qlate rfl
  let Θ := ENNReal.ofReal (blockMass Cstar m Lb / 2 * h) •
    P K0 (isOpen_euclideanBall v (4 * ρ)).measurableSet qlate
  have hfF1 : IsFiniteMeasure F1 := isFiniteMeasure_of_le _ hF1
  have hfF2 : IsFiniteMeasure F2 := isFiniteMeasure_of_le _ hF2
  obtain ⟨hΦ, -, -, hf1, hf2⟩ := block_continued_phase_error lam Lam m Lb Cstar σ
    J B b hsetting ξ v 0 hξ γ1 γ2 hγ1 hγ2 hphase
    S1 K1 S2 K2 S0 K0 hreal1 hreal2 hreal0 q1 q2 rfl rfl
    R1 R2 hR1 hR2 hsT E1 E2 F1 F2 hE1 hE2 hF1 hF2
  have hMone : M.real univ ≤ 1 := by
    simpa only [measureReal_def, ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (K.mass_le_one qT)
  have hmass : blockMass Cstar m Lb * h * q0 / 2 ≤ Θ.real univ := by
    convert hfloor using 1
    ring
  have hphaseν : IsPhaseProjection (phaseCoordinate ξ 0) M ν := by
    intro A hA
    exact hν A hA
  have hcancel := (block_interior_cancellation ξ 0 M F1 F2 Θ (blockMass Cstar m Lb)
    h q0 _ _ hMone hFsum hmap1 hmap2 hmass hΦ hf1 hf2 ν hphaseν)
  exact hcancel.trans (sub_le_sub_left (min_le_left δ0 (1 / 2)) 1)

/-- Source scaled blocks in case W, relative only to the authorized source predecessors. -/
theorem nonzero_frequency_blocks_of_unitBlock (d : ℕ) (hd : 1 ≤ d)
    (lam Lam : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ L δ , 0 < L ∧ 0 < δ ∧ δ < 1 ∧
      ∀ B, IsSectionTwoCoefficient lam Lam B →
      ∀ S
        K,
        RealizesTerminalEvolution univ stationary MeasurableSet.univ
          (zIndependentCoefficient B) id S K →
      ∀ ξ, ξ ≠ 0 →
      ∀ s v (q : EvolutionQuery (univ : Set (Vec d)) stationary),
        q.1 = (s, s + L * (vecEuclideanNorm ξ) ^ (-(2 / 3 : ℝ)), v, 0) →
      ∀ ν, IsFourierProjection K q ξ ν → TV ν ≤ 1 - δ := by
  -- The exact case-W unit-block conditions, conditional only on the authorized
  -- terminal-evolution existence statement.
  obtain ⟨δ, hδ, hδ1, hunit⟩ := interior_block d hd lam Lam 1 1 hlam hlamLam zero_lt_one le_rfl
  have hL : 0 < blockTime 1 1 := by
    unfold blockTime
    have := blockL0_pos (m := 1) one_pos
    positivity
  let L := blockTime 1 1
  refine ⟨L, δ, hL, hδ, hδ1, ?_⟩
  intro B hB S K hreal ξ hξ s v q hq ν hν
  obtain ⟨hr, hr2, hrunit⟩ := frequency_radius_identities hξ
  let r : {r : ℝ // 0 < r} := ⟨vecEuclideanNorm ξ ^ (-(1 / 3)), hr⟩
  let Φ := KineticAffineScaling.ofRadius s v 0 (identityDrift d) r
  let hm : Φ.MapsDomain univ stationary univ stationary :=
    KineticAffineScaling.mapsDomain_wholeSpace Φ
  let K' := KineticAffineScaling.pushKernel hm K
  let S' := fiberOperator K' MeasurableSet.univ
  have hB' := scaledCoefficient_sectionTwo lam Lam B hB s v r
  have hreal' :=
    realizes_ofRadius_wholeSpace s v 0 r hreal
  obtain ⟨hmono', hmargin', -⟩ := iteration_evolution_clauses hd hlam hlamLam
    (scaledCoefficient B s v r) hB' S' K' hreal'
  let q' :=
    wholeSpaceQuery 0 L hL.le (0 : Vec d) 0
  let ν' := fourierKernel K' 0 L hL.le (r.1 ^ 3 • ξ) 0
  have hν' : IsFourierProjection K' q' (r.1 ^ 3 • ξ) ν' :=
    fourierKernel_spec K' 0 L hL.le _ 0
  have hsetting : SourceSetting lam Lam 1 1 univ (scaledCoefficient B s v r) id :=
    ⟨hB', identityDrift_smooth d, zero_lt_one, le_rfl, identityDrift_bounds d,
      Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  have hv' : (0 : Vec d) ∈ movingDomain univ stationary 0 := by
    change 0 ∈ movingDomain (wholeSpace d) (fun _ => 0) 0
    rw [movingDomain_wholeSpace]; exact mem_univ _
  have hL0 : 0 ≤ 0 + L := by linarith only [hL]
  have hq' : movingQuery 0 (0 + L) hL0 0 0 hv' = q' := by
    apply Subtype.ext
    simp
    rfl
  have hνunit : IsFourierProjection K' (movingQuery 0 (0 + L) hL0 0 0 hv')
      (r.1 ^ 3 • ξ) ν' := by
    rw [hq']
    exact hν'
  have hunit' := hunit univ (scaledCoefficient B s v r) id hsetting MeasurableSet.univ
    S' K' hreal' hmono' hmargin' (r.1 ^ 3 • ξ) hrunit
    0 0 hv' (subset_univ _) hL0 ν' hνunit
  have hquery : KineticAffineScaling.queryMap hm q' = q := by
    apply Subtype.ext
    rw [hq]
    change (s + r.1 ^ 2 * 0, s + r.1 ^ 2 * L,
      v + r.1 • 0, 0 +
        (r.1 ^ 2 * 0) • identityDrift d v + r.1 ^ 3 • 0) = _
    simp
    rw [hr2, mul_comm L]
  have hνmap : IsFourierProjection K (KineticAffineScaling.queryMap hm q') ξ ν := by
    rw [hquery]; exact hν
  have htv := (realizes_ofRadius_fourier_tv s v 0 r hreal hreal' q' ξ ν ν'
    hνmap hν').2
  change (totalVariationNorm ν).toReal ≤ 1 - δ
  rw [htv]
  exact hunit'

/-- The floor estimate includes the zero-block case without a lower bound on duration. -/
theorem decay_floor_power {a x : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    a ^ Nat.floor x ≤ a ^ (x - 1) := by
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_ge ha ha1
  have hf := Nat.lt_floor_add_one x
  linarith only [hf]

/-- The source real power is exactly its exponential with prefactor a inverse. -/
theorem decay_power_exponential {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (t N : ℝ) :
    a ^ (t * N / L - 1) = a⁻¹ * Real.exp (-(-Real.log a / L) * t * N) := by
  rw [Real.rpow_sub ha, Real.rpow_one, div_eq_mul_inv, mul_comm _ a⁻¹,
    Real.rpow_def_of_pos ha]
  congr 2
  field_simp

/-- The Fourier measure of a Borel set depends measurably on the complete query. -/
theorem measurable_fourierProjection_apply {d : ℕ} {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (ξ : Vec d)
    (E : Set (Vec d)) (hE : MeasurableSet E) :
    Measurable (fun q => fourierProjection K q ξ E) := by
  have hm : Measurable (fun p : EvolutionQuery Ω γ × EvolutionAmbientState d =>
      fourierPhase ξ p.1.1.2.2.2 p.2) := by
    unfold fourierPhase vecDot
    fun_prop
  convert ((hm.indicator (measurable_snd (hE.prod MeasurableSet.univ))).stronglyMeasurable.integral_kernel_prod_right' (κ := K.master)).measurable using 1
  funext q
  rw [fourierProjection_spec K q ξ E hE, ← integral_indicator (hE.prod MeasurableSet.univ)]
  rfl

/-- Whole-space Fourier kernels are Borel in their starting velocity. -/
theorem measurable_fourierKernel_apply {d : ℕ}
    (K : MovingFiberKernel (wholeSpace d) (fun _ => 0))
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ : Vec d)
    (E : Set (Vec d)) (hE : MeasurableSet E) :
    Measurable (fun v => fourierKernel K σ τ hστ ξ v E) := (measurable_fourierProjection_apply K ξ E hE).comp
    ((measurable_const.prodMk (measurable_const.prodMk
      (measurable_id.prodMk measurable_const))).subtype_mk)

/-- A modulus-one density has precisely the original positive variation measure. -/
theorem variation_density_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (g : α → ℂ) (hg : Measurable g) (hn : ∀ x, ‖g x‖ = 1) :
    (μ.withDensityᵥ g).variation = μ := by
  rw [Measure.variation_withDensityᵥ (Integrable.mono' (integrable_const 1)
    hg.aestronglyMeasurable (Filter.Eventually.of_forall (fun x => (hn x).le)))]
  have he : (fun x => ‖g x‖ₑ) = 1 := by
    funext x
    rw [← ofReal_norm, hn x]
    norm_num
  simp_all

/-- Complex integration against a modulus-one density is ordinary weighted integration. -/
theorem integral_density_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (g : α → ℂ) (hg : Measurable g) (hn : ∀ x, ‖g x‖ = 1)
    (f : α → ℂ) (hf : Integrable f μ) :
    (∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ.withDensityᵥ g]) =
      ∫ x, f x * g x ∂μ := by
  let ν := μ.withDensityᵥ g
  have hv : ν.variation = μ := variation_density_one μ g hg hn
  have : IsFiniteMeasure ν.variation := by rw [hv]; infer_instance
  have hgi : Integrable g μ := Integrable.mono' (integrable_const (1 : ℝ))
    hg.aestronglyMeasurable (Filter.Eventually.of_forall (fun x => (hn x).le))
  have hm : ∀ f : α → ℂ, Integrable f μ → Integrable (fun x => f x * g x) μ :=
    fun f hf => hf.mul_bdd hg.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => (hn x).le))
  let J : (α →₁[μ] ℂ) →ₗ[ℝ] ℂ :=
    { toFun := fun u => ∫ x, u x * g x ∂μ
      map_add' := fun u v => by
        rw [← integral_add (hm u (L1.integrable_coeFn u)) (hm v (L1.integrable_coeFn v))]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add u v] with x hx
        simp only [hx, Pi.add_apply, add_mul]
      map_smul' := fun c u => by
        rw [← integral_smul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c u] with x hx
        simp only [hx, Pi.smul_apply, smul_mul_assoc, RingHom.id_apply] }
  have hJ : ∀ u, ‖J u‖ ≤ 1 * ‖u‖ := by
    intro u
    calc
      _ ≤ ∫ x, ‖u x * g x‖ ∂μ := norm_integral_le_integral_norm _
      _ = 1 * ‖u‖ := by
        simp only [norm_mul, hn, mul_one, one_mul, L1.norm_eq_integral_norm]
  have hc := (J.mkContinuous 1 hJ).continuous
  apply hf.induction (P := fun f =>
    (∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) = ∫ x, f x * g x ∂μ)
  · intro c E hE hfinite
    rw [VectorMeasure.integral_indicator_const c hE, withDensityᵥ_apply hgi hE]
    change c * (∫ x in E, g x ∂μ) = ∫ x, E.indicator (fun _ => c) x * g x ∂μ
    rw [← integral_const_mul]
    have he : (fun x => E.indicator (fun _ => c) x * g x) =
        E.indicator (fun x => c * g x) := by
      funext x
      by_cases hx : x ∈ E <;> simp only [Set.indicator, hx, ↓reduceIte, zero_mul]
    rw [he, integral_indicator hE]
  · intro f₁ f₂ hd h₁ h₂ he₁ he₂
    have hi₁ : ν.Integrable f₁ := by simpa only [VectorMeasure.Integrable, hv] using h₁
    have hi₂ : ν.Integrable f₂ := by simpa only [VectorMeasure.Integrable, hv] using h₂
    rw [VectorMeasure.integral_add hi₁ hi₂, he₁, he₂, ← integral_add (hm f₁ h₁) (hm f₂ h₂)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => (add_mul (f₁ x) (f₂ x) (g x)).symm)
  · apply isClosed_eq _ hc
    have hcv := VectorMeasure.continuous_integral (μ := ν)
      (B := ContinuousLinearMap.mul ℝ ℂ)
    rw [hv] at hcv
    exact hcv
  · intro f₁ f₂ he hi hp
    have heν : f₁ =ᵐ[ν.variation] f₂ := by simpa only [hv] using he
    rw [← VectorMeasure.integral_congr_ae heν, hp]
    apply integral_congr_ae
    exact he.mono (fun x hx => congrArg (fun z => z * g x) hx)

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
      (Filter.Eventually.of_forall (fun w => hC w.1))
  have hiv : ((K.master q).withDensityᵥ g).Integrable (f ∘ Prod.fst) := by
    simpa only [VectorMeasure.Integrable, hv, Function.comp_def] using hi
  rw [VectorMeasure.integral_map measurable_fst hf.aestronglyMeasurable hiv]
  exact integral_density_one _ g (continuous_fourierPhase ξ _).measurable
    (norm_fourierPhase ξ _) _ hi

/-- Ambient position translation is Borel. -/
theorem measurable_evolutionAmbientStateShift {d : ℕ} (h : Vec d) :
    Measurable (evolutionAmbientStateShift h) := measurable_fst.prodMk (measurable_snd.add_const h)

/-- Translation on the terminal state subtype is Borel. -/
theorem measurable_evolutionStateShift {d : ℕ} (Ω : Set (Vec d))
    (γ : ℝ → Vec d) (σ : ℝ) (h : Vec d) :
    Measurable (evolutionStateShift Ω γ σ h) :=
  ((measurable_evolutionAmbientStateShift h).comp measurable_subtype_coe).subtype_mk

/-- Fiber covariance pushes forward to the ambient master measures. -/
theorem master_translation {d : ℕ} {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (hΩ : MeasurableSet Ω) (K : MovingFiberKernel Ω γ)
    (hcov : IsTranslationCovariantEvolution Ω γ hΩ K)
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ) (h : Vec d) :
    Measure.map (evolutionAmbientStateShift h)
        (K.master (evolutionQueryOfState Ω γ σ τ hστ p)) =
      K.master (evolutionQueryOfState Ω γ σ τ hστ (evolutionStateShift Ω γ σ h p)) := by
  rw [← K.map_fiberKernel_eq_master hΩ σ τ hστ p,
    Measure.map_map (measurable_evolutionAmbientStateShift h) measurable_subtype_coe]
  have hc := congrArg
    (Measure.map Subtype.val)
    (hcov σ τ hστ h p)
  rwa [Measure.map_map measurable_subtype_coe
    (measurable_evolutionStateShift Ω γ τ h), K.map_fiberKernel_eq_master] at hc

/-- Translating both positions leaves the displacement Fourier phase unchanged. -/
theorem fourierPhase_shift {d : ℕ} (ξ z h : Vec d) (w : EvolutionAmbientState d) :
    fourierPhase ξ (z + h) (evolutionAmbientStateShift h w) = fourierPhase ξ z w := by
  simp [fourierPhase, evolutionAmbientStateShift]

/-- The Fourier projection is independent of simultaneous starting-position translation. -/
theorem fourierProjection_translation {d : ℕ} {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (hΩ : MeasurableSet Ω) (K : MovingFiberKernel Ω γ)
    (hcov : IsTranslationCovariantEvolution Ω γ hΩ K)
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ) (h ξ : Vec d) :
    fourierProjection K
      (evolutionQueryOfState Ω γ σ τ hστ (evolutionStateShift Ω γ σ h p)) ξ =
    fourierProjection K (evolutionQueryOfState Ω γ σ τ hστ p) ξ := by
  apply VectorMeasure.ext
  intro E hE
  rw [fourierProjection_spec K _ ξ E hE, fourierProjection_spec K _ ξ E hE,
    ← master_translation hΩ K hcov σ τ hστ p h]
  rw [← integral_indicator (hE.prod MeasurableSet.univ),
    ← integral_indicator (hE.prod MeasurableSet.univ)]
  rw [integral_map (measurable_evolutionAmbientStateShift h).aemeasurable
    (((continuous_fourierPhase ξ _).measurable.indicator
      (hE.prod MeasurableSet.univ)).aestronglyMeasurable)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro w
  change (E ×ˢ univ).indicator (fourierPhase ξ (p.1.2 + h))
    (evolutionAmbientStateShift h w) = (E ×ˢ univ).indicator (fourierPhase ξ p.1.2) w
  by_cases hw : w.1 ∈ E
  · rw [indicator_of_mem (by aesop),
      indicator_of_mem (by grind), fourierPhase_shift]
  · rw [indicator_of_notMem (fun hw' => hw hw'.1),
      indicator_of_notMem (fun hw' => hw hw'.1)]

/-- Starting position does not affect the whole-space Fourier kernel. -/
theorem fourierKernel_eq_startingPosition {d : ℕ}
    (K : MovingFiberKernel (wholeSpace d) (fun _ => 0))
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0)
      MeasurableSet.univ K)
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ v z : Vec d) :
    fourierProjection K (wholeSpaceQuery σ τ hστ v z) ξ =
      fourierKernel K σ τ hστ ξ v := by
  let p : EvolutionState (wholeSpace d) (fun _ => 0) σ :=
    ⟨(v, 0), (wholeSpaceQuery σ τ hστ v 0).property.2⟩
  have hq : evolutionQueryOfState (wholeSpace d) (fun _ => 0) σ τ hστ
      (evolutionStateShift (wholeSpace d) (fun _ => 0) σ z p) =
      wholeSpaceQuery σ τ hστ v z := by
    apply Subtype.ext
    simp [evolutionQueryOfState, evolutionStateShift, evolutionAmbientStateShift,
      wholeSpaceQuery, p]
  exact (congrArg (fun q => fourierProjection K q ξ) hq).symm.trans
    ((fourierProjection_translation MeasurableSet.univ K hcov σ τ hστ p z ξ).trans (congrArg (fun q => fourierProjection K q ξ) rfl))

/-- Integrals against the ambient master measure equal integrals against the derived fiber. -/
theorem master_integral_eq_fiber {d : ℕ} {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω)
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ)
    (f : EvolutionAmbientState d → ℂ) (hf : Measurable f) :
    (∫ w, f w ∂K.master (evolutionQueryOfState Ω γ σ τ hστ p)) =
      ∫ w, f w.1 ∂K.fiberKernel hΩ σ τ hστ p := by
  rw [← K.map_fiberKernel_eq_master hΩ σ τ hστ p]
  exact integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable

/-- Fourier phases factor at the intermediate position, with the source sign convention. -/
theorem fourierPhase_factor {d : ℕ} (ξ z : Vec d)
    (w w' : EvolutionAmbientState d) :
    fourierPhase ξ z w' = fourierPhase ξ z w * fourierPhase ξ w.2 w' := by
  have hd : vecDot ξ (w'.2 - z) =
      vecDot ξ (w.2 - z) + vecDot ξ (w'.2 - w.2) := by
    unfold vecDot
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp
    ring
  unfold fourierPhase
  rw [hd, Complex.ofReal_add, mul_add, Complex.exp_add]

/-- Chapman--Kolmogorov gives iterated integration of every bounded Borel complex datum. -/
theorem master_integral_composition {d : ℕ} {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω)
    (hcomp : K.HasComposition hΩ) (σ r τ : ℝ) (hσr : σ ≤ r) (hrτ : r ≤ τ)
    (p : EvolutionState Ω γ σ) (f : EvolutionAmbientState d → ℂ)
    (hf : Measurable f) (hbound : ∃ C , ∀ w, ‖f w‖ ≤ C) :
    (∫ w, f w ∂K.master (evolutionQueryOfState Ω γ σ τ (hσr.trans hrτ) p)) =
      ∫ w, (∫ w', f w' ∂K.master (evolutionQueryOfState Ω γ r τ hrτ w))
        ∂K.fiberKernel hΩ σ r hσr p := by
  rw [master_integral_eq_fiber K hΩ σ τ (hσr.trans hrτ) p f hf,
    hcomp σ r τ hσr hrτ]
  have hi : Integrable (fun w => f w.1)
      ((K.fiberKernel hΩ r τ hrτ ∘ₖ K.fiberKernel hΩ σ r hσr) p) := by
    obtain ⟨C, hC⟩ := hbound
    exact Integrable.mono' (integrable_const C)
      (hf.comp measurable_subtype_coe).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun w => hC w.1))
  rw [ProbabilityTheory.Kernel.integral_comp hi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun w =>
    (master_integral_eq_fiber K hΩ r τ hrτ w f hf).symm

/-- Every Fourier kernel value has norm at most one, uniformly in the Borel set. -/
theorem fourierKernel_apply_norm_le_one {d : ℕ}
    (K : MovingFiberKernel (wholeSpace d) (fun _ => 0))
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ v : Vec d) (E : Set (Vec d)) :
    ‖fourierKernel K σ τ hστ ξ v E‖ ≤ 1 := by
  have he :=
    (measure_mono (subset_univ E)).trans
      (fourierKernel_totalVariation_le_one K σ τ hστ ξ v)
  have hn := VectorMeasure.norm_measure_le_variation
     (ne_of_lt (he.trans_lt ENNReal.one_lt_top))
  exact hn.trans (by simpa [Measure.real] using
    ENNReal.toReal_mono ENNReal.one_ne_top he)

/-- The Fourier kernel obeys temporal composition with complex multiplication pairing. -/
theorem fourierKernel_composition {d : ℕ}
    (K : MovingFiberKernel (wholeSpace d) (fun _ => 0))
    (hcomp : K.HasComposition MeasurableSet.univ)
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) (fun _ => 0)
      MeasurableSet.univ K)
    (σ r τ : ℝ) (hσr : σ ≤ r) (hrτ : r ≤ τ) (ξ v : Vec d)
    (E : Set (Vec d)) (hE : MeasurableSet E) :
    fourierKernel K σ τ (hσr.trans hrτ) ξ v E =
      ∫ᵛ v', fourierKernel K r τ hrτ ξ v' E
        ∂[ContinuousLinearMap.mul ℝ ℂ; fourierKernel K σ r hσr ξ v] := by
  let p : EvolutionState (wholeSpace d) (fun _ => 0) σ :=
    ⟨(v, 0), (wholeSpaceQuery σ r hσr v 0).property.2⟩
  let f := fun v' => fourierKernel K r τ hrτ ξ v' E
  let g := (E ×ˢ univ).indicator (fourierPhase ξ 0)
  have hf := measurable_fourierKernel_apply K r τ hrτ ξ E hE
  have hgb : ∃ C , ∀ w, ‖g w‖ ≤ C := by
    refine ⟨1, fun w => ?_⟩
    by_cases hw : w ∈ E ×ˢ univ
    · simpa [g, indicator_of_mem hw] using (norm_fourierPhase ξ 0 w).le
    · simp [g, indicator_of_notMem hw, zero_le_one]
  rw [fourierProjection_integral_complex K _ ξ _
    (fourierKernel_spec K σ r hσr ξ v) f hf ⟨1, fun v' => fourierKernel_apply_norm_le_one K r τ hrτ ξ v' E⟩]
  change _ = ∫ w, f w.1 * fourierPhase ξ 0 w
    ∂K.master (evolutionQueryOfState (wholeSpace d) (fun _ => 0) σ r hσr p)
  rw [fourierKernel_spec K σ τ (hσr.trans hrτ) ξ v E hE,
    ← integral_indicator (hE.prod MeasurableSet.univ)]
  change (∫ w, g w ∂K.master
    (evolutionQueryOfState (wholeSpace d) (fun _ => 0) σ τ (hσr.trans hrτ) p)) = _
  rw [master_integral_composition K MeasurableSet.univ hcomp σ r τ hσr hrτ p g ((continuous_fourierPhase ξ 0).measurable.indicator
    (hE.prod MeasurableSet.univ)) hgb,
    master_integral_eq_fiber K MeasurableSet.univ σ r hσr p
      (fun w => f w.1 * fourierPhase ξ 0 w)
      ((hf.comp measurable_fst).mul (continuous_fourierPhase ξ 0).measurable)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro w
  change (∫ w', g w' ∂K.master (wholeSpaceQuery r τ hrτ w.1.1 w.1.2)) =
    fourierKernel K r τ hrτ ξ w.1.1 E * fourierPhase ξ 0 w.1
  rw [← fourierKernel_eq_startingPosition K hcov r τ hrτ ξ w.1.1 w.1.2,
    fourierProjection_spec K _ ξ E hE,
    ← integral_indicator (hE.prod MeasurableSet.univ), ← integral_mul_const]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro w'
  by_cases hw' : w'.1 ∈ E
  · simp [g, indicator_of_mem (show w' ∈ E ×ˢ univ from ⟨hw', mem_univ _⟩)]
    rw [fourierPhase_factor ξ 0 w.1 w', mul_comm]
    rfl
  · simp [g, indicator_of_notMem
      (show w' ∉ E ×ˢ univ from fun hw => hw' hw.1), zero_mul]

end KineticAleksandrovChallenge
