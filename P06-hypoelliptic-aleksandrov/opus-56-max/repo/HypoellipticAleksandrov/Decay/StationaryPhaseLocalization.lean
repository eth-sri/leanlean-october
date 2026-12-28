module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Decay.InfinityBarrier
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import Mathlib.Tactic.Positivity
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Ring
public import HypoellipticAleksandrov.Holder.BarrierCutoffOne
public import HypoellipticAleksandrov.Holder.CenteredCylinderEventuallySubsetOpen
public import HypoellipticAleksandrov.Evolution.DifferentiableAtDiffusionField
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.FieldSimp
public import Mathlib.MeasureTheory.Measure.Module
public import HypoellipticAleksandrov.Holder.CovarianceDet
public import HypoellipticAleksandrov.Decay.VecDotMulVecLowerOfLoewner
public import HypoellipticAleksandrov.Occupation.VariationLeRemainderAddOfCancellation
public import HypoellipticAleksandrov.Evolution.KineticAffineScalingPointPointInv

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped MatrixOrder ENNReal Topology NNReal

namespace KineticAleksandrovChallenge

/-- The operator on the quadratic transported-variable penalty. -/
theorem lop_infinityBarrier {d : ℕ} (B : CoefficientField d)
    (b : Vec d → Vec d) (η M τ : ℝ) (z0 : Vec d) (p : KineticPoint d) :
    lop B b (infinityBarrier η M τ z0) p =
      η * Real.exp ((M + 1) * (τ - p.time)) *
        (-(M + 1) * (1 + vecNormSq (p.velocity - z0)) +
          2 * vecDot (b p.position) (p.velocity - z0)) := by
  have ht : kineticTimeDerivative (infinityBarrier η M τ z0) p =
      η * (1 + vecNormSq (p.velocity - z0)) *
        (Real.exp ((M + 1) * (τ - p.time)) * (-(M + 1))) := by
    have he := ((((hasDerivAt_id p.time).const_sub τ).const_mul (M + 1)).exp.const_mul (η * (1 + vecNormSq (p.velocity - z0)))).deriv
    change kineticTimeDerivative (infinityBarrier η M τ z0) p = _ at he
    simpa using he
  have hg : kineticVelocityGradient (infinityBarrier η M τ z0) p =
      fun i => 2 * (η * Real.exp ((M + 1) * (τ - p.time))) * (p.velocity i - z0 i) := by
    have hf : (fun z => infinityBarrier η M τ z0 ⟨p.time, p.position, z⟩) =
        fun z => (fun s => η * Real.exp ((M + 1) * (τ - p.time)) * (1 + s))
          (vecNormSq (z - z0)) := by
      funext z
      unfold infinityBarrier
      ring
    unfold kineticVelocityGradient
    rw [hf, classicalGradient_comp_vecNormSq_sub
      ((contDiffAt_affine_weight _ _ _).differentiableAt (by norm_num)), deriv_affine_weight]
  have hh : diffusedHessian (infinityBarrier η M τ z0) p = 0 := by
    have hzero : (fun y => kineticPositionGradient
        (infinityBarrier η M τ z0) ⟨p.time, y, p.velocity⟩) = fun _ => 0 := by
      funext y i
      change fderiv ℝ (fun _ => η *
        (1 + vecNormSq (p.velocity - z0)) *
        Real.exp ((M + 1) * (τ - p.time))) y (basisVec i) = 0
      simp
    aesop
  unfold lop transportedForwardOperatorOfTimeDiffusedCoefficient transportedForwardOperator
  rw [hg, hh]
  simp
  have hd : vecDot (b p.position)
      (fun i => 2 * (η * Real.exp ((M + 1) * (τ - p.time))) * (p.velocity i - z0 i)) =
      2 * (η * Real.exp ((M + 1) * (τ - p.time))) *
        vecDot (b p.position) (p.velocity - z0) := by
    simp [vecDot, Pi.sub_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith

/-- A local drift bound makes the quadratic infinity penalty a strict supersolution. -/
theorem lop_infinityBarrier_le {d : ℕ} (B : CoefficientField d)
    (b : Vec d → Vec d) {η M τ : ℝ} (hη : 0 ≤ η) (hM : 0 ≤ M)
    (z0 : Vec d) (p : KineticPoint d) (hb : vecEuclideanNorm (b p.position) ≤ M) :
    lop B b (infinityBarrier η M τ z0) p ≤ -infinityBarrier η M τ z0 p := by
  have hcs := abs_vecDot_le_vecEuclideanNorm_mul (b p.position) (p.velocity - z0)
  have hn := vecEuclideanNorm_nonneg (p.velocity - z0)
  have hsq := vecEuclideanNorm_sq (p.velocity - z0)
  have hdot : 2 * vecDot (b p.position) (p.velocity - z0) ≤
      M * (1 + vecNormSq (p.velocity - z0)) := by
    have hm' := mul_nonneg hM (sq_nonneg (vecEuclideanNorm (p.velocity - z0) - 1))
    nlinarith [le_abs_self (vecDot (b p.position) (p.velocity - z0))]
  rw [lop_infinityBarrier]
  unfold infinityBarrier
  have hh := mul_le_mul_of_nonneg_left hdot
    (mul_nonneg hη (Real.exp_pos ((M + 1) * (τ - p.time))).le)
  nlinarith

/-- The quadratic penalty dominates every level uniformly at transported infinity. -/
theorem infinityBarrier_uniform_growth {d : ℕ} {η M τ : ℝ}
    (hη : 0 < η) (hM : 0 ≤ M) (z0 : Vec d) (A : ℝ) :
    ∃ R , 0 ≤ R ∧ ∀ p , p.time ≤ τ →
      R ≤ vecEuclideanNorm p.velocity → A ≤ infinityBarrier η M τ z0 p := by
  let Q := max (A / η) 0 + 1
  refine ⟨vecEuclideanNorm z0 + Q, ?_, ?_⟩
  · exact add_nonneg (vecEuclideanNorm_nonneg _)
      (by positivity)
  · intro p ht hp
    have htriangle := vecEuclideanNorm_add_le (p.velocity - z0) z0
    rw [sub_add_cancel] at htriangle
    have hsq := vecEuclideanNorm_sq (p.velocity - z0)
    have hbase : A ≤ η * (1 + vecNormSq (p.velocity - z0)) := by
      have hAs : A ≤ η * Q := by
        simpa [mul_comm] using (div_le_iff₀ hη).mp (by linarith [le_max_left (A / η) 0])
      exact hAs.trans (mul_le_mul_of_nonneg_left
        (by nlinarith) hη.le)
    exact hbase.trans (le_mul_of_one_le_right
      (mul_nonneg hη.le (by nlinarith)) (Real.one_le_exp (mul_nonneg (by linarith) (sub_nonneg.mpr ht))))

/-- An explicit Euclidean Lipschitz bound implies continuity in the native topology. -/
theorem continuous_of_euclidean_lipschitz {d : ℕ} {Lb : ℝ}
    {b : Vec d → Vec d} (hb : HasEuclideanLipschitzDrift Lb b) :
    Continuous b := by
  let K : ℝ≥0 := ⟨|Lb| * Real.sqrt d, mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)⟩
  apply (LipschitzWith.of_dist_le_mul (K := K) ?_).continuous
  intro x y
  simp [dist_eq_norm]
  calc
    ‖b x - b y‖ ≤ vecEuclideanNorm (b x - b y) := norm_le_vecEuclideanNorm _
    _ ≤ _ := hb x y
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (vecEuclideanNorm_nonneg _)
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (vecEuclideanNorm_le_sqrt_natCast_mul_norm _)
        (abs_nonneg _)
    _ = K * ‖x - y‖ := by change _ = (|Lb| * Real.sqrt d) * ‖x - y‖; ring

/-- The quadratic infinity penalty is slice regular everywhere. -/
theorem infinityBarrier_isSliceRegularAt {d : ℕ} (η M τ : ℝ) (z0 : Vec d)
    (p : KineticPoint d) : IsSliceRegularAt (infinityBarrier η M τ z0) p := by
  apply IsSliceRegularAt.of_contDiffAt
  unfold rawLift infinityBarrier vecNormSq vecDot
  fun_prop

/-- The phase center has the source integrand as its derivative at interior times. -/
theorem phaseCenter_hasDerivAt {d : ℕ} (ξ : Vec d)
    {Lb : ℝ} {b : Vec d → Vec d} (hb : HasEuclideanLipschitzDrift Lb b)
    {γ : ℝ → Vec d} {σ τ t : ℝ} (hγ : ContinuousOn γ (Icc σ τ))
    (ht : t ∈ Ioo σ τ) :
    HasDerivAt (phaseCenter ξ b γ σ) (vecDot ξ (b (γ t))) t := by
  have hc : Continuous (fun y => vecDot ξ (b y)) := continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((continuous_apply i).comp (continuous_of_euclidean_lipschitz hb))
  have hf := hc.comp_continuousOn hγ
  exact intervalIntegral.integral_hasDerivAt_right ((hf.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
      (hf.mono Ioo_subset_Icc_self) t ht) (hf.continuousAt (Icc_mem_nhds ht.1 ht.2))

/-- The signed phase is independent of the diffused coordinate. -/
theorem phase_diffused_hessian {d : ℕ} (sgn : ℝ) (ξ z0 : Vec d)
    (b : Vec d → Vec d) (γ : ℝ → Vec d) (σ Lb ρ : ℝ)
    (p : KineticPoint d) :
    diffusedHessian (phaseBarrier sgn ξ z0 b γ σ Lb ρ) p = 0 := by
  have hg : (fun y => kineticPositionGradient
      (phaseBarrier sgn ξ z0 b γ σ Lb ρ) ⟨p.time, y, p.velocity⟩) = fun _ => 0 := by
    funext y i
    change fderiv ℝ (fun _ =>
      sgn * (vecDot ξ (p.velocity - z0) - phaseCenter ξ b γ σ p.time) -
      Lb * ρ * (p.time - σ)) y (basisVec i) = 0
    simp
  aesop

/-- The transported gradient of the signed phase is its signed unit direction. -/
theorem phase_velocity_gradient {d : ℕ} (sgn : ℝ) (ξ z0 : Vec d)
    (b : Vec d → Vec d) (γ : ℝ → Vec d) (σ Lb ρ : ℝ)
    (p : KineticPoint d) :
    kineticVelocityGradient (phaseBarrier sgn ξ z0 b γ σ Lb ρ) p = sgn • ξ := by
  let L :=
    ∑ i, (sgn * ξ i) • (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)
  have h : HasFDerivAt
      (fun z => phaseBarrier sgn ξ z0 b γ σ Lb ρ ⟨p.time, p.position, z⟩)
      L p.velocity := by
    have hd : HasFDerivAt (fun z => vecDot ξ (z - z0))
        (∑ i, ξ i • (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)) p.velocity := HasFDerivAt.fun_sum fun i _ =>
        ((hasFDerivAt_apply i p.velocity).sub_const (z0 i)).const_mul (ξ i)
    convert ((hd.sub_const (phaseCenter ξ b γ σ p.time)).const_mul sgn).sub_const
      (Lb * ρ * (p.time - σ)) using 1
    · rfl
    · simp [L, Finset.smul_sum, smul_smul]
  ext i
  change fderiv ℝ _ p.velocity (basisVec i) = _
  rw [h.fderiv]
  simp [L]

/-- The signed affine phase barrier has nonpositive transported operator in the tube. -/
theorem phase_barrier_drift {d : ℕ} (B : CoefficientField d)
    (b : Vec d → Vec d) (γ : ℝ → Vec d)
    (σ τ Lb ρ : ℝ) (hρ : 0 < ρ) (ξ z0 : Vec d) (hξ : vecNormSq ξ = 1)
    (hb : HasEuclideanLipschitzDrift Lb b) (hγ : ContinuousOn γ (Icc σ τ))
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    (p : KineticPoint d) (ht : p.time ∈ Ioo σ τ)
    (hv : p.position ∈ euclideanBall (γ p.time) ρ) :
    lop B b (phaseBarrier sgn ξ z0 b γ σ Lb ρ) p =
      sgn * vecDot ξ (b p.position - b (γ p.time)) - Lb * ρ ∧
    lop B b (phaseBarrier sgn ξ z0 b γ σ Lb ρ) p ≤ 0 := by
  have htime : kineticTimeDerivative (phaseBarrier sgn ξ z0 b γ σ Lb ρ) p =
      -sgn * vecDot ξ (b (γ p.time)) - Lb * ρ := by
    change deriv (fun t => sgn * (vecDot ξ (p.velocity - z0) -
      phaseCenter ξ b γ σ t) - Lb * ρ * (t - σ)) p.time = _
    have he := ((((hasDerivAt_const p.time (vecDot ξ (p.velocity - z0))).sub
      (phaseCenter_hasDerivAt ξ hb hγ ht)).const_mul sgn).sub
      (((hasDerivAt_id p.time).sub_const σ).const_mul (Lb * ρ))).deriv
    change deriv (fun t => sgn * (vecDot ξ (p.velocity - z0) -
      phaseCenter ξ b γ σ t) - Lb * ρ * (t - σ)) p.time = _ at he
    linarith
  have heq : lop B b (phaseBarrier sgn ξ z0 b γ σ Lb ρ) p =
      sgn * vecDot ξ (b p.position - b (γ p.time)) - Lb * ρ := by
    unfold lop transportedForwardOperatorOfTimeDiffusedCoefficient transportedForwardOperator
    rw [htime, phase_diffused_hessian, phase_velocity_gradient]
    simp
    have hd : vecDot (b p.position) (sgn • ξ) =
        sgn * vecDot ξ (b p.position) := by
      unfold vecDot
      simp [Finset.mul_sum]
      grind
    rw [hd]
    have hs : vecDot ξ (b p.position - b (γ p.time)) =
        vecDot ξ (b p.position) - vecDot ξ (b (γ p.time)) := by
      simp [vecDot, mul_sub, Finset.sum_sub_distrib]
    rw [hs]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hnorm : vecEuclideanNorm ξ = 1 := by
    simp [vecEuclideanNorm, hξ]
  have hLb : 0 ≤ Lb := by
    have hh := hb ξ 0
    have hn : vecEuclideanNorm (ξ - 0) = 1 := by simp_all
    rw [hn, mul_one] at hh
    exact (vecEuclideanNorm_nonneg _).trans hh
  have hdot : |vecDot ξ (b p.position - b (γ p.time))| ≤ Lb * ρ := by
    calc
      _ ≤ vecEuclideanNorm ξ * vecEuclideanNorm
          (b p.position - b (γ p.time)) := abs_vecDot_le_vecEuclideanNorm_mul _ _
      _ = vecEuclideanNorm (b p.position - b (γ p.time)) := by simp_all
      _ ≤ _ := hb _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mem_euclideanBall_iff_vecEuclideanNorm_lt hρ).mp hv).le hLb
  rcases hsgn with rfl | rfl
  · grind
  grind

/-- A smooth monotone phase cutoff dominates every `[0,1]` test in the forbidden set. -/
theorem exists_phase_cutoff {E : Type*} [TopologicalSpace E]
    {φ q : E → ℝ} (hφ : HasCompactSupport φ) (hq : Continuous q)
    (hs : tsupport φ ⊆ {x | 0 < q x}) (hbound : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    ∃ χ , ContDiff ℝ (⊤ : ℕ∞) χ ∧ Monotone χ ∧
      χ 0 = 0 ∧ (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧ (∀ x, φ x ≤ χ (q x)) := by
  -- A compact test supported in a positive phase region has a uniform positive margin.
  obtain ⟨δ, hδ, hm⟩ : ∃ δ , 0 < δ ∧ ∀ x ∈ tsupport φ, δ ≤ q x := by
    by_cases he : (tsupport φ).Nonempty
    · obtain ⟨x, hx, hmin⟩ := hφ.exists_isMinOn he hq.continuousOn
      tauto
    · exact ⟨1, zero_lt_one, fun x hx => False.elim (he ⟨x, hx⟩)⟩
  refine ⟨fun r => Real.smoothTransition (r / δ), ?_, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · intro r s hrs
    exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right hrs hδ.le)
  · simp
  · intro r
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro x
    change φ x ≤ Real.smoothTransition (q x / δ)
    by_cases hx : x ∈ tsupport φ
    · rw [Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr (hm x hx))]
      grind
    · rw [image_eq_zero_of_notMem_tsupport hx]
      exact Real.smoothTransition.nonneg _

/-- The phase barrier is slice regular; no derivative of the moving center is needed. -/
theorem phaseBarrier_isSliceRegularAt {d : ℕ} (sgn : ℝ) (ξ z0 : Vec d)
    {b : Vec d → Vec d} {Lb : ℝ} (hb : HasEuclideanLipschitzDrift Lb b)
    {γ : ℝ → Vec d} {σ τ ρ : ℝ} (hγ : ContinuousOn γ (Icc σ τ))
    (p : KineticPoint d) (ht : p.time ∈ Ioo σ τ) :
    IsSliceRegularAt (phaseBarrier sgn ξ z0 b γ σ Lb ρ) p := by
  -- The signed phase barrier has its explicit time derivative at interior times.
  have phaseBarrier_hasDerivAt : HasDerivAt (fun t => phaseBarrier sgn ξ z0 b γ σ Lb ρ ⟨t, p.position, p.velocity⟩)
        (sgn * (0 - vecDot ξ (b (γ p.time))) - Lb * ρ) p.time := by
    convert
      (((hasDerivAt_const p.time (vecDot ξ (p.velocity - z0))).sub
        (phaseCenter_hasDerivAt ξ hb hγ ht)).const_mul sgn).sub
          (((hasDerivAt_id p.time).sub_const σ).const_mul (Lb * ρ)) using 1 <;>
      first | rfl | simp
  refine ⟨(phaseBarrier_hasDerivAt).differentiableAt, ?_, ?_⟩
  · change ContDiffAt ℝ 2 (fun _ =>
      sgn * (vecDot ξ (p.velocity - z0) - phaseCenter ξ b γ σ p.time) -
      Lb * ρ * (p.time - σ)) p.position
    exact contDiffAt_const
  · dsimp only [phaseBarrier]
    unfold vecDot
    simp
    fun_prop

/-- The transported operator obeys the scalar chain rule on an affine phase barrier. -/
theorem lop_phaseCutoff {d : ℕ} (B : CoefficientField d) (sgn : ℝ) (ξ z0 : Vec d)
    {b : Vec d → Vec d} {Lb : ℝ} (hb : HasEuclideanLipschitzDrift Lb b)
    {γ : ℝ → Vec d} {σ τ ρ : ℝ} (hγ : ContinuousOn γ (Icc σ τ))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (p : KineticPoint d) (ht : p.time ∈ Ioo σ τ) :
    lop B b (fun q => χ (phaseBarrier sgn ξ z0 b γ σ Lb ρ q)) p =
      deriv χ (phaseBarrier sgn ξ z0 b γ σ Lb ρ p) *
        lop B b (phaseBarrier sgn ξ z0 b γ σ Lb ρ) p := by
  let κ := phaseBarrier sgn ξ z0 b γ σ Lb ρ
  have hr := phaseBarrier_isSliceRegularAt sgn ξ z0 hb (ρ := ρ) hγ p ht
  have hd := (hχ.differentiable (by norm_num)).differentiableAt.hasDerivAt
    (x := κ p)
  have htime : kineticTimeDerivative (fun q => χ (κ q)) p =
      deriv χ (κ p) * kineticTimeDerivative κ p := (hd.comp p.time hr.time.hasDerivAt).deriv
  have hgrad : kineticVelocityGradient (fun q => χ (κ q)) p =
      deriv χ (κ p) • kineticVelocityGradient κ p := by
    ext i
    change fderiv ℝ (χ ∘ fun z =>
      phaseBarrier sgn ξ z0 b γ σ Lb ρ ⟨p.time, p.position, z⟩)
        p.velocity (basisVec i) = _
    rw [(hd.comp_hasFDerivAt p.velocity
      (hr.velocity.differentiableAt (by norm_num)).hasFDerivAt).fderiv]
    rfl
  have hh : diffusedHessian (fun q => χ (κ q)) p = 0 := by
    have hz : (fun y => kineticPositionGradient
        (fun q => χ (κ q)) ⟨p.time, y, p.velocity⟩) = fun _ => 0 := by
      funext y i
      change fderiv ℝ (fun _ => χ (κ p)) y (basisVec i) = 0
      simp
    aesop
  unfold lop transportedForwardOperatorOfTimeDiffusedCoefficient transportedForwardOperator
  rw [htime, hgrad, hh, phase_diffused_hessian]
  simp
  simp [vecDot, smul_eq_mul]
  have hs : (∑ i, b p.position i * (deriv χ (κ p) * kineticVelocityGradient κ p i)) =
      ∑ i, deriv χ (κ p) * (b p.position i * kineticVelocityGradient κ p i) := Finset.sum_congr rfl fun i _ => by ring
  rw [hs, ← Finset.mul_sum]
  ring

/-- A classical terminal solution with a forbidden-phase test is nonpositive initially. -/
theorem classical_phase_test_nonpos {d : ℕ} (B : CoefficientField d)
    (b : Vec d → Vec d) (γ : ℝ → Vec d)
    (σ τ Lb ρ : ℝ) (hστ : σ < τ) (hρ : 0 < ρ)
    (ξ z0 : Vec d) (hξ : vecNormSq ξ = 1)
    (hb : HasEuclideanLipschitzDrift Lb b) (hγ : Continuous γ)
    (hB : ∀ t v, (B t v).PosSemidef)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    (φ : BoundedBorel (EvolutionAmbientState d))
    (hφ : IsSmoothCompactTerminalDatum (euclideanBall 0 ρ) γ τ φ)
    (hbound : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hs : tsupport φ ⊆
      {x | 0 < sgn * (phaseCoordinate ξ z0 x - phaseCenter ξ b γ σ τ) -
        Lb * ρ * (τ - σ)})
    (u : KineticPoint d → ℝ)
    (hu : IsClassicalTerminalSolution (euclideanBall 0 ρ) γ
      (zIndependentCoefficient B) b τ φ u)
    (v : Vec d) (hv : v ∈ movingDomain (euclideanBall 0 ρ) γ σ) :
    u ⟨σ, v, z0⟩ ≤ 0 := by
  let Ω := euclideanBall (0 : Vec d) ρ
  let κ := phaseBarrier sgn ξ z0 b γ σ Lb ρ
  let q := fun x =>
    sgn * (phaseCoordinate ξ z0 x - phaseCenter ξ b γ σ τ) - Lb * ρ * (τ - σ)
  have hq : Continuous q := by
    dsimp only [q, phaseCoordinate]
    unfold vecDot
    simp
    fun_prop
  obtain ⟨χ, hχ, hmχ, hχ0, hχbounds, hdom⟩ := exists_phase_cutoff hφ.2.1 hq hs hbound
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le
    (WithTop.coe_le_coe.mpr le_top)
  let F := fun p => χ (κ p)
  have hFnonneg := fun p => (hχbounds (κ p)).1
  -- The phase barrier is continuous on the closed time slab.
  have phaseBarrier_continuousOn : ContinuousOn (phaseBarrier sgn ξ z0 b γ σ Lb ρ) {p | p.time ∈ Icc σ τ} := by
    have hc : Continuous (fun p : KineticPoint d => vecDot ξ (p.velocity - z0)) := by
      exact continuous_finsetSum _ fun i _ => continuous_const.mul
        (((continuous_apply i).comp continuous_velocity).sub continuous_const)
    -- The integral phase center is continuous on its defining closed time interval.
    have phaseCenter_continuousOn : ContinuousOn (phaseCenter ξ b γ σ) (Icc σ τ) := by
      have hc : Continuous (fun y => vecDot ξ (b y)) := continuous_finsetSum _ fun i _ =>
          continuous_const.mul ((continuous_apply i).comp (continuous_of_euclidean_lipschitz hb))
      unfold phaseCenter
      simpa [uIcc_of_le hστ.le] using
        intervalIntegral.continuousOn_primitive_interval' ((hc.comp_continuousOn hγ.continuousOn).intervalIntegrable_of_Icc hστ.le) Set.left_mem_uIcc
    exact ((hc.continuousOn.sub ((phaseCenter_continuousOn).comp
      continuous_time.continuousOn (fun _ hp => hp))).const_mul sgn).sub
      ((continuous_time.continuousOn.sub continuousOn_const).const_mul (Lb * ρ))
  have hFc : ContinuousOn F (maximumClosedTube Ω γ σ τ) :=
    hχ.continuous.comp_continuousOn
      ((phaseBarrier_continuousOn).mono
        (fun p hp => hp.1))
  -- Composing a signed phase with a smooth scalar cutoff preserves slice regularity.
  have hFr : ∀ p ∈ maximumOpenTube Ω γ σ τ, IsSliceRegularAt F p :=
    fun p hp => by
        have hr := phaseBarrier_isSliceRegularAt sgn ξ z0 hb (ρ := ρ) hγ.continuousOn p hp.1
        exact ⟨(hχ2.differentiable (by norm_num)).differentiableAt.comp p.time hr.time,
          hχ2.contDiffAt.comp p.position hr.position, hχ2.contDiffAt.comp p.velocity hr.velocity⟩
  have hFlop : ∀ p ∈ maximumOpenTube Ω γ σ τ, lop B b F p ≤ 0 := by
    intro p hp
    rw [lop_phaseCutoff B sgn ξ z0 hb hγ.continuousOn hχ2 p hp.1]
    apply mul_nonpos_of_nonneg_of_nonpos hmχ.deriv_nonneg
    apply (phase_barrier_drift B b γ σ τ Lb ρ hρ ξ z0 hξ hb hγ.continuousOn
      sgn hsgn p hp.1 ?_).2
    simpa only [Ω, euclideanBall, euclideanSqDist, Set.mem_ofPred_eq, sub_zero] using mem_movingDomain_iff.mp hp.2
  -- A finite local drift bound supplies the source supersolution and uniform growth.
  obtain ⟨M, hM, hbM, -⟩ : ∃ M , 0 ≤ M ∧
          (∀ p ∈ maximumClosedTube (euclideanBall 0 ρ) γ σ τ,
            vecEuclideanNorm (b p.position) ≤ M) ∧
          ∀ η , 0 < η →
            (∀ p ∈ maximumOpenTube (euclideanBall 0 ρ) γ σ τ,
              lop B b (infinityBarrier η M τ z0) p ≤ -infinityBarrier η M τ z0 p) ∧
            (∀ A , ∃ R , 0 ≤ R ∧
              ∀ p ∈ maximumClosedTube (euclideanBall 0 ρ) γ σ τ,
                R ≤ vecEuclideanNorm p.velocity → A ≤ infinityBarrier η M τ z0 p) := by
      have hf : Continuous
          (fun p : KineticPoint d => vecEuclideanNorm (b p.position)) :=
        continuous_vecEuclideanNorm.comp
          ((continuous_of_euclidean_lipschitz hb).comp (KineticPoint.homeomorphProd d).continuous.snd.fst)
      obtain ⟨C, hC⟩ := (isCompact_maximumClosedTube_truncated
        (isCompact_closure_of_maximumPrinciple_domain (Or.inl ⟨0, ρ, hρ, rfl⟩)) hγ.continuousOn
        (le_rfl)).exists_bound_of_continuousOn hf.continuousOn
      have hbnd : ∀ p ∈ maximumClosedTube (euclideanBall 0 ρ) γ σ τ,
          vecEuclideanNorm (b p.position) ≤ max C 0 := by
        intro p hp
        have hh := hC ⟨p.time, p.position, 0⟩
          (⟨hp, by simp [euclideanClosedBall, vecDot]⟩)
        have ha : ‖vecEuclideanNorm (b p.position)‖ =
            vecEuclideanNorm (b p.position) := by
          rw [Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)]
        grind
      refine ⟨max C 0, le_max_right C 0, hbnd, fun η hη => ⟨?_, ?_⟩⟩
      · intro p hp
        apply lop_infinityBarrier_le B b hη.le (le_max_right C 0) z0 p
        exact hbnd p ⟨⟨hp.1.1.le, hp.1.2.le⟩, subset_closure hp.2⟩
      · intro A
        obtain ⟨R, hR, hh⟩ := infinityBarrier_uniform_growth hη (le_max_right C 0) z0 A
        exact ⟨R, hR, fun p hp => hh p hp.1.2⟩
  obtain ⟨C, -, hC⟩ := hu.1
  have hclosed : maximumClosedTube Ω γ σ τ ⊆ evolutionPastClosedCylinder Ω γ τ :=
    fun p hp => ⟨hp.1.2, hp.2⟩
  have hopen : maximumOpenTube Ω γ σ τ ⊆ evolutionPastOpenCylinder Ω γ τ :=
    fun p hp => ⟨hp.1.2, hp.2⟩
  have hur : ∀ p ∈ maximumOpenTube Ω γ σ τ, IsSliceRegularAt u p :=
    fun p hp => ((isClassicalViscousTerminalSolution_zero_iff Ω γ
    (zIndependentCoefficient B) b τ φ u).mpr hu).isSliceRegularAt (isOpen_euclideanBall 0 ρ) hγ (hopen hp)
  have huinitial : ∀ η , 0 < η →
      u ⟨σ, v, z0⟩ ≤ η * Real.exp ((M + 1) * (τ - σ)) := by
    intro η hη
    let H := infinityBarrier η M τ z0
    let w := fun p => u p - F p - H p
    have hHr := infinityBarrier_isSliceRegularAt η M τ z0
    have hwcontrol : IsUniformlyNegAtInfinityOn w (maximumClosedTube Ω γ σ τ) := by
      intro A
      obtain ⟨R, hR, hh⟩ := infinityBarrier_uniform_growth hη hM z0 (C - A)
      refine ⟨R, hR, ?_⟩
      intro p hp hz
      have huC := (le_abs_self (u p)).trans (hC p (hclosed hp))
      have hH := hh p hp.1.2 hz
      have hF := hFnonneg p
      linarith
    have hwr :=
      fun p hp => ((hur p hp).sub (hFr p hp)).sub (hHr p)
    have hwsub : ∀ p ∈ maximumOpenTube Ω γ σ τ,
        0 ≤ transportedForwardOperator (zIndependentCoefficient B) b w p := by
      intro p hp
      have hr := hur p hp
      have hfr := hFr p hp
      have heq := hu.2.2.2.1 p (hopen hp)
      have hf := hFlop p hp
      have hh := lop_infinityBarrier_le B b (τ := τ) hη.le hM z0 p
        (hbM p ⟨⟨hp.1.1.le, hp.1.2.le⟩, subset_closure hp.2⟩)
      have hHpos : 0 ≤ H p := by
        have hn := vecNormSq_nonneg (p.velocity - z0)
        dsimp [H, infinityBarrier]
        positivity
      have he : transportedForwardOperator (zIndependentCoefficient B) b w p =
          transportedForwardOperator (zIndependentCoefficient B) b u p -
            lop B b F p - lop B b H p := by
        simpa only [viscousTransportedOperator_zero, (viscousTransportedOperator_sub (B := zIndependentCoefficient B)
          (b := b) (ε := 0) hr hfr), w, lop,
          transportedForwardOperatorOfTimeDiffusedCoefficient] using viscousTransportedOperator_sub (B := zIndependentCoefficient B)
          (b := b) (ε := 0) (hr.sub hfr) (hHr p)
      linarith
    have hterminal : ∀ p ∈ maximumClosedTube Ω γ σ τ, p.time = τ → w p ≤ 0 := by
      intro p hp ht
      have hut := hu.2.2.2.2.1 p ⟨ht, ht ▸ hp.2⟩
      have hdom' := hdom (p.position, p.velocity)
      have hF : F p = χ (q (p.position, p.velocity)) := by
        dsimp [F, κ, q, phaseBarrier, phaseCoordinate]
        rw [ht]
      have hH : 0 ≤ H p := by
        have hn := vecNormSq_nonneg (p.velocity - z0)
        dsimp [H, infinityBarrier]
        positivity
      linarith
    have hlateral : ∀ p ∈ maximumClosedTube Ω γ σ τ,
        p.position ∈ frontier (movingDomain Ω γ p.time) → w p ≤ 0 := by
      intro p hp hf
      have hul := hu.2.2.2.2.2 p ⟨hp.1.2, hf⟩
      have hF := hFnonneg p
      have hH : 0 ≤ H p := by
        have hn := vecNormSq_nonneg (p.velocity - z0)
        dsimp [H, infinityBarrier]
        positivity
      linarith
    -- The quadratic infinity penalty is continuous in all source coordinates.
    have infinityBarrier_continuous : Continuous (infinityBarrier η M τ z0) := by
      have hv : Continuous (fun p : KineticPoint d => p.velocity - z0) :=
        continuous_velocity.sub continuous_const
      have hn := continuous_vecNormSq.comp hv
      exact (continuous_const.mul (continuous_const.add hn)).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_time)))
    have hw := nonpos_on_maximumClosedTube hστ (isOpen_euclideanBall 0 ρ)
      (isCompact_closure_of_maximumPrinciple_domain (Or.inl ⟨0, ρ, hρ, rfl⟩))
      hγ.continuousOn
      (((hu.2.1.mono hclosed).sub hFc).sub (infinityBarrier_continuous).continuousOn)
      (Or.inr hwcontrol)
      (fun p hp => ⟨(hwr p hp).time, (hwr p hp).position,
        (hwr p hp).velocity.differentiableAt (by norm_num)⟩)
      (fun p _ => hB p.time p.position) hwsub hterminal hlateral
      ⟨σ, v, z0⟩ ⟨⟨le_rfl, hστ.le⟩, subset_closure hv⟩
    have hstart : F ⟨σ, v, z0⟩ = 0 := by
      dsimp [F, κ, phaseBarrier, phaseCenter]
      simpa only [sub_self, vecDot, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, intervalIntegral.integral_same, sub_zero] using hχ0
    dsimp at hw
    rw [hstart] at hw
    simpa only [infinityBarrier, sub_self, vecNormSq, vecDot, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, add_zero, mul_one, sub_zero, sub_nonpos] using hw
  by_contra hn
  let E := Real.exp ((M + 1) * (τ - σ))
  have he : 0 < E := Real.exp_pos _
  have hh := huinitial (u ⟨σ, v, z0⟩ / (2 * E)) (div_pos (lt_of_not_ge hn) (by positivity))
  have hcancel : u ⟨σ, v, z0⟩ / (2 * E) * E = u ⟨σ, v, z0⟩ / 2 := by
    field_simp
  rw [hcancel] at hh
  linarith

/-- Smooth forbidden-phase tests have zero integral against the supplied moving kernel. -/
theorem phase_test_zero (d : ℕ)
    (lam Lam : ℝ)
    (m Lb : ℝ) (D : Set (Vec d)) (B : CoefficientField d)
    (b : Vec d → Vec d) (hsetting : SourceSetting lam Lam m Lb D B b)
    (σ τ ρ : ℝ) (c : Vec d) (γ : ℝ → Vec d) (hρ : 0 < ρ)
    (hγ : Continuous γ)
    (S : TerminalOperatorFamily (euclideanBall c ρ) γ)
    (K : MovingFiberKernel (euclideanBall c ρ) γ)
    (hreal : RealizesTerminalEvolution (euclideanBall c ρ) γ
      (isOpen_euclideanBall c ρ).measurableSet (zIndependentCoefficient B) b S K)
    (ξ z0 v : Vec d) (hξ : vecNormSq ξ = 1)
    (hστ : σ ≤ τ)
    (hv : v ∈ movingDomain (euclideanBall c ρ) γ σ)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    (φ : BoundedBorel (EvolutionAmbientState d))
    (hφ : IsSmoothCompactTerminalDatum (euclideanBall c ρ)
      γ τ φ)
    (hbound : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hs : tsupport φ ⊆
      {x | 0 < sgn * (phaseCoordinate ξ z0 x - phaseCenter ξ b (fun t => c + γ t) σ τ) -
        Lb * ρ * (τ - σ)}) :
    ∫ x, φ x ∂K.master (movingQuery σ τ hστ v z0 hv) = 0 := by
  let Ω := euclideanBall c ρ
  let γc := γ
  let p : EvolutionState Ω γc σ := ⟨(v, z0), hv, mem_univ _⟩
  have hi : ∫ x, φ x ∂K.master (movingQuery σ τ hστ v z0 hv) =
      ∫ x, φ x.1 ∂K.fiberKernel (isOpen_euclideanBall c ρ).measurableSet σ τ hστ p :=
    integral_master_eq_fiber K (isOpen_euclideanBall c ρ).measurableSet
      σ τ hστ p φ φ.measurable
  by_cases ht : σ = τ
  · subst τ
    rw [hi, hreal.2.2.1 σ]
    simp [ProbabilityTheory.Kernel.id_apply, integral_dirac]
    change φ (v, z0) = 0
    by_contra hn
    have hs' := hs (subset_tsupport φ
      (hn))
    simp [phaseCoordinate, phaseCenter, vecDot, lt_self_iff_false]
      at hs'
  · obtain ⟨u, hu, hup, -⟩ := hreal.1 τ φ hφ
    have hmove t : movingDomain (euclideanBall 0 ρ) (fun t => c + γ t) t =
        movingDomain (euclideanBall c ρ) γ t := by
      ext w
      rw [mem_movingDomain_euclideanBall_iff, mem_movingDomain_euclideanBall_iff, add_zero, add_comm]
    have hφ' : IsSmoothCompactTerminalDatum (euclideanBall 0 ρ)
        (fun t => c + γ t) τ φ := by
      simpa [IsSmoothCompactTerminalDatum, evolutionStateSet, hmove] using hφ
    have hu' : IsClassicalTerminalSolution (euclideanBall 0 ρ) (fun t => c + γ t)
        (zIndependentCoefficient B) b τ φ u := by
      simpa [IsClassicalTerminalSolution, evolutionPastClosedCylinder,
        evolutionPastInteriorRaw, evolutionPastOpenCylinder, evolutionTerminalClosure,
        evolutionLateralFrontier, hmove] using hu
    have hv' : v ∈ movingDomain (euclideanBall 0 ρ) (fun t => c + γ t) σ := by
      rw [hmove]
      exact hv
    have hnonpos := classical_phase_test_nonpos B b (fun t => c + γ t) σ τ Lb ρ (lt_of_le_of_ne hστ ht) hρ ξ z0 hξ
      hsetting.2.2.2.2.1.1 (continuous_const.add hγ) (fun t v => posSemidef_of_hasEverywhereLoewnerBounds hsetting.1.1.le (sectionTwoCoefficient_fullBounds lam Lam B hsetting.1).2.2 t v 0) sgn hsgn
      φ hφ' hbound hs u hu' v hv'
    have huintegral : ∫ x, φ x ∂K.master (movingQuery σ τ hστ v z0 hv) =
        u ⟨σ, v, z0⟩ := by
      rw [hi]
      exact (hreal.2.1 σ τ hστ p (terminalStateDatum φ)).symm.trans (hup σ hστ p).symm
    apply le_antisymm
    · linarith
    · exact integral_nonneg (fun x => (hbound x).1)

/-- The supplied moving kernel is concentrated in the source closed phase strip. -/
theorem phase_localization (d : ℕ)
    (lam Lam : ℝ)
    (m Lb : ℝ) (D : Set (Vec d)) (B : CoefficientField d)
    (b : Vec d → Vec d) (hsetting : SourceSetting lam Lam m Lb D B b)
    (σ τ ρ : ℝ) (c : Vec d) (γ : ℝ → Vec d) (hρ : 0 < ρ)
    (hγ : Continuous γ)
    (S : TerminalOperatorFamily (euclideanBall c ρ) γ)
    (K : MovingFiberKernel (euclideanBall c ρ) γ)
    (hreal : RealizesTerminalEvolution (euclideanBall c ρ) γ
      (isOpen_euclideanBall c ρ).measurableSet (zIndependentCoefficient B) b S K)
    (ξ z0 v : Vec d) (hξ : vecNormSq ξ = 1)
    (hστ : σ ≤ τ)
    (hv : v ∈ movingDomain (euclideanBall c ρ) γ σ)
    : ∀ᵐ x ∂K.master (movingQuery σ τ hστ v z0 hv),
      |phaseCoordinate ξ z0 x - phaseCenter ξ b (fun t => c + γ t) σ τ| ≤ Lb * ρ * (τ - σ) := by
  let μ := K.master (movingQuery σ τ hστ v z0 hv)
  have hfinite : IsFiniteMeasure μ := ⟨(K.mass_le_one _).trans_lt ENNReal.one_lt_top⟩
  let U := evolutionStateSet (euclideanBall c ρ) γ τ
  have hU : IsOpen U := (isOpen_movingDomain (isOpen_euclideanBall c ρ) τ).prod
    isOpen_univ
  have hμ : μ Uᶜ = 0 := by
    have hr : μ.restrict U = μ := K.terminal_support _
    calc
      μ Uᶜ = (μ.restrict U) Uᶜ := by grind
      _ = _ := Measure.restrict_apply hU.measurableSet.compl
      _ = 0 := by simp
  have hq : Continuous (fun x =>
      phaseCoordinate ξ z0 x - phaseCenter ξ b (fun t => c + γ t) σ τ) := by
    unfold phaseCoordinate vecDot
    simp
    fun_prop
  apply ae_phase_strip_of_forbidden_tests hU hμ hq (Lb * ρ * (τ - σ))
  intro sgn hsgn φ hφ hc hs hbound
  let φB := smoothTestDatum φ hφ hbound
  exact phase_test_zero d lam Lam
    m Lb D B b hsetting σ τ ρ c γ hρ hγ S K hreal
    ξ z0 v hξ hστ hv sgn hsgn φB ⟨hφ, hc, fun x hx => (hs hx).2⟩ hbound (fun x hx => (hs hx).1)

end KineticAleksandrovChallenge
