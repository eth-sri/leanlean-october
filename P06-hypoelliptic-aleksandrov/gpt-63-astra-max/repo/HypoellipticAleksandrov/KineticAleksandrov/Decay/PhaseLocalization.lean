module

public import HypoellipticAleksandrov.KineticAleksandrov.Decay.MinorantMassComparison
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.CompositionTraceComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-!
# Signed phase barrier calculus

The position field is the diffused source variable v; the velocity field is the
transported source variable z. The source's positive radius is explicit.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Decay

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open Set Filter
open scoped Topology NNReal

section
variable {d : ℕ}

/-- An explicit Euclidean Lipschitz bound implies continuity in the native topology. -/
theorem continuous_of_euclidean_lipschitz {Lb}
    {b : PDE.Vec d → PDE.Vec d} (hb : HasEuclideanLipschitzDrift Lb b) :
    Continuous b := by
  let K : ℝ≥0 := ⟨|Lb| * Real.sqrt d, mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)⟩
  apply (LipschitzWith.of_dist_le_mul (K := K) ?_).continuous
  intro x y
  simp [dist_eq_norm]
  calc
    ‖b x - b y‖ ≤ PDE.vecEuclideanNorm (b x - b y) := PDE.norm_le_vecEuclideanNorm _
    _ ≤ Lb * PDE.vecEuclideanNorm (x - y) := hb x y
    _ ≤ |Lb| * PDE.vecEuclideanNorm (x - y) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (PDE.vecEuclideanNorm_nonneg _)
    _ ≤ |Lb| * (Real.sqrt d * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left (PDE.vecEuclideanNorm_le_sqrt_natCast_mul_norm _)
        (abs_nonneg _)
    _ = K * ‖x - y‖ := by change _ = |Lb| * Real.sqrt d * ‖x - y‖; ring

/-- The phase center has the source integrand as its derivative at interior times. -/
theorem phaseCenter_hasDerivAt (ξ : PDE.Vec d)
    {Lb} {b} (hb : HasEuclideanLipschitzDrift Lb b)
    {γ} {σ τ t} (hγ : ContinuousOn γ (Icc σ τ))
    (ht : t ∈ Ioo σ τ) :
    HasDerivAt (phaseCenter ξ b γ σ) (PDE.vecDot ξ (b (γ t))) t := by
  have hc : Continuous (fun y => PDE.vecDot ξ (b y)) := continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((continuous_apply i).comp (continuous_of_euclidean_lipschitz hb))
  have hf := hc.comp_continuousOn hγ
  exact intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
      (hf.mono Ioo_subset_Icc_self) t ht) (hf.continuousAt (Icc_mem_nhds ht.1 ht.2))

/-- The signed phase is independent of the diffused coordinate. -/
theorem phase_diffused_hessian sgn ξ z0
    b γ σ Lb ρ
    (p : KineticPoint d) :
    diffusedHessian (phaseBarrier sgn ξ z0 b γ σ Lb ρ) p = 0 := by
  have hg : (fun y => kineticPositionGradient
      (phaseBarrier sgn ξ z0 b γ σ Lb ρ) ⟨p.time, y, p.velocity⟩) = fun _ => 0 := by
    funext y i
    change fderiv ℝ (fun _ =>
      sgn * (PDE.vecDot ξ (p.velocity - z0) - phaseCenter ξ b γ σ p.time) -
      Lb * ρ * (p.time - σ)) y (PDE.basisVec i) = 0
    simp
  ext i j
  simp [diffusedHessian]
  rw [hg, fderiv_const_apply]
  rfl

section
variable (sgn : ℝ) (ξ z0 : PDE.Vec d) {b : PDE.Vec d → PDE.Vec d} {Lb : ℝ}
  (hb : HasEuclideanLipschitzDrift Lb b) {γ : ℝ → PDE.Vec d} {σ τ ρ : ℝ}
  (hγ : ContinuousOn γ (Icc σ τ)) (p : KineticPoint d) (ht : p.time ∈ Ioo σ τ)
include hb hγ ht

/-- The phase barrier is slice regular; no derivative of the moving center is needed. -/
theorem phaseBarrier_isSliceRegularAt :
    IsSliceRegularAt (phaseBarrier sgn ξ z0 b γ σ Lb ρ) p := by
  refine ⟨(show HasDerivAt (phaseBarrier sgn ξ z0 b γ σ Lb ρ ⟨·, p.position, p.velocity⟩) (sgn * (0 - PDE.vecDot ξ (b (γ p.time))) - Lb * ρ) p.time from by
      convert
        (((hasDerivAt_const p.time (PDE.vecDot ξ (p.velocity - z0))).sub
          (phaseCenter_hasDerivAt ξ hb hγ ht)).const_mul sgn).sub
            (((hasDerivAt_id p.time).sub_const σ).const_mul (Lb * ρ)) using 1 <;>
        first | rfl | simp).differentiableAt, ?_, ?_⟩
  · change ContDiffAt ℝ 2 (fun _ =>
      sgn * (PDE.vecDot ξ (p.velocity - z0) - phaseCenter ξ b γ σ p.time) -
      Lb * ρ * (p.time - σ)) p.position
    exact contDiffAt_const
  · dsimp [phaseBarrier]
    unfold PDE.vecDot
    simp [Pi.sub_apply]
    fun_prop

end

/-- The signed affine phase barrier has nonpositive transported operator in the tube. -/
theorem phase_barrier_drift B
    b γ
    σ τ Lb ρ (hρ : 0 < ρ) ξ z0 (hξ : PDE.vecNormSq ξ = 1)
    (hb : HasEuclideanLipschitzDrift Lb b) (hγ : ContinuousOn γ (Icc σ τ))
    sgn (hsgn : sgn = 1 ∨ sgn = -1)
    (p : KineticPoint d) (ht : p.time ∈ Ioo σ τ)
    (hv : p.position ∈ PDE.euclideanBall (γ p.time) ρ) :
    lop B b (phaseBarrier sgn ξ z0 b γ σ Lb ρ) p =
      sgn * PDE.vecDot ξ (b p.position - b (γ p.time)) - Lb * ρ ∧
    lop B b (phaseBarrier sgn ξ z0 b γ σ Lb ρ) p ≤ 0 := by
  have htime : kineticTimeDerivative (phaseBarrier sgn ξ z0 b γ σ Lb ρ) p =
      -sgn * PDE.vecDot ξ (b (γ p.time)) - Lb * ρ := by
    have h := (((hasDerivAt_const p.time (PDE.vecDot ξ (p.velocity - z0))).sub
      (phaseCenter_hasDerivAt ξ hb hγ ht)).const_mul sgn).sub
      (((hasDerivAt_id p.time).sub_const σ).const_mul (Lb * ρ))
    change deriv _ p.time = _
    change deriv (fun t => sgn * (PDE.vecDot ξ (p.velocity - z0) -
      phaseCenter ξ b γ σ t) - Lb * ρ * (t - σ)) p.time = _
    have he := h.deriv
    change deriv (fun t => sgn * (PDE.vecDot ξ (p.velocity - z0) -
      phaseCenter ξ b γ σ t) - Lb * ρ * (t - σ)) p.time = _ at he
    rw [he]
    ring
  have heq : lop B b (phaseBarrier sgn ξ z0 b γ σ Lb ρ) p =
      sgn * PDE.vecDot ξ (b p.position - b (γ p.time)) - Lb * ρ := by
    unfold lop transportedForwardOperatorOfTimeDiffusedCoefficient transportedForwardOperator
    have phase_velocity_gradient : kineticVelocityGradient (phaseBarrier sgn ξ z0 b γ σ Lb ρ) p = sgn • ξ := by
      let L :=
        ∑ i, (sgn * ξ i) • (ContinuousLinearMap.proj i : PDE.Vec d →L[ℝ] ℝ)
      have h : HasFDerivAt
          (phaseBarrier sgn ξ z0 b γ σ Lb ρ ⟨p.time, p.position, ·⟩)
          L p.velocity := by
        have hd : HasFDerivAt (fun z => PDE.vecDot ξ (z - z0))
            (∑ i, ξ i • (ContinuousLinearMap.proj i : PDE.Vec d →L[ℝ] ℝ)) p.velocity :=
              HasFDerivAt.fun_sum fun i _ =>
                ((hasFDerivAt_apply i p.velocity).sub_const (z0 i)).const_mul (ξ i)
        convert ((hd.sub_const (phaseCenter ξ b γ σ p.time)).const_mul sgn).sub_const
          (Lb * ρ * (p.time - σ)) using 1
        · rfl
        · simp [L, Finset.smul_sum, smul_smul]
      ext i
      change fderiv ℝ _ p.velocity (PDE.basisVec i) = _
      rw [h.fderiv]
      simp [L]
    rw [htime, phase_diffused_hessian, phase_velocity_gradient]
    simp only [matrixContraction, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    have hd : PDE.vecDot (b p.position) (sgn • ξ) =
        sgn * PDE.vecDot ξ (b p.position) := by
      unfold PDE.vecDot
      simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hd]
    have hs : PDE.vecDot ξ (b p.position - b (γ p.time)) =
        PDE.vecDot ξ (b p.position) - PDE.vecDot ξ (b (γ p.time)) := by
      simp [PDE.vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hs]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hnorm : PDE.vecEuclideanNorm ξ = 1 := by
    simp [PDE.vecEuclideanNorm, hξ]
  have hLb := by
    have hh := hb ξ 0
    have hn : PDE.vecEuclideanNorm (ξ - 0) = 1 := by simpa using hnorm
    rw [hn, mul_one] at hh
    exact (PDE.vecEuclideanNorm_nonneg _).trans hh
  have hdot : |PDE.vecDot ξ (b p.position - b (γ p.time))| ≤ Lb * ρ := by
    calc
      _ ≤ PDE.vecEuclideanNorm ξ * PDE.vecEuclideanNorm
          (b p.position - b (γ p.time)) := PDE.abs_vecDot_le_vecEuclideanNorm_mul _ _
      _ = PDE.vecEuclideanNorm (b p.position - b (γ p.time)) := by rw [hnorm, one_mul]
      _ ≤ Lb * PDE.vecEuclideanNorm (p.position - γ p.time) := hb _ _
      _ ≤ Lb * ρ := mul_le_mul_of_nonneg_left
        ((PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hρ).mp hv).le hLb
  rcases hsgn with rfl | rfl
  · nlinarith [le_abs_self (PDE.vecDot ξ (b p.position - b (γ p.time)))]
  · nlinarith [neg_le_abs (PDE.vecDot ξ (b p.position - b (γ p.time)))]

end

/-!
# Quadratic phase penalty at transported infinity

Compactness bounds the drift on the moving diffused tube. The resulting local
constant is used only for comparison with a vanishing positive penalty.
-/

section
variable {d : ℕ}

/-- The quadratic infinity penalty is slice regular everywhere. -/
theorem infinityBarrier_isSliceRegularAt η M τ z0
    (p : KineticPoint d) : IsSliceRegularAt (infinityBarrier η M τ z0) p := by
  apply IsSliceRegularAt.of_contDiffAt
  unfold rawLift infinityBarrier PDE.vecNormSq PDE.vecDot
  fun_prop

/-- The operator on the quadratic transported-variable penalty. -/
theorem lop_infinityBarrier B
    b η M τ z0 (p : KineticPoint d) :
    lop B b (infinityBarrier η M τ z0) p =
      η * Real.exp ((M + 1) * (τ - p.time)) *
        (-(M + 1) * (1 + PDE.vecNormSq (p.velocity - z0)) +
          2 * PDE.vecDot (b p.position) (p.velocity - z0)) := by
  have ht : kineticTimeDerivative (infinityBarrier η M τ z0) p =
      η * (1 + PDE.vecNormSq (p.velocity - z0)) *
        (Real.exp ((M + 1) * (τ - p.time)) * (-(M + 1))) := by
    have he := (((((hasDerivAt_id p.time).const_sub τ).const_mul (M + 1)).exp).const_mul (η * (1 + PDE.vecNormSq (p.velocity - z0)))).deriv
    change kineticTimeDerivative (infinityBarrier η M τ z0) p = _ at he
    simpa using he
  have hg : kineticVelocityGradient (infinityBarrier η M τ z0) p =
      fun i => 2 * (η * Real.exp ((M + 1) * (τ - p.time))) * (p.velocity i - z0 i) := by
    have hf : (infinityBarrier η M τ z0 ⟨p.time, p.position, ·⟩) =
        fun z => (fun s => η * Real.exp ((M + 1) * (τ - p.time)) * (1 + s))
          (PDE.vecNormSq (z - z0)) := by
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
        (1 + PDE.vecNormSq (p.velocity - z0)) *
        Real.exp ((M + 1) * (τ - p.time))) y (PDE.basisVec i) = 0
      simp
    ext i j
    simp [diffusedHessian]
    rw [hzero, fderiv_const_apply]
    rfl
  unfold lop transportedForwardOperatorOfTimeDiffusedCoefficient transportedForwardOperator
  rw [ht, hg, hh]
  simp only [matrixContraction, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  have hd : PDE.vecDot (b p.position)
      (fun i => 2 * (η * Real.exp ((M + 1) * (τ - p.time))) * (p.velocity i - z0 i)) =
      2 * (η * Real.exp ((M + 1) * (τ - p.time))) *
        PDE.vecDot (b p.position) (p.velocity - z0) := by
    simp [PDE.vecDot, Pi.sub_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hd]
  ring

/-- A local drift bound makes the quadratic infinity penalty a strict supersolution. -/
theorem lop_infinityBarrier_le B
    b {η M τ} (hη : 0 ≤ η) (hM : 0 ≤ M)
    z0 (p : KineticPoint d) (hb : PDE.vecEuclideanNorm (b p.position) ≤ M) :
    lop B b (infinityBarrier η M τ z0) p ≤ -infinityBarrier η M τ z0 p := by
  have hcs := PDE.abs_vecDot_le_vecEuclideanNorm_mul (b p.position) (p.velocity - z0)
  have hsq := PDE.vecEuclideanNorm_sq (p.velocity - z0)
  have hdot : 2 * PDE.vecDot (b p.position) (p.velocity - z0) ≤
      M * (1 + PDE.vecNormSq (p.velocity - z0)) := by
    have hb' := mul_le_mul_of_nonneg_right hb (PDE.vecEuclideanNorm_nonneg (p.velocity - z0))
    have hm' := mul_nonneg hM (sq_nonneg (PDE.vecEuclideanNorm (p.velocity - z0) - 1))
    nlinarith [le_abs_self (PDE.vecDot (b p.position) (p.velocity - z0))]
  rw [lop_infinityBarrier]
  unfold infinityBarrier
  have hh := mul_le_mul_of_nonneg_left hdot
    (mul_nonneg hη (Real.exp_pos ((M + 1) * (τ - p.time))).le)
  nlinarith

/-- The quadratic penalty dominates every level uniformly at transported infinity. -/
theorem infinityBarrier_uniform_growth {η M τ}
    (hη : 0 < η) (hM : 0 ≤ M) z0 A :
    ∃ R, 0 ≤ R ∧ ∀ p : KineticPoint d, p.time ≤ τ →
      R ≤ PDE.vecEuclideanNorm p.velocity → A ≤ infinityBarrier η M τ z0 p := by
  let Q := max (A / η) 0 + 1
  refine ⟨PDE.vecEuclideanNorm z0 + Q, ?_, ?_⟩
  · exact add_nonneg (PDE.vecEuclideanNorm_nonneg _)
      (by positivity)
  · intro p ht hp
    have htriangle := PDE.vecEuclideanNorm_add_le (p.velocity - z0) z0
    rw [sub_add_cancel] at htriangle
    have hsq := PDE.vecEuclideanNorm_sq (p.velocity - z0)
    have hbase := by
      have hA : A / η ≤ Q := by linarith [le_max_left (A / η) 0]
      have hAs := by
        simpa [mul_comm] using (div_le_iff₀ hη).mp hA
      exact hAs.trans (mul_le_mul_of_nonneg_left
        (show Q ≤ 1 + PDE.vecNormSq (p.velocity - z0) by nlinarith) hη.le)
    exact hbase.trans (le_mul_of_one_le_right
      (mul_nonneg hη.le (by linarith [PDE.vecNormSq_nonneg (p.velocity - z0)]))
        (Real.one_le_exp (mul_nonneg (by linarith) (sub_nonneg.mpr ht))))

/-- A finite local drift bound supplies the source supersolution and uniform growth. -/
theorem phase_infinity_barrier B
    b σ τ ρ (hρ : 0 < ρ)
    γ (hγ : ContinuousOn γ (Icc σ τ))
    (hb : Continuous b) (z0 : PDE.Vec d) :
    ∃ M, 0 ≤ M ∧
      (∀ p ∈ maximumClosedTube (PDE.euclideanBall 0 ρ) γ σ τ,
        PDE.vecEuclideanNorm (b p.position) ≤ M) ∧
      ∀ η, 0 < η →
        (∀ p ∈ maximumOpenTube (PDE.euclideanBall 0 ρ) γ σ τ,
          lop B b (infinityBarrier η M τ z0) p ≤ -infinityBarrier η M τ z0 p) ∧
        (∀ A, ∃ R, 0 ≤ R ∧
          ∀ p ∈ maximumClosedTube (PDE.euclideanBall 0 ρ) γ σ τ,
            R ≤ PDE.vecEuclideanNorm p.velocity → A ≤ infinityBarrier η M τ z0 p) := by
  have hc := isCompact_maximumClosedTube_truncated
    (isCompact_closure_of_maximumPrinciple_domain (Or.inl ⟨0, ρ, hρ, rfl⟩)) hγ
    (show (0 : ℝ) ≤ 0 from le_rfl)
  have hf : Continuous
      (fun p : KineticPoint d => PDE.vecEuclideanNorm (b p.position)) :=
    PDE.continuous_vecEuclideanNorm.comp
      (hb.comp (KineticPoint.homeomorphProd d).continuous.snd.fst)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  have hbnd : ∀ p ∈ maximumClosedTube (PDE.euclideanBall 0 ρ) γ σ τ,
      PDE.vecEuclideanNorm (b p.position) ≤ max C 0 := by
    intro p hp
    have hh := hC ⟨p.time, p.position, 0⟩
      (show ⟨p.time, p.position, 0⟩ ∈
          {p ∈ maximumClosedTube (PDE.euclideanBall 0 ρ) γ σ τ |
            p.velocity ∈ PDE.euclideanClosedBall 0 0} from
        ⟨hp, by simp [PDE.euclideanClosedBall, PDE.euclideanSqDist,
          PDE.vecNormSq, PDE.vecDot]⟩)
    have ha : ‖PDE.vecEuclideanNorm (b p.position)‖ =
        PDE.vecEuclideanNorm (b p.position) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (PDE.vecEuclideanNorm_nonneg _)]
    grind
  refine ⟨max C 0, le_max_right C 0, hbnd, fun η hη => ⟨?_, ?_⟩⟩
  · intro p hp
    apply lop_infinityBarrier_le B b hη.le (le_max_right C 0) z0 p
    exact hbnd p ⟨⟨hp.1.1.le, hp.1.2.le⟩, subset_closure hp.2⟩
  · intro A
    obtain ⟨R, hR, hh⟩ := infinityBarrier_uniform_growth hη (le_max_right C 0) z0 A
    exact ⟨R, hR, fun p hp => hh p hp.1.2⟩

end

open MeasureTheory

/-!
# Cutoffs of the strictly forbidden phase

A compactly supported terminal test has a positive phase margin. A smooth
increasing cutoff of the phase then dominates the test and vanishes at phase zero.
-/

section
variable {E : Type*} [TopologicalSpace E] {φ q : E → ℝ} (hφ : HasCompactSupport φ)
  (hq : Continuous q) (hs : tsupport φ ⊆ {x | 0 < q x})
include hφ hq hs

/-- A smooth monotone phase cutoff dominates every `[0,1]` test in the forbidden set. -/
theorem exists_phase_cutoff (hbound : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    ∃ χ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ Monotone χ ∧
      χ 0 = 0 ∧ (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧ (∀ x, φ x ≤ χ (q x)) := by
  obtain ⟨δ, hδ, hm⟩ : ∃ δ, 0 < δ ∧ ∀ x ∈ tsupport φ, δ ≤ q x := by
    by_cases he : (tsupport φ).Nonempty
    · obtain ⟨x, hx, hmin⟩ := hφ.exists_isMinOn he hq.continuousOn
      exact ⟨q x, hs hx, fun y hy => hmin hy⟩
    · exact ⟨1, zero_lt_one, fun x hx => False.elim (he ⟨x, hx⟩)⟩
  refine ⟨fun r => Real.smoothTransition (r / δ), ?_, ?_, ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp (contDiff_id.div_const δ)
  · intro r s hrs
    exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right hrs hδ.le)
  · simp
  · intro r
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro x
    change φ x ≤ Real.smoothTransition (q x / δ)
    by_cases hx : x ∈ tsupport φ
    · rw [Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr (hm x hx))]
      exact (hbound x).2
    · rw [image_eq_zero_of_notMem_tsupport hx]
      exact Real.smoothTransition.nonneg _

end

/-- A classical terminal solution with a forbidden-phase test is nonpositive initially. -/
theorem classical_phase_test_nonpos {d : ℕ} B
    b γ
    σ τ Lb ρ (hστ : σ < τ) (hρ : 0 < ρ)
    ξ z0 (hξ : PDE.vecNormSq ξ = 1)
    (hb : HasEuclideanLipschitzDrift Lb b) (hγ : Continuous γ)
    (hB : ∀ t v, (B t v).PosSemidef)
    sgn (hsgn : sgn = 1 ∨ sgn = -1)
    φ
    (hφ : IsSmoothCompactTerminalDatum (PDE.euclideanBall 0 ρ) γ τ φ)
    (hbound : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hs : tsupport (φ : EvolutionAmbientState d → ℝ) ⊆
      {x | 0 < sgn * (phaseCoordinate ξ z0 x - phaseCenter ξ b γ σ τ) -
        Lb * ρ * (τ - σ)})
    u
    (hu : IsClassicalTerminalSolution (PDE.euclideanBall 0 ρ) γ
      (zIndependentCoefficient B) b τ φ u)
    v (hv : v ∈ movingDomain (PDE.euclideanBall 0 ρ) γ σ) :
    u ⟨σ, v, z0⟩ ≤ 0 := by
  let Ω := PDE.euclideanBall (0 : PDE.Vec d) ρ
  let κ := phaseBarrier sgn ξ z0 b γ σ Lb ρ
  let q : EvolutionAmbientState d → ℝ := fun x =>
    sgn * (phaseCoordinate ξ z0 x - phaseCenter ξ b γ σ τ) - Lb * ρ * (τ - σ)
  have hq : Continuous q := by
    dsimp [q, phaseCoordinate]
    unfold PDE.vecDot
    simp [Pi.sub_apply]
    fun_prop
  obtain ⟨χ, hχ, hmχ, hχ0, hχbounds, hdom⟩ := exists_phase_cutoff hφ.2.1 hq hs hbound
  have hχ2 := hχ.of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  let F := fun p => χ (κ p)
  have hFnonneg := fun p => (hχbounds (κ p)).1
  have phaseBarrier_continuousOn : ContinuousOn (phaseBarrier sgn ξ z0 b γ σ Lb ρ) {p | p.time ∈ Icc σ τ} := by
    have hc : Continuous (fun p : KineticPoint d => PDE.vecDot ξ (p.velocity - z0)) := by
      exact continuous_finsetSum _ fun i _ => continuous_const.mul
        (((continuous_apply i).comp continuous_velocity).sub continuous_const)
    exact ((hc.continuousOn.sub ((show ContinuousOn (phaseCenter ξ b γ σ) (Icc σ τ) from by
        have hc : Continuous (fun y : PDE.Vec d => PDE.vecDot ξ (b y)) := by
          exact continuous_finsetSum _ fun i _ =>
            continuous_const.mul ((continuous_apply i).comp (continuous_of_euclidean_lipschitz hb))
        have hi : IntervalIntegrable (fun r => PDE.vecDot ξ (b (γ r)))
            MeasureTheory.volume σ τ := (hc.comp_continuousOn hγ.continuousOn).intervalIntegrable_of_Icc hστ.le
        unfold phaseCenter
        simpa only [uIcc_of_le hστ.le] using
          intervalIntegral.continuousOn_primitive_interval' hi Set.left_mem_uIcc).comp
      continuous_time.continuousOn (fun _ hp => hp))).const_mul sgn).sub
      ((continuous_time.continuousOn.sub continuousOn_const).const_mul (Lb * ρ))
  have hFc : ContinuousOn F (maximumClosedTube Ω γ σ τ) :=
    hχ.continuous.comp_continuousOn
      ((phaseBarrier_continuousOn).mono
        (fun p hp => hp.1))
  have hFr : ∀ p ∈ maximumOpenTube Ω γ σ τ, IsSliceRegularAt F p :=
    fun p hp => (by
        have hr := phaseBarrier_isSliceRegularAt sgn ξ z0 hb (ρ := ρ) hγ.continuousOn p hp.1
        exact ⟨(hχ2.differentiable (by norm_num)).differentiableAt.comp p.time hr.time,
          hχ2.contDiffAt.comp p.position hr.position, hχ2.contDiffAt.comp p.velocity hr.velocity⟩)
  have hFlop : ∀ p ∈ maximumOpenTube Ω γ σ τ, lop B b F p ≤ 0 := by
    intro p hp
    have lop_phaseCutoff :
      lop B b (fun q => χ (phaseBarrier sgn ξ z0 b γ σ Lb ρ q)) p =
      deriv χ (phaseBarrier sgn ξ z0 b γ σ Lb ρ p) *
        lop B b (phaseBarrier sgn ξ z0 b γ σ Lb ρ) p := by
      let κ := phaseBarrier sgn ξ z0 b γ σ Lb ρ
      have hr := phaseBarrier_isSliceRegularAt sgn ξ z0 hb (ρ := ρ) hγ.continuousOn p hp.1
      have hd := (hχ2.differentiable (by norm_num)).differentiableAt.hasDerivAt
        (x := κ p)
      have htime : kineticTimeDerivative (fun q => χ (κ q)) p =
          deriv χ (κ p) * kineticTimeDerivative κ p := (hd.comp p.time hr.time.hasDerivAt).deriv
      have hgrad : kineticVelocityGradient (fun q => χ (κ q)) p =
          deriv χ (κ p) • kineticVelocityGradient κ p := by
        ext i
        change fderiv ℝ (χ ∘ fun z : PDE.Vec d =>
          phaseBarrier sgn ξ z0 b γ σ Lb ρ ⟨p.time, p.position, z⟩)
            p.velocity (PDE.basisVec i) = _
        rw [(hd.comp_hasFDerivAt p.velocity
          (hr.velocity.differentiableAt (by norm_num)).hasFDerivAt).fderiv]
        rfl
      have hh : diffusedHessian (fun q => χ (κ q)) p = 0 := by
        have hz : (fun y : PDE.Vec d => kineticPositionGradient
            (fun q => χ (κ q)) ⟨p.time, y, p.velocity⟩) = fun _ => 0 := by
          funext y i
          change fderiv ℝ (fun _ : PDE.Vec d => χ (κ p)) y (PDE.basisVec i) = 0
          simp
        ext i j
        simp [diffusedHessian]
        rw [hz, fderiv_const_apply]
        rfl
      unfold lop transportedForwardOperatorOfTimeDiffusedCoefficient transportedForwardOperator
      rw [htime, hgrad, hh, phase_diffused_hessian]
      simp
      simp [PDE.vecDot, Pi.smul_apply, smul_eq_mul]
      have hs : (∑ i, b p.position i * (deriv χ (κ p) * kineticVelocityGradient κ p i)) =
          ∑ i, deriv χ (κ p) * (b p.position i * kineticVelocityGradient κ p i) := Finset.sum_congr rfl fun i _ => by ring
      rw [hs, ← Finset.mul_sum]
      ring
    rw [lop_phaseCutoff]
    apply mul_nonpos_of_nonneg_of_nonpos hmχ.deriv_nonneg
    apply (phase_barrier_drift B b γ σ τ Lb ρ hρ ξ z0 hξ hb hγ.continuousOn
      sgn hsgn p hp.1 ?_).2
    simpa [Ω, PDE.euclideanBall, PDE.euclideanSqDist, Set.mem_ofPred_eq, sub_zero] using
      (mem_movingDomain_iff.mp hp.2)
  obtain ⟨M, hM, hbM, -⟩ :=
    phase_infinity_barrier B b σ τ ρ hρ γ hγ.continuousOn
      (continuous_of_euclidean_lipschitz hb) z0
  obtain ⟨C, -, hC⟩ := hu.1
  have hclosed : maximumClosedTube Ω γ σ τ ⊆ evolutionPastClosedCylinder Ω γ τ :=
    fun p hp => ⟨hp.1.2, hp.2⟩
  have hopen : maximumOpenTube Ω γ σ τ ⊆ evolutionPastOpenCylinder Ω γ τ :=
    fun p hp => ⟨hp.1.2, hp.2⟩
  have hur : ∀ p ∈ maximumOpenTube Ω γ σ τ, IsSliceRegularAt u p :=
    fun p hp => ((isClassicalViscousTerminalSolution_zero_iff Ω γ
      (zIndependentCoefficient B) b τ φ u).mpr hu).isSliceRegularAt (PDE.isOpen_euclideanBall 0 ρ) hγ (hopen hp)
  have huinitial : ∀ η : ℝ, 0 < η →
      u ⟨σ, v, z0⟩ ≤ η * Real.exp ((M + 1) * (τ - σ)) := by
    intro η hη
    let H := infinityBarrier η M τ z0
    let w := fun p => u p - F p - H p
    have hHr := infinityBarrier_isSliceRegularAt η M τ z0
    have hwr :=
      fun p hp => ((hur p hp).sub (hFr p hp)).sub (hHr p)
    have hwsub : ∀ p ∈ maximumOpenTube Ω γ σ τ,
        0 ≤ transportedForwardOperator (zIndependentCoefficient B) b w p := by
      intro p hp
      have hr := hur p hp
      have hfr := hFr p hp
      have hhr := hHr p
      have hf := hFlop p hp
      have hh := lop_infinityBarrier_le B b (τ := τ) hη.le hM z0 p
        (hbM p ⟨⟨hp.1.1.le, hp.1.2.le⟩, subset_closure hp.2⟩)
      have hHpos : 0 ≤ H p := by
        have hn := PDE.vecNormSq_nonneg (p.velocity - z0)
        dsimp [H, infinityBarrier]
        positivity
      have he : transportedForwardOperator (zIndependentCoefficient B) b w p =
          transportedForwardOperator (zIndependentCoefficient B) b u p -
            lop B b F p - lop B b H p := by
        simpa only [viscousTransportedOperator_zero,
          (viscousTransportedOperator_sub (B := zIndependentCoefficient B)
            (b := b) (ε := 0) hr hfr), w, lop,
          transportedForwardOperatorOfTimeDiffusedCoefficient] using
            (viscousTransportedOperator_sub (B := zIndependentCoefficient B)
              (b := b) (ε := 0) (hr.sub hfr) hhr)
      rw [he, (hu.2.2.2.1 p (hopen hp))]
      linarith
    have hw := nonpos_on_maximumClosedTube hστ (PDE.isOpen_euclideanBall 0 ρ)
      (isCompact_closure_of_maximumPrinciple_domain (Or.inl ⟨0, ρ, hρ, rfl⟩))
      hγ.continuousOn
      (((hu.2.1.mono hclosed).sub hFc).sub (show Continuous (infinityBarrier η M τ z0) from by
          have hv : Continuous (fun p : KineticPoint d => p.velocity - z0) :=
            continuous_velocity.sub continuous_const
          exact (continuous_const.mul (continuous_const.add (PDE.continuous_vecNormSq.comp hv))).mul
            (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_time)))).continuousOn)
      (Or.inr (by
        intro A
        obtain ⟨R, hR, hh⟩ := infinityBarrier_uniform_growth hη hM z0 (C - A)
        refine ⟨R, hR, ?_⟩
        intro p hp hz
        have huC := (le_abs_self (u p)).trans (hC p (hclosed hp))
        have hH := hh p hp.1.2 hz
        have hF := hFnonneg p
        dsimp
        linarith))
      (fun p hp => ⟨(hwr p hp).time, (hwr p hp).position,
        (hwr p hp).velocity.differentiableAt (by norm_num)⟩)
      (fun p _ => hB p.time p.position) hwsub (by
        intro p hp ht
        have hdom' := hdom (p.position, p.velocity)
        have hF : F p = χ (q (p.position, p.velocity)) := by
          dsimp [F, κ, q, phaseBarrier, phaseCoordinate]
          rw [ht]
        have hH : 0 ≤ H p := by
          have hn := PDE.vecNormSq_nonneg (p.velocity - z0)
          dsimp [H, infinityBarrier]
          positivity
        dsimp [w]
        rw [(hu.2.2.2.2.1 p ⟨ht, ht ▸ hp.2⟩), hF]
        linarith) (by
        intro p hp hf
        have hF := hFnonneg p
        have hH : 0 ≤ H p := by
          have hn := PDE.vecNormSq_nonneg (p.velocity - z0)
          dsimp [H, infinityBarrier]
          positivity
        dsimp [w]
        rw [(hu.2.2.2.2.2 p ⟨hp.1.2, hf⟩)]
        linarith)
      ⟨σ, v, z0⟩ ⟨⟨le_rfl, hστ.le⟩, subset_closure hv⟩
    have hstart : F ⟨σ, v, z0⟩ = 0 := by
      dsimp [F, κ, phaseBarrier, phaseCenter]
      simpa [sub_self, PDE.vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        intervalIntegral.integral_same, sub_zero] using hχ0
    dsimp [w, H] at hw
    rw [hstart] at hw
    simpa only [infinityBarrier, sub_self, PDE.vecNormSq, PDE.vecDot, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, add_zero, mul_one, sub_zero, sub_nonpos] using hw
  by_contra hn
  let E := Real.exp ((M + 1) * (τ - σ))
  have he : 0 < E := Real.exp_pos _
  have hh := huinitial (u ⟨σ, v, z0⟩ / (2 * E)) (div_pos (lt_of_not_ge hn) (by positivity))
  have hcancel : u ⟨σ, v, z0⟩ / (2 * E) * E = u ⟨σ, v, z0⟩ / 2 := by
    field_simp
  linarith

/-!
# Closed phase strips from vanishing forbidden-region tests

The two strictly forbidden open sets have zero mass. Their complement is the
source's closed phase strip, interpreted as an almost-everywhere measure statement.
-/

/-- Two signs of vanishing smooth tests place a finite measure in the closed phase strip. -/
theorem ae_phase_strip_of_forbidden_tests {d}
    {μ : Measure (EvolutionAmbientState d)} [IsFiniteMeasure μ]
    {D} (hD : IsOpen D) (hμ : μ Dᶜ = 0)
    {q} (hq : Continuous q) c
    (htest : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ∀ φ : EvolutionAmbientState d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
        HasCompactSupport φ → tsupport φ ⊆ {x | 0 < sgn * q x - c} ∩ D →
        (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) → ∫ x, φ x ∂μ = 0) :
    ∀ᵐ x ∂μ, |q x| ≤ c := by
  have hzero : ∀ sgn, sgn = 1 ∨ sgn = -1 → μ {x | 0 < sgn * q x - c} = 0 := by
    intro sgn hs
    apply measure_eq_zero_of_smooth_integral_eq_zero_of_support
      (isOpen_lt continuous_const ((continuous_const.mul hq).sub continuous_const)) hD hμ
    exact htest sgn hs
  apply ae_iff.mpr
  apply measure_mono_null (fun x hx => ?_)
    (measure_union_null (hzero 1 (Or.inl rfl)) (hzero (-1) (Or.inr rfl)))
  change ¬ |q x| ≤ c at hx
  change 0 < 1 * q x - c ∨ 0 < -1 * q x - c
  by_cases hp : 0 ≤ q x
  · rw [abs_of_nonneg hp] at hx
    left
    linarith
  · rw [abs_of_neg (lt_of_not_ge hp)] at hx
    right
    linarith

end HypoellipticAleksandrov.KineticAleksandrov.Decay
