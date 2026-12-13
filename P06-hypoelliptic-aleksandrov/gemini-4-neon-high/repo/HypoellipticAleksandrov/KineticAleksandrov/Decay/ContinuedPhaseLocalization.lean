module

public import HypoellipticAleksandrov.KineticAleksandrov.Decay.FrequencyBlocksRadius
public import HypoellipticAleksandrov.KineticAleksandrov.Decay.MaxPrinciple
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ComparisonCompact
public import HypoellipticAleksandrov.KineticAleksandrov.Decay.PhaseCalculus
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.Uniqueness
public import HypoellipticAleksandrov.KineticAleksandrov.Decay.SmoothTestOrder
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierSet
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.Compact
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierBound
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Decay
open PDE Real Finset
open MeasureTheory
open HypoellipticAleksandrov HypoellipticAleksandrov.KineticAleksandrov.SectionTwo HypoellipticAleksandrov.Parabolic Set

variable {d : ℕ} (B : CoefficientField d) (b : Vec d → Vec d)

/-- The quadratic infinity penalty is continuous in all source coordinates. -/
theorem infinityBarrier_continuous {d : ℕ} (η M τ : ℝ) (z0 : Vec d) :
    Continuous (infinityBarrier η M τ z0) := by
  have hv : Continuous (fun p : KineticPoint d => p.velocity - z0) :=
    continuous_velocity.sub continuous_const
  have hn := continuous_vecNormSq.comp hv
  exact (continuous_const.mul (continuous_const.add hn)).mul
    (continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_time)))

/-- The quadratic infinity penalty is slice regular everywhere. -/
theorem infinityBarrier_isSliceRegularAt {d : ℕ} (η M τ : ℝ) (z0 : Vec d)
    (p : KineticPoint d) : IsSliceRegularAt (infinityBarrier η M τ z0) p := by
  apply IsSliceRegularAt.of_contDiffAt
  unfold rawLift infinityBarrier vecNormSq vecDot
  fun_prop

/-- The operator on the quadratic transported-variable penalty. -/
theorem lop_infinityBarrier (η M τ : ℝ) (z0 : Vec d) (p : KineticPoint d) :
    lop B b (infinityBarrier η M τ z0) p =
      η * exp ((M + 1) * (τ - p.time)) *
        (-(M + 1) * (1 + vecNormSq (p.velocity - z0)) +
          2 * vecDot (b p.position) (p.velocity - z0)) := by
  have ht : kineticTimeDerivative (infinityBarrier η M τ z0) p =
      η * (1 + vecNormSq (p.velocity - z0)) *
        (exp ((M + 1) * (τ - p.time)) * (-(M + 1))) := by
    have h := (((hasDerivAt_id p.time).const_sub τ).const_mul (M + 1)).exp
    have he := (h.const_mul (η * (1 + vecNormSq (p.velocity - z0)))).deriv
    change kineticTimeDerivative (infinityBarrier η M τ z0) p = _ at he
    simpa only [id_eq, mul_neg_one] using he
  have hg : kineticVelocityGradient (infinityBarrier η M τ z0) p =
      fun i => 2 * (η * exp ((M + 1) * (τ - p.time))) * (p.velocity i - z0 i) := by
    have hf : (fun z : Vec d => infinityBarrier η M τ z0 ⟨p.time, p.position, z⟩) =
        fun z => (fun s : ℝ => η * exp ((M + 1) * (τ - p.time)) * (1 + s))
          (vecNormSq (z - z0)) := by
      funext z
      unfold infinityBarrier
      ring
    unfold kineticVelocityGradient
    rw [hf, classicalGradient_comp_vecNormSq_sub
      ((contDiffAt_affine_weight _ _ _).differentiableAt (by norm_num)), deriv_affine_weight]
  have hh : diffusedHessian (infinityBarrier η M τ z0) p = 0 := by
    have hzero : (fun y : Vec d => kineticPositionGradient
        (infinityBarrier η M τ z0) ⟨p.time, y, p.velocity⟩) = fun _ => 0 := by
      funext y i
      change fderiv ℝ (fun _ : Vec d => η *
        (1 + vecNormSq (p.velocity - z0)) *
        exp ((M + 1) * (τ - p.time))) y (basisVec i) = 0
      rw [fderiv_const_apply]
      rfl
    ext i j
    simp only [diffusedHessian]
    rw [hzero, fderiv_const_apply]
    rfl
  unfold lop transportedForwardOperatorOfTimeDiffusedCoefficient transportedForwardOperator
  rw [ht, hg, hh]
  simp only [matrixContraction, Matrix.zero_apply, mul_zero, sum_const_zero, add_zero]
  have hd : vecDot (b p.position)
      (fun i => 2 * (η * exp ((M + 1) * (τ - p.time))) * (p.velocity i - z0 i)) =
      2 * (η * exp ((M + 1) * (τ - p.time))) *
        vecDot (b p.position) (p.velocity - z0) := by
    simp only [vecDot, Pi.sub_apply, mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [hd]
  ring

/-- A local drift bound makes the quadratic infinity penalty a strict supersolution. -/
theorem lop_infinityBarrier_le {η M τ : ℝ} (hη : 0 ≤ η) (hM : 0 ≤ M)
    (z0 : Vec d) (p : KineticPoint d) (hb : vecEuclideanNorm (b p.position) ≤ M) :
    lop B b (infinityBarrier η M τ z0) p ≤ -infinityBarrier η M τ z0 p := by
  have hcs := abs_vecDot_le_vecEuclideanNorm_mul (b p.position) (p.velocity - z0)
  have hn := vecEuclideanNorm_nonneg (p.velocity - z0)
  have hsq := vecEuclideanNorm_sq (p.velocity - z0)
  have hdot : 2 * vecDot (b p.position) (p.velocity - z0) ≤
      M * (1 + vecNormSq (p.velocity - z0)) := by
    have hb' := mul_le_mul_of_nonneg_right hb hn
    have hm' := mul_nonneg hM (sq_nonneg (vecEuclideanNorm (p.velocity - z0) - 1))
    nlinarith [le_abs_self (vecDot (b p.position) (p.velocity - z0))]
  rw [lop_infinityBarrier]
  unfold infinityBarrier
  have hh := mul_le_mul_of_nonneg_left hdot
    (mul_nonneg hη (exp_pos ((M + 1) * (τ - p.time))).le)
  nlinarith

/-- The quadratic penalty dominates every level uniformly at transported infinity. -/
theorem infinityBarrier_uniform_growth {d : ℕ} {η M τ : ℝ}
    (hη : 0 < η) (hM : 0 ≤ M) (z0 : Vec d) (A : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ p : KineticPoint d, p.time ≤ τ →
      R ≤ vecEuclideanNorm p.velocity → A ≤ infinityBarrier η M τ z0 p := by
  let Q := max (A / η) 0 + 1
  refine ⟨vecEuclideanNorm z0 + Q, ?_, ?_⟩
  · dsimp [Q]
    exact add_nonneg (vecEuclideanNorm_nonneg _)
      (by linarith [le_max_right (A / η) 0])
  · intro p ht hp
    have htriangle := vecEuclideanNorm_add_le (p.velocity - z0) z0
    rw [sub_add_cancel] at htriangle
    have hQ : 1 ≤ Q := by dsimp [Q]; linarith [le_max_right (A / η) 0]
    have hq : Q ≤ vecEuclideanNorm (p.velocity - z0) := by linarith
    have hsq := vecEuclideanNorm_sq (p.velocity - z0)
    have hbase : A ≤ η * (1 + vecNormSq (p.velocity - z0)) := by
      have hA : A / η ≤ Q := by dsimp [Q]; linarith [le_max_left (A / η) 0]
      have hAs : A ≤ η * Q := by
        simpa only [mul_comm] using (div_le_iff₀ hη).mp hA
      have hmul := mul_le_mul_of_nonneg_left
        (show Q ≤ 1 + vecNormSq (p.velocity - z0) by nlinarith) hη.le
      exact hAs.trans hmul
    have he : 1 ≤ exp ((M + 1) * (τ - p.time)) :=
      one_le_exp (mul_nonneg (by linarith) (sub_nonneg.mpr ht))
    unfold infinityBarrier
    exact hbase.trans (le_mul_of_one_le_right
      (mul_nonneg hη.le (by linarith [vecNormSq_nonneg (p.velocity - z0)])) he)

/-- A finite local drift bound supplies the source supersolution and uniform growth. -/
theorem phase_infinity_barrier (σ τ ρ : ℝ) (hρ : 0 < ρ)
    (γ : ℝ → Vec d) (hγ : ContinuousOn γ (Icc σ τ))
    (hb : Continuous b) (z0 : Vec d) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ p ∈ maximumClosedTube (euclideanBall 0 ρ) γ σ τ,
        vecEuclideanNorm (b p.position) ≤ M) ∧
      ∀ η : ℝ, 0 < η →
        (∀ p ∈ maximumOpenTube (euclideanBall 0 ρ) γ σ τ,
          lop B b (infinityBarrier η M τ z0) p ≤ -infinityBarrier η M τ z0 p) ∧
        (∀ A : ℝ, ∃ R : ℝ, 0 ≤ R ∧
          ∀ p ∈ maximumClosedTube (euclideanBall 0 ρ) γ σ τ,
            R ≤ vecEuclideanNorm p.velocity → A ≤ infinityBarrier η M τ z0 p) := by
  have hc := isCompact_maximumClosedTube_truncated
    (isCompact_closure_of_maximumPrinciple_domain (Or.inl ⟨0, ρ, hρ, rfl⟩)) hγ
    (le_rfl)
  have hf : Continuous
      (fun p : KineticPoint d => vecEuclideanNorm (b p.position)) :=
    continuous_vecEuclideanNorm.comp
      (hb.comp (KineticPoint.homeomorphProd d).continuous.snd.fst)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  have hbnd : ∀ p ∈ maximumClosedTube (euclideanBall 0 ρ) γ σ τ,
      vecEuclideanNorm (b p.position) ≤ max C 0 := by
    intro p hp
    have hh := hC ⟨p.time, p.position, 0⟩
      (show (⟨p.time, p.position, 0⟩ : KineticPoint d) ∈
          {p ∈ maximumClosedTube (euclideanBall 0 ρ) γ σ τ |
            p.velocity ∈ euclideanClosedBall 0 0} from
        ⟨hp, by simp [euclideanClosedBall, euclideanSqDist,
          vecNormSq, vecDot]⟩)
    have ha : ‖vecEuclideanNorm (b p.position)‖ =
        vecEuclideanNorm (b p.position) := by
      rw [norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)]
    rw [ha] at hh
    exact hh.trans (le_max_left C 0)
  refine ⟨max C 0, le_max_right C 0, hbnd, fun η hη => ⟨?_, ?_⟩⟩
  · intro p hp
    apply lop_infinityBarrier_le B b hη.le (le_max_right C 0) z0 p
    exact hbnd p ⟨⟨hp.1.1.le, hp.1.2.le⟩, subset_closure hp.2⟩
  · intro A
    obtain ⟨R, hR, hh⟩ := infinityBarrier_uniform_growth hη (le_max_right C 0) z0 A
    exact ⟨R, hR, fun p hp => hh p hp.1.2⟩

/-- A compact test supported in a positive phase region has a uniform positive margin. -/
theorem exists_positive_phase_margin {E : Type*} [TopologicalSpace E]
    {φ q : E → ℝ} (hφ : HasCompactSupport φ) (hq : Continuous q)
    (hs : tsupport φ ⊆ {x | 0 < q x}) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ tsupport φ, δ ≤ q x := by
  by_cases he : (tsupport φ).Nonempty
  · obtain ⟨x, hx, hmin⟩ := hφ.exists_isMinOn he hq.continuousOn
    exact ⟨q x, hs hx, fun y hy => hmin hy⟩
  · exact ⟨1, zero_lt_one, fun x hx => False.elim (he ⟨x, hx⟩)⟩

/-- A smooth monotone phase cutoff dominates every `[0,1]` test in the forbidden set. -/
theorem exists_phase_cutoff {E : Type*} [TopologicalSpace E]
    {φ q : E → ℝ} (hφ : HasCompactSupport φ) (hq : Continuous q)
    (hs : tsupport φ ⊆ {x | 0 < q x}) (hbound : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ Monotone χ ∧
      χ 0 = 0 ∧ (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧ (∀ x, φ x ≤ χ (q x)) := by
  obtain ⟨δ, hδ, hm⟩ := exists_positive_phase_margin hφ hq hs
  refine ⟨fun r => smoothTransition (r / δ), ?_, ?_, ?_, ?_, ?_⟩
  · exact smoothTransition.contDiff.comp (contDiff_id.div_const δ)
  · intro r s hrs
    exact smoothTransition.monotone (div_le_div_of_nonneg_right hrs hδ.le)
  · simp only [zero_div, smoothTransition.zero]
  · intro r
    exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  · intro x
    change φ x ≤ smoothTransition (q x / δ)
    by_cases hx : x ∈ tsupport φ
    · rw [smoothTransition.one_of_one_le ((one_le_div hδ).mpr (hm x hx))]
      exact (hbound x).2
    · rw [image_eq_zero_of_notMem_tsupport hx]
      exact smoothTransition.nonneg _

/-- Composing a signed phase with a smooth scalar cutoff preserves slice regularity. -/
theorem phaseCutoff_isSliceRegularAt {d : ℕ} (sgn : ℝ) (ξ z0 : Vec d)
    {b : Vec d → Vec d} {Lb : ℝ} (hb : HasEuclideanLipschitzDrift Lb b)
    {γ : ℝ → Vec d} {σ τ ρ : ℝ} (hγ : ContinuousOn γ (Icc σ τ))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (p : KineticPoint d) (ht : p.time ∈ Ioo σ τ) :
    IsSliceRegularAt (fun q => χ (phaseBarrier sgn ξ z0 b γ σ Lb ρ q)) p := by
  have hr := phaseBarrier_isSliceRegularAt sgn ξ z0 hb (ρ := ρ) hγ p ht
  exact ⟨(hχ.differentiable (by norm_num)).differentiableAt.comp p.time hr.time,
    hχ.contDiffAt.comp p.position hr.position, hχ.contDiffAt.comp p.velocity hr.velocity⟩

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
      deriv χ (κ p) * kineticTimeDerivative κ p := by
    exact (hd.comp p.time hr.time.hasDerivAt).deriv
  have hgrad : kineticVelocityGradient (fun q => χ (κ q)) p =
      deriv χ (κ p) • kineticVelocityGradient κ p := by
    have hv := hd.comp_hasFDerivAt p.velocity
      (hr.velocity.differentiableAt (by norm_num)).hasFDerivAt
    ext i
    change fderiv ℝ (χ ∘ fun z : Vec d =>
      phaseBarrier sgn ξ z0 b γ σ Lb ρ ⟨p.time, p.position, z⟩)
        p.velocity (basisVec i) = _
    rw [hv.fderiv]
    rfl
  have hh : diffusedHessian (fun q => χ (κ q)) p = 0 := by
    have hz : (fun y : Vec d => kineticPositionGradient
        (fun q => χ (κ q)) ⟨p.time, y, p.velocity⟩) = fun _ => 0 := by
      funext y i
      change fderiv ℝ (fun _ : Vec d => χ (κ p)) y (basisVec i) = 0
      rw [fderiv_const_apply]
      rfl
    ext i j
    simp only [diffusedHessian]
    rw [hz, fderiv_const_apply]
    rfl
  unfold lop transportedForwardOperatorOfTimeDiffusedCoefficient transportedForwardOperator
  rw [htime, hgrad, hh, phase_diffused_hessian]
  simp only [matrixContraction, Matrix.zero_apply, mul_zero, sum_const_zero, add_zero]
  simp only [vecDot, Pi.smul_apply, smul_eq_mul]
  have hs : (∑ i, b p.position i * (deriv χ (κ p) * kineticVelocityGradient κ p i)) =
      ∑ i, deriv χ (κ p) * (b p.position i * kineticVelocityGradient κ p i) := by
    exact sum_congr rfl fun i _ => by ring
  rw [hs, ← mul_sum]
  dsimp only [κ]
  ring

/-- A classical terminal solution with a forbidden-phase test is nonpositive initially. -/
theorem classical_phase_test_nonpos (γ : ℝ → Vec d)
    (σ τ Lb ρ : ℝ) (hστ : σ < τ) (hρ : 0 < ρ)
    (ξ z0 : Vec d) (hξ : vecNormSq ξ = 1)
    (hb : HasEuclideanLipschitzDrift Lb b) (hγ : Continuous γ)
    (hB : ∀ t v, (B t v).PosSemidef)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    (φ : BoundedBorel (EvolutionAmbientState d))
    (hφ : IsSmoothCompactTerminalDatum (euclideanBall 0 ρ) γ τ φ)
    (hbound : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hs : tsupport (φ : EvolutionAmbientState d → ℝ) ⊆
      {x | 0 < sgn * (phaseCoordinate ξ z0 x - phaseCenter ξ b γ σ τ) -
        Lb * ρ * (τ - σ)})
    (u : KineticPoint d → ℝ)
    (hu : IsClassicalTerminalSolution (euclideanBall 0 ρ) γ
      (zIndependentCoefficient B) b τ φ u)
    (v : Vec d) (hv : v ∈ movingDomain (euclideanBall 0 ρ) γ σ) :
    u ⟨σ, v, z0⟩ ≤ 0 := by
  let Ω := euclideanBall (0 : Vec d) ρ
  let κ := phaseBarrier sgn ξ z0 b γ σ Lb ρ
  let q : EvolutionAmbientState d → ℝ := fun x =>
    sgn * (phaseCoordinate ξ z0 x - phaseCenter ξ b γ σ τ) - Lb * ρ * (τ - σ)
  have hq : Continuous q := by
    dsimp only [q, phaseCoordinate]
    unfold vecDot
    simp only [Pi.sub_apply]
    fun_prop
  obtain ⟨χ, hχ, hmχ, hχ0, hχbounds, hdom⟩ := exists_phase_cutoff hφ.2.1 hq hs hbound
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  let F : KineticPoint d → ℝ := fun p => χ (κ p)
  have hFnonneg : ∀ p, 0 ≤ F p := fun p => (hχbounds (κ p)).1
  have hFc : ContinuousOn F (maximumClosedTube Ω γ σ τ) :=
    hχ.continuous.comp_continuousOn
      ((phaseBarrier_continuousOn sgn ξ z0 hb (ρ := ρ) hστ.le hγ.continuousOn).mono
        (fun p hp => hp.1))
  have hFr : ∀ p ∈ maximumOpenTube Ω γ σ τ, IsSliceRegularAt F p :=
    fun p hp => phaseCutoff_isSliceRegularAt sgn ξ z0 hb hγ.continuousOn hχ2 p hp.1
  have hFlop : ∀ p ∈ maximumOpenTube Ω γ σ τ, lop B b F p ≤ 0 := by
    intro p hp
    rw [lop_phaseCutoff B sgn ξ z0 hb hγ.continuousOn hχ2 p hp.1]
    apply mul_nonpos_of_nonneg_of_nonpos hmχ.deriv_nonneg
    apply (phase_barrier_drift B b γ σ τ Lb ρ hρ ξ z0 hξ hb hγ.continuousOn
      sgn hsgn p hp.1 ?_).2
    have hv' := mem_movingDomain_iff.mp hp.2
    simpa only [Ω, euclideanBall, euclideanSqDist, mem_ofPred_eq, sub_zero] using hv'
  obtain ⟨M, hM, hbM, -⟩ :=
    phase_infinity_barrier B b σ τ ρ hρ γ hγ.continuousOn
      (continuous_of_euclidean_lipschitz hb) z0
  obtain ⟨C, -, hC⟩ := hu.1
  have hclosed : maximumClosedTube Ω γ σ τ ⊆ evolutionPastClosedCylinder Ω γ τ :=
    fun p hp => ⟨hp.1.2, hp.2⟩
  have hopen : maximumOpenTube Ω γ σ τ ⊆ evolutionPastOpenCylinder Ω γ τ :=
    fun p hp => ⟨hp.1.2, hp.2⟩
  have huv := (isClassicalViscousTerminalSolution_zero_iff Ω γ
    (zIndependentCoefficient B) b τ φ u).mpr hu
  have hur : ∀ p ∈ maximumOpenTube Ω γ σ τ, IsSliceRegularAt u p :=
    fun p hp => huv.isSliceRegularAt (isOpen_euclideanBall 0 ρ) hγ (hopen hp)
  have huinitial : ∀ η : ℝ, 0 < η →
      u ⟨σ, v, z0⟩ ≤ η * exp ((M + 1) * (τ - σ)) := by
    intro η hη
    let H := infinityBarrier η M τ z0
    let w : KineticPoint d → ℝ := fun p => u p - F p - H p
    have hHr := infinityBarrier_isSliceRegularAt η M τ z0
    have hwcontrol : IsUniformlyNegAtInfinityOn w (maximumClosedTube Ω γ σ τ) := by
      intro A
      obtain ⟨R, hR, hh⟩ := infinityBarrier_uniform_growth hη hM z0 (C - A)
      refine ⟨R, hR, ?_⟩
      intro p hp hz
      have huC := (le_abs_self (u p)).trans (hC p (hclosed hp))
      have hH := hh p hp.1.2 hz
      have hF := hFnonneg p
      dsimp [w, H]
      linarith
    have hwr : ∀ p ∈ maximumOpenTube Ω γ σ τ, IsSliceRegularAt w p :=
      fun p hp => ((hur p hp).sub (hFr p hp)).sub (hHr p)
    have hwsub : ∀ p ∈ maximumOpenTube Ω γ σ τ,
        0 ≤ transportedForwardOperator (zIndependentCoefficient B) b w p := by
      intro p hp
      have hr := hur p hp
      have hfr := hFr p hp
      have hhr := hHr p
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
        have h1 := viscousTransportedOperator_sub (B := zIndependentCoefficient B)
          (b := b) (ε := 0) (hr.sub hfr) hhr
        have h2 := viscousTransportedOperator_sub (B := zIndependentCoefficient B)
          (b := b) (ε := 0) hr hfr
        simpa only [viscousTransportedOperator_zero, h2, w, lop,
          transportedForwardOperatorOfTimeDiffusedCoefficient] using h1
      rw [he, heq]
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
      dsimp [w]
      rw [hut, hF]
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
      dsimp [w]
      rw [hul]
      linarith
    have hw := nonpos_on_maximumClosedTube hστ (isOpen_euclideanBall 0 ρ)
      (isCompact_closure_of_maximumPrinciple_domain (Or.inl ⟨0, ρ, hρ, rfl⟩))
      hγ.continuousOn
      (((hu.2.1.mono hclosed).sub hFc).sub (infinityBarrier_continuous η M τ z0).continuousOn)
      (Or.inr hwcontrol)
      (fun p hp => ⟨(hwr p hp).time, (hwr p hp).position,
        (hwr p hp).velocity.differentiableAt (by norm_num)⟩)
      (fun p _ => hB p.time p.position) hwsub hterminal hlateral
      ⟨σ, v, z0⟩ ⟨⟨le_rfl, hστ.le⟩, subset_closure hv⟩
    have hstart : F ⟨σ, v, z0⟩ = 0 := by
      dsimp [F, κ, phaseBarrier, phaseCenter]
      simpa only [sub_self, vecDot, Pi.zero_apply, mul_zero,
        sum_const_zero, intervalIntegral.integral_same, sub_zero] using hχ0
    dsimp [w, H] at hw
    rw [hstart] at hw
    simpa only [infinityBarrier, sub_self, vecNormSq, vecDot, Pi.zero_apply,
      mul_zero, sum_const_zero, add_zero, mul_one, sub_zero, sub_nonpos] using hw
  by_contra hn
  have hpos : 0 < u ⟨σ, v, z0⟩ := lt_of_not_ge hn
  let E := exp ((M + 1) * (τ - σ))
  have he : 0 < E := exp_pos _
  have hh := huinitial (u ⟨σ, v, z0⟩ / (2 * E)) (div_pos hpos (by positivity))
  have hcancel : u ⟨σ, v, z0⟩ / (2 * E) * E = u ⟨σ, v, z0⟩ / 2 := by
    field_simp
  rw [hcancel] at hh
  linarith

/-- Two signs of vanishing smooth tests place a finite measure in the closed phase strip. -/
theorem ae_phase_strip_of_forbidden_tests {d : ℕ}
    {μ : Measure (EvolutionAmbientState d)} [IsFiniteMeasure μ]
    {D : Set (EvolutionAmbientState d)} (hD : IsOpen D) (hμ : μ Dᶜ = 0)
    {q : EvolutionAmbientState d → ℝ} (hq : Continuous q) (c : ℝ)
    (htest : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ∀ φ : EvolutionAmbientState d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
        HasCompactSupport φ → tsupport φ ⊆ {x | 0 < sgn * q x - c} ∩ D →
        (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) → ∫ x, φ x ∂μ = 0) :
    ∀ᵐ x ∂μ, |q x| ≤ c := by
  have hzero : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → μ {x | 0 < sgn * q x - c} = 0 := by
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

section
variable (d : ℕ) (lam Lam : ℝ) (m Lb : ℝ) (D : Set (Vec d)) (B : CoefficientField d) (b : Vec d → Vec d) (hsetting : SourceSetting lam Lam m Lb D B b)
include hsetting

/-- Smooth forbidden-phase tests have zero integral against the supplied moving kernel. -/
theorem phase_test_zero_of_continuous_curve
    (σ τ ρ : ℝ) (γ : ℝ → Vec d) (hρ : 0 < ρ)
    (hγ : Continuous γ)
    (S : TerminalOperatorFamily (euclideanBall 0 ρ) γ)
    (K : MovingFiberKernel (euclideanBall 0 ρ) γ)
    (hreal : RealizesTerminalEvolution (euclideanBall 0 ρ) γ
      (isOpen_euclideanBall 0 ρ).measurableSet (zIndependentCoefficient B) b S K)
    (ξ z0 v : Vec d) (hξ : vecNormSq ξ = 1)
    (hστ : σ ≤ τ)
    (hv : v ∈ movingDomain (euclideanBall 0 ρ) γ σ)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    (φ : BoundedBorel (EvolutionAmbientState d))
    (hφ : IsSmoothCompactTerminalDatum (euclideanBall 0 ρ)
      γ τ φ)
    (hbound : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hs : tsupport (φ : EvolutionAmbientState d → ℝ) ⊆
      {x | 0 < sgn * (phaseCoordinate ξ z0 x - phaseCenter ξ b γ σ τ) -
        Lb * ρ * (τ - σ)}) :
    ∫ x, φ x ∂K.master (movingQuery σ τ hστ v z0 hv) = 0 := by
  let Ω := euclideanBall (0 : Vec d) ρ
  let γc := γ
  let p : EvolutionState Ω γc σ := ⟨(v, z0), hv, mem_univ _⟩
  have hi : ∫ x, φ x ∂K.master (movingQuery σ τ hστ v z0 hv) =
      ∫ x, φ x.1 ∂K.fiberKernel (isOpen_euclideanBall 0 ρ).measurableSet σ τ hστ p :=
    integral_master_eq_fiber K (isOpen_euclideanBall 0 ρ).measurableSet
      σ τ hστ p φ φ.measurable
  by_cases ht : σ = τ
  · subst τ
    rw [hi, hreal.2.2.1 σ]
    simp only [ProbabilityTheory.Kernel.id_apply, integral_dirac]
    change φ (v, z0) = 0
    by_contra hn
    have hs' := hs (subset_tsupport (φ : EvolutionAmbientState d → ℝ)
      (hn))
    simp only [mem_ofPred_eq, phaseCoordinate, phaseCenter, sub_self,
      vecDot, Pi.zero_apply,
      mul_zero, sum_const_zero, intervalIntegral.integral_same, sub_zero, lt_self_iff_false]
      at hs'
  · have ht' : σ < τ := lt_of_le_of_ne hστ ht
    obtain ⟨u, hu, hup, -⟩ := hreal.1 τ φ hφ
    have hB : ∀ t v, (B t v).PosSemidef := by
      intro t v
      have hbounds := (sectionTwoCoefficient_fullBounds lam Lam B hsetting.1).2.2
      exact posSemidef_of_hasEverywhereLoewnerBounds hsetting.1.1.le hbounds t v 0
    have hnonpos := classical_phase_test_nonpos B b γc σ τ Lb ρ ht' hρ ξ z0 hξ
      hsetting.2.2.2.2.1.1 hγ hB sgn hsgn
      φ hφ hbound hs u hu v hv
    have huintegral : ∫ x, φ x ∂K.master (movingQuery σ τ hστ v z0 hv) =
        u ⟨σ, v, z0⟩ := by
      rw [hi]
      exact (hreal.2.1 σ τ hστ p (terminalStateDatum φ)).symm.trans (hup σ hστ p).symm
    apply le_antisymm
    · exact huintegral.trans_le hnonpos
    · exact integral_nonneg (fun x => (hbound x).1)


/-- The supplied moving kernel is concentrated in the source closed phase strip. -/
theorem phase_localization_of_continuous_curve
    (σ τ ρ : ℝ) (γ : ℝ → Vec d) (hρ : 0 < ρ)
    (hγ : Continuous γ)
    (S : TerminalOperatorFamily (euclideanBall 0 ρ) γ)
    (K : MovingFiberKernel (euclideanBall 0 ρ) γ)
    (hreal : RealizesTerminalEvolution (euclideanBall 0 ρ) γ
      (isOpen_euclideanBall 0 ρ).measurableSet (zIndependentCoefficient B) b S K)
    (ξ z0 v : Vec d) (hξ : vecNormSq ξ = 1)
    (hστ : σ ≤ τ)
    (hv : v ∈ movingDomain (euclideanBall 0 ρ) γ σ)
    : ∀ᵐ x ∂K.master (movingQuery σ τ hστ v z0 hv),
      |phaseCoordinate ξ z0 x - phaseCenter ξ b γ σ τ| ≤ Lb * ρ * (τ - σ) := by
  let μ := K.master (movingQuery σ τ hστ v z0 hv)
  have hfinite : IsFiniteMeasure μ := ⟨(K.mass_le_one _).trans_lt ENNReal.one_lt_top⟩
  let U := evolutionStateSet (euclideanBall 0 ρ) γ τ
  have hU : IsOpen U := (isOpen_movingDomain (isOpen_euclideanBall 0 ρ) τ).prod
    isOpen_univ
  have hμ : μ Uᶜ = 0 := by
    have hr : μ.restrict U = μ := K.terminal_support _
    calc
      μ Uᶜ = (μ.restrict U) Uᶜ := by rw [hr]
      _ = μ (Uᶜ ∩ U) := Measure.restrict_apply hU.measurableSet.compl
      _ = 0 := by simp only [compl_inter_self, measure_empty]
  have hq : Continuous (fun x : EvolutionAmbientState d =>
      phaseCoordinate ξ z0 x - phaseCenter ξ b γ σ τ) := by
    unfold phaseCoordinate vecDot
    simp
    fun_prop
  apply ae_phase_strip_of_forbidden_tests hU hμ hq (Lb * ρ * (τ - σ))
  intro sgn hsgn φ hφ hc hs hbound
  let φB := smoothTestDatum φ hφ hbound
  have hdatum : IsSmoothCompactTerminalDatum (euclideanBall 0 ρ)
      γ τ φB := ⟨hφ, hc, fun x hx => (hs hx).2⟩
  exact phase_test_zero_of_continuous_curve d lam Lam
    m Lb D B b hsetting σ τ ρ γ hρ hγ S K hreal
    ξ z0 v hξ hστ hv sgn hsgn φB hdatum hbound (fun x hx => (hs hx).1)

end

end HypoellipticAleksandrov.KineticAleksandrov.Decay
