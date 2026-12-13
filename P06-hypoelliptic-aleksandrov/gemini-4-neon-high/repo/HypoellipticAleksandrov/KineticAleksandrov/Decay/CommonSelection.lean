module

public import HypoellipticAleksandrov.KineticAleksandrov.Decay.MinorantScaling
public import HypoellipticAleksandrov.Parabolic.LocalClassical
public import HypoellipticAleksandrov.KineticAleksandrov.Decay.UnitBlockRetentionLift
public import HypoellipticAleksandrov.KineticAleksandrov.Decay.UnitBlockFiber
import HypoellipticAleksandrov.Statements.ParabolicHarnack
import HypoellipticAleksandrov.Parabolic.ContDiffOnTwoToScalarC12
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Measure.Real

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Decay
open PDE
open HypoellipticAleksandrov HypoellipticAleksandrov.KineticAleksandrov.SectionTwo HypoellipticAleksandrov.Parabolic MeasureTheory Set

variable {d : ℕ}

/-! ### Calculus for the affine change of scalar variables -/

/-- Spatial gradient under an affine change of variables. -/
theorem scalarSpatialGradient_comp_scalarAffine {V : TimeVelocity d → ℝ}
    {α a : ℝ} {c : Vec d} {e : ℝ} {z : TimeVelocity d}
    (hV : DifferentiableAt ℝ (fun y : Vec d => V (α + a * z.1, y)) (c + e • z.2)) :
    scalarSpatialGradient (fun p => V (scalarAffine α a c e p)) z =
      e • scalarSpatialGradient V (scalarAffine α a c e z) := by
  have hA : HasFDerivAt (fun y : Vec d => c + e • y)
      (e • ContinuousLinearMap.id ℝ (Vec d)) z.2 :=
    ((hasFDerivAt_id (𝕜 := ℝ) z.2).const_smul e).const_add c
  have hcomp := hV.hasFDerivAt.comp z.2 hA
  funext i
  change fderiv ℝ ((fun y : Vec d => V (α + a * z.1, y)) ∘ fun y => c + e • y) z.2
      (basisVec i) = e * fderiv ℝ (fun y : Vec d => V (α + a * z.1, y))
        (c + e • z.2) (basisVec i)
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]

/-- The anisotropic `C^{1,2}` class is stable under affine changes of variables. -/
theorem isScalarC12On_comp_scalarAffine {u : TimeVelocity d → ℝ}
    {S S' : Set (TimeVelocity d)} {α a : ℝ} {c : Vec d} {e : ℝ}
    (hu : IsScalarC12On u S') (hmaps : MapsTo (scalarAffine α a c e) S S') :
    IsScalarC12On (fun p => u (scalarAffine α a c e p)) S := by
  have hAff := contDiff_scalarAffine α a c e
  have hcont := hAff.continuous
  have hdiff : ∀ z ∈ S, DifferentiableAt ℝ (fun r : ℝ => u (r, c + e • z.2)) (α + a * z.1) :=
    fun z hz => hu.timeSlice_differentiableAt (hmaps hz)
  have hspace : ∀ z ∈ S, ContDiffAt ℝ 2 (fun y : Vec d => u (α + a * z.1, y))
      (c + e • z.2) := fun z hz => hu.spatialSlice_contDiffAt (hmaps hz)
  refine ⟨hu.continuousOn.comp hcont.continuousOn hmaps, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have h1 : DifferentiableAt ℝ (fun r : ℝ => α + a * r) z.1 := by fun_prop
    exact DifferentiableAt.comp (g := fun r : ℝ => u (r, c + e • z.2)) z.1 (hdiff z hz) h1
  · intro z hz
    have h1 : ContDiffAt ℝ 2 (fun y : Vec d => c + e • y) z.2 := by fun_prop
    exact ContDiffAt.comp (g := fun y : Vec d => u (α + a * z.1, y)) z.2 (hspace z hz) h1
  · refine ContinuousOn.congr (f := fun z => a * scalarTimeDerivative u (scalarAffine α a c e z))
      (continuousOn_const.mul
        (hu.continuousOn_scalarTimeDerivative.comp hcont.continuousOn hmaps)) ?_
    intro z hz
    exact scalarTimeDerivative_comp_scalarAffine (hdiff z hz)
  · refine ContinuousOn.congr (f := fun z => e • scalarSpatialGradient u (scalarAffine α a c e z))
      (ContinuousOn.const_smul
        (hu.continuousOn_scalarSpatialGradient.comp hcont.continuousOn hmaps) e) ?_
    intro z hz
    exact scalarSpatialGradient_comp_scalarAffine
      ((hspace z hz).differentiableAt (by norm_num))
  · refine ContinuousOn.congr
      (f := fun z => e ^ 2 • scalarSpatialHessian u (scalarAffine α a c e z))
      (ContinuousOn.const_smul
        (hu.continuousOn_scalarSpatialHessian.comp hcont.continuousOn hmaps) (e ^ 2)) ?_
    intro z hz
    exact scalarSpatialHessian_comp_scalarAffine (hspace z hz)

/-! ### The six-step Harnack chain -/

/-- **Six-step Harnack chain** (companion paper, Lemma 3.6, analytic part).  Translated
applications of the unit-cylinder Harnack inequality along the points
`(1 + j/2, (j/6) v)`, `j = 0, ..., 6`, with cylinders in `(0, ∞) × B₄`. -/
theorem normalized_six_step_harnack (d : ℕ) (hd : 1 ≤ d)
    (lam Lam : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ hfrak : ℝ, 0 < hfrak ∧
      ∀ (B : CoefficientField d) (u : TimeVelocity d → ℝ),
        IsContinuousCoefficientOn B (Ioi (0 : ℝ) ×ˢ euclideanBall 0 4) →
        (∀ p ∈ Ioi (0 : ℝ) ×ˢ euclideanBall 0 4, (coefficientAt B p).IsSymm) →
        HasLowerEllipticityOn lam B (Ioi (0 : ℝ) ×ˢ euclideanBall 0 4) →
        HasUpperEllipticityOn Lam B (Ioi (0 : ℝ) ×ˢ euclideanBall 0 4) →
        IsScalarC12On u (Ioi (0 : ℝ) ×ˢ euclideanBall 0 4) →
        IsNonnegativeOn u (Ioi (0 : ℝ) ×ˢ euclideanBall 0 4) →
        (∀ p ∈ Ioi (0 : ℝ) ×ˢ euclideanBall 0 4,
          scalarTimeDerivative u p =
            matrixContraction (coefficientAt B p) (scalarSpatialHessian u p)) →
        ∀ v ∈ euclideanBall 0 1, hfrak ^ 6 * u (1, 0) ≤ u (4, v) := by
  obtain ⟨hf, hfpos, hfH⟩ := parabolic_harnack_unit_cylinder d hd lam hlam Lam hlamLam
  refine ⟨hf, hfpos, ?_⟩
  intro B u hcont hsymm hlow hup hC12 hnn heq v hv
  have hv' : vecEuclideanNorm v < 1 := by
    have := (mem_euclideanBall_iff_vecEuclideanNorm_lt (x₀ := (0 : Vec d))
      (by norm_num : (0 : ℝ) < 1)).1 hv
    simpa only [sub_zero] using this
  -- one translated application of the Harnack inequality
  have step : ∀ (t0 : ℝ) (c p p' : Vec d), 0 < t0 → c ∈ euclideanBall 0 1 →
      p - c ∈ euclideanBall 0 (1 / 2) → p' - c ∈ euclideanBall 0 (1 / 2) →
      ∀ t t' : ℝ, t = t0 + 3 / 8 → t' = t0 + 7 / 8 → hf * u (t, p) ≤ u (t', p') := by
    intro t0 c p p' ht0 hc hp hp' t t' ht ht'
    have hc' : vecEuclideanNorm c < 1 := by
      have := (mem_euclideanBall_iff_vecEuclideanNorm_lt (x₀ := (0 : Vec d))
        (by norm_num : (0 : ℝ) < 1)).1 hc
      simpa only [sub_zero] using this
    have hmaps : MapsTo (scalarAffine t0 1 c 1)
        (Ioo (0 : ℝ) 1 ×ˢ euclideanBall (0 : Vec d) 1)
        (Ioi (0 : ℝ) ×ˢ euclideanBall (0 : Vec d) 4) := by
      rintro ⟨s, w⟩ ⟨⟨hs0, hs1⟩, hw⟩
      refine ⟨?_, ?_⟩
      · change 0 < t0 + 1 * s
        linarith
      · have hw' : vecEuclideanNorm w < 1 := by
          have := (mem_euclideanBall_iff_vecEuclideanNorm_lt (x₀ := (0 : Vec d))
            (by norm_num : (0 : ℝ) < 1)).1 hw
          simpa only [sub_zero] using this
        rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num : (0 : ℝ) < 4), sub_zero]
        change vecEuclideanNorm (c + (1 : ℝ) • w) < 4
        rw [one_smul]
        linarith [vecEuclideanNorm_add_le c w]
    have hu12 := isScalarC12On_comp_scalarAffine hC12 hmaps
    have hP0 : ((3 / 8 : ℝ), p - c) ∈ Ioo (1 / 4 : ℝ) (1 / 2 : ℝ) ×ˢ
        euclideanBall (0 : Vec d) (1 / 2 : ℝ) :=
      ⟨⟨by norm_num, by norm_num⟩, hp⟩
    have hP1 : ((7 / 8 : ℝ), p' - c) ∈ Ioo (3 / 4 : ℝ) 1 ×ˢ
        euclideanBall (0 : Vec d) (1 / 2 : ℝ) :=
      ⟨⟨by norm_num, by norm_num⟩, hp'⟩
    have key := hfH (fun s w => B (t0 + 1 * s) (c + (1 : ℝ) • w))
      (fun z => u (scalarAffine t0 1 c 1 z))
      (hcont.comp (contDiff_scalarAffine t0 1 c 1).continuous.continuousOn hmaps)
      (fun z hz => hsymm _ (hmaps hz))
      (fun z hz => hlow _ (hmaps hz)) (fun z hz => hup _ (hmaps hz)) hu12
      (fun z hz => hnn _ (hmaps hz))
      (by
        intro z hz
        have h1 := hC12.timeSlice_differentiableAt (hmaps hz)
        have h2 := hC12.spatialSlice_contDiffAt (hmaps hz)
        rw [scalarTimeDerivative_comp_scalarAffine h1,
          scalarSpatialHessian_comp_scalarAffine h2,
          show coefficientAt (fun s w => B (t0 + 1 * s) (c + (1 : ℝ) • w)) z =
            coefficientAt B (scalarAffine t0 1 c 1 z) from rfl,
          one_pow, one_smul, one_mul]
        exact heq _ (hmaps hz))
      _ hP0 _ hP1
    have e0 : scalarAffine t0 1 c 1 ((3 / 8 : ℝ), p - c) = (t, p) := by
      simp only [scalarAffine, one_mul, one_smul, ht, add_sub_cancel]
    have e1 : scalarAffine t0 1 c 1 ((7 / 8 : ℝ), p' - c) = (t', p') := by
      simp only [scalarAffine, one_mul, one_smul, ht', add_sub_cancel]
    simpa only [e0, e1] using key
  -- the chain
  have chain : ∀ j : ℕ, j ≤ 6 →
      hf ^ j * u (1, 0) ≤ u (1 + (j : ℝ) / 2, ((j : ℝ) / 6) • v) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have hjR : (j : ℝ) ≤ 5 := by exact_mod_cast (by omega : j ≤ 5)
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hnv0 := vecEuclideanNorm_nonneg v
      have hc : (((2 * j + 1) / 12 : ℝ)) • v ∈ euclideanBall (0 : Vec d) 1 := by
        rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num : (0 : ℝ) < 1), sub_zero,
          vecEuclideanNorm_smul, abs_of_nonneg (by positivity)]
        nlinarith
      have hp : ((j : ℝ) / 6) • v - (((2 * j + 1) / 12 : ℝ)) • v ∈
          euclideanBall (0 : Vec d) (1 / 2) := by
        have : ((j : ℝ) / 6) • v - (((2 * j + 1) / 12 : ℝ)) • v = (-(1 / 12 : ℝ)) • v := by
          module
        rw [this, mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num : (0 : ℝ) < 1 / 2),
          sub_zero, vecEuclideanNorm_smul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)]
        nlinarith
      have hp' : (((j + 1 : ℕ) : ℝ) / 6) • v - (((2 * j + 1) / 12 : ℝ)) • v ∈
          euclideanBall (0 : Vec d) (1 / 2) := by
        have : (((j + 1 : ℕ) : ℝ) / 6) • v - (((2 * j + 1) / 12 : ℝ)) • v =
            ((1 / 12 : ℝ)) • v := by
          push_cast
          module
        rw [this, mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num : (0 : ℝ) < 1 / 2),
          sub_zero, vecEuclideanNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)]
        nlinarith
      have hstep := step (5 / 8 + (j : ℝ) / 2) (((2 * j + 1) / 12 : ℝ) • v)
        (((j : ℝ) / 6) • v) ((((j + 1 : ℕ) : ℝ) / 6) • v) (by positivity) hc hp hp'
        (1 + (j : ℝ) / 2) (1 + ((j + 1 : ℕ) : ℝ) / 2) (by ring) (by push_cast; ring)
      calc hf ^ (j + 1) * u (1, 0) = hf * (hf ^ j * u (1, 0)) := by ring
        _ ≤ hf * u (1 + (j : ℝ) / 2, ((j : ℝ) / 6) • v) :=
          mul_le_mul_of_nonneg_left ih' hfpos.le
        _ ≤ u (1 + ((j + 1 : ℕ) : ℝ) / 2, (((j + 1 : ℕ) : ℝ) / 6) • v) := hstep
  have h6 := chain 6 le_rfl
  norm_num at h6
  convert h6 using 2

/-! ### Time reversal of the supplied scalar solutions -/

/-- The time reversal `(θ, v) ↦ (T - θ, v)`, written as an affine scalar change of variables. -/
abbrev timeReversal {d : ℕ} (T : ℝ) : TimeVelocity d → TimeVelocity d :=
  scalarAffine T (-1) 0 1

theorem timeReversal_apply (T θ : ℝ) (v : Vec d) :
    timeReversal T (θ, v) = (T - θ, v) := by
  simp [timeReversal, scalarAffine, sub_eq_add_neg]

theorem timeReversal_mapsTo {d : ℕ} {Ω : Set (Vec d)} (T : ℝ) :
    MapsTo (timeReversal T) (Ioi (0 : ℝ) ×ˢ Ω)
      (ParabolicProbe.scalarPastOpenCylinder Ω stationary T) := by
  rintro ⟨θ, v⟩ ⟨hθ, hv⟩
  rw [mem_scalarPastOpenCylinder_stationary, timeReversal_apply]
  exact ⟨by simpa using hθ, hv⟩

/-- The time-reversed classical scalar solution is `C^{1,2}` on `(0, ∞) × Ω`. -/
theorem timeReversed_isScalarC12On {Ω : Set (Vec d)} (hΩ : IsOpen Ω)
    {B : CoefficientField d} {T : ℝ} {F : BoundedBorel (Vec d)} {V : TimeVelocity d → ℝ}
    (hV : ParabolicProbe.IsClassicalScalarTerminalSolution Ω stationary
      (zIndependentCoefficient B) T F V) :
    IsScalarC12On (fun p => V (timeReversal T p)) (Ioi (0 : ℝ) ×ˢ Ω) :=
  isScalarC12On_comp_scalarAffine
    (isScalarC12On_of_isOpen_contDiffOn_two (isOpen_scalarPastOpenCylinder_stationary hΩ T)
      (hV.2.2.1.of_le (by norm_num))) (timeReversal_mapsTo T)

/-- The time-reversed classical scalar solution solves the forward equation with the
reversed coefficient. -/
theorem timeReversed_equation {Ω : Set (Vec d)} (hΩ : IsOpen Ω)
    {B : CoefficientField d} {T : ℝ} {F : BoundedBorel (Vec d)} {V : TimeVelocity d → ℝ}
    (hV : ParabolicProbe.IsClassicalScalarTerminalSolution Ω stationary
      (zIndependentCoefficient B) T F V) :
    ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ω,
      scalarTimeDerivative (fun p => V (timeReversal T p)) p =
        matrixContraction (coefficientAt B (timeReversal T p))
          (scalarSpatialHessian (fun p => V (timeReversal T p)) p) := by
  intro p hp
  have hc12 := isScalarC12On_of_isOpen_contDiffOn_two
    (isOpen_scalarPastOpenCylinder_stationary hΩ T) (hV.2.2.1.of_le (by norm_num))
  have h1 := hc12.timeSlice_differentiableAt (timeReversal_mapsTo T hp)
  have h2 := hc12.spatialSlice_contDiffAt (timeReversal_mapsTo T hp)
  have hop := hV.2.2.2.1 _ (timeReversal_mapsTo T hp)
  have hgrad : vecDot ((0 : ℝ → Vec d → Vec d)
      (timeReversal T p).1 (timeReversal T p).2)
      (scalarSpatialGradient V (timeReversal T p)) = 0 := by
    simp [vecDot]
  rw [scalarParabolicOperator_apply, hgrad, add_zero] at hop
  rw [scalarTimeDerivative_comp_scalarAffine h1, scalarSpatialHessian_comp_scalarAffine h2,
    one_pow, one_smul]
  change -1 * scalarTimeDerivative V (timeReversal T p) = _
  have hop' : scalarTimeDerivative V (timeReversal T p) =
      -matrixContraction (coefficientAt B (timeReversal T p))
        (scalarSpatialHessian V (timeReversal T p)) := by
    have : zIndependentCoefficient B (timeReversal T p).1 (timeReversal T p).2 0 =
        coefficientAt B (timeReversal T p) := rfl
    rw [this] at hop
    linarith
  rw [hop']
  ring

/-- Smooth coefficients are jointly continuous. -/
theorem continuous_coefficientAt_of_smooth {B : CoefficientField d}
    (hB : IsSmoothFullKineticCoefficient (zIndependentCoefficient B)) :
    Continuous (coefficientAt B) := by
  refine continuous_matrix fun i j => ?_
  exact (hB i j).continuous.comp
    (continuous_fst.prodMk (continuous_snd.prodMk (continuous_const (y := (0 : Vec d)))))

/-! ### The measure comparison -/

section
variable (d : ℕ) (hd : 1 ≤ d) (lam Lam : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
include hd hlam hlamLam

/-- The measure comparison after arbitrary parabolic translation and scaling. -/
theorem scaled_minorant_comparison :
    ∃ h : ℝ, 0 < h ∧
      ∀ (B : CoefficientField d), IsSectionTwoCoefficient lam Lam B →
      ∀ (v0 : Vec d) (ρ T : ℝ), 0 < ρ →
      ∀ (K : MovingFiberKernel (euclideanBall v0 (4 * ρ)) stationary),
        HasParabolicMarginalBundle (euclideanBall v0 (4 * ρ)) stationary
          (isOpen_euclideanBall v0 (4 * ρ)).measurableSet
          (zIndependentCoefficient B) K →
      ∀ (qearly qlate : ParabolicEvolutionQuery (euclideanBall v0 (4 * ρ)) stationary),
        qearly.1 = (T - 4 * ρ ^ 2, T, qearly.1.2.2) →
        qlate.1 = (T - ρ ^ 2, T, v0) →
        qearly.1.2.2 ∈ euclideanBall v0 ρ →
        ENNReal.ofReal h • P K (isOpen_euclideanBall v0 (4 * ρ)).measurableSet qlate ≤
          P K (isOpen_euclideanBall v0 (4 * ρ)).measurableSet qearly := by
  obtain ⟨hf, hfpos, hfH⟩ := normalized_six_step_harnack d hd lam Lam hlam hlamLam
  refine ⟨hf ^ 6, pow_pos hfpos 6, ?_⟩
  intro B hB v0 ρ T hρ K hpar qearly qlate hqe hql hv
  have hΩo := isOpen_euclideanBall v0 (4 * ρ)
  rcases qearly with ⟨⟨σ, τ, y⟩, hστ, hy⟩
  rcases qlate with ⟨⟨σ', τ', y'⟩, hστ', hy'⟩
  dsimp only at hqe hql hv
  simp only [Prod.mk.injEq, and_true] at hqe hql
  obtain ⟨hσ, hτ⟩ := hqe
  obtain ⟨hσ', hτ', hy0⟩ := hql
  subst y'
  subst hσ hσ'
  have hT1 := hτ.symm
  have hT2 := hτ'.symm
  subst hT1 hT2
  have hfin : IsFiniteMeasure (ENNReal.ofReal (hf ^ 6) •
      P K hΩo.measurableSet ⟨(T - ρ ^ 2, T, v0), hστ', hy'⟩) := by
    refine ⟨?_⟩
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  refine measure_le_of_smooth_integral_le hΩo ?_ ?_
  · rw [Measure.smul_apply, P_compl_eq_zero_stationary, smul_zero]
  · intro φ hφ hφc hφsupp h01
    obtain ⟨V, hV, -, hVeval⟩ := exists_scalar_probe hΩo.measurableSet B K hpar
      φ hφ hφc hφsupp T
    let φ' : Vec d → ℝ := fun w => φ (parabolicAffine v0 ρ w)
    have hφ' : ContDiff ℝ (⊤ : ℕ∞) φ' := hφ.comp (contDiff_parabolicAffine v0 ρ)
    have hc' := hφc.comp_homeomorph (parabolicAffineHomeo v0 hρ)
    have hV0 : ParabolicProbe.IsClassicalScalarTerminalSolution
        (euclideanBall v0 (4 * ρ)) stationary (zIndependentCoefficient B)
        (T + ρ ^ 2 * 0) (smoothTestBorel φ hφ.continuous hφc) V := by
      simpa only [mul_zero, add_zero] using hV
    let B' := normalizedParabolicCoefficient B T ρ v0
    let W : TimeVelocity d → ℝ := fun p => V (minorantAffine T ρ v0 p)
    have hW := isClassicalScalarTerminalSolution_comp_minorantAffine hΩo B T v0 hρ
      (parabolicAffine_preimage_ball v0 hρ).symm 0
      (smoothTestBorel φ hφ.continuous hφc) (smoothTestBorel φ' hφ'.continuous hc')
      (fun _ => rfl) hV0
    have hB' := normalizedParabolicCoefficient_sectionTwo lam Lam B hB T v0 ρ hρ
    have hcontB := continuous_coefficientAt_of_smooth hB'.2.2.1
    let w := ρ⁻¹ • (y - v0)
    have hwpoint : parabolicAffine v0 ρ w = y := by
      simp [w, parabolicAffine, smul_smul, ne_of_gt hρ]
    have hw : w ∈ euclideanBall 0 1 := by
      change vecNormSq (w - 0) < 1 ^ 2
      simp only [sub_zero, one_pow]
      have heq : vecNormSq (y - v0) = ρ ^ 2 * vecNormSq w := by
        rw [← hwpoint]
        change euclideanSqDist (v0 + ρ • w) v0 = _
        rw [add_comm, euclideanSqDist_affine_center]
        simp only [euclideanSqDist, sub_zero]
      change vecNormSq (y - v0) < ρ ^ 2 at hv
      nlinarith [sq_pos_of_pos hρ]
    have hnonneg : IsNonnegativeOn (fun p => W (timeReversal 0 p))
        (Ioi (0 : ℝ) ×ˢ euclideanBall 0 4) := by
      intro p hp
      have hpball : parabolicAffine v0 ρ p.2 ∈ euclideanBall v0 (4 * ρ) := by
        rw [← parabolicAffine_preimage_ball v0 hρ] at hp
        exact hp.2
      have ht : T + ρ ^ 2 * (-p.1) ≤ T := by
        have hprod := mul_nonneg (sq_nonneg ρ) (hp.1.le)
        nlinarith only [hprod]
      have heval := hVeval _ ht (parabolicAffine v0 ρ p.2)
        (by simpa only [movingDomain_stationary] using hpball)
      have he : timeReversal 0 p = (-p.1, p.2) := by
        simpa only [zero_sub] using timeReversal_apply 0 p.1 p.2
      change 0 ≤ W (timeReversal 0 p)
      rw [he]
      change 0 ≤ V (T + ρ ^ 2 * (-p.1), parabolicAffine v0 ρ p.2)
      rw [heval]
      exact integral_nonneg fun x => (h01 x).1
    have key := hfH (fun θ v => B' (0 + -1 * θ) (0 + (1 : ℝ) • v))
      (fun p => W (timeReversal 0 p))
      (hcontB.continuousOn.comp (contDiff_scalarAffine 0 (-1) 0 1).continuous.continuousOn
        (fun p _ => mem_univ _))
      (fun p _ => hB'.2.2.2.1 _ _)
      (fun p _ => hB'.2.2.2.2.1 _ _) (fun p _ => hB'.2.2.2.2.2 _ _)
      (timeReversed_isScalarC12On (isOpen_euclideanBall 0 4) hW)
      hnonneg (timeReversed_equation (isOpen_euclideanBall 0 4) hW) w hw
    have e1 : minorantAffine T ρ v0 (timeReversal 0 (1, 0)) =
        (T - ρ ^ 2, v0) := by
      simp [minorantAffine, scalarAffine, timeReversal, sub_eq_add_neg]
    have e4 : minorantAffine T ρ v0 (timeReversal 0 (4, w)) =
        (T - 4 * ρ ^ 2, y) := by
      rw [timeReversal_apply]
      simp only [zero_sub]
      change (T + ρ ^ 2 * (-4), parabolicAffine v0 ρ w) = _
      rw [hwpoint]
      congr 1
      ring
    change hf ^ 6 * V (minorantAffine T ρ v0 (timeReversal 0 (1, 0))) ≤
      V (minorantAffine T ρ v0 (timeReversal 0 (4, w))) at key
    rw [e1, e4] at key
    have hlate := hVeval (T - ρ ^ 2) hστ' v0 hy'
    have hearly := hVeval (T - 4 * ρ ^ 2) hστ y hy
    rw [integral_smul_measure, ENNReal.toReal_ofReal (pow_pos hfpos 6).le, smul_eq_mul]
    change hf ^ 6 * ∫ x, φ x ∂(P K hΩo.measurableSet
        (scalarQuery (T - ρ ^ 2) T hστ' v0 hy')) ≤
      ∫ x, φ x ∂(P K hΩo.measurableSet (scalarQuery (T - 4 * ρ ^ 2) T hστ y hy))
    rw [← hlate, ← hearly]
    exact key

/-- The source common terminal minorant for the same supplied marginal kernel. -/
theorem common_terminal_minorant :
    ∃ h q0 : ℝ, 0 < h ∧ 0 < q0 ∧
      ∀ (m Lb : ℝ) (D : Set (Vec d)) (B : CoefficientField d)
        (b : Vec d → Vec d), SourceSetting lam Lam m Lb D B b →
      ∀ (v0 : Vec d) (ρ T : ℝ), v0 ∈ D → 0 < ρ →
        euclideanBall v0 (4 * ρ) ⊆ D →
      ∀ (S : TerminalOperatorFamily (euclideanBall v0 (4 * ρ)) stationary)
        (K : MovingFiberKernel (euclideanBall v0 (4 * ρ)) stationary),
        RealizesTerminalEvolution (euclideanBall v0 (4 * ρ)) stationary
          (isOpen_euclideanBall v0 (4 * ρ)).measurableSet
          (zIndependentCoefficient B) b S K →
        HasParabolicMarginalBundle (euclideanBall v0 (4 * ρ)) stationary
          (isOpen_euclideanBall v0 (4 * ρ)).measurableSet
          (zIndependentCoefficient B) K →
        IsDomainMonotoneEvolution (euclideanBall v0 (4 * ρ)) stationary
          (zIndependentCoefficient B) b K →
      ∀ (qearly qlate : ParabolicEvolutionQuery (euclideanBall v0 (4 * ρ)) stationary),
        qearly.1 = (T - 4 * ρ ^ 2, T, qearly.1.2.2) →
        qlate.1 = (T - ρ ^ 2, T, v0) →
        qearly.1.2.2 ∈ euclideanBall v0 ρ →
        ENNReal.ofReal h • P K (isOpen_euclideanBall v0 (4 * ρ)).measurableSet qlate ≤
          P K (isOpen_euclideanBall v0 (4 * ρ)).measurableSet qearly ∧
        ENNReal.ofReal q0 ≤
          P K (isOpen_euclideanBall v0 (4 * ρ)).measurableSet qlate
            (euclideanBall v0 (4 * ρ)) := by
  obtain ⟨h, hh, hcomp⟩ := scaled_minorant_comparison d hd lam Lam hlam hlamLam
  obtain ⟨C, q, _hC, _hq, hqpos, hmass⟩ := minorant_mass_floor d hd lam Lam hlam hlamLam
  refine ⟨h, q, hh, hqpos, ?_⟩
  intro m Lb D B b hset v0 ρ T hv0 hρ hsub S K hreal hpar hmono
    qearly qlate hqe hql hv
  have _ := And.intro hv0 (And.intro hsub (And.intro hreal hmono))
  exact ⟨hcomp B hset.1 v0 ρ T hρ K hpar qearly qlate hqe hql hv,
    hmass B hset.1 v0 ρ T (4 * ρ) hρ rfl K hpar qlate hql⟩

end

section
variable {D : Set (Vec d)}

private theorem marginal_query_eq
    {γ : ℝ → Vec d} (hD : MeasurableSet D) (B : CoefficientField d)
    (K : MovingFiberKernel D γ)
    (hpar : HasParabolicMarginalBundle D γ hD (zIndependentCoefficient B) K)
    (s T : ℝ) (hsT : s ≤ T) (p : EvolutionState D γ s) :
    P K hD (scalarQuery s T hsT p.1.1 p.2.1) =
      (K.master (evolutionQueryOfState D γ s T hsT p)).map Prod.fst := by
  obtain ⟨Q, hfirst, _⟩ := hpar (fun _ _ _ _ => rfl)
  change Measure.map Subtype.val
    (parabolicMarginalKernel K hD s T hsT ⟨p.1.1, p.2.1⟩) = _
  rw [hfirst s T hsT ⟨p.1.1, p.2.1⟩ p.1.2,
    K.map_fiberFirstMarginal_eq_firstMarginal hD s T hsT]
  rfl

private theorem integrated_minorant
    {γ : ℝ → Vec d} (K : MovingFiberKernel D γ) {s T : ℝ} (hsT : s ≤ T)
    (R : Measure (EvolutionState D γ s)) [IsFiniteMeasure R]
    (a h : ℝ) (ha : 0 < a) (hmass : R.real univ = a)
    (ν : Measure (Vec d))
    (hminor : ∀ᵐ p ∂R, ENNReal.ofReal h • ν ≤
      (K.master (evolutionQueryOfState D γ s T hsT p)).map Prod.fst) :
    ENNReal.ofReal (a * h) • ν ≤ (continuedMeasure K hsT R).map Prod.fst := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.smul_apply, smul_eq_mul,
    Measure.map_apply measurable_fst hA, continuedMeasure_apply K hsT R (measurable_fst hA)]
  have hmass' : R univ = ENNReal.ofReal a := by
    rw [← hmass]
    exact (ofReal_measureReal (measure_ne_top _ _)).symm
  calc
    ENNReal.ofReal (a * h) * ν A =
        ∫⁻ _p, ENNReal.ofReal h * ν A ∂R := by
      rw [lintegral_const, hmass', ENNReal.ofReal_mul ha.le]
      ring
    _ ≤ _ := lintegral_mono_ae (by
      filter_upwards [hminor] with p hp
      have he := hp A
      simpa only [Measure.smul_apply, smul_eq_mul,
        Measure.map_apply measurable_fst hA] using he)

end

/-- Integrating the source terminal minorant supplies two dominated portions
with exactly the same first marginal and the uniform source mass floor. -/
theorem continued_common_minorant_trimming (d : ℕ) (hd : 1 ≤ d)
    (lam Lam : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ h q0 : ℝ, 0 < h ∧ 0 < q0 ∧
      ∀ (m Lb : ℝ) (D : Set (Vec d)) (B : CoefficientField d)
        (b : Vec d → Vec d), SourceSetting lam Lam m Lb D B b →
      ∀ (v0 : Vec d) (ρ T : ℝ), v0 ∈ D → 0 < ρ →
        euclideanBall v0 (4 * ρ) ⊆ D →
      ∀ (S : TerminalOperatorFamily (euclideanBall v0 (4 * ρ)) stationary)
        (K : MovingFiberKernel (euclideanBall v0 (4 * ρ)) stationary),
        RealizesTerminalEvolution (euclideanBall v0 (4 * ρ)) stationary
          (isOpen_euclideanBall v0 (4 * ρ)).measurableSet
          (zIndependentCoefficient B) b S K →
        HasParabolicMarginalBundle (euclideanBall v0 (4 * ρ)) stationary
          (isOpen_euclideanBall v0 (4 * ρ)).measurableSet
          (zIndependentCoefficient B) K →
        IsDomainMonotoneEvolution (euclideanBall v0 (4 * ρ)) stationary
          (zIndependentCoefficient B) b K →
      ∀ (s a η : ℝ), s = T - 4 * ρ ^ 2 →
      ∀ (hsT : s ≤ T), 0 < a → 0 < η → η < ρ →
      ∀ (R1 R2 : Measure (EvolutionState (euclideanBall v0 (4 * ρ)) stationary s)),
        IsFiniteMeasure R1 → IsFiniteMeasure R2 →
        R1.real univ = a → R2.real univ = a →
        (∀ᵐ p ∂R1, p.1.1 ∈ euclideanBall v0 η) →
        (∀ᵐ p ∂R2, p.1.1 ∈ euclideanBall v0 η) →
      ∀ (E1 E2 M : Measure (EvolutionAmbientState d)), IsFiniteMeasure M →
        (∀ A, MeasurableSet A → E1 A =
          ∫⁻ p, K.master (movingQuery s T hsT p.1.1 p.1.2 p.2.1) A ∂R1) →
        (∀ A, MeasurableSet A → E2 A =
          ∫⁻ p, K.master (movingQuery s T hsT p.1.1 p.1.2 p.2.1) A ∂R2) →
        E1 + E2 ≤ M →
      ∀ (qlate : ParabolicEvolutionQuery (euclideanBall v0 (4 * ρ)) stationary),
        qlate.1 = (T - ρ ^ 2, T, v0) →
        let Θ := ENNReal.ofReal (a * h) •
          P K (isOpen_euclideanBall v0 (4 * ρ)).measurableSet qlate
        Θ ≤ E1.map Prod.fst ∧ Θ ≤ E2.map Prod.fst ∧ a * h * q0 ≤ Θ.real univ ∧
        ∃ F1 F2 : Measure (EvolutionAmbientState d),
          F1 ≤ E1 ∧ F2 ≤ E2 ∧ F1 + F2 ≤ M ∧
          F1.map Prod.fst = Θ ∧ F2.map Prod.fst = Θ := by
  obtain ⟨h, q0, hh, hq0, hminor⟩ := common_terminal_minorant d hd lam Lam hlam hlamLam
  refine ⟨h, q0, hh, hq0, ?_⟩
  intro m Lb D B b hsetting v0 ρ T hv0 hρ hsub S K hreal hpar hmono
    s a η hs hsT ha hη hηρ R1 R2 hf1 hf2 hmass1 hmass2 hsupport1 hsupport2
    E1 E2 M hfM hE1 hE2 hdom qlate hql
  let ν := P K (isOpen_euclideanBall v0 (4 * ρ)).measurableSet qlate
  let Θ := ENNReal.ofReal (a * h) • ν
  have hpoint (R : Measure (EvolutionState (euclideanBall v0 (4 * ρ)) stationary s))
      (hsupport : ∀ᵐ p ∂R, p.1.1 ∈ euclideanBall v0 η) :
      ∀ᵐ p ∂R, ENNReal.ofReal h • ν ≤
        (K.master (evolutionQueryOfState _ stationary s T hsT p)).map Prod.fst := by
    filter_upwards [hsupport] with p hp
    have hpρ : p.1.1 ∈ euclideanBall v0 ρ :=
      euclideanBall_mono hη.le hηρ.le hp
    have hh' := (hminor m Lb D B b hsetting v0 ρ T hv0 hρ hsub S K hreal hpar
      hmono (scalarQuery s T hsT p.1.1 p.2.1) qlate
      (by simp only [scalarQuery]; exact Prod.ext hs (Prod.ext rfl rfl)) hql hpρ).1
    rw [marginal_query_eq (isOpen_euclideanBall v0 (4 * ρ)).measurableSet
      B K hpar s T hsT p] at hh'
    exact hh'
  have heq1 : E1 = continuedMeasure K hsT R1 := eq_continuedMeasure_of_apply K hsT R1 hE1
  have heq2 := eq_continuedMeasure_of_apply K hsT R2 hE2
  have hmin1 : Θ ≤ E1.map Prod.fst := by
    rw [heq1]
    exact integrated_minorant K hsT R1 a h ha hmass1 ν (hpoint R1 hsupport1)
  have hmin2 : Θ ≤ E2.map Prod.fst := by
    rw [heq2]
    exact integrated_minorant K hsT R2 a h ha hmass2 ν (hpoint R2 hsupport2)
  have hfE1 : IsFiniteMeasure E1 := heq1.symm ▸ inferInstance
  have hfE2 : IsFiniteMeasure E2 := heq2.symm ▸ inferInstance
  have hνmass : q0 ≤ ν.real univ := by
    let p : EvolutionPosition (euclideanBall v0 (4 * ρ)) stationary s :=
      ⟨v0, by
        rw [movingDomain_stationary]
        simpa only [euclideanBall, euclideanSqDist, mem_ofPred_eq, sub_self,
          vecNormSq, vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
          using sq_pos_of_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hρ)⟩
    have hpρ : v0 ∈ euclideanBall v0 ρ := by
      simpa only [euclideanBall, euclideanSqDist, mem_ofPred_eq, sub_self,
        vecNormSq, vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
        using sq_pos_of_pos hρ
    have he := (hminor m Lb D B b hsetting v0 ρ T hv0 hρ hsub S K hreal hpar
      hmono (scalarQuery s T hsT v0 p.2) qlate
      (by simp only [scalarQuery]; exact Prod.ext hs (Prod.ext rfl rfl)) hql hpρ).2
    have hfν : IsFiniteMeasure ν := inferInstance
    have h' := ENNReal.toReal_mono (measure_ne_top ν univ)
      (he.trans (measure_mono (subset_univ _)))
    simpa only [ENNReal.toReal_ofReal hq0.le, measureReal_def] using h'
  have hfloor : a * h * q0 ≤ Θ.real univ := by
    rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (mul_pos ha hh).le]
    exact mul_le_mul_of_nonneg_left hνmass (mul_pos ha hh).le
  obtain ⟨g1, hg1, hgle1, hΘ1, hmap1, hF1⟩ := exists_trimming_of_le_map_fst E1 Θ hmin1
  obtain ⟨g2, hg2, hgle2, hΘ2, hmap2, hF2⟩ := exists_trimming_of_le_map_fst E2 Θ hmin2
  exact ⟨hmin1, hmin2, hfloor, E1.withDensity (g1 ∘ Prod.fst),
    E2.withDensity (g2 ∘ Prod.fst), hF1, hF2, (add_le_add hF1 hF2).trans hdom,
    hmap1, hmap2⟩

end HypoellipticAleksandrov.KineticAleksandrov.Decay
