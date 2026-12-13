module

public import HypoellipticAleksandrov.LinearAlgebra.LoewnerEntryBound
public import HypoellipticAleksandrov.Measure.SourceDensityNearOneMeasure
public import HypoellipticAleksandrov.Parabolic.SourceDensityPositivePropagation
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The parabolic resolvent barrier

This module implements the hyperbolic-cosine barrier in Krylov--Safonov,
Lemma 3.1, specialized to the second-order operator without lower-order terms.
It proves the time derivative, velocity Hessian, matrix contraction, and exact
forward-operator formula before establishing the coefficient-uniform strict
sign under pointwise two-sided Loewner ellipticity.

The coefficient field is used only at the evaluation point. In particular,
the result requires no coefficient regularity or off-point ellipticity.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

open Matrix
open scoped BigOperators MatrixOrder

section
variable {d : ℕ}

/-- The scalar phase of the Krylov--Safonov resolvent barrier. -/
def resolventPhase (a rho : ℝ) (z : TimeVelocity d) : ℝ :=
  a * Real.sqrt rho * (PDE.vecNormSq z.2 - z.1)

/-- The hyperbolic-cosine resolvent barrier. -/
def resolventBarrier (a rho : ℝ) : TimeVelocity d → ℝ :=
  fun z => Real.cosh (resolventPhase a rho z)

private theorem fderiv_vecDot_snd_apply q
    z w :
    fderiv ℝ (fun y : TimeVelocity d => PDE.vecDot y.2 q) z w =
      PDE.vecDot w.2 q := by
  classical
  unfold PDE.vecDot
  rw [fderiv_fun_sum fun i _ => by fun_prop]
  simp [ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [fderiv_mul_const (by fun_prop) (q i)]
  simp
  rw [fderiv_velocityCoordinate_apply]
  ring

private theorem fderiv_vecNormSq_snd_apply
    z w :
    fderiv ℝ (fun y : TimeVelocity d => PDE.vecNormSq y.2) z w =
      2 * PDE.vecDot z.2 w.2 := by
  classical
  unfold PDE.vecNormSq PDE.vecDot
  rw [fderiv_fun_sum fun i _ => by fun_prop]
  simp [ContinuousLinearMap.sum_apply]
  conv_rhs => rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [fderiv_fun_mul (by fun_prop) (by fun_prop)]
  simp
  rw [fderiv_velocityCoordinate_apply]
  ring

section
variable (a rho : ℝ)

private theorem contDiff_resolventPhase :
    ContDiff ℝ 2 (resolventPhase (d := d) a rho) := by
  unfold resolventPhase PDE.vecNormSq PDE.vecDot
  fun_prop

/-- The resolvent barrier is globally twice continuously differentiable. -/
theorem contDiff_resolventBarrier :
    ContDiff ℝ 2 (resolventBarrier (d := d) a rho) := (contDiff_resolventPhase a rho).cosh

private theorem fderiv_resolventPhase_apply
    (z w : TimeVelocity d) :
    fderiv ℝ (resolventPhase a rho) z w =
      a * Real.sqrt rho * (2 * PDE.vecDot z.2 w.2 - w.1) := by
  unfold resolventPhase
  rw [fderiv_const_mul (by
    unfold PDE.vecNormSq PDE.vecDot
    fun_prop) (a * Real.sqrt rho)]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [fderiv_fun_sub (by
    unfold PDE.vecNormSq PDE.vecDot
    fun_prop) (by fun_prop)]
  simp only [ContinuousLinearMap.sub_apply]
  rw [fderiv_vecNormSq_snd_apply, fderiv_timeCoordinate_apply]

private theorem fderiv_resolventBarrier_apply
    (z w : TimeVelocity d) :
    fderiv ℝ (resolventBarrier a rho) z w =
      Real.sinh (resolventPhase a rho z) *
        (a * Real.sqrt rho * (2 * PDE.vecDot z.2 w.2 - w.1)) := by
  unfold resolventBarrier
  rw [fderiv_cosh
    ((contDiff_resolventPhase a rho).differentiable (by norm_num) z)]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [fderiv_resolventPhase_apply]

/-- The resolvent barrier has the exact negative time derivative. -/
theorem timeDerivative_resolventBarrier
    (z : TimeVelocity d) :
    timeDerivative (resolventBarrier a rho) z =
      -(a * Real.sqrt rho) * Real.sinh (resolventPhase a rho z) := by
  unfold timeDerivative
  rw [fderiv_resolventBarrier_apply]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, PDE.vecDot]
  ring

private theorem fderiv_fderiv_resolventBarrier_apply (z w₁ w₂ : TimeVelocity d) :
    fderiv ℝ (fderiv ℝ (resolventBarrier a rho)) z w₁ w₂ =
      Real.cosh (resolventPhase a rho z) *
          (a * Real.sqrt rho *
            (2 * PDE.vecDot z.2 w₁.2 - w₁.1)) *
          (a * Real.sqrt rho *
            (2 * PDE.vecDot z.2 w₂.2 - w₂.1)) +
        Real.sinh (resolventPhase a rho z) *
          (2 * (a * Real.sqrt rho) * PDE.vecDot w₁.2 w₂.2) := by
  let p : TimeVelocity d → ℝ := resolventPhase a rho
  let phi : TimeVelocity d → ℝ := resolventBarrier a rho
  have hEvalAt := congrArg
    (fun L : TimeVelocity d →L[ℝ] ℝ => L w₁) (by
      simpa only [ContinuousLinearMap.comp_zero, zero_add] using
        (((((contDiff_resolventBarrier a rho).fderiv_right (m := 1) (by norm_num)).differentiable_one) z).hasFDerivAt.clm_apply
          (hasFDerivAt_const w₂ z)).fderiv)
  simp only [ContinuousLinearMap.flip_apply] at hEvalAt
  have hfun := by
    funext y
    exact fderiv_resolventBarrier_apply a rho y w₂
  have hphaseDiff :=
    (contDiff_resolventPhase a rho).differentiable (by norm_num) z
  have hleft : DifferentiableAt ℝ (fun y => Real.sinh (p y)) z :=
    hphaseDiff.sinh
  have hright : DifferentiableAt ℝ
      (fun y : TimeVelocity d =>
        a * Real.sqrt rho *
          (2 * PDE.vecDot y.2 w₂.2 - w₂.1)) z := by
    unfold PDE.vecDot
    fun_prop
  calc
    fderiv ℝ (fderiv ℝ (resolventBarrier a rho)) z w₁ w₂ =
        fderiv ℝ (fderiv ℝ phi · w₂) z w₁ := hEvalAt.symm
    _ = fderiv ℝ
        (fun y =>
          Real.sinh (p y) *
            (a * Real.sqrt rho *
              (2 * PDE.vecDot y.2 w₂.2 - w₂.1))) z w₁ := by
      rw [hfun]
    _ = Real.cosh (resolventPhase a rho z) *
          (a * Real.sqrt rho *
            (2 * PDE.vecDot z.2 w₁.2 - w₁.1)) *
          (a * Real.sqrt rho *
            (2 * PDE.vecDot z.2 w₂.2 - w₂.1)) +
        Real.sinh (resolventPhase a rho z) *
          (2 * (a * Real.sqrt rho) * PDE.vecDot w₁.2 w₂.2) := by
      rw [fderiv_fun_mul hleft hright]
      simp only [ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul]
      rw [(show fderiv ℝ (fun y => a * Real.sqrt rho * (2 * PDE.vecDot y.2 w₂.2 - w₂.1)) z w₁ = 2 * (a * Real.sqrt rho) * PDE.vecDot w₁.2 w₂.2 from by
          have hdot : DifferentiableAt ℝ
              (fun y : TimeVelocity d => PDE.vecDot y.2 w₂.2) z := by
            unfold PDE.vecDot
            fun_prop
          rw [fderiv_const_mul ((hdot.const_mul 2).sub_const w₂.1)
            (a * Real.sqrt rho)]
          simp
          rw [fderiv_fun_sub (hdot.const_mul 2) (differentiableAt_const w₂.1)]
          simp
          rw [fderiv_const_mul hdot 2]
          simp
          rw [fderiv_vecDot_snd_apply]
          ring)]
      rw [fderiv_sinh hphaseDiff]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      rw [fderiv_resolventPhase_apply]
      simp only [p]
      ring

/-- The exact velocity Hessian of the resolvent barrier. -/
theorem velocityHessian_resolventBarrier
    z :
    velocityHessian (resolventBarrier a rho) z =
      (2 * (a * Real.sqrt rho) *
          Real.sinh (resolventPhase a rho z)) • (1 : PDE.Mat d) +
        (4 * (a * Real.sqrt rho) ^ 2 *
          Real.cosh (resolventPhase a rho z)) •
            Matrix.vecMulVec z.2 z.2 := by
  classical
  ext i j
  unfold velocityHessian
  rw [fderiv_fderiv_resolventBarrier_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst j
    simp [PDE.vecDot, Pi.single_apply]
    ring
  · simp [PDE.vecDot, Pi.single_apply, hij, Ne.symm hij]
    ring

end

/-- Contraction with `v vᵀ` is the quadratic form of the left matrix. -/
theorem matrixContraction_vecMulVec_eq_vecDot_mulVec
    A (v : PDE.Vec d) :
    matrixContraction A (Matrix.vecMulVec v v) =
      PDE.vecDot v (A *ᵥ v) := by
  classical
  unfold matrixContraction PDE.vecDot Matrix.mulVec dotProduct
  simp [Matrix.vecMulVec_apply]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _hj
  ring

/-- The exact contraction of a coefficient matrix with the barrier Hessian. -/
theorem matrixContraction_velocityHessian_resolventBarrier
    A a rho (z : TimeVelocity d) :
    matrixContraction A (velocityHessian (resolventBarrier a rho) z) =
      2 * (a * Real.sqrt rho) *
          Real.sinh (resolventPhase a rho z) * A.trace +
        4 * (a * Real.sqrt rho) ^ 2 *
          Real.cosh (resolventPhase a rho z) *
            PDE.vecDot z.2 (A *ᵥ z.2) := by
  rw [velocityHessian_resolventBarrier,
    matrixContraction_add_right, matrixContraction_smul_right,
    matrixContraction_smul_right, movingLens_matrixContraction_one_eq_trace,
    matrixContraction_vecMulVec_eq_vecDot_mulVec]

end

private theorem resolvent_scalar_expression_pos
    {a rho C X tr q s}
    (ha : 0 < a) (hC : 0 < C) (hrho : 1 < rho)
    (htr : 0 ≤ tr) (htrC : 1 + 2 * tr ≤ C) (hqX : q ≤ X)
    (hcoef : 0 < 1 - a * C - 4 * a ^ 2 * X) :
    0 < rho * Real.cosh s -
        (a * Real.sqrt rho) * Real.sinh s * (1 + 2 * tr) -
      4 * (a * Real.sqrt rho) ^ 2 * Real.cosh s * q := by
  have hrhoPos := lt_trans zero_lt_one hrho
  have hphi := Real.cosh_pos s
  have hT : 0 < 1 + 2 * tr := by nlinarith
  have hsinhTrace :
      Real.sinh s * (1 + 2 * tr) < Real.cosh s * C := by
    calc
      Real.sinh s * (1 + 2 * tr) <
          Real.cosh s * (1 + 2 * tr) :=
        mul_lt_mul_of_pos_right (Real.sinh_lt_cosh s) hT
      _ ≤ Real.cosh s * C :=
        mul_le_mul_of_nonneg_left htrC hphi.le
  have hsinhTerm :
      a * Real.sqrt rho * Real.sinh s * (1 + 2 * tr) <
        a * Real.sqrt rho * Real.cosh s * C := by
    simpa [mul_assoc] using
      mul_lt_mul_of_pos_left hsinhTrace (mul_pos ha (Real.sqrt_pos.2 hrhoPos))
  have hquadTerm :
      4 * (a * Real.sqrt rho) ^ 2 * Real.cosh s * q ≤
        4 * (a * Real.sqrt rho) ^ 2 * Real.cosh s * X :=
    mul_le_mul_of_nonneg_left hqX (by
      positivity)
  have hsqrtLt : Real.sqrt rho < rho := by
    rw [Real.sqrt_lt' hrhoPos]
    nlinarith
  have hkTerm :
      a * Real.sqrt rho * Real.cosh s * C ≤
        a * rho * Real.cosh s * C := by gcongr
  have hkSq : (a * Real.sqrt rho) ^ 2 = a ^ 2 * rho := by
    rw [mul_pow, Real.sq_sqrt hrhoPos.le]
  have hlower :
      rho * Real.cosh s -
          a * Real.sqrt rho * Real.cosh s * C -
        4 * (a * Real.sqrt rho) ^ 2 * Real.cosh s * X <
      rho * Real.cosh s -
          a * Real.sqrt rho * Real.sinh s * (1 + 2 * tr) -
        4 * (a * Real.sqrt rho) ^ 2 * Real.cosh s * q := by
    nlinarith
  have hlower' :
      rho * Real.cosh s - a * rho * Real.cosh s * C -
          4 * a ^ 2 * rho * Real.cosh s * X ≤
        rho * Real.cosh s -
            a * Real.sqrt rho * Real.cosh s * C -
          4 * (a * Real.sqrt rho) ^ 2 * Real.cosh s * X := by
    rw [hkSq]
    nlinarith
  have hpositive :=
    mul_pos (mul_pos hrhoPos hphi) hcoef
  calc
    0 < rho * Real.cosh s * (1 - a * C - 4 * a ^ 2 * X) := hpositive
    _ = rho * Real.cosh s - a * rho * Real.cosh s * C -
        4 * a ^ 2 * rho * Real.cosh s * X := by ring
    _ ≤ rho * Real.cosh s -
          a * Real.sqrt rho * Real.cosh s * C -
        4 * (a * Real.sqrt rho) ^ 2 * Real.cosh s * X := hlower'
    _ < rho * Real.cosh s -
          a * Real.sqrt rho * Real.sinh s * (1 + 2 * tr) -
        4 * (a * Real.sqrt rho) ^ 2 * Real.cosh s * q := hlower

/-- There is a positive resolvent-barrier parameter, chosen only from the
dimension and ellipticity constants, for which the project-sign resolvent
expression is strictly positive at every point in the unit velocity cube
obeying the two pointwise Loewner bounds. -/
theorem exists_resolventBarrier_strict_sign_of_mem_velocityCube {d} (lam Lam : ℝ)
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ a > 0, ∀ rho > 1, ∀ A, ∀ z,
      z.2 ∈ velocityCube 0 1 →
      lam • 1 ≤ coefficientAt A z →
      coefficientAt A z ≤ Lam • (1 : PDE.Mat d) →
      0 < parabolicOperator A (resolventBarrier a rho) z +
        rho * resolventBarrier a rho z := by
  let D : ℝ := d
  let C := 1 + 2 * D * Lam
  let a := 1 / (8 * C)
  have hD : 0 ≤ D := by positivity
  have hLam := lt_of_lt_of_le hlam hlamLam
  have hwitness :
    let C := 1 + 2 * D * Lam
    let a := 1 / (8 * C)
    0 < a ∧ 0 < 1 - a * C - 4 * a ^ 2 * (D * Lam) := by
    let C := 1 + 2 * D * Lam
    let a := 1 / (8 * C)
    have hX := mul_nonneg hD hLam.le
    have hCne : C ≠ 0 := ne_of_gt (by nlinarith)
    have haC : a * C = 1 / 8 := by
      dsimp [a]
      field_simp [hCne]
    constructor
    · positivity
    · nlinarith
  change 0 < a ∧ _ at hwitness
  obtain ⟨ha, hcoef⟩ := hwitness
  refine ⟨a, ha, ?_⟩
  intro rho hrho A z hzVelocity hlower hupper
  let M := coefficientAt A z
  have htraceUpper := trace_le_natCast_mul_of_loewner_upper hupper
  have hnorm : PDE.vecNormSq z.2 ≤ d := by
    rw [PDE.vecNormSq_eq_sum_sq]
    calc
      ∑ i, z.2 i ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _hi
        have habs := by
          simpa using hzVelocity i
        simpa using (sq_le_sq₀ (abs_nonneg (z.2 i)) zero_le_one).mpr habs.le
      _ = d := by simp
  have hC : 0 < C := by positivity
  have htraceC : 1 + 2 * M.trace ≤ C := by nlinarith
  rw [show parabolicOperator A (resolventBarrier a rho) z + rho * resolventBarrier a rho z = rho * Real.cosh (resolventPhase a rho z) - a * Real.sqrt rho * Real.sinh (resolventPhase a rho z) * (1 + 2 * (coefficientAt A z).trace) - 4 * (a * Real.sqrt rho) ^ 2 * Real.cosh (resolventPhase a rho z) * PDE.vecDot z.2 (coefficientAt A z *ᵥ z.2) from by
      rw [parabolicOperator_apply, timeDerivative_resolventBarrier,
        matrixContraction_velocityHessian_resolventBarrier]
      simp only [resolventBarrier]
      ring]
  refine resolvent_scalar_expression_pos ha hC hrho (HypoellipticAleksandrov.posDef_of_loewner_lower hlam hlower).posSemidef.trace_nonneg
    htraceC ?_ hcoef
  calc
    PDE.vecDot z.2 (M *ᵥ z.2) ≤ Lam * PDE.vecNormSq z.2 :=
      HypoellipticAleksandrov.vecDot_mulVec_upper_of_loewner hupper z.2
    _ ≤ Lam * D := mul_le_mul_of_nonneg_left hnorm hLam.le
    _ = D * Lam := mul_comm _ _

open Set
open scoped Topology

/-!
# Translated resolvent barriers for the near-one argument

The barrier in this module is the resolvent barrier based at the terminal
point `(1, v0)`, normalized to have value the reciprocal cosh factor there.
All operator identities are pointwise in the coefficient field.
-/

section
variable {d : ℕ}

/-- The resolvent barrier translated to the terminal point `(1, v0)`. -/
def translatedResolventBarrier (a rho : ℝ) (v0 : PDE.Vec d)
    (z : TimeVelocity d) : ℝ :=
  resolventBarrier a rho (z.1 - 1, z.2 - v0)

/-- The translated resolvent barrier normalized by its forward-boundary cosh
factor. -/
def normalizedTranslatedResolventBarrier (a rho : ℝ) (v0 : PDE.Vec d)
    (z : TimeVelocity d) : ℝ :=
  translatedResolventBarrier a rho v0 z / Real.cosh (a * Real.sqrt rho / 4)

/-- Translation from the terminal centre to the resolvent barrier coordinates. -/
def terminalTranslation (v0 : PDE.Vec d) :
    TimeVelocity d → TimeVelocity d :=
  fun z => z - (1, v0)

private theorem translatedResolventBarrier_eq_comp a rho
    (v0 : PDE.Vec d) :
    translatedResolventBarrier a rho v0 =
      resolventBarrier a rho ∘ terminalTranslation v0 := rfl

private theorem contDiff_terminalTranslation (v0 : PDE.Vec d) :
    ContDiff ℝ 2 (terminalTranslation v0) := contDiff_id.sub contDiff_const

section
variable (a rho : ℝ) (v0 : PDE.Vec d)

/-- The translated resolvent barrier is globally twice continuously
differentiable. -/
theorem contDiff_translatedResolventBarrier :
    ContDiff ℝ 2 (translatedResolventBarrier a rho v0) := (contDiff_resolventBarrier a rho).comp (contDiff_terminalTranslation v0)

private theorem fderiv_translatedResolventBarrier (z : TimeVelocity d) :
    fderiv ℝ (translatedResolventBarrier a rho v0) z =
      fderiv ℝ (resolventBarrier a rho) (terminalTranslation v0 z) := by
  rw [translatedResolventBarrier_eq_comp]
  exact (((contDiff_resolventBarrier a rho).differentiable (by norm_num)
    (terminalTranslation v0 z)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).sub_const (1, v0))).fderiv

private theorem fderiv_fderiv_translatedResolventBarrier (z w1 w2 : TimeVelocity d) :
    fderiv ℝ (fderiv ℝ (translatedResolventBarrier a rho v0)) z w1 w2 =
      fderiv ℝ (fderiv ℝ (resolventBarrier a rho))
        (terminalTranslation v0 z) w1 w2 := by
  have hfirst := by
    funext x
    exact fderiv_translatedResolventBarrier a rho v0 x
  rw [hfirst]
  have hcomp := (((contDiff_resolventBarrier a rho).fderiv_right (m := 1)
    (by norm_num)).differentiable_one (terminalTranslation v0 z)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).sub_const (1, v0))
  exact congrArg (· w1 w2) hcomp.fderiv

section
variable (z : TimeVelocity d)

private theorem timeDerivative_translatedResolventBarrier :
    timeDerivative (translatedResolventBarrier a rho v0) z =
      timeDerivative (resolventBarrier a rho) (terminalTranslation v0 z) := by
  unfold timeDerivative
  rw [fderiv_translatedResolventBarrier]

private theorem velocityHessian_translatedResolventBarrier :
    velocityHessian (translatedResolventBarrier a rho v0) z =
      velocityHessian (resolventBarrier a rho) (terminalTranslation v0 z) := by
  ext i j
  exact fderiv_fderiv_translatedResolventBarrier a rho v0 z
    (0, Pi.single i 1) (0, Pi.single j 1)

end

end

private theorem timeDerivative_div_const {u}
    (hu : ContDiff ℝ 1 u) c (z : TimeVelocity d) :
    timeDerivative (fun x => u x / c) z = timeDerivative u z / c := by
  unfold timeDerivative
  rw [show (u · / c) = fun x => c⁻¹ * u x by
    funext x; ring]
  rw [fderiv_const_mul (hu.differentiable (by norm_num) z)]
  simp
  ring

private theorem velocityHessian_div_const {u}
    (hu : ContDiff ℝ 2 u) c (z : TimeVelocity d) :
    velocityHessian (fun x => u x / c) z = c⁻¹ • velocityHessian u z := by
  have hfirst := by
    funext x
    exact fderiv_const_mul (hu.differentiable (by norm_num) x) c⁻¹
  ext i j
  rw [Matrix.smul_apply]
  unfold velocityHessian
  rw [show (u · / c) = fun x => c⁻¹ * u x by
    funext x; ring, hfirst]
  have hscaled :
      fderiv ℝ (fun x => c⁻¹ • fderiv ℝ u x) z = c⁻¹ • fderiv ℝ (fderiv ℝ u) z :=
    (((hu.fderiv_right (m := 1) (by norm_num)).differentiable_one z).hasFDerivAt.const_smul c⁻¹).fderiv
  rw [hscaled]
  simp only [_root_.smul_apply, smul_eq_mul]

/-- Exact normalization of the translated resolvent operator. -/
theorem parabolicOperator_add_resolvent_normalizedTranslatedResolventBarrier A a rho v0
    (z : TimeVelocity d) :
    parabolicOperator A (normalizedTranslatedResolventBarrier a rho v0) z +
        rho * normalizedTranslatedResolventBarrier a rho v0 z =
      (Real.cosh (a * Real.sqrt rho / 4))⁻¹ *
        (parabolicOperator (fun _ _ => coefficientAt A z) (resolventBarrier a rho)
          (terminalTranslation v0 z) +
          rho * resolventBarrier a rho (terminalTranslation v0 z)) := by
  let c := Real.cosh (a * Real.sqrt rho / 4)
  have hcont := contDiff_translatedResolventBarrier a rho v0
  change parabolicOperator A (translatedResolventBarrier a rho v0 · / c) z +
      rho * (translatedResolventBarrier a rho v0 z / c) = _
  rw [parabolicOperator_apply, timeDerivative_div_const
    (hcont.of_le (by norm_num)), velocityHessian_div_const hcont]
  calc
    _ = c⁻¹ * (parabolicOperator A (translatedResolventBarrier a rho v0) z +
        rho * translatedResolventBarrier a rho v0 z) := by
      rw [matrixContraction_smul_right, parabolicOperator_apply]
      ring
    _ = c⁻¹ *
        (parabolicOperator (fun _ _ => coefficientAt A z) (resolventBarrier a rho)
          (terminalTranslation v0 z) +
          rho * resolventBarrier a rho (terminalTranslation v0 z)) := by
      rw [show parabolicOperator A (translatedResolventBarrier a rho v0) z = parabolicOperator (fun _ _ => coefficientAt A z) (resolventBarrier a rho) (terminalTranslation v0 z) from by
          rw [parabolicOperator_apply, parabolicOperator_apply,
            timeDerivative_translatedResolventBarrier,
            velocityHessian_translatedResolventBarrier]
          rfl,
        translatedResolventBarrier_eq_comp]
      rfl
    _ = _ := rfl

/-- The translated normalized barrier has the exact reciprocal-cosh value at
its terminal centre. -/
theorem normalizedTranslatedResolventBarrier_target
    a rho (v0 : PDE.Vec d) :
    normalizedTranslatedResolventBarrier a rho v0 (1, v0) =
      (Real.cosh (a * Real.sqrt rho / 4))⁻¹ := by
  simp [normalizedTranslatedResolventBarrier, translatedResolventBarrier,
    resolventBarrier, resolventPhase, PDE.vecNormSq, PDE.vecDot]

/-- A parameter chosen before the coefficient, point, and centre gives a
strictly positive normalized translated resolvent expression. -/
theorem exists_normalizedTranslatedResolventBarrier_strict_sign
    (lam Lam : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ a > 0, ∀ rho > 1, ∀ A, ∀ z v0,
      z.2 - v0 ∈ velocityCube 0 1 →
      lam • 1 ≤ coefficientAt A z →
      coefficientAt A z ≤ Lam • (1 : PDE.Mat d) →
      0 < parabolicOperator A (normalizedTranslatedResolventBarrier a rho v0) z +
        rho * normalizedTranslatedResolventBarrier a rho v0 z := by
  obtain ⟨a, ha, hsign⟩ :=
    exists_resolventBarrier_strict_sign_of_mem_velocityCube lam Lam hlam hlamLam
  refine ⟨a, ha, ?_⟩
  intro rho hrho A z v0 hz hlower hupper
  rw [parabolicOperator_add_resolvent_normalizedTranslatedResolventBarrier]
  apply mul_pos (inv_pos.mpr (Real.cosh_pos _))
  exact hsign rho hrho (fun _ _ => coefficientAt A z) (terminalTranslation v0 z) hz hlower hupper

private theorem one_le_normalizedTranslatedResolventBarrier_localABPAffine {a rho} {v0} (w : TimeVelocity d)
    (ha : 0 < a) (hrho : 1 < rho)
    (hbracketFinal : 1 ≤ PDE.vecNormSq w.2 + 1 - w.1) :
    1 ≤ normalizedTranslatedResolventBarrier a rho v0 (localABPAffine v0 w) := by
  have hfactor : 0 ≤ a * Real.sqrt rho / 4 := by positivity
  have hcosh : Real.cosh (a * Real.sqrt rho / 4) ≤
      Real.cosh (a * Real.sqrt rho / 4 *
        (PDE.vecNormSq w.2 + 1 - w.1)) := by
    rw [Real.cosh_le_cosh]
    simpa [abs_of_nonneg hfactor,
      abs_of_nonneg
      (mul_nonneg hfactor (zero_le_one.trans hbracketFinal))] using calc
      a * Real.sqrt rho / 4 = a * Real.sqrt rho / 4 * 1 := by ring
      _ ≤ a * Real.sqrt rho / 4 * (PDE.vecNormSq w.2 + 1 - w.1) :=
        mul_le_mul_of_nonneg_left hbracketFinal hfactor
  change 1 ≤ Real.cosh (resolventPhase a rho
      (terminalTranslation v0 (localABPAffine v0 w))) /
      Real.cosh (a * Real.sqrt rho / 4)
  rw [show resolventPhase a rho (terminalTranslation v0 (localABPAffine v0 w)) = a * Real.sqrt rho / 4 * (PDE.vecNormSq w.2 + 1 - w.1) from by
      unfold resolventPhase terminalTranslation localABPAffine parabolicAffine
      simp [PDE.vecNormSq_smul]
      ring]
  exact (le_div_iff₀ (Real.cosh_pos _)).mpr (by simpa using hcosh)

/-- The normalized translated barrier is at least one on the actual initial
or lateral boundary of the local round ABP cylinder. -/
theorem one_le_normalizedTranslatedResolventBarrier_on_localABPForwardBoundary {a rho} {v0}
    (ha : 0 < a) (hrho : 1 < rho) {z : TimeVelocity d}
    (hz : z ∈ localABPForwardBoundary v0) :
    1 ≤ normalizedTranslatedResolventBarrier a rho v0 z := by
  rcases hz with ⟨w, hw, rfl⟩
  rcases mem_forwardParabolicBoundary_iff.mp hw with hinitial | hlateral
  · rcases hinitial with ⟨ht, _⟩
    apply one_le_normalizedTranslatedResolventBarrier_localABPAffine w ha hrho
    linarith [PDE.vecNormSq_nonneg w.2]
  · rcases hlateral with ⟨_, ht1, hSphere⟩
    apply one_le_normalizedTranslatedResolventBarrier_localABPAffine w ha hrho
    have hnorm : PDE.vecNormSq w.2 = 1 := by
      change _ = 1 ^ 2 at hSphere
      simpa [PDE.euclideanSqDist] using hSphere
    linarith

end

open Filter MeasureTheory

/-!
# Source-aware near-one density-to-point estimate

This module proves the normalized near-one density-to-point implication with
a supplied nonnegative source.  Its density threshold and source coefficient
are selected uniformly before the local coefficient, solution, domain, source,
and terminal velocity.
-/

private theorem nonneg_on_localABPForwardBoundary
    {d} U u
    (hU : IsOpen U)
    (hclosed : parabolicClosedBox 1 1 0 (0 : PDE.Vec d) ⊆ U)
    (hu : ContDiffOn Real 2 u U)
    (hnonneg : IsNonnegativeOn u (parabolicBox 1 1 0 0))
    v0 (hv0 : v0 ∈ velocityClosedCube 0 (1 / 2)) :
    ∀ z ∈ localABPForwardBoundary v0, 0 ≤ u z := by
  intro z hz
  have hmaps : MapsTo u (localABPInterior v0) (Ici 0) := by
    intro y hy
    exact hnonneg y (localABPInterior_subset_parabolicBox_one hv0 hy)
  simpa using
    (((contDiffAt_of_contDiffOn_of_isOpen hU hu (hclosed (localABPClosure_subset_parabolicClosedBox_one hv0
      (localABPForwardBoundary_subset_closure v0 hz)))).continuousAt).continuousWithinAt.mem_closure (localABPForwardBoundary_subset_closure_interior v0 hz) hmaps)

/-- For every target value strictly between zero and one, a sufficiently
near-one superlevel density gives the source-aware terminal lower bound. -/
theorem exists_sourceDensityToPoint_near_one
    d (hd : 0 < d) lam (hlam : 0 < lam)
    Lam (hlamLam : lam ≤ Lam) g
    (hg0 : 0 < g) (hg1 : g < 1) :
    ∃ beta, 0 < beta ∧ beta < 1 ∧
      ∃ C, 0 < C ∧
        SourceDensityToPoint d lam Lam beta g C := by
  obtain ⟨CABP, hCABP, hABP⟩ :=
    exists_local_abp_inner_cylinder_of_lower_ellipticity_on_closure
      d hd lam hlam
  obtain ⟨a, ha, hbarrier⟩ :=
    exists_normalizedTranslatedResolventBarrier_strict_sign
      lam Lam hlam hlamLam
  let Csource :=
    CABP * (1 / 2 : Real) ^ ((d : Real) / ((d : Real) + 1))
  have hCsource : 0 < Csource := by positivity
  let eps := (1 - g) / 4
  have heps : 0 < eps := div_pos (sub_pos.mpr hg1) ((hg0.trans hg1).trans (by norm_num))
  let x := Real.arcosh (max 1 eps⁻¹)
  let s := 2 + 4 * x / a
  let rho := s ^ 2
  have hmax : 1 ≤ max 1 eps⁻¹ := le_max_left _ _
  have hx : 0 ≤ x := Real.arcosh_nonneg hmax
  have hs : 1 < s := by
    have : 0 ≤ 4 * x / a := div_nonneg (mul_nonneg (by norm_num) hx) ha.le
    linarith
  have hsqrt : Real.sqrt rho = s := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (hs.le.trans' zero_le_one)]
  have harg : x ≤ a * Real.sqrt rho / 4 := by
    rw [hsqrt]
    dsimp [s]
    field_simp [ha.ne']
    nlinarith [ha]
  have harg0 : 0 ≤ a * Real.sqrt rho / 4 := by positivity
  have hrho : 1 < rho := by nlinarith
  have htargetBarrier : (Real.cosh (a * Real.sqrt rho / 4))⁻¹ ≤ eps := by
    refine (inv_le_comm₀ (Real.cosh_pos _) heps).2 ?_
    calc
      eps⁻¹ ≤ max 1 eps⁻¹ := le_max_right _ _
      _ = Real.cosh x := (Real.cosh_arcosh hmax).symm
      _ ≤ Real.cosh (a * Real.sqrt rho / 4) := by
        rw [Real.cosh_le_cosh]
        simpa [abs_of_nonneg hx, abs_of_nonneg harg0] using harg
  have hrhoPos := zero_lt_one.trans hrho
  let n := d + 1
  let K :=
    CABP * (1 / 2 : Real) ^ ((d : Real) / ((d : Real) + 1)) * rho
  let q := (2 : Real) ^ d
  let x := eps / K
  let eta0 := x ^ n / q
  let eta := min (1 / 2) eta0
  have hpow : 0 < (1 / 2 : Real) ^ ((d : Real) / ((d : Real) + 1)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hK : 0 < K := by positivity
  have hq : 0 < q := by positivity
  have hx : 0 < x := by positivity
  have heta : 0 < eta := lt_min (by norm_num) (by positivity)
  have heta_bound : eta * q ≤ x ^ n := by
    have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2 : Real) eta0) hq.le
    dsimp only [eta0] at this
    field_simp [hq.ne'] at this
    simpa [eta, mul_comm] using this
  have hp : 0 ≤ 1 / ((d : Real) + 1) := by positivity
  have hbase := mul_nonneg heta.le hq.le
  have hrpow := by
    calc
      Real.rpow (eta * q) (1 / ((d : Real) + 1)) ≤
          Real.rpow (x ^ n) (1 / ((d : Real) + 1)) :=
        Real.rpow_le_rpow hbase heta_bound hp
      _ = x := by
        have hcast : (n : Real) = (d : Real) + 1 := by
          dsimp [n]
          norm_num
        rw [show 1 / ((d : Real) + 1) = ((n : Real))⁻¹ by
          rw [hcast]
          simp]
        exact Real.pow_rpow_inv_natCast hx.le (by
          omega)
  have hetaOne : eta < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have herror : CABP * (1 / 2) ^ (d / ((d : Real) + 1)) * rho * Real.rpow (eta * 2 ^ d) (1 / (d + 1)) ≤ eps := by
    calc
      K * Real.rpow (eta * q) (1 / ((d : Real) + 1)) ≤ K * x :=
        mul_le_mul_of_nonneg_left hrpow hK.le
      _ = eps := by
        dsimp [x]
        field_simp [hK.ne']
  let beta := 1 - eta
  refine ⟨beta, (by linarith), (by linarith), Csource, hCsource, ?_⟩
  intro U B Fsrc u hU hclosed hB hu hFsrc hu_nonneg hFsrc_nonneg
    hlower hupper hsuper hdensity v0 hv0
  let psi :=
    normalizedTranslatedResolventBarrier a rho v0
  let w := fun z ↦ -(u z + psi z - 1 + eps)
  let Ftot :=
    fun z ↦ Fsrc z + rho * max (1 - u z) 0
  have hQU : parabolicBox 1 1 0 (0 : PDE.Vec d) ⊆ U := by
    intro z hz
    apply hclosed
    rcases hz with ⟨⟨ht0, ht1⟩, hzv⟩
    exact ⟨⟨ht0.le, ht1.le⟩, fun i ↦ (hzv i).le⟩
  have hpsi : ContDiffOn Real 2 psi U := ((contDiff_translatedResolventBarrier a rho v0).div_const _).contDiffOn
  have hineq : ∀ z ∈ localABPInterior v0,
      parabolicOperator B w z + rho * w z ≤ Ftot z := by
    intro z hz
    have hzQ :=
      localABPInterior_subset_parabolicBox_one hv0 hz
    have hzU := hQU hzQ
    have hconst :
        parabolicOperator B (fun y ↦ u y + psi y - 1 + eps) z =
          parabolicOperator B (fun y ↦ u y + psi y) z := by
      calc
        parabolicOperator B (fun y ↦ u y + psi y - 1 + eps) z =
            parabolicOperator B (fun y ↦ (u y + psi y) + (-1 + eps)) z := by
          congr 2
          funext y
          ring
        _ = parabolicOperator B (fun y ↦ u y + psi y) z :=
          parabolicOperator_add_const B (fun y ↦ u y + psi y) (-1 + eps) z
    have hop : parabolicOperator B w z + rho * w z =
        -parabolicOperator B u z -
            (parabolicOperator B psi z + rho * psi z) +
          rho * (1 - u z - eps) := by
      have parabolicOperator_add_of_contDiffAt :
        parabolicOperator B (fun y ↦ u y + psi y) z =
        parabolicOperator B u z + parabolicOperator B psi z := by
        have hu₀ := contDiffAt_of_contDiffOn_of_isOpen hU hu hzU
        have hv := contDiffAt_of_contDiffOn_of_isOpen hU hpsi hzU
        have hfirst :
            fderiv Real (fun y ↦ u y + psi y) =ᶠ[nhds z]
              fun y ↦ fderiv Real u y + fderiv Real psi y := by
          filter_upwards [hu₀.eventually (by norm_num), hv.eventually (by norm_num)]
            with y huy hvy
          exact fderiv_fun_add (huy.differentiableAt (by norm_num))
            (hvy.differentiableAt (by norm_num))
        have huFirstDiff :=
          (hu₀.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
        have hvFirstDiff :=
          (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
        have hsecond :
            fderiv Real (fderiv Real (fun y ↦ u y + psi y)) z =
              fderiv Real (fderiv Real u) z + fderiv Real (fderiv Real psi) z := by
          calc
            fderiv Real (fderiv Real (fun y ↦ u y + psi y)) z =
                fderiv Real (fun y ↦ fderiv Real u y + fderiv Real psi y) z :=
              hfirst.fderiv_eq
            _ = fderiv Real (fderiv Real u) z + fderiv Real (fderiv Real psi) z :=
              fderiv_fun_add huFirstDiff hvFirstDiff
        have htime : timeDerivative (fun y ↦ u y + psi y) z =
            timeDerivative u z + timeDerivative psi z := by
          unfold timeDerivative
          rw [fderiv_fun_add (hu₀.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num))]
          rfl
        have hhessian : velocityHessian (fun y ↦ u y + psi y) z =
            velocityHessian u z + velocityHessian psi z := by
          ext i j
          unfold velocityHessian
          rw [hsecond]
          rfl
        rw [parabolicOperator_apply, parabolicOperator_apply, parabolicOperator_apply,
          htime, hhessian, HypoellipticAleksandrov.matrixContraction_add_right]
        ring
      rw [parabolicOperator_neg, hconst,
        (parabolicOperator_add_of_contDiffAt)]
      ring
    have hsourceOperator : -parabolicOperator B u z ≤ Fsrc z := by
      have hsup := hsuper z hzQ
      linarith
    have hpsiOperator := by
      apply hbarrier rho hrho B z v0
      · rcases hz with ⟨w, hw, rfl⟩
        have heq : (localABPAffine v0 w).2 - v0 = (1 / 2 : Real) • w.2 := by
          simp [localABPAffine, parabolicAffine]
        rw [heq]
        intro i
        have hi := (euclideanBall_subset_velocityCube (by norm_num) ((mem_parabolicInterior_iff.mp hw).2.2)) i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero] at hi ⊢
        rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : Real))]
        linarith
      · exact hlower z hzQ
      · exact hupper z hzQ
    have hscalar : rho * (1 - u z - eps) ≤ rho * max (1 - u z) 0 := by
      apply mul_le_mul_of_nonneg_left _ hrhoPos.le
      exact (sub_le_self (1 - u z) heps.le).trans (le_max_left _ _)
    rw [hop]
    linarith
  have habp := hABP U B w Ftot v0 rho hU
    ((localABPClosure_subset_parabolicClosedBox_one hv0).trans hclosed) hB (by
    fun_prop) (by
    exact hFsrc.add (continuousOn_const.mul
      ((continuousOn_const.sub hu.continuousOn).sup continuousOn_const)))
    (by
      have hlowClosed := hlower.closure hB (by rw [closure_parabolicBox_one]; exact hclosed)
      rw [closure_parabolicBox_one] at hlowClosed
      exact hlowClosed.mono (localABPClosure_subset_parabolicClosedBox_one hv0))
    (by
      intro z hz
      exact add_nonneg (hFsrc_nonneg z (localABPInterior_subset_parabolicBox_one hv0 hz))
        (mul_nonneg hrhoPos.le (le_max_right _ _))) hineq (by
      intro z hz
      have huz :=
        nonneg_on_localABPForwardBoundary U u hU hclosed hu hu_nonneg v0 hv0 z hz
      have hpsiz := by
        exact one_le_normalizedTranslatedResolventBarrier_on_localABPForwardBoundary
          ha hrho hz
      linarith)
  let E :=
    parabolicBox 1 1 0 0 ∩ {z | u z < 1}
  have hnorm :=
    exp_neg_quarter_mul_parabolicLpNormOn_localABP_weighted_source_add_one_sub_le
      d hd rho hrhoPos.le U Fsrc u hclosed hu hFsrc hu_nonneg hFsrc_nonneg v0 hv0
  have habpLow := by
    calc
      w (1, v0) ≤ Csource *
          (Real.exp (-rho / 4) *
            parabolicLpNormOn d
              (fun z ↦ Real.exp (rho * (z.1 - 3 / 4)) * Ftot z)
              (localABPInterior v0)) := by
        simpa [Csource, mul_assoc] using habp
      _ ≤ Csource *
          (parabolicLpNormOn d Fsrc (parabolicBox 1 1 0 0) +
            rho * Real.rpow (volume E).toReal
              (1 / ((d : Real) + 1))) := by
        apply mul_le_mul_of_nonneg_left
        · exact hnorm
        · exact hCsource.le
      _ = Csource * parabolicLpNormOn d Fsrc (parabolicBox 1 1 0 0) +
          Csource * rho *
            Real.rpow (volume E).toReal (1 / ((d : Real) + 1)) := by
        ring
  have hvolume :
    (volume (parabolicBox 1 1 0 0 ∩ {z | u z < 1})).toReal ≤
    (1 - beta) * (volume (parabolicBox 1 1 0 (0 : PDE.Vec d))).toReal := by
    let Q : Set (TimeVelocity d) := parabolicBox 1 1 0 0
    let L := Q ∩ {z | u z < 1}
    let H := Q ∩ {z | 1 ≤ u z}
    have hL : MeasurableSet L := measurableSet_parabolicBox_inter_lt_one_of_contDiffOn d U u hQU hu
    have hinter : Q ∩ L = L := inter_eq_right.mpr (fun _ hz => hz.1)
    have hdiff : Q \ L = H := by
      ext z
      simp only [L, H, Set.mem_diff, Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hzQ, hzL⟩
        exact ⟨hzQ, le_of_not_gt fun hlt => hzL ⟨hzQ, hlt⟩⟩
      · rintro ⟨hzQ, hzu⟩
        constructor
        · exact hzQ
        · rintro ⟨_, hlt⟩
          exact (not_lt_of_ge hzu) hlt
    have hdecomp : (volume L).toReal + (volume H).toReal = (volume Q).toReal := by
      simpa [Measure.real, hinter, hdiff] using
        (measureReal_inter_add_diff (μ := volume) (s := Q) hL
          (volume_parabolicBox_one_ne_top d))
    change beta * (volume Q).toReal ≤ (volume H).toReal at hdensity
    linarith
  have hrpowVolume :
      Real.rpow (volume E).toReal (1 / ((d : Real) + 1)) ≤
        Real.rpow (eta * (2 : Real) ^ d) (1 / ((d : Real) + 1)) :=
    Real.rpow_le_rpow ENNReal.toReal_nonneg (by
      rw [volume_parabolicBox_one_toReal] at hvolume
      simpa [beta] using hvolume) (by positivity)
  have hsourcePref :=
    mul_nonneg hCsource.le hrhoPos.le
  have habpError : w (1, v0) ≤
      Csource * parabolicLpNormOn d Fsrc (parabolicBox 1 1 0 0) + eps := by
    calc
      w (1, v0) ≤ Csource * parabolicLpNormOn d Fsrc
          (parabolicBox 1 1 0 0) + Csource * rho *
            Real.rpow (volume E).toReal (1 / ((d : Real) + 1)) := habpLow
      _ ≤ Csource * parabolicLpNormOn d Fsrc
          (parabolicBox 1 1 0 0) + Csource * rho *
            Real.rpow (eta * (2 : Real) ^ d) (1 / ((d : Real) + 1)) :=
        by gcongr
      _ ≤ Csource * parabolicLpNormOn d Fsrc
          (parabolicBox 1 1 0 0) + eps := by gcongr
  have hpsiTarget : psi (1, v0) ≤ eps := by
    dsimp [psi]
    rw [normalizedTranslatedResolventBarrier_target]
    exact htargetBarrier
  have hepsFormula : 4 * eps = 1 - g := by ring
  linarith

end HypoellipticAleksandrov.Parabolic
