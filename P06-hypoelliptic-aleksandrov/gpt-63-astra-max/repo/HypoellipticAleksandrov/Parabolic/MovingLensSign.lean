module

public import HypoellipticAleksandrov.Parabolic.HarnackChainGeometry
public import HypoellipticAleksandrov.Parabolic.LocalClassical
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp

/-!
# Moving-lens geometry for forward propagation

This file records the compact moving lens used in the source proof of the
forward propagation lemma.  Its direct inequalities avoid introducing a
division into the set definitions.  Under a positive denominator they are
equivalent to the usual radius-ratio conditions.

The active lens includes its terminal interior face.  Accordingly, its local
neighborhood statement is relative to the causal past, not an ambient-open
statement at the terminal time.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

open Filter Set
open scoped Topology

/-- The positive time-dependent denominator of a moving lens. -/
def movingLensDenominator (xi eps t : ℝ) : ℝ :=
  xi * t + eps ^ 2

section
variable {d : ℕ}

/-- The velocity displacement from the free-transport center `t • y`. -/
def movingLensDisplacement (y : PDE.Vec d) (z : TimeVelocity d) : PDE.Vec d :=
  z.2 - z.1 • y

/-- The squared radius ratio of a moving lens, wherever its denominator is nonzero. -/
def movingLensRadiusSq (xi eps : ℝ) (y : PDE.Vec d) (z : TimeVelocity d) : ℝ :=
  PDE.vecNormSq (movingLensDisplacement y z) / movingLensDenominator xi eps z.1

/-- The compact closed moving lens, including its initial and lateral faces. -/
def movingLensClosed (xi eps tau : ℝ) (y : PDE.Vec d) : Set (TimeVelocity d) :=
  {z | 0 ≤ z.1 ∧ z.1 ≤ tau ∧
    PDE.vecNormSq (movingLensDisplacement y z) ≤ movingLensDenominator xi eps z.1}

/-- The active moving lens.  Its terminal interior face is deliberately included. -/
def movingLensActive (xi eps tau : ℝ) (y : PDE.Vec d) : Set (TimeVelocity d) :=
  {z | 0 < z.1 ∧ z.1 ≤ tau ∧
    PDE.vecNormSq (movingLensDisplacement y z) < movingLensDenominator xi eps z.1}

end

/-- The moving-lens denominator is positive on nonnegative times. -/
theorem movingLensDenominator_pos {xi eps t}
    (hxi : 0 ≤ xi) (heps : 0 < eps) (ht : 0 ≤ t) :
    0 < movingLensDenominator xi eps t := by
  unfold movingLensDenominator
  nlinarith [mul_nonneg hxi ht, sq_pos_of_pos heps]

section
variable {d : ℕ} {xi eps : ℝ} {y : PDE.Vec d} {z : TimeVelocity d}
  (hden : 0 < movingLensDenominator xi eps z.1)
include hden

/-- Under a positive denominator, the radius-ratio inequality is the direct strict
spatial inequality used by the active lens. -/
theorem movingLensRadiusSq_lt_one_iff :
    movingLensRadiusSq xi eps y z < 1 ↔
      PDE.vecNormSq (movingLensDisplacement y z) < movingLensDenominator xi eps z.1 := by
  unfold movingLensRadiusSq
  rw [div_lt_iff₀ hden]
  ring_nf

/-- Under a positive denominator, the radius-ratio inequality is the direct closed
spatial inequality used by the closed lens. -/
theorem movingLensRadiusSq_le_one_iff :
    movingLensRadiusSq xi eps y z ≤ 1 ↔
      PDE.vecNormSq (movingLensDisplacement y z) ≤ movingLensDenominator xi eps z.1 := by
  unfold movingLensRadiusSq
  rw [div_le_iff₀ hden]
  ring_nf

end

/-- The moving-lens denominator varies continuously with time. -/
theorem continuous_movingLensDenominator xi eps :
    Continuous (movingLensDenominator xi eps) := by
  unfold movingLensDenominator
  fun_prop

section
variable {d : ℕ}

/-- The direct spatial gap of a moving lens is continuous. -/
theorem continuous_movingLensSpatialGap xi eps y :
    Continuous (fun z : TimeVelocity d =>
      PDE.vecNormSq (movingLensDisplacement y z) - movingLensDenominator xi eps z.1) :=
        (PDE.continuous_vecNormSq.comp (by
            unfold movingLensDisplacement
            fun_prop)).sub
          ((continuous_movingLensDenominator xi eps).comp continuous_fst)

/-- The strict spatial moving-lens inequality is open. -/
theorem isOpen_movingLensSpatialStrict xi eps y :
    IsOpen {z : TimeVelocity d |
      PDE.vecNormSq (movingLensDisplacement y z) < movingLensDenominator xi eps z.1} := by
  rw [show {z : TimeVelocity d |
      PDE.vecNormSq (movingLensDisplacement y z) < movingLensDenominator xi eps z.1} =
      (fun z => PDE.vecNormSq (movingLensDisplacement y z) -
        movingLensDenominator xi eps z.1) ⁻¹' Iio 0 by
    grind]
  exact isOpen_Iio.preimage (continuous_movingLensSpatialGap xi eps y)

/-- The positive-time strict spatial conditions of a moving lens are open. -/
theorem isOpen_movingLensPositiveSpatialStrict xi eps y :
    IsOpen {z : TimeVelocity d | 0 < z.1 ∧
      PDE.vecNormSq (movingLensDisplacement y z) < movingLensDenominator xi eps z.1} := (isOpen_Ioi.preimage continuous_fst).inter (isOpen_movingLensSpatialStrict xi eps y)

section
variable (xi eps tau : ℝ) (y : PDE.Vec d)

/-- Every active point lies in the corresponding closed lens. -/
theorem movingLensActive_subset_movingLensClosed :
    movingLensActive xi eps tau y ⊆ movingLensClosed xi eps tau y := by
  rintro z ⟨ht, htau, hspatial⟩
  exact ⟨ht.le, htau, hspatial.le⟩

end

/-- The closed lens minus the active lens consists exactly of its initial and lateral
faces; there is no terminal boundary contribution. -/
theorem mem_movingLensClosed_diff_active_iff {xi eps tau}
    {y} {z : TimeVelocity d} :
    z ∈ movingLensClosed xi eps tau y \ movingLensActive xi eps tau y ↔
      (z.1 = 0 ∧ z.1 ≤ tau ∧
        PDE.vecNormSq (movingLensDisplacement y z) ≤ movingLensDenominator xi eps z.1) ∨
      (0 ≤ z.1 ∧ z.1 ≤ tau ∧
        PDE.vecNormSq (movingLensDisplacement y z) = movingLensDenominator xi eps z.1) := by
  constructor
  · rintro ⟨⟨hzero, htau, hle⟩, hnot⟩
    by_cases htime : z.1 = 0
    · exact Or.inl ⟨htime, htau, hle⟩
    · right
      refine ⟨hzero, htau, le_antisymm hle ?_⟩
      exact le_of_not_gt fun hlt => hnot ⟨lt_of_le_of_ne hzero (Ne.symm htime), htau, hlt⟩
  · rintro (hinitial | hlateral)
    · rcases hinitial with ⟨htime, htau, hle⟩
      refine ⟨⟨htime.ge, htau, hle⟩, ?_⟩
      rintro ⟨hpos, _⟩
      exact (ne_of_gt hpos) htime
    · rcases hlateral with ⟨hzero, htau, heq⟩
      refine ⟨⟨hzero, htau, heq.le⟩, ?_⟩
      rintro ⟨_, _, hlt⟩
      exact (ne_of_lt hlt) heq

private def movingLensTransport (y : PDE.Vec d) : TimeVelocity d → TimeVelocity d :=
  fun z => (z.1, z.2 + z.1 • y)

/-- A closed moving lens is compact under the source-side nonnegative time and
opening parameters. -/
theorem isCompact_movingLensClosed {xi eps tau : ℝ} {y : PDE.Vec d}
    (hxi : 0 ≤ xi) (heps : 0 < eps) (htau : 0 ≤ tau) :
    IsCompact (movingLensClosed xi eps tau y) := by
  let R := Real.sqrt (xi * tau + eps ^ 2)
  have himage : IsCompact (movingLensTransport y '' (Icc 0 tau ×ˢ PDE.euclideanClosedBall 0 R)) :=
    (isCompact_Icc.prod (PDE.isCompact_euclideanClosedBall 0 (Real.sqrt_nonneg _))).image (by
        unfold movingLensTransport
        fun_prop)
  refine himage.of_isClosed_subset (by
      have hspatial : IsClosed {z : TimeVelocity d |
          PDE.vecNormSq (movingLensDisplacement y z) ≤ movingLensDenominator xi eps z.1} := by
        rw [show {z : TimeVelocity d |
            PDE.vecNormSq (movingLensDisplacement y z) ≤ movingLensDenominator xi eps z.1} =
            (fun z => PDE.vecNormSq (movingLensDisplacement y z) -
              movingLensDenominator xi eps z.1) ⁻¹' Iic 0 by
          grind]
        exact isClosed_Iic.preimage (continuous_movingLensSpatialGap xi eps y)
      have hset : movingLensClosed xi eps tau y =
          {z : TimeVelocity d | 0 ≤ z.1 ∧ z.1 ≤ tau} ∩
            {z | PDE.vecNormSq (movingLensDisplacement y z) ≤ movingLensDenominator xi eps z.1} := by
        ext z
        constructor
        · rintro ⟨hzero, htau, hspatial⟩
          exact ⟨⟨hzero, htau⟩, hspatial⟩
        · rintro ⟨⟨hzero, htau⟩, hspatial⟩
          exact ⟨hzero, htau, hspatial⟩
      rw [hset]
      exact ((isClosed_Ici.preimage continuous_fst).inter (isClosed_Iic.preimage continuous_fst)).inter hspatial) ?_
  intro z hz
  rcases hz with ⟨hzero, hzTau, hspatial⟩
  refine ⟨(z.1, movingLensDisplacement y z), ?_, ?_⟩
  · constructor
    · exact ⟨hzero, hzTau⟩
    · have hden : movingLensDenominator xi eps z.1 ≤ xi * tau + eps ^ 2 := by
        unfold movingLensDenominator
        nlinarith [mul_le_mul_of_nonneg_left hzTau hxi]
      calc
        PDE.vecNormSq (movingLensDisplacement y z - 0) =
            PDE.vecNormSq (movingLensDisplacement y z) := by simp
        _ ≤ movingLensDenominator xi eps z.1 := hspatial
        _ ≤ xi * tau + eps ^ 2 := hden
        _ = R ^ 2 := by
          rw [Real.sq_sqrt ((add_pos_of_nonneg_of_pos (mul_nonneg hxi htau) (sq_pos_of_pos heps)).le)]
  · change (z.1, z.2 - z.1 • y + z.1 • y) = z
    simp

end

open Matrix
open Topology
open scoped BigOperators

/-!
# Exact moving-lens barrier calculus

This module contains only the local classical calculus for the rational
moving-lens barrier.  It uses the project convention
`P_A = ∂t - A : Dv²`.  The subsequent coefficient-uniform sign argument is
deliberately kept in a separate module.
-/

section
variable {d : ℕ}

/-- The rank-one velocity matrix formed from the moving-lens displacement. -/
def movingLensDisplacementOuter (y : PDE.Vec d) (z : TimeVelocity d) : PDE.Mat d :=
  fun i j => movingLensDisplacement y z i * movingLensDisplacement y z j

/-- The source rational barrier on a moving lens. -/
def movingLensBarrier (xi eps : ℝ) (n : ℕ) (y : PDE.Vec d) :
    TimeVelocity d → ℝ :=
  fun z =>
    (1 - movingLensRadiusSq xi eps y z) ^ 2 /
      (movingLensDenominator xi eps z.1) ^ n

/-- Pointwise `C²` regularity of the moving radius under a nonzero denominator. -/
theorem contDiffAt_movingLensRadiusSq {xi eps} {y}
    {z : TimeVelocity d} (hden : movingLensDenominator xi eps z.1 ≠ 0) :
    ContDiffAt ℝ 2 (movingLensRadiusSq xi eps y) z := by
  apply ContDiffAt.div
  · unfold PDE.vecNormSq PDE.vecDot
    apply ContDiffAt.sum
    intro i _
    unfold movingLensDisplacement
    fun_prop
  · unfold movingLensDenominator
    fun_prop
  · exact hden

/-- Pointwise `C²` regularity of the moving barrier under a nonzero denominator. -/
theorem contDiffAt_movingLensBarrier {xi eps} {n} {y}
    {z : TimeVelocity d} (hden : movingLensDenominator xi eps z.1 ≠ 0) :
    ContDiffAt ℝ 2 (movingLensBarrier xi eps n y) z := by
  apply ContDiffAt.div
  · exact (contDiffAt_const.sub (contDiffAt_movingLensRadiusSq hden)).pow 2
  · unfold movingLensDenominator
    fun_prop
  · exact pow_ne_zero n hden

theorem fderiv_timeCoordinate_apply
    z w :
    fderiv ℝ (fun q : TimeVelocity d => q.1) z w = w.1 := by
  rw [(hasFDerivAt_fst (𝕜 := ℝ) (p := z)).fderiv]
  rfl

theorem fderiv_velocityCoordinate_apply i
    z w :
    fderiv ℝ (fun q : TimeVelocity d => q.2 i) z w = w.2 i := by
  change (fderiv ℝ ((· i) ∘ Prod.snd) z) w = w.2 i
  rw [((hasFDerivAt_apply (𝕜 := ℝ) i z.2).comp z
    (hasFDerivAt_snd)).fderiv]
  rfl

private theorem fderiv_movingLensDenominator_apply xi eps
    z w :
    fderiv ℝ (fun q : TimeVelocity d => movingLensDenominator xi eps q.1) z w =
      xi * w.1 := by
  unfold movingLensDenominator
  rw [fderiv_fun_add (by fun_prop) (by fun_prop),
    fderiv_const_mul (by fun_prop) xi]
  simp [ContinuousLinearMap.smul_apply, smul_eq_mul, fderiv_timeCoordinate_apply,
    fderiv_const_apply, add_zero]

private theorem fderiv_movingLensDisplacement_apply y
    i z w :
    fderiv ℝ (fun q : TimeVelocity d => movingLensDisplacement y q i) z w =
      w.2 i - w.1 * y i := by
  change fderiv ℝ (fun q => q.2 i - q.1 * y i) z w = _
  have htime :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).differentiableAt
  have hvelocity : DifferentiableAt ℝ (·.2 i) z := by fun_prop
  rw [fderiv_fun_sub hvelocity (htime.mul_const (y i)),
    fderiv_fun_mul htime (differentiableAt_const (y i))]
  simp [fderiv_velocityCoordinate_apply, fderiv_timeCoordinate_apply]
  ring

private theorem fderiv_movingLensDisplacementNormSq_apply y
    z w :
    fderiv ℝ (fun q : TimeVelocity d => PDE.vecNormSq (movingLensDisplacement y q)) z w =
      2 * (PDE.vecDot (movingLensDisplacement y z) w.2 -
        w.1 * PDE.vecDot (movingLensDisplacement y z) y) := by
  classical
  unfold PDE.vecNormSq PDE.vecDot
  have hdispDiff i : DifferentiableAt ℝ
      (movingLensDisplacement y · i) z := by
    unfold movingLensDisplacement
    fun_prop
  have hsum :
      fderiv ℝ (fun q =>
        ∑ i, movingLensDisplacement y q i * movingLensDisplacement y q i) z =
        ∑ i, fderiv ℝ (fun q =>
          movingLensDisplacement y q i * movingLensDisplacement y q i) z :=
    fderiv_fun_sum fun i _ => (hdispDiff i).mul (hdispDiff i)
  rw [hsum]
  simp [ContinuousLinearMap.sum_apply]
  calc
    ∑ i, (fderiv ℝ
        (fun q => movingLensDisplacement y q i * movingLensDisplacement y q i) z) w =
        ∑ i, 2 * movingLensDisplacement y z i * (w.2 i - w.1 * y i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [fderiv_fun_mul (hdispDiff i) (hdispDiff i)]
      simp
      rw [fderiv_movingLensDisplacement_apply]
      ring
    _ = 2 * (∑ i, movingLensDisplacement y z i * w.2 i -
        w.1 * ∑ i, movingLensDisplacement y z i * y i) := by
      calc
        ∑ i, 2 * movingLensDisplacement y z i * (w.2 i - w.1 * y i) =
            ∑ i, (2 * movingLensDisplacement y z i * w.2 i -
              2 * w.1 * (movingLensDisplacement y z i * y i)) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = 2 * ∑ i, movingLensDisplacement y z i * w.2 i -
            2 * w.1 * ∑ i, movingLensDisplacement y z i * y i := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
          apply congrArg₂ (· - ·)
          · ring
          · rfl
        _ = _ := by ring

section
variable (xi eps : ℝ)

private theorem differentiableAt_movingLensDenominator
    z :
    DifferentiableAt ℝ (fun q : TimeVelocity d => movingLensDenominator xi eps q.1) z := by
  unfold movingLensDenominator
  fun_prop

private theorem fderiv_movingLensDenominatorInv_apply
    z w (hden : movingLensDenominator xi eps z.1 ≠ 0) :
    fderiv ℝ (fun q : TimeVelocity d => (movingLensDenominator xi eps q.1)⁻¹) z w =
      -(xi * w.1) / (movingLensDenominator xi eps z.1) ^ 2 := by
  change fderiv ℝ ((·⁻¹) ∘ (fun a => movingLensDenominator xi eps a.1)) z w = _
  rw [((hasFDerivAt_inv hden).comp z
    (differentiableAt_movingLensDenominator xi eps z).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply, smul_eq_mul]
  rw [fderiv_movingLensDenominator_apply]
  ring

private theorem fderiv_movingLensDenominatorInvPow_apply
    (n : ℕ) z w (hden : movingLensDenominator xi eps z.1 ≠ 0) :
    fderiv ℝ (fun q : TimeVelocity d =>
      (movingLensDenominator xi eps q.1)⁻¹ ^ n) z w =
      n * (movingLensDenominator xi eps z.1)⁻¹ ^ (n - 1) *
        (-(xi * w.1) / (movingLensDenominator xi eps z.1) ^ 2) := by
  rw [fderiv_fun_pow]
  · simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [fderiv_movingLensDenominatorInv_apply xi eps z w hden]
    ring
  · exact (differentiableAt_movingLensDenominator xi eps z).inv hden

private theorem fderiv_movingLensRadiusSq_apply
    y (z w : TimeVelocity d)
    (hden : movingLensDenominator xi eps z.1 ≠ 0) :
    fderiv ℝ (movingLensRadiusSq xi eps y) z w =
      (2 * (PDE.vecDot (movingLensDisplacement y z) w.2 -
          w.1 * PDE.vecDot (movingLensDisplacement y z) y)) /
          movingLensDenominator xi eps z.1 -
        movingLensRadiusSq xi eps y z * (xi * w.1) /
          movingLensDenominator xi eps z.1 := by
  have hnum : DifferentiableAt ℝ
      (fun q => PDE.vecNormSq (movingLensDisplacement y q)) z := by
    unfold PDE.vecNormSq PDE.vecDot movingLensDisplacement
    fun_prop
  have hinv : DifferentiableAt ℝ
      (fun q : TimeVelocity d => (movingLensDenominator xi eps q.1)⁻¹) z := (differentiableAt_movingLensDenominator xi eps z).inv hden
  unfold movingLensRadiusSq
  change fderiv ℝ (fun q : TimeVelocity d =>
    PDE.vecNormSq (movingLensDisplacement y q) *
      (movingLensDenominator xi eps q.1)⁻¹) z w = _
  rw [fderiv_fun_mul hnum hinv]
  simp
  rw [fderiv_movingLensDisplacementNormSq_apply,
    fderiv_movingLensDenominatorInv_apply xi eps z w hden]
  field_simp [hden]
  ring

private theorem fderiv_movingLensBarrier_apply n
    y z w
    (hden : movingLensDenominator xi eps z.1 ≠ 0) :
    fderiv ℝ (movingLensBarrier xi eps n y) z w =
      2 * (movingLensRadiusSq xi eps y z - 1) *
          fderiv ℝ (movingLensRadiusSq xi eps y) z w *
          (movingLensDenominator xi eps z.1)⁻¹ ^ n +
        (1 - movingLensRadiusSq xi eps y z) ^ 2 *
          fderiv ℝ (fun q : TimeVelocity d =>
            (movingLensDenominator xi eps q.1)⁻¹ ^ n) z w := by
  have hr : DifferentiableAt ℝ (movingLensRadiusSq xi eps y) z :=
    (contDiffAt_movingLensRadiusSq hden).differentiableAt (by norm_num)
  have hq : DifferentiableAt ℝ
      (fun q : TimeVelocity d => (movingLensDenominator xi eps q.1)⁻¹ ^ n) z :=
    ((differentiableAt_movingLensDenominator xi eps z).inv hden).pow n
  unfold movingLensBarrier
  have hrewrite :
      (fun q =>
        (1 - movingLensRadiusSq xi eps y q) ^ 2 /
          movingLensDenominator xi eps q.1 ^ n) =
        fun q => (1 - movingLensRadiusSq xi eps y q) ^ 2 *
          (movingLensDenominator xi eps q.1)⁻¹ ^ n := by
    funext q
    rw [div_eq_mul_inv, inv_pow]
  rw [hrewrite]
  have hbase : DifferentiableAt ℝ
      (fun q : TimeVelocity d => 1 - movingLensRadiusSq xi eps y q) z :=
    (differentiableAt_const (1 : ℝ)).sub hr
  have hnum : DifferentiableAt ℝ
      (fun q : TimeVelocity d => (1 - movingLensRadiusSq xi eps y q) ^ 2) z :=
    hbase.pow 2
  have hmul := congrArg (fun L : TimeVelocity d →L[ℝ] ℝ => L w)
    (fderiv_fun_mul hnum hq)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul] at hmul
  rw [hmul]
  rw [fderiv_fun_pow 2 hbase]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [fderiv_fun_sub (differentiableAt_const (1 : ℝ)) hr]
  simp only [ContinuousLinearMap.neg_apply, fderiv_const_apply, zero_sub]
  ring

end

theorem fderiv_fderiv_apply_eq_fderiv_eval
    {w : TimeVelocity d → ℝ} {z direction₁ direction₂}
    (hw : ContDiffAt ℝ 2 w z) :
    fderiv ℝ (fderiv ℝ w) z direction₁ direction₂ =
      fderiv ℝ (fun a => fderiv ℝ w a direction₂) z direction₁ := by
  have hEvalAt := congrArg
    (fun L : TimeVelocity d →L[ℝ] ℝ => L direction₁) (by
      simpa only [ContinuousLinearMap.comp_zero, zero_add] using
        (((hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const direction₂ z)).fderiv)
  exact hEvalAt.symm

private theorem fderiv_fderiv_movingLensBarrier_velocity_apply
    xi eps n y z
    (i j : Fin d) (hden : movingLensDenominator xi eps z.1 ≠ 0) :
    fderiv ℝ (fderiv ℝ (movingLensBarrier xi eps n y)) z
      (0, Pi.single i 1) (0, Pi.single j 1) =
      8 * movingLensDisplacement y z i * movingLensDisplacement y z j /
          (movingLensDenominator xi eps z.1) ^ (n + 2) +
        4 * (movingLensRadiusSq xi eps y z - 1) /
          (movingLensDenominator xi eps z.1) ^ (n + 1) * if i = j then 1 else 0 := by
  let b : TimeVelocity d → ℝ := movingLensBarrier xi eps n y
  let direction₁ : TimeVelocity d := (0, Pi.single i 1)
  let direction₂ : TimeVelocity d := (0, Pi.single j 1)
  have hdenCont : ContinuousAt
      (fun a : TimeVelocity d => movingLensDenominator xi eps a.1) z := by
    unfold movingLensDenominator
    fun_prop
  have hfirst :
      (fun a => fderiv ℝ b a direction₂) =ᶠ[𝓝 z]
        fun a => 4 * (movingLensRadiusSq xi eps y a - 1) *
          movingLensDisplacement y a j /
            (movingLensDenominator xi eps a.1) ^ (n + 1) := by
    filter_upwards [(hdenCont.eventually_ne hden)] with a ha
    dsimp only [b, direction₂]
    rw [fderiv_movingLensBarrier_apply xi eps n y a (0, Pi.single j 1) ha,
      fderiv_movingLensRadiusSq_apply xi eps y a (0, Pi.single j 1) ha,
      fderiv_movingLensDenominatorInvPow_apply xi eps n a (0, Pi.single j 1) ha]
    simp [PDE.vecDot, Pi.single_apply]
    ring
  have hr : DifferentiableAt ℝ (movingLensRadiusSq xi eps y) z :=
    (contDiffAt_movingLensRadiusSq hden).differentiableAt (by norm_num)
  have hdisp : DifferentiableAt ℝ
      (fun a : TimeVelocity d => movingLensDisplacement y a j) z := by
    unfold movingLensDisplacement
    fun_prop
  have hq : DifferentiableAt ℝ
      (fun a : TimeVelocity d =>
        (movingLensDenominator xi eps a.1)⁻¹ ^ (n + 1)) z :=
    ((differentiableAt_movingLensDenominator xi eps z).inv hden).pow (n + 1)
  calc
    fderiv ℝ (fderiv ℝ b) z direction₁ direction₂ =
        fderiv ℝ (fun a => fderiv ℝ b a direction₂) z direction₁ :=
      fderiv_fderiv_apply_eq_fderiv_eval (contDiffAt_movingLensBarrier hden)
    _ = fderiv ℝ (fun a => 4 * (movingLensRadiusSq xi eps y a - 1) *
        movingLensDisplacement y a j /
          (movingLensDenominator xi eps a.1) ^ (n + 1)) z direction₁ := by
      exact congrArg (fun L : TimeVelocity d →L[ℝ] ℝ => L direction₁) hfirst.fderiv_eq
    _ = 8 * movingLensDisplacement y z i * movingLensDisplacement y z j /
          (movingLensDenominator xi eps z.1) ^ (n + 2) +
        4 * (movingLensRadiusSq xi eps y z - 1) /
          (movingLensDenominator xi eps z.1) ^ (n + 1) * if i = j then 1 else 0 := by
      have hrewrite :
          (fun a : TimeVelocity d => 4 * (movingLensRadiusSq xi eps y a - 1) *
            movingLensDisplacement y a j /
              (movingLensDenominator xi eps a.1) ^ (n + 1)) =
            fun a => (4 * (movingLensRadiusSq xi eps y a - 1) *
              movingLensDisplacement y a j) *
                (movingLensDenominator xi eps a.1)⁻¹ ^ (n + 1) := by
        funext a
        rw [div_eq_mul_inv, inv_pow]
      rw [hrewrite]
      have hprod : DifferentiableAt ℝ (fun a : TimeVelocity d =>
          4 * (movingLensRadiusSq xi eps y a - 1) *
            movingLensDisplacement y a j) z :=
        ((differentiableAt_const (4 : ℝ)).mul (hr.sub_const 1)).mul hdisp
      rw [fderiv_fun_mul hprod hq]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul]
      have hscalar : DifferentiableAt ℝ (fun a : TimeVelocity d =>
          4 * (movingLensRadiusSq xi eps y a - 1)) z :=
        (differentiableAt_const (4 : ℝ)).mul (hr.sub_const 1)
      rw [fderiv_fun_mul hscalar hdisp]
      rw [fderiv_fun_mul (differentiableAt_const (4 : ℝ)) (hr.sub_const 1)]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul, fderiv_const_apply]
      rw [fderiv_fun_sub hr (differentiableAt_const (1 : ℝ))]
      simp only [fderiv_const_apply, sub_zero]
      rw [fderiv_movingLensRadiusSq_apply xi eps y z direction₁ hden,
        fderiv_movingLensDisplacement_apply,
        fderiv_movingLensDenominatorInvPow_apply xi eps (n + 1) z direction₁ hden]
      dsimp only [direction₁]
      simp [PDE.vecDot, Pi.single_apply]
      by_cases hij : i = j
      · subst j
        simp
        ring
      · simp [hij, (Ne.symm hij)]
        ring

section
variable (A : PDE.Mat d)

/-- Contraction with the identity is the matrix trace. -/
theorem movingLens_matrixContraction_one_eq_trace :
    matrixContraction A 1 = A.trace := by
  classical
  simp [matrixContraction, Matrix.trace, Matrix.diag, Matrix.one_apply]

/-- The exact contraction of the moving-lens barrier Hessian with an arbitrary
matrix.  No symmetry or ellipticity assumption on the matrix is used. -/
theorem matrixContraction_velocityHessian_movingLensBarrier {xi eps} {n} {y}
    {z} (hden : movingLensDenominator xi eps z.1 ≠ 0) :
    matrixContraction A (velocityHessian (movingLensBarrier xi eps n y) z) =
      8 * PDE.vecDot (movingLensDisplacement y z)
          (A *ᵥ movingLensDisplacement y z) /
          (movingLensDenominator xi eps z.1) ^ (n + 2) +
        4 * (movingLensRadiusSq xi eps y z - 1) * A.trace /
          (movingLensDenominator xi eps z.1) ^ (n + 1) := by
  rw [show velocityHessian (movingLensBarrier xi eps n y) z = (8 / movingLensDenominator xi eps z.1 ^ (n + 2)) • movingLensDisplacementOuter y z + (4 * (movingLensRadiusSq xi eps y z - 1) / movingLensDenominator xi eps z.1 ^ (n + 1)) • (1 : PDE.Mat d) from by
      ext i j
      unfold velocityHessian
      rw [fderiv_fderiv_movingLensBarrier_velocity_apply xi eps n y z i j hden]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        movingLensDisplacementOuter, smul_eq_mul]
      ring,
    HypoellipticAleksandrov.matrixContraction_add_right,
    HypoellipticAleksandrov.matrixContraction_smul_right,
    HypoellipticAleksandrov.matrixContraction_smul_right,
    show matrixContraction A (movingLensDisplacementOuter y z) = PDE.vecDot (movingLensDisplacement y z) (A *ᵥ movingLensDisplacement y z) from by
        classical
        unfold movingLensDisplacementOuter matrixContraction PDE.vecDot Matrix.mulVec dotProduct
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring,
    movingLens_matrixContraction_one_eq_trace]
  ring

end

/-- The project-sign moving-lens barrier identity.  Since
`P_A = ∂t - A : Dv²`, this is the source identity for `-P_A`. -/
theorem movingLensBarrier_neg_parabolicOperator_identity
    (A : CoefficientField d) {xi eps} {n} {y}
    {z} (hden : movingLensDenominator xi eps z.1 ≠ 0) :
    (movingLensDenominator xi eps z.1) ^ (n + 1) *
        (-parabolicOperator A (movingLensBarrier xi eps n y) z) =
      n * xi * (1 - movingLensRadiusSq xi eps y z) ^ 2 +
        8 * (PDE.vecDot (movingLensDisplacement y z)
          (coefficientAt A z *ᵥ movingLensDisplacement y z) /
          movingLensDenominator xi eps z.1) +
        2 * (movingLensRadiusSq xi eps y z - 1) *
          (xi * movingLensRadiusSq xi eps y z +
            2 * PDE.vecDot (movingLensDisplacement y z) y +
            2 * (coefficientAt A z).trace) := by
  rw [parabolicOperator_apply,
    show timeDerivative (movingLensBarrier xi eps n y) z = (-2 * (movingLensRadiusSq xi eps y z - 1) * (2 * PDE.vecDot (movingLensDisplacement y z) y + xi * movingLensRadiusSq xi eps y z) - n * xi * (1 - movingLensRadiusSq xi eps y z) ^ 2) / movingLensDenominator xi eps z.1 ^ (n + 1) from by
        unfold timeDerivative
        rw [fderiv_movingLensBarrier_apply xi eps n y z (1, 0) hden,
          fderiv_movingLensRadiusSq_apply xi eps y z (1, 0) hden,
          fderiv_movingLensDenominatorInvPow_apply xi eps n z (1, 0) hden]
        simp only [Pi.zero_apply, mul_zero, PDE.vecDot, Finset.sum_const_zero]
        cases n with
        | zero =>
          ring
        | succ n =>
          simp only [Nat.cast_succ, Nat.succ_sub_one, inv_pow]
          field_simp [hden]
          ring,
    matrixContraction_velocityHessian_movingLensBarrier (coefficientAt A z) hden]
  field_simp [hden]
  ring

end

open scoped MatrixOrder

/-!
# Uniform sign of the moving-lens barrier

This module proves the principal-part, coefficient-uniform strict sign of the
source moving-lens barrier.  It uses only the two pointwise Loewner bounds at
the evaluated point.  In particular it assumes no coefficient regularity or
derivative.

The project convention is `P_A = ∂t - A : Dv²`; hence the conclusion is the
strict inequality `P_A psi < 0`.
-/

/-- The fixed source lens slope used for the principal-part sign argument. -/
def movingLensSignXi (kappa : ℝ) : ℝ :=
  kappa ^ 3 / 2

/-- A uniform upper bound for the signed lower-order bracket in the barrier
identity. -/
def movingLensSignB (d : ℕ) (lam Lam kappa : ℝ) : ℝ :=
  let _ := lam
  movingLensSignXi kappa + 1 + (d : ℝ) * kappa ^ (-4 : ℤ) +
    2 * (d : ℝ) * |Lam|

/-- The two-region radius threshold for the moving-lens sign argument. -/
def movingLensSignR0 (d : ℕ) (lam Lam kappa : ℝ) : ℝ :=
  (movingLensSignB d lam Lam kappa + 2 * lam) /
    (movingLensSignB d lam Lam kappa + 4 * lam)

/-- The natural exponent selected uniformly before every coefficient and lens
datum. -/
def movingLensSignExponent (d : ℕ) (lam Lam kappa : ℝ) : ℕ :=
  1 + ⌈2 * movingLensSignB d lam Lam kappa /
    (movingLensSignXi kappa * (1 - movingLensSignR0 d lam Lam kappa) ^ 2)⌉₊

private theorem movingLensSignXi_pos {kappa} (hkappa : 0 < kappa) :
    0 < movingLensSignXi kappa := by
  unfold movingLensSignXi
  positivity

private theorem movingLensSignB_pos d {lam Lam kappa}
    (hkappa : 0 < kappa) :
    0 < movingLensSignB d lam Lam kappa := by
  unfold movingLensSignB
  have hxi := movingLensSignXi_pos hkappa
  positivity

theorem trace_le_natCast_mul_of_loewner_upper {d : ℕ} {Lam}
    {M} (hupper : M ≤ Lam • (1 : PDE.Mat d)) :
    M.trace ≤ d * Lam := by
  have htrace := (Matrix.le_iff.mp hupper).trace_nonneg
  simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul] at htrace
  linarith

private theorem movingLensSign_two_region_positive d {lam Lam kappa}
    (hlam : 0 < lam) (hkappa : 0 < kappa)
    {r} (hr_nonneg : 0 ≤ r) (hr_lt : r < 1) :
    0 < (movingLensSignExponent d lam Lam kappa) * movingLensSignXi kappa *
        (1 - r) ^ 2 + 8 * lam * r -
      2 * movingLensSignB d lam Lam kappa * (1 - r) := by
  have hB := movingLensSignB_pos d (lam := lam) (Lam := Lam) hkappa
  have hxi := movingLensSignXi_pos hkappa
  let B := movingLensSignB d lam Lam kappa
  let xi := movingLensSignXi kappa
  let r0 := movingLensSignR0 d lam Lam kappa
  let n := movingLensSignExponent d lam Lam kappa
  have hden : 0 < B + 4 * lam := by linarith
  have hlinearR0 : 0 < 8 * lam * r0 - 2 * B * (1 - r0) := by
    have heq : 8 * lam * r0 - 2 * B * (1 - r0) = 4 * lam := by
      dsimp [r0]
      unfold movingLensSignR0
      field_simp [hden.ne']
      ring
    linarith
  by_cases hhigh : r0 < r
  · have hlinear : 0 < 8 * lam * r - 2 * B * (1 - r) := by
      nlinarith [hlinearR0]
    have hpow : 0 ≤ (n : ℝ) * xi * (1 - r) ^ 2 := by positivity
    linarith
  · have hlow := le_of_not_gt hhigh
    have hgap : 0 < 1 - r0 := by have movingLensSignR0_mem_Ioo : movingLensSignR0 d lam Lam kappa ∈ Set.Ioo 0 1 := by
                                   unfold movingLensSignR0
                                   have hB := movingLensSignB_pos d (lam := lam) (Lam := Lam) hkappa
                                   have hden : 0 < movingLensSignB d lam Lam kappa + 4 * lam := by linarith
                                   constructor
                                   · exact div_pos (by linarith) hden
                                   · rw [div_lt_iff₀ hden]
                                     linarith
                                 linarith [(movingLensSignR0_mem_Ioo).2]
    have hx : 0 < xi * (1 - r0) ^ 2 := by positivity
    have hceil : 2 * B / (xi * (1 - r0) ^ 2) ≤ (⌈2 * B /
        (xi * (1 - r0) ^ 2)⌉₊ : ℝ) := Nat.le_ceil _
    have hceilMul := by
      have hmul := mul_le_mul_of_nonneg_right hceil hx.le
      rw [div_mul_cancel₀ _ hx.ne'] at hmul
      exact hmul
    have hn : 2 * B < n * xi * (1 - r0) ^ 2 := by
      simp [n, movingLensSignExponent]
      nlinarith
    have hmono : (1 - r0) ^ 2 ≤ (1 - r) ^ 2 := by nlinarith
    have hfirst :=
      lt_of_lt_of_le hn (mul_le_mul_of_nonneg_left hmono
        (mul_nonneg (Nat.cast_nonneg n) hxi.le))
    have hlast : 2 * B * (1 - r) ≤ 2 * B := by
      nlinarith
    nlinarith

/-- Under only pointwise two-sided Loewner ellipticity, the fixed source
moving-lens barrier is a strict project-sign subsolution on the normalized
small-denominator lens core. -/
theorem parabolicOperator_movingLensBarrier_lt_zero_of_pointwise_loewner
    (d : ℕ) lam Lam kappa
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hkappa : 0 < kappa) (hkappa_one : kappa ≤ 1)
    A y z eps
    (hden_pos : 0 < movingLensDenominator (movingLensSignXi kappa) eps z.1)
    (hden_lt : movingLensDenominator (movingLensSignXi kappa) eps z.1 < kappa ^ 2)
    (hy : PDE.vecNormSq y ≤ d * kappa ^ (-4 : ℤ))
    (hr_lt : movingLensRadiusSq (movingLensSignXi kappa) eps y z < 1)
    (hlower : lam • 1 ≤ coefficientAt A z)
    (hupper : coefficientAt A z ≤ Lam • (1 : PDE.Mat d)) :
    parabolicOperator A
      (movingLensBarrier (movingLensSignXi kappa) eps
        (movingLensSignExponent d lam Lam kappa) y) z < 0 := by
  let xi := movingLensSignXi kappa
  let n := movingLensSignExponent d lam Lam kappa
  let r := movingLensRadiusSq xi eps y z
  let q := movingLensDenominator xi eps z.1
  let h := movingLensDisplacement y z
  let M := coefficientAt A z
  have hr_nonneg : 0 ≤ r := div_nonneg (PDE.vecNormSq_nonneg _) hden_pos.le
  have hbracket : xi * r + 2 * PDE.vecDot h y + 2 * M.trace ≤
      movingLensSignB d lam Lam kappa := by
    have hdisp : PDE.vecNormSq (movingLensDisplacement y z) < 1 := by
      exact ((movingLensRadiusSq_lt_one_iff hden_pos).mp hr_lt).trans (hden_lt.trans_le (by nlinarith))
    have hdot :
      2 * PDE.vecDot (movingLensDisplacement y z) y ≤ PDE.vecNormSq (movingLensDisplacement y z) + PDE.vecNormSq y := by
      let v := movingLensDisplacement y z
      have hcs :=
        PDE.sq_vecDot_le_vecNormSq_mul_vecNormSq v y
      have hv := PDE.vecNormSq_nonneg v
      have hw := PDE.vecNormSq_nonneg y
      nlinarith [sq_nonneg (PDE.vecNormSq v - PDE.vecNormSq y)]
    have htrace := trace_le_natCast_mul_of_loewner_upper hupper
    have habs := le_abs_self Lam
    have hxi := (movingLensSignXi_pos hkappa).le
    unfold movingLensSignB
    nlinarith
  have hquad :
    8 * (PDE.vecDot (movingLensDisplacement y z)
    ((coefficientAt A z) *ᵥ movingLensDisplacement y z) /
    movingLensDenominator (movingLensSignXi kappa) eps z.1) ≥
    8 * lam * movingLensRadiusSq (movingLensSignXi kappa) eps y z := by
    have hdiv := (div_le_div_iff_of_pos_right hden_pos).mpr
      (HypoellipticAleksandrov.vecDot_mulVec_lower_of_loewner hlower (movingLensDisplacement y z))
    calc
      8 * (PDE.vecDot (movingLensDisplacement y z)
          ((coefficientAt A z) *ᵥ movingLensDisplacement y z) /
          movingLensDenominator (movingLensSignXi kappa) eps z.1) ≥
          8 * (lam * PDE.vecNormSq (movingLensDisplacement y z) /
            movingLensDenominator (movingLensSignXi kappa) eps z.1) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
      _ = 8 * lam * (PDE.vecNormSq (movingLensDisplacement y z) /
            movingLensDenominator (movingLensSignXi kappa) eps z.1) := by ring
  have hscalar := movingLensSign_two_region_positive d (Lam := Lam) hlam hkappa
    hr_nonneg hr_lt
  have _ := hlamLam
  have hidentity := movingLensBarrier_neg_parabolicOperator_identity
    (A := A) (xi := xi) (eps := eps) (n := n) (y := y) hden_pos.ne'
  have hfactor : 0 ≤ 2 * (1 - r) := by linarith
  have hbracketTerm : 2 * (r - 1) * (xi * r + 2 * PDE.vecDot h y + 2 * M.trace) ≥
      -2 * movingLensSignB d lam Lam kappa * (1 - r) := by
    have hmul := mul_le_mul_of_nonneg_left hbracket hfactor
    nlinarith
  have hscaled : 0 < q ^ (n + 1) *
      (-parabolicOperator A (movingLensBarrier xi eps n y) z) := by linarith
  have hnegative :=
    pos_of_mul_pos_right hscaled (pow_pos hden_pos _).le
  exact neg_pos.mp (hnegative)

end HypoellipticAleksandrov.Parabolic
