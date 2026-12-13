module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ComparisonRadial
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.WeakCompactLocal
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import HypoellipticAleksandrov.Parabolic.MinimumPrinciple

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open PDE
open Filter HypoellipticAleksandrov Set
open scoped Topology

section
open HypoellipticAleksandrov.Parabolic Matrix
open scoped MatrixOrder
/-- The growth barrier `Φ(σ, y, z) = exp (C (T - σ)) (1 + |y|² + |z|²)`. -/
def growthBarrier {n : ℕ} (C T : ℝ) (p : KineticPoint n) : ℝ :=
  Real.exp (C * (T - p.time)) * (1 + radialSq p)

/-- The explicit growth constant, depending only on `d`, `Λ`, `|b 0|` and `L_b`. -/
def growthConstant (n : ℕ) (Lam b0 Lb : ℝ) : ℝ :=
  2 * n * (|Lam| + 1) + b0 + |Lb| + 1

/-- The growth barrier is positive. -/
theorem growthBarrier_pos {n : ℕ} (C T : ℝ) (p : KineticPoint n) :
    0 < growthBarrier C T p := by
  unfold growthBarrier
  have : 0 ≤ radialSq p := add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)
  positivity

/-- The growth barrier dominates `1 + |y|² + |z|²` for `σ ≤ T`. -/
theorem one_add_radialSq_le_growthBarrier {n : ℕ} {C T : ℝ} (hC : 0 ≤ C) {p : KineticPoint n}
    (hp : p.time ≤ T) : 1 + radialSq p ≤ growthBarrier C T p := by
  unfold growthBarrier
  have h1 : 1 ≤ Real.exp (C * (T - p.time)) := by
    apply Real.one_le_exp
    exact mul_nonneg hC (sub_nonneg.mpr hp)
  have h2 : 0 ≤ 1 + radialSq p := by
    have : 0 ≤ radialSq p := add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)
    linarith
  nlinarith

/-- Derivative of an affine function of the squared distance. -/
theorem deriv_affine_weight (c a : ℝ) :
    deriv (fun s : ℝ => c * (a + s)) = fun _ => c := by simp

section
variable {n : ℕ}

/-- The squared distance to a fixed point is smooth. -/
theorem contDiff_vecNormSq_sub (m : Vec n) :
    ContDiff ℝ 2 (fun y : Vec n => vecNormSq (y - m)) := by
  have : (fun y : Vec n => vecNormSq (y - m)) = fun y => ∑ i, (y i - m i) ^ 2 := by
    funext y
    rw [vecNormSq_eq_sum_sq]
    rfl
  rw [this]
  exact ContDiff.sum fun i _ => ((contDiff_apply ℝ ℝ i).sub contDiff_const).pow 2

/-- The growth barrier is slice regular everywhere. -/
theorem isSliceRegularAt_growthBarrier (C T : ℝ) (p : KineticPoint n) :
    IsSliceRegularAt (growthBarrier C T) p := by
  have hpos : ContDiff ℝ 2 (fun y : Vec n => vecNormSq y) := by
    simpa using contDiff_vecNormSq_sub (0 : Vec n)
  refine ⟨?_, ?_, ?_⟩
  · have : DifferentiableAt ℝ (fun t : ℝ => Real.exp (C * (T - t)) * (1 + radialSq p)) p.time := by
      fun_prop
    exact this
  · have h : ContDiff ℝ 2 (fun y : Vec n =>
        Real.exp (C * (T - p.time)) * (1 + (vecNormSq y + vecNormSq p.velocity))) :=
      contDiff_const.mul (contDiff_const.add (hpos.add contDiff_const))
    exact h.contDiffAt
  · have h : ContDiff ℝ 2 (fun z : Vec n =>
        Real.exp (C * (T - p.time)) * (1 + (vecNormSq p.position + vecNormSq z))) :=
      contDiff_const.mul (contDiff_const.add (contDiff_const.add hpos))
    exact h.contDiffAt

/-- The time derivative of the growth barrier. -/
theorem kineticTimeDerivative_growthBarrier (C T : ℝ) (p : KineticPoint n) :
    kineticTimeDerivative (growthBarrier C T) p =
      Real.exp (C * (T - p.time)) * (-C * (1 + radialSq p)) := by
  show deriv (fun r : ℝ => Real.exp (C * (T - r)) * (1 + radialSq p)) p.time = _
  have h1 : HasDerivAt (fun r : ℝ => C * (T - r)) (C * (-1)) p.time :=
    ((hasDerivAt_id p.time).const_sub T).const_mul C
  have h2 := (h1.exp).mul_const (1 + radialSq p)
  rw [h2.deriv]
  ring

/-- The `y`-slice of the growth barrier, as a function of `|y|²`. -/
theorem growthBarrier_positionSlice (C T : ℝ) (p : KineticPoint n) :
    (fun y : Vec n => growthBarrier C T ⟨p.time, y, p.velocity⟩) =
      fun y => (fun s : ℝ => Real.exp (C * (T - p.time)) *
        ((1 + vecNormSq p.velocity) + s)) (vecNormSq (y - 0)) := by
  funext y
  simp only [growthBarrier, radialSq, sub_zero]
  ring

/-- The `z`-slice of the growth barrier, as a function of `|z|²`. -/
theorem growthBarrier_velocitySlice (C T : ℝ) (p : KineticPoint n) :
    (fun z : Vec n => growthBarrier C T ⟨p.time, p.position, z⟩) =
      fun z => (fun s : ℝ => Real.exp (C * (T - p.time)) *
        ((1 + vecNormSq p.position) + s)) (vecNormSq (z - 0)) := by
  funext z
  simp only [growthBarrier, radialSq, sub_zero]
  ring

end

/-- Affine functions are smooth. -/
theorem contDiffAt_affine_weight (c a s : ℝ) :
    ContDiffAt ℝ 2 (fun s : ℝ => c * (a + s)) s :=
  (contDiff_const.mul (contDiff_const.add contDiff_id)).contDiffAt

section
variable {n : ℕ}

/-- The viscous operator applied to the growth barrier. -/
theorem viscousTransportedOperator_growthBarrier (B : FullKineticCoefficient n)
    (b : Vec n → Vec n) (ε C T : ℝ) (p : KineticPoint n) :
    viscousTransportedOperator B b ε (growthBarrier C T) p =
      Real.exp (C * (T - p.time)) *
        (-C * (1 + radialSq p) + 2 * (B p.time p.position p.velocity).trace +
          2 * vecDot (b p.position) p.velocity + 2 * ε * n) := by
  set E := Real.exp (C * (T - p.time)) with hE
  have hdiff : matrixContraction (B p.time p.position p.velocity) (diffusedHessian
      (growthBarrier C T) p) = 2 * E * (B p.time p.position p.velocity).trace := by
    rw [diffusedHessian_eq_sliceHessian, growthBarrier_positionSlice,
      matrixContraction_sliceHessian_comp_vecNormSq_sub
        (contDiffAt_affine_weight E (1 + vecNormSq p.velocity) _),
      deriv_affine_weight, deriv_const']
    simp
  have hgrad : kineticVelocityGradient (growthBarrier C T) p =
      fun i => 2 * E * (p.velocity i - (0 : Vec n) i) := by
    show classicalGradient (fun z : Vec n => growthBarrier C T ⟨p.time, p.position, z⟩)
      p.velocity = _
    rw [growthBarrier_velocitySlice,
      classicalGradient_comp_vecNormSq_sub
        ((contDiffAt_affine_weight E (1 + vecNormSq p.position) _).differentiableAt
          (by norm_num)),
      deriv_affine_weight]
  have hlap : ∑ i, kineticVelocityHessian (growthBarrier C T) p i i = 2 * n * E := by
    rw [kineticVelocityHessian_eq_sliceHessian, growthBarrier_velocitySlice,
      sum_diag_sliceHessian_comp_vecNormSq_sub
        (contDiffAt_affine_weight E (1 + vecNormSq p.position) _),
      deriv_affine_weight, deriv_const']
    simp
  rw [viscousTransportedOperator_apply, transportedForwardOperator_apply]
  simp
  rw [kineticTimeDerivative_growthBarrier, hdiff, hgrad, hlap]
  have hdot : vecDot (b p.position) (fun i => 2 * E * (p.velocity i - (0 : Vec n) i)) =
      2 * E * vecDot (b p.position) p.velocity := by
    unfold vecDot
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by simp; ring)
  rw [hdot]
  ring

/-- Linear growth of a Lipschitz drift in the Euclidean norm. -/
theorem vecEuclideanNorm_le_of_lipschitz {b : Vec n → Vec n} {Lb : ℝ}
    (hb : ∀ y y', vecEuclideanNorm (b y - b y') ≤ Lb * vecEuclideanNorm (y - y'))
    (y : Vec n) :
    vecEuclideanNorm (b y) ≤ vecEuclideanNorm (b 0) + |Lb| * vecEuclideanNorm y := by
  have h1 := hb y 0
  have h2 : vecEuclideanNorm (b y) ≤
      vecEuclideanNorm (b y - b 0) + vecEuclideanNorm (b 0) := by
    have := vecEuclideanNorm_add_le (b y - b 0) (b 0)
    simpa using this
  have h3 : Lb * vecEuclideanNorm (y - 0) ≤ |Lb| * vecEuclideanNorm y := by
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_right (le_abs_self Lb) (vecEuclideanNorm_nonneg _)
  linarith

/-- The trace of a matrix bounded above by `Λ I` is at most `n Λ`. -/
theorem trace_le_of_le_smul_one {A : Mat n} {Lam : ℝ}
    (h : A ≤ Lam • (1 : Mat n)) : A.trace ≤ n * Lam := by
  have h1 := Matrix.le_iff.mp h
  have h2 := h1.trace_nonneg
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one] at h2
  simp at h2
  linarith

/-- The Lyapunov inequality `L_ε Φ ≤ -Φ` for the growth barrier with the explicit
constant, for every `0 ≤ ε ≤ 1`, at every kinetic point. -/
theorem viscousTransportedOperator_growthBarrier_le {B : FullKineticCoefficient n}
    {b : Vec n → Vec n} {ε Lam Lb : ℝ} (hε1 : ε ≤ 1)
    (hBLam : ∀ σ y z, B σ y z ≤ Lam • (1 : Mat n))
    (hb : ∀ y y', vecEuclideanNorm (b y - b y') ≤ Lb * vecEuclideanNorm (y - y'))
    (T : ℝ) (p : KineticPoint n) :
    viscousTransportedOperator B b ε
        (growthBarrier (growthConstant n Lam (vecEuclideanNorm (b 0)) Lb) T) p ≤
      -growthBarrier (growthConstant n Lam (vecEuclideanNorm (b 0)) Lb) T p := by
  rw [viscousTransportedOperator_growthBarrier]
  unfold growthBarrier growthConstant
  set E := Real.exp (growthConstant n Lam (vecEuclideanNorm (b 0)) Lb * (T - p.time)) with hE
  unfold growthConstant at hE
  have hEpos : 0 < E := Real.exp_pos _
  set b0 := vecEuclideanNorm (b 0) with hb0
  have hb0nn : 0 ≤ b0 := vecEuclideanNorm_nonneg _
  have htr := trace_le_of_le_smul_one (hBLam p.time p.position p.velocity)
  have hs := vecEuclideanNorm_sq p.position
  have hr := vecEuclideanNorm_sq p.velocity
  set s := vecEuclideanNorm p.position
  set r := vecEuclideanNorm p.velocity
  have hsn : 0 ≤ s := vecEuclideanNorm_nonneg _
  have hrn : 0 ≤ r := vecEuclideanNorm_nonneg _
  have hdot : vecDot (b p.position) p.velocity ≤ (b0 + |Lb| * s) * r := by
    calc vecDot (b p.position) p.velocity ≤ |vecDot (b p.position) p.velocity| :=
          le_abs_self _
      _ ≤ vecEuclideanNorm (b p.position) * r := abs_vecDot_le_vecEuclideanNorm_mul _ _
      _ ≤ (b0 + |Lb| * s) * r :=
          mul_le_mul_of_nonneg_right (vecEuclideanNorm_le_of_lipschitz hb _) hrn
  have hLn : 0 ≤ |Lb| := abs_nonneg _
  have hq : 1 ≤ 1 + radialSq p := by
    have : 0 ≤ radialSq p := add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)
    linarith
  have hradial : radialSq p = s ^ 2 + r ^ 2 := by
    unfold radialSq
    rw [← hs, ← hr]
  have hcross : 2 * ((b0 + |Lb| * s) * r) ≤ (b0 + |Lb|) * (1 + radialSq p) := by
    rw [hradial]
    have h1 : 0 ≤ b0 * (r - 1) ^ 2 := mul_nonneg hb0nn (sq_nonneg _)
    have h2 : 0 ≤ |Lb| * (s - r) ^ 2 := mul_nonneg hLn (sq_nonneg _)
    nlinarith [h1, h2]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hLamabs := le_abs_self Lam
  have hpart : 2 * (B p.time p.position p.velocity).trace + 2 * ε * n ≤
      2 * n * (|Lam| + 1) * (1 + radialSq p) := by
    have h1 : 2 * (B p.time p.position p.velocity).trace ≤ 2 * (n * |Lam|) := by
      have : n * Lam ≤ n * |Lam| := mul_le_mul_of_nonneg_left hLamabs hn
      linarith
    have h2 : 2 * ε * n ≤ 2 * n := by nlinarith
    have h3 : 2 * n * (|Lam| + 1) ≤ 2 * n * (|Lam| + 1) * (1 + radialSq p) := by
      have : 0 ≤ 2 * n * (|Lam| + 1) := by positivity
      nlinarith
    nlinarith
  have hkey : -(2 * n * (|Lam| + 1) + b0 + |Lb| + 1) * (1 + radialSq p) +
      2 * (B p.time p.position p.velocity).trace +
        2 * vecDot (b p.position) p.velocity + 2 * ε * n ≤ -(1 + radialSq p) := by
    nlinarith
  calc E * (-(2 * n * (|Lam| + 1) + b0 + |Lb| + 1) * (1 + radialSq p) +
        2 * (B p.time p.position p.velocity).trace +
          2 * vecDot (b p.position) p.velocity + 2 * ε * n)
      ≤ E * (-(1 + radialSq p)) := mul_le_mul_of_nonneg_left hkey hEpos.le
    _ = -(E * (1 + radialSq p)) := by ring

/-- The collar barrier `w(r₀ - |y - m(σ)|)`, independent of the transported coordinate. -/
def collarBarrier (κ r₀ : ℝ) (m : ℝ → Vec n) (p : KineticPoint n) : ℝ :=
  collarProfile κ r₀ (vecNormSq (p.position - m p.time))

/-- The gradient of a constant function vanishes. -/
theorem classicalGradient_const (c : ℝ) (x : Vec n) :
    classicalGradient (fun _ : Vec n => c) x = 0 := by
  ext i
  simp [classicalGradient]

/-- The Hessian of a constant function vanishes. -/
theorem sliceHessian_const (c : ℝ) (x : Vec n) :
    sliceHessian (fun _ : Vec n => c) x = 0 := by
  have hz : (fun y : Vec n => classicalGradient (fun _ : Vec n => c) y) =
      fun _ => (0 : Vec n) := by
    funext y
    exact classicalGradient_const c y
  ext i j
  simp only [sliceHessian, hz]
  simp

/-- `x ᵀ A x ≤ (tr A) |x|²` for positive semidefinite `A`. -/
theorem dotProduct_mulVec_le_trace_mul {A : Mat n} (hA : A.PosSemidef)
    (x : Vec n) :
    dotProduct x (A.mulVec x) ≤ A.trace * vecNormSq x := by
  let P := vecNormSq x • (1 : Mat n) - Matrix.vecMulVec x x
  have hP : P.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · apply Matrix.IsHermitian.ext
      intro i j
      simp only [P, star_trivial, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.vecMulVec_apply]
      by_cases h : i = j
      · subst h; simp
      · have h' : j ≠ i := fun e => h e.symm
        simp [h, h', mul_comm]
    · intro v
      have hcs := sq_vecDot_le_vecNormSq_mul_vecNormSq x v
      have e : dotProduct (star v) (P.mulVec v) =
          vecNormSq x * vecNormSq v - vecDot x v ^ 2 := by
        simp only [P, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Matrix.vecMulVec_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        simp [vecNormSq, vecDot, dotProduct, pow_two, mul_comm]
      rw [e]
      linarith
  have h1 := trace_mul_nonneg_of_posSemidef hA hP
  have h2 : (A * P).trace = A.trace * vecNormSq x - dotProduct x (A.mulVec x) := by
    simp only [P, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul]
    rw [mul_comm]
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
      Matrix.mulVec]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  linarith

/-- A lower Loewner bound gives `λ |x|² ≤ x ᵀ A x`. -/
theorem mul_vecNormSq_le_dotProduct_mulVec {A : Mat n} {lam : ℝ}
    (h : lam • (1 : Mat n) ≤ A) (x : Vec n) :
    lam * vecNormSq x ≤ dotProduct x (A.mulVec x) := by
  have h1 := Matrix.le_iff.mp h
  have h2 := h1.dotProduct_mulVec_nonneg x
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at h2
  have : dotProduct x x = vecNormSq x := rfl
  rw [this] at h2
  linarith

/-- The collar barrier is slice regular where the centre is differentiable and `y ≠ m(σ)`. -/
theorem isSliceRegularAt_collarBarrier (κ r₀ : ℝ) {m : ℝ → Vec n}
    {p : KineticPoint n} (hm : DifferentiableAt ℝ m p.time)
    (hS : 0 < vecNormSq (p.position - m p.time)) :
    IsSliceRegularAt (collarBarrier κ r₀ m) p := by
  refine ⟨?_, ?_, ?_⟩
  · have hS' : DifferentiableAt ℝ (fun t => vecNormSq (p.position - m t)) p.time := by
      have hfun : (fun t => vecNormSq (p.position - m t)) =
          fun t => ∑ i, (p.position i - m t i) ^ 2 := by
        funext t
        rw [vecNormSq_eq_sum_sq]
        rfl
      rw [hfun]
      refine DifferentiableAt.fun_sum (fun i _ => ?_)
      have : DifferentiableAt ℝ (fun t => m t i) p.time :=
        (differentiableAt_pi.mp hm) i
      exact (this.const_sub (p.position i)).pow 2
    exact ((contDiffAt_collarProfile κ r₀ hS).differentiableAt (by norm_num)).comp p.time hS'
  · exact (contDiffAt_collarProfile κ r₀ hS).comp p.position
      (contDiff_vecNormSq_sub (m p.time)).contDiffAt
  · exact (show ContDiffAt ℝ 2 (fun _ : Vec n => collarBarrier κ r₀ m p) p.velocity from
      contDiffAt_const)

end

/-- Pure algebra of the collar computation. -/
theorem collar_algebra {E κ ρ S X t g W' W'' : ℝ} (hρ : 0 < ρ) (hS : S = ρ ^ 2)
    (hW' : W' = -(E / (2 * ρ))) (hW'' : W'' = -(E / (4 * S)) * (κ - 1 / ρ)) :
    W' * (-2 * g) + (4 * W'' * X + 2 * W' * t) =
      E * (-κ * (X / S) - (t - X / S) / ρ + g / ρ) := by grind

section
variable {n : ℕ} {B : FullKineticCoefficient n} {b : Vec n → Vec n}

/-- The exact collar identity `L_ε w(d) = w'' e·Be - (w'/|y-m|)(tr B - e·Be) + w' m'·e`
with `w' = exp (-κ d)` and `w'' = -κ exp (-κ d)`; here `S = |y - m|²`, `X = x·Bx`,
`x = y - m`. -/
theorem viscousTransportedOperator_collarBarrier (ε : ℝ) {κ : ℝ} (hκ : κ ≠ 0) (r₀ : ℝ) {m : ℝ → Vec n}
    {m' : Vec n} {p : KineticPoint n} (hm : HasDerivAt m m' p.time)
    (hS : 0 < vecNormSq (p.position - m p.time)) :
    viscousTransportedOperator B b ε (collarBarrier κ r₀ m) p =
      Real.exp (-κ * (r₀ - Real.sqrt (vecNormSq (p.position - m p.time)))) *
        (-κ * (dotProduct (p.position - m p.time)
              ((B p.time p.position p.velocity).mulVec (p.position - m p.time)) /
            vecNormSq (p.position - m p.time)) -
          ((B p.time p.position p.velocity).trace -
              dotProduct (p.position - m p.time)
                ((B p.time p.position p.velocity).mulVec (p.position - m p.time)) /
                vecNormSq (p.position - m p.time)) /
            Real.sqrt (vecNormSq (p.position - m p.time)) +
          vecDot (p.position - m p.time) m' /
            Real.sqrt (vecNormSq (p.position - m p.time))) := by
  have hΨd := (contDiffAt_collarProfile κ r₀ hS).differentiableAt (by norm_num)
  have htime : kineticTimeDerivative (collarBarrier κ r₀ m) p =
      deriv (collarProfile κ r₀) (vecNormSq (p.position - m p.time)) *
        (-2 * ∑ i, (p.position i - m p.time i) * m' i) :=
    (hasDerivAt_comp_vecNormSq_sub_moving (Ψ := collarProfile κ r₀) p.position hm hΨd).deriv
  have hdiff : matrixContraction (B p.time p.position p.velocity)
      (diffusedHessian (collarBarrier κ r₀ m) p) =
      4 * deriv (deriv (collarProfile κ r₀)) (vecNormSq (p.position - m p.time)) *
        dotProduct (p.position - m p.time)
          ((B p.time p.position p.velocity).mulVec (p.position - m p.time)) +
      2 * deriv (collarProfile κ r₀) (vecNormSq (p.position - m p.time)) *
        (B p.time p.position p.velocity).trace := by
    rw [diffusedHessian_eq_sliceHessian]
    exact matrixContraction_sliceHessian_comp_vecNormSq_sub
      (Ψ := collarProfile κ r₀) (m := m p.time) (x := p.position)
      (contDiffAt_collarProfile κ r₀ hS) _
  have hgrad : kineticVelocityGradient (collarBarrier κ r₀ m) p = 0 :=
    classicalGradient_const (collarBarrier κ r₀ m p) p.velocity
  have hlap : ∑ i, kineticVelocityHessian (collarBarrier κ r₀ m) p i i = 0 := by
    have : kineticVelocityHessian (collarBarrier κ r₀ m) p = 0 :=
      sliceHessian_const (collarBarrier κ r₀ m p) p.velocity
    simp [this]
  rw [viscousTransportedOperator_apply, transportedForwardOperator_apply]
  simp only [fullKineticCoefficientAt_apply]
  rw [htime, hdiff, hgrad, hlap, deriv_collarProfile hκ r₀ hS,
    deriv_deriv_collarProfile hκ r₀ hS]
  have hρ : 0 < Real.sqrt (vecNormSq (p.position - m p.time)) := Real.sqrt_pos.mpr hS
  have hsum : ∑ i, (p.position i - m p.time i) * m' i = vecDot (p.position - m p.time) m' :=
    rfl
  have h0 : vecDot (b p.position) (0 : Vec n) = 0 := by simp [vecDot]
  rw [h0, hsum]
  have := collar_algebra
    (E := Real.exp (-κ * (r₀ - Real.sqrt (vecNormSq (p.position - m p.time)))))
    (κ := κ) (X := dotProduct (p.position - m p.time)
      ((B p.time p.position p.velocity).mulVec (p.position - m p.time)))
    (t := (B p.time p.position p.velocity).trace)
    (g := vecDot (p.position - m p.time) m') hρ (Real.sq_sqrt hS.le).symm rfl rfl
  simp only [mul_zero, add_zero]
  linarith

/-- The collar inequality `L_ε w(d) ≤ w'(d) (L_γ - λ κ)` with `w'(d) = exp (-κ d)`, where
`L_γ` bounds the speed `|m'|` of the centre and `λ I ≤ B`. -/
theorem viscousTransportedOperator_collarBarrier_le (ε : ℝ) {κ lam Lγ : ℝ} (hκ : 0 < κ) (hlam : 0 ≤ lam)
    (r₀ : ℝ) {m : ℝ → Vec n} {m' : Vec n} {p : KineticPoint n}
    (hm : HasDerivAt m m' p.time) (hm' : vecEuclideanNorm m' ≤ Lγ)
    (hS : 0 < vecNormSq (p.position - m p.time))
    (hB : lam • (1 : Mat n) ≤ B p.time p.position p.velocity) :
    viscousTransportedOperator B b ε (collarBarrier κ r₀ m) p ≤
      Real.exp (-κ * (r₀ - Real.sqrt (vecNormSq (p.position - m p.time)))) *
        (Lγ - lam * κ) := by
  rw [viscousTransportedOperator_collarBarrier ε hκ.ne' r₀ hm hS]
  set x := p.position - m p.time with hx
  set S := vecNormSq x with hSdef
  set A := B p.time p.position p.velocity with hA
  set X := dotProduct x (A.mulVec x) with hX
  have hρ := Real.sqrt_pos.mpr hS
  have hApsd : A.PosSemidef := by
    have h0 : (0 : Mat n) ≤ lam • (1 : Mat n) := by
      rw [Matrix.nonneg_iff_posSemidef]
      exact Matrix.PosSemidef.one.smul hlam
    exact Matrix.nonneg_iff_posSemidef.mp (h0.trans hB)
  have hX1 := mul_vecNormSq_le_dotProduct_mulVec hB x
  have hX2 := dotProduct_mulVec_le_trace_mul hApsd x
  have hXS : lam ≤ X / S := by rw [le_div_iff₀ hS]; exact hX1
  have hXt : X / S ≤ A.trace := by rw [div_le_iff₀ hS]; exact hX2
  have hg : vecDot x m' ≤ Real.sqrt S * Lγ := by
    calc vecDot x m' ≤ |vecDot x m'| := le_abs_self _
      _ ≤ vecEuclideanNorm x * vecEuclideanNorm m' :=
          abs_vecDot_le_vecEuclideanNorm_mul _ _
      _ ≤ Real.sqrt S * Lγ :=
          mul_le_mul_of_nonneg_left hm' (Real.sqrt_nonneg _)
  have hgρ : vecDot x m' / Real.sqrt S ≤ Lγ := by
    rw [div_le_iff₀ hρ]
    linarith
  have hEpos : 0 < Real.exp (-κ * (r₀ - Real.sqrt S)) := Real.exp_pos _
  have hb1 : -κ * (X / S) ≤ -κ * lam := by nlinarith
  have hb2 : -((A.trace - X / S) / Real.sqrt S) ≤ 0 := by
    have : 0 ≤ (A.trace - X / S) / Real.sqrt S := div_nonneg (by linarith) hρ.le
    linarith
  have hbracket : -κ * (X / S) - (A.trace - X / S) / Real.sqrt S +
      vecDot x m' / Real.sqrt S ≤ Lγ - lam * κ := by
    linarith
  exact mul_le_mul_of_nonneg_left hbracket hEpos.le

/-- The collar barrier is a supersolution: with `κ λ = 1 + L_γ` one has `L_ε w(d) ≤ 0`. -/
theorem viscousTransportedOperator_collarBarrier_nonpos (ε : ℝ) {κ lam Lγ : ℝ} (hκ : 0 < κ) (hlam : 0 ≤ lam)
    (hκlam : κ * lam = 1 + Lγ) (r₀ : ℝ) {m : ℝ → Vec n} {m' : Vec n}
    {p : KineticPoint n} (hm : HasDerivAt m m' p.time) (hm' : vecEuclideanNorm m' ≤ Lγ)
    (hS : 0 < vecNormSq (p.position - m p.time))
    (hB : lam • (1 : Mat n) ≤ B p.time p.position p.velocity) :
    viscousTransportedOperator B b ε (collarBarrier κ r₀ m) p ≤ 0 := by
  have h := viscousTransportedOperator_collarBarrier_le (b := b) ε hκ hlam r₀ hm hm' hS hB
  have hE := Real.exp_pos (-κ * (r₀ - Real.sqrt (vecNormSq (p.position - m p.time))))
  have : Lγ - lam * κ = -1 := by linarith
  rw [this] at h
  linarith
end

end

/-- The profile `w(t) = (1 - exp (-κ t))/κ`. -/
def barrierW (κ t : ℝ) : ℝ := (1 - Real.exp (-κ * t)) / κ

/-- The constant `κ = (1 + L_γ)/λ`. -/
def collarKappa (Lγ lam : ℝ) : ℝ := (1 + Lγ) / lam

section
variable {n : ℕ} (c : Vec n)

/-- The squared distance of the position from the moving centre `γ(σ) + c`. -/
def centreSq (γ : ℝ → Vec n) (p : KineticPoint n) : ℝ :=
  vecNormSq (p.position - (γ p.time + c))

/-- The closed collar region of the moving ball on the time slab `[a, b]`. -/
def collarClosed (r₀ dstar : ℝ) (γ : ℝ → Vec n) (a b : ℝ) :
    Set (KineticPoint n) :=
  movingClosedSlab (euclideanBall c r₀) γ a b ∩ {p | (r₀ - dstar) ^ 2 ≤ centreSq c γ p}

/-- The active part of the collar region on `[a, b)`. -/
def collarActive (r₀ dstar : ℝ) (γ : ℝ → Vec n) (a b : ℝ) :
    Set (KineticPoint n) :=
  movingActiveSlab (euclideanBall c r₀) γ a b ∩ {p | (r₀ - dstar) ^ 2 < centreSq c γ p}

/-- The scaled supersolution `FB * w(d)/w(d_*)`, with `d = r₀ - |y - γ(σ) - c|`. -/
def collarSupersolution (r₀ dstar Lγ lam FB : ℝ)
    (γ : ℝ → Vec n) (p : KineticPoint n) : ℝ :=
  FB / barrierW (collarKappa Lγ lam) dstar *
    collarBarrier (collarKappa Lγ lam) r₀ (fun t => γ t + c) p

end

/-- The profile `w` is positive on positive arguments. -/
theorem barrierW_pos {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t) : 0 < barrierW κ t := by
  unfold barrierW
  have : Real.exp (-κ * t) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith
  exact div_pos (by linarith) hκ

section
variable {n : ℕ} (c : Vec n)

/-- Continuity of the squared distance to the moving centre. -/
theorem continuous_centreSq {γ : ℝ → Vec n} (hγ : Continuous γ) :
    Continuous (centreSq c γ) := by
  have h1 : Continuous (fun p : KineticPoint n => p.position - (γ p.time + c)) :=
    continuous_position.sub ((hγ.comp continuous_time).add continuous_const)
  have : centreSq c γ = fun p => ∑ i, (p.position i - (γ p.time + c) i) ^ 2 := by
    funext p
    unfold centreSq
    rw [vecNormSq_eq_sum_sq]
    rfl
  rw [this]
  refine continuous_finsetSum _ (fun i _ => ?_)
  exact ((continuous_apply i).comp h1).pow 2

/-- Continuity of the collar barrier. -/
theorem continuous_collarBarrier (κ r₀ : ℝ) {γ : ℝ → Vec n}
    (hγ : Continuous γ) :
    Continuous (collarBarrier κ r₀ (fun t => γ t + c)) := by
  have h := continuous_centreSq c hγ
  unfold collarBarrier collarProfile
  have h' : Continuous (fun p : KineticPoint n => vecNormSq (p.position - (γ p.time + c))) := h
  fun_prop

/-- Continuity of the scaled collar supersolution. -/
theorem continuous_collarSupersolution (r₀ dstar Lγ lam FB : ℝ)
    {γ : ℝ → Vec n} (hγ : Continuous γ) :
    Continuous (collarSupersolution c r₀ dstar Lγ lam FB γ) :=
  continuous_const.mul (continuous_collarBarrier c _ r₀ hγ)

end

section
variable {n : ℕ} {c : Vec n}

/-- The collar barrier is nonnegative inside the closed ball. -/
theorem collarBarrier_nonneg {κ r₀ : ℝ} (hκ : 0 < κ) (hr₀ : 0 ≤ r₀)
    {γ : ℝ → Vec n} {p : KineticPoint n} (hS : centreSq c γ p ≤ r₀ ^ 2) :
    0 ≤ collarBarrier κ r₀ (fun t => γ t + c) p := by
  unfold collarBarrier collarProfile
  have h1 : Real.sqrt (vecNormSq (p.position - (γ p.time + c))) ≤ r₀ :=
    Real.sqrt_le_iff.mpr ⟨hr₀, hS⟩
  have h2 : Real.exp (-κ * (r₀ - Real.sqrt (vecNormSq (p.position - (γ p.time + c))))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  exact div_nonneg (by linarith) hκ.le

/-- On the inner edge of the collar the barrier equals `w(d_*)`. -/
theorem collarBarrier_inner {κ r₀ dstar : ℝ} (hd : dstar < r₀)
    {γ : ℝ → Vec n} {p : KineticPoint n} (hS : centreSq c γ p = (r₀ - dstar) ^ 2) :
    collarBarrier κ r₀ (fun t => γ t + c) p = barrierW κ dstar := by
  unfold collarBarrier collarProfile barrierW
  have h : vecNormSq (p.position - (γ p.time + c)) = (r₀ - dstar) ^ 2 := hS
  rw [h, Real.sqrt_sq (by linarith)]
  congr 3
  ring

/-- On the inner edge of the collar the supersolution equals `‖F‖`. -/
theorem collarSupersolution_inner {r₀ dstar Lγ lam FB : ℝ}
    (hd : dstar < r₀) (hκ : 0 < collarKappa Lγ lam) (hdpos : 0 < dstar)
    {γ : ℝ → Vec n} {p : KineticPoint n} (hS : centreSq c γ p = (r₀ - dstar) ^ 2) :
    collarSupersolution c r₀ dstar Lγ lam FB γ p = FB := by
  unfold collarSupersolution
  rw [collarBarrier_inner hd hS]
  have := (barrierW_pos hκ hdpos).ne'
  field_simp

end

end HypoellipticAleksandrov.KineticAleksandrov
