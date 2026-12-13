module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ComparisonGrowth
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A bounded interval is a one-dimensional ball

For `d = 1` an admissible bounded interval `(lo, hi)` is the Euclidean ball with centre
`(lo + hi)/2` and radius `(hi - lo)/2`, and the Euclidean distance to the centre is the absolute
value of the scalar coordinate.  The distance `d = r₀ - |y - m|` to the lateral boundary of the
ball is the distance to the nearer of the two endpoints.  Consequently an admissible domain
other than `ℝ^d` is always a ball, and the ball barriers of (A.1) apply to it.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov

open Set

/-- The midpoint of the interval `(lo, hi)` as a point of `Vec 1`. -/
def intervalCentre (lo hi : ℝ) : PDE.Vec 1 := fun _ => (lo + hi) / 2

/-- The Euclidean norm on `Vec 1` is the absolute value of the coordinate. -/
theorem vecEuclideanNorm_vec_one (x : PDE.Vec 1) : PDE.vecEuclideanNorm x = |x 0| := by
  unfold PDE.vecEuclideanNorm
  rw [PDE.vecNormSq_eq_sum_sq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]

/-- A bounded interval is a Euclidean ball in `Vec 1`. -/
theorem oneDimensionalAxisBox_eq_euclideanBall {lo hi} (hlohi : lo < hi) :
    PDE.oneDimensionalAxisBox lo hi =
      PDE.euclideanBall (intervalCentre lo hi) ((hi - lo) / 2) := by
  ext x
  rw [PDE.mem_oneDimensionalAxisBox_iff,
    PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (by linarith), vecEuclideanNorm_vec_one]
  simp only [PDE.vecOneCoordinate, Pi.sub_apply, intervalCentre, mem_Ioo]
  grind

open Filter
open scoped Topology

/-!
# The collar profile `w(d)` as a function of the squared distance

For `κ > 0` and `r₀`, the profile `w(t) = (1 - exp (-κ t)) / κ` composed with the distance
`d = r₀ - √s` to the boundary, as a function of the squared distance `s = |y - m|²` from
the centre.  For `s > 0` the first two derivatives in `s` are
`W' = -exp (-κ d) / (2 √s)` and `W'' = -exp (-κ d) (κ - 1/√s) / (4 s)`.
-/

/-- The collar profile `w(r₀ - √s)` with `w(t) = (1 - exp (-κ t)) / κ`. -/
def collarProfile (κ r₀ s : ℝ) : ℝ :=
  (1 - Real.exp (-κ * (r₀ - Real.sqrt s))) / κ

section
variable {κ : ℝ} (hκ : κ ≠ 0) (r₀ : ℝ) {s : ℝ} (hs : 0 < s)
include hκ hs

/-- First derivative of the collar profile in the squared distance. -/
theorem hasDerivAt_collarProfile :
    HasDerivAt (collarProfile κ r₀) (-(Real.exp (-κ * (r₀ - Real.sqrt s)) /
      (2 * Real.sqrt s))) s := by
  refine (((hasDerivAt_const s (1 : ℝ)).sub
    ((((Real.hasDerivAt_sqrt hs.ne').const_sub r₀).const_mul (-κ)).exp)).div_const κ).congr_deriv ?_
  field_simp
  ring

/-- The first derivative of the collar profile. -/
theorem deriv_collarProfile :
    deriv (collarProfile κ r₀) s =
      -(Real.exp (-κ * (r₀ - Real.sqrt s)) / (2 * Real.sqrt s)) :=
  (hasDerivAt_collarProfile hκ r₀ hs).deriv

/-- Second derivative of the collar profile in the squared distance. -/
theorem hasDerivAt_collarProfile_deriv :
    HasDerivAt (deriv (collarProfile κ r₀))
      (-(Real.exp (-κ * (r₀ - Real.sqrt s)) / (4 * s)) * (κ - 1 / Real.sqrt s)) s := by
  have hsq := (Real.sqrt_pos.mpr hs).ne'
  have h1 := Real.hasDerivAt_sqrt hs.ne'
  refine ((((((h1.const_sub r₀).const_mul (-κ)).exp).div (h1.const_mul 2) (by positivity)).neg).congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds hs] with t ht
    exact deriv_collarProfile hκ r₀ ht)).congr_deriv ?_
  have hs2 := Real.sq_sqrt hs.le
  generalize Real.sqrt s = ρ at *
  subst hs2
  field_simp
  ring

end

/-- The collar profile is `C²` away from the centre. -/
theorem contDiffAt_collarProfile κ r₀ {s} (hs : 0 < s) :
    ContDiffAt ℝ 2 (collarProfile κ r₀) s := (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_id.sqrt hs.ne'))).exp).div_const κ

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Matrix
open scoped MatrixOrder

/-!
# The collar supersolution `w(d)`

Proposition 2.1: with `d = r₀ - |y - m(σ)|`, `κ = (1 + L_γ)/λ` and
`w(t) = (1 - exp (-κ t))/κ`, the function `(σ, y, z) ↦ w(d)` satisfies, for every
`ε ≥ 0` and wherever `y ≠ m(σ)` and `m` is differentiable,
`L_ε w(d) = w'' e·Be - (w'/|y-m|)(tr B - e·Be) + w' m'·e ≤ w'(L_γ - λκ) = -w' ≤ 0`.
Here `e = (y - m)/|y - m|`, and `m = γ + c` is the centre of the moving ball.
-/

section
variable {n : ℕ}

/-- The collar barrier `w(r₀ - |y - m(σ)|)`, independent of the transported coordinate. -/
def collarBarrier (κ r₀ : ℝ) (m : ℝ → PDE.Vec n) (p : KineticPoint n) : ℝ :=
  collarProfile κ r₀ (PDE.vecNormSq (p.position - m p.time))

/-- The gradient of a constant function vanishes. -/
theorem classicalGradient_const c x :
    PDE.classicalGradient (fun _ : PDE.Vec n => c) x = 0 := by
  ext i
  simp

/-- The Hessian of a constant function vanishes. -/
theorem sliceHessian_const c x :
    sliceHessian (fun _ : PDE.Vec n => c) x = 0 := by
  have hz : (PDE.classicalGradient (fun _ => c)) =
      fun _ => (0 : PDE.Vec n) := by
    funext y
    exact classicalGradient_const c y
  ext i j
  simp only [sliceHessian, hz]
  simp

/-- The collar barrier is slice regular where the centre is differentiable and `y ≠ m(σ)`. -/
theorem isSliceRegularAt_collarBarrier κ r₀ {m}
    {p : KineticPoint n} (hm : DifferentiableAt ℝ m p.time)
    (hS : 0 < PDE.vecNormSq (p.position - m p.time)) :
    IsSliceRegularAt (collarBarrier κ r₀ m) p := by
  refine ⟨?_, ?_, ?_⟩
  · refine ((contDiffAt_collarProfile κ r₀ hS).differentiableAt (by norm_num)).comp p.time ?_
    have hfun : (fun t => PDE.vecNormSq (p.position - m t)) =
        fun t => ∑ i, (p.position i - m t i) ^ 2 := by
      funext t
      rw [PDE.vecNormSq_eq_sum_sq]
      rfl
    rw [hfun]
    refine DifferentiableAt.fun_sum (fun i _ => ?_)
    have : DifferentiableAt ℝ (m · i) p.time :=
      (differentiableAt_pi.mp hm) i
    exact (this.const_sub (p.position i)).pow 2
  · exact (contDiffAt_collarProfile κ r₀ hS).comp p.position
      (contDiff_vecNormSq_sub (m p.time)).contDiffAt
  · exact show ContDiffAt ℝ 2 (fun _ => collarBarrier κ r₀ m p) p.velocity from
      contDiffAt_const

end

/-- Pure algebra of the collar computation. -/
theorem collar_algebra {E κ ρ S X t g W' W'' : ℝ} (hρ : 0 < ρ) (hS : S = ρ ^ 2)
    (hW' : W' = -(E / (2 * ρ))) (hW'' : W'' = -(E / (4 * S)) * (κ - 1 / ρ)) :
    W' * (-2 * g) + (4 * W'' * X + 2 * W' * t) =
      E * (-κ * (X / S) - (t - X / S) / ρ + g / ρ) := by
  subst hW' hW'' hS
  field_simp
  ring

section
variable {n : ℕ} {B : FullKineticCoefficient n} {b : PDE.Vec n → PDE.Vec n} (ε : ℝ)

/-- The exact collar identity `L_ε w(d) = w'' e·Be - (w'/|y-m|)(tr B - e·Be) + w' m'·e`
with `w' = exp (-κ d)` and `w'' = -κ exp (-κ d)`; here `S = |y - m|²`, `X = x·Bx`,
`x = y - m`. -/
theorem viscousTransportedOperator_collarBarrier {κ} (hκ : κ ≠ 0) r₀ {m}
    {m'} {p : KineticPoint n} (hm : HasDerivAt m m' p.time)
    (hS : 0 < PDE.vecNormSq (p.position - m p.time)) :
    viscousTransportedOperator B b ε (collarBarrier κ r₀ m) p =
      Real.exp (-κ * (r₀ - Real.sqrt (PDE.vecNormSq (p.position - m p.time)))) *
        (-κ * (dotProduct (p.position - m p.time)
              ((B p.time p.position p.velocity).mulVec (p.position - m p.time)) /
            PDE.vecNormSq (p.position - m p.time)) -
          ((B p.time p.position p.velocity).trace -
              dotProduct (p.position - m p.time)
                ((B p.time p.position p.velocity).mulVec (p.position - m p.time)) /
                PDE.vecNormSq (p.position - m p.time)) /
            Real.sqrt (PDE.vecNormSq (p.position - m p.time)) +
          PDE.vecDot (p.position - m p.time) m' /
            Real.sqrt (PDE.vecNormSq (p.position - m p.time))) := by
  have htime : kineticTimeDerivative (collarBarrier κ r₀ m) p =
      deriv (collarProfile κ r₀) (PDE.vecNormSq (p.position - m p.time)) *
        (-2 * ∑ i, (p.position i - m p.time i) * m' i) :=
    (hasDerivAt_comp_vecNormSq_sub_moving (Ψ := collarProfile κ r₀) p.position hm
      ((contDiffAt_collarProfile κ r₀ hS).differentiableAt (by norm_num))).deriv
  have hdiff : matrixContraction (B p.time p.position p.velocity)
      (diffusedHessian (collarBarrier κ r₀ m) p) =
      4 * deriv (deriv (collarProfile κ r₀)) (PDE.vecNormSq (p.position - m p.time)) *
        dotProduct (p.position - m p.time)
          ((B p.time p.position p.velocity).mulVec (p.position - m p.time)) +
      2 * deriv (collarProfile κ r₀) (PDE.vecNormSq (p.position - m p.time)) *
        (B p.time p.position p.velocity).trace := matrixContraction_sliceHessian_comp_vecNormSq_sub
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
    ((hasDerivAt_collarProfile_deriv hκ r₀ hS).deriv)]
  have hsum : ∑ i, (p.position i - m p.time i) * m' i = PDE.vecDot (p.position - m p.time) m' :=
    rfl
  have h0 : PDE.vecDot (b p.position) (0 : PDE.Vec n) = 0 := by simp [PDE.vecDot]
  rw [h0, hsum]
  have := collar_algebra
    (E := Real.exp (-κ * (r₀ - Real.sqrt (PDE.vecNormSq (p.position - m p.time)))))
    (κ := κ) (X := dotProduct (p.position - m p.time)
      ((B p.time p.position p.velocity).mulVec (p.position - m p.time)))
    (t := (B p.time p.position p.velocity).trace)
    (g := PDE.vecDot (p.position - m p.time) m') (Real.sqrt_pos.mpr hS) (Real.sq_sqrt hS.le).symm rfl rfl
  linarith

/-- The collar barrier is a supersolution: with `κ λ = 1 + L_γ` one has `L_ε w(d) ≤ 0`. -/
theorem viscousTransportedOperator_collarBarrier_nonpos {κ lam Lγ : ℝ} (hκ : 0 < κ) (hlam : 0 ≤ lam)
    (hκlam : κ * lam = 1 + Lγ) r₀ {m} {m'}
    {p} (hm : HasDerivAt m m' p.time) (hm' : PDE.vecEuclideanNorm m' ≤ Lγ)
    (hS : 0 < PDE.vecNormSq (p.position - m p.time))
    (hB : lam • (1 : PDE.Mat n) ≤ B p.time p.position p.velocity) :
    viscousTransportedOperator B b ε (collarBarrier κ r₀ m) p ≤ 0 := by
  have h :
    viscousTransportedOperator B b ε (collarBarrier κ r₀ m) p ≤
    Real.exp (-κ * (r₀ - Real.sqrt (PDE.vecNormSq (p.position - m p.time)))) *
      (Lγ - lam * κ) := by
    rw [viscousTransportedOperator_collarBarrier ε hκ.ne' r₀ hm hS]
    set x := p.position - m p.time with hx
    set S := PDE.vecNormSq x with hSdef
    set A := B p.time p.position p.velocity with hA
    set X := dotProduct x (A.mulVec x) with hX
    have hρ := Real.sqrt_pos.mpr hS
    have hApsd : A.PosSemidef := by
      have h0 : 0 ≤ lam • (1 : PDE.Mat n) := by
        rw [Matrix.nonneg_iff_posSemidef]
        exact Matrix.PosSemidef.one.smul hlam
      exact Matrix.nonneg_iff_posSemidef.mp (h0.trans hB)
    have hXS : lam * PDE.vecNormSq x ≤ dotProduct x (A.mulVec x) := by
      have h2 := (Matrix.le_iff.mp hB).dotProduct_mulVec_nonneg x
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul] at h2
      have : dotProduct x x = PDE.vecNormSq x := rfl
      rw [this] at h2
      linarith
    rw [← le_div_iff₀ hS] at hXS
    have hXt : dotProduct x (A.mulVec x) ≤ A.trace * PDE.vecNormSq x := by
      let P := PDE.vecNormSq x • (1 : PDE.Mat n) - Matrix.vecMulVec x x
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
          have hcs := PDE.sq_vecDot_le_vecNormSq_mul_vecNormSq x v
          have e : dotProduct (star v) (P.mulVec v) =
              PDE.vecNormSq x * PDE.vecNormSq v - PDE.vecDot x v ^ 2 := by
            simp only [P, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
              Matrix.vecMulVec_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
            simp [PDE.vecNormSq, PDE.vecDot, dotProduct, pow_two, mul_comm]
          linarith
      have h1 := trace_mul_nonneg_of_posSemidef hApsd hP
      have h2 : (A * P).trace = A.trace * PDE.vecNormSq x - dotProduct x (A.mulVec x) := by
        simp [P, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
          Matrix.trace_smul, smul_eq_mul]
        rw [mul_comm]
        congr 1
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
          Matrix.mulVec]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      linarith
    rw [← div_le_iff₀ hS] at hXt
    have hg : PDE.vecDot x m' ≤ Real.sqrt S * Lγ := by
      calc PDE.vecDot x m' ≤ |PDE.vecDot x m'| := le_abs_self _
        _ ≤ PDE.vecEuclideanNorm x * PDE.vecEuclideanNorm m' :=
            PDE.abs_vecDot_le_vecEuclideanNorm_mul _ _
        _ ≤ Real.sqrt S * Lγ :=
            mul_le_mul_of_nonneg_left hm' (Real.sqrt_nonneg _)
    have hgρ : PDE.vecDot x m' / Real.sqrt S ≤ Lγ := by
      rw [div_le_iff₀ hρ]
      linarith
    have hb1 : -κ * (X / S) ≤ -κ * lam := by nlinarith
    have hb2 : -((A.trace - X / S) / Real.sqrt S) ≤ 0 := by
      have : 0 ≤ (A.trace - X / S) / Real.sqrt S := div_nonneg (by linarith) hρ.le
      linarith
    exact mul_le_mul_of_nonneg_left (by
      linarith) (Real.exp_pos _).le
  have hE := Real.exp_pos (-κ * (r₀ - Real.sqrt (PDE.vecNormSq (p.position - m p.time))))
  have : Lγ - lam * κ = -1 := by linarith
  rw [this] at h
  linarith

end

/-!
# Geometry of the moving ball

Facts about `movingDomain (euclideanBall c r₀) γ σ`, the ball of radius `r₀` centred at
`γ(σ) + c`, and about Lipschitz and piecewise `C¹` curves, used by the collar barrier of
(A.1).
-/

section
variable {n : ℕ}

section
variable {c : PDE.Vec n} {r₀ : ℝ} {γ : ℝ → PDE.Vec n} {σ : ℝ} {y : PDE.Vec n}

/-- Membership in the moving ball: the centre of the ball at time `σ` is `γ σ + c`. -/
theorem mem_movingDomain_euclideanBall_iff :
    y ∈ movingDomain (PDE.euclideanBall c r₀) γ σ ↔
      PDE.vecNormSq (y - (γ σ + c)) < r₀ ^ 2 := by
  rw [mem_movingDomain_iff]
  change PDE.vecNormSq (y - γ σ - c) < r₀ ^ 2 ↔ _
  rw [sub_sub]

/-- Points of the closure of the moving ball have squared distance at most `r₀²`. -/
theorem vecNormSq_le_of_mem_closure_movingDomain
    (hy : y ∈ closure (movingDomain (PDE.euclideanBall c r₀) γ σ)) :
    PDE.vecNormSq (y - (γ σ + c)) ≤ r₀ ^ 2 := by
  have hsub : movingDomain (PDE.euclideanBall c r₀) γ σ ⊆
      {y : PDE.Vec n | PDE.vecNormSq (y - (γ σ + c)) ≤ r₀ ^ 2} := by
    intro y hy
    exact (mem_movingDomain_euclideanBall_iff.mp hy).le
  refine closure_minimal hsub ?_ hy
  refine isClosed_le ?_ continuous_const
  have : (fun y => PDE.vecNormSq (y - (γ σ + c))) =
      fun y => ∑ i, (y i - (γ σ + c) i) ^ 2 := by
    funext y
    rw [PDE.vecNormSq_eq_sum_sq]
    rfl
  rw [this]
  fun_prop

/-- Frontier points of the moving ball lie on the sphere. -/
theorem vecNormSq_eq_of_mem_frontier_movingDomain
    (hy : y ∈ frontier (movingDomain (PDE.euclideanBall c r₀) γ σ)) :
    PDE.vecNormSq (y - (γ σ + c)) = r₀ ^ 2 := by
  rw [(isOpen_movingDomain (PDE.isOpen_euclideanBall c r₀) σ).frontier_eq] at hy
  exact le_antisymm (vecNormSq_le_of_mem_closure_movingDomain hy.1) (not_lt.mp (fun h =>
    hy.2 (mem_movingDomain_euclideanBall_iff.mpr h)))

end

/-- A Euclidean-Lipschitz curve has derivative of Euclidean norm at most the Lipschitz
constant. -/
theorem vecEuclideanNorm_le_of_hasDerivAt_lipschitz {γ}
    {γ' : PDE.Vec n} {σ Lγ} (hLγ : 0 ≤ Lγ) (hγ : HasDerivAt γ γ' σ)
    (hL : ∀ s t, PDE.vecEuclideanNorm (γ s - γ t) ≤ Lγ * |s - t|) :
    PDE.vecEuclideanNorm γ' ≤ Lγ := by
  have hφ : HasDerivAt (fun x => PDE.vecDot γ' (γ x)) (PDE.vecDot γ' γ') σ := HasDerivAt.fun_sum (fun i _ => ((hasDerivAt_pi.1 hγ) i).const_mul (γ' i))
  have hbound := hφ.le_of_lip' (mul_nonneg (PDE.vecEuclideanNorm_nonneg _) hLγ) (by
    refine Filter.Eventually.of_forall (fun x => ?_)
    have h1 : PDE.vecDot γ' (γ x) - PDE.vecDot γ' (γ σ) = PDE.vecDot γ' (γ x - γ σ) := by
      unfold PDE.vecDot
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by simp [mul_sub])
    rw [h1, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |PDE.vecDot γ' (γ x - γ σ)| ≤
          PDE.vecEuclideanNorm γ' * PDE.vecEuclideanNorm (γ x - γ σ) :=
            PDE.abs_vecDot_le_vecEuclideanNorm_mul _ _
      _ ≤ PDE.vecEuclideanNorm γ' * (Lγ * |x - σ|) :=
            mul_le_mul_of_nonneg_left (hL x σ) (PDE.vecEuclideanNorm_nonneg _)
      _ = PDE.vecEuclideanNorm γ' * Lγ * |x - σ| := by ring)
  rw [Real.norm_eq_abs] at hbound
  have hsq : PDE.vecDot γ' γ' = PDE.vecEuclideanNorm γ' ^ 2 := by
    rw [PDE.vecEuclideanNorm_sq]
    rfl
  rw [hsq, abs_of_nonneg (sq_nonneg _)] at hbound
  by_cases h0 : PDE.vecEuclideanNorm γ' = 0
  · rw [h0]; exact hLγ
  · nlinarith

end

/-!
# The collar region and the scaled supersolution

Definitions for the collar comparison of (A.1): the profile
`w(t) = (1 - exp (-κ t))/κ`, the collar region `{r₀ - d_* ≤ |y - m(σ)| ≤ r₀}` of the moving
ball, and the supersolution `‖F‖ w(d)/w(d_*)` with `m = γ + c`.
-/

/-- The profile `w(t) = (1 - exp (-κ t))/κ`. -/
def barrierW (κ t : ℝ) : ℝ := (1 - Real.exp (-κ * t)) / κ

/-- The constant `κ = (1 + L_γ)/λ`. -/
def collarKappa (Lγ lam : ℝ) : ℝ := (1 + Lγ) / lam

section
variable {n : ℕ}

/-- The squared distance of the position from the moving centre `γ(σ) + c`. -/
def centreSq (c : PDE.Vec n) (γ : ℝ → PDE.Vec n) (p : KineticPoint n) : ℝ :=
  PDE.vecNormSq (p.position - (γ p.time + c))

/-- The closed collar region of the moving ball on the time slab `[a, b]`. -/
def collarClosed (c : PDE.Vec n) (r₀ dstar : ℝ) (γ : ℝ → PDE.Vec n) (a b : ℝ) :
    Set (KineticPoint n) :=
  movingClosedSlab (PDE.euclideanBall c r₀) γ a b ∩ {p | (r₀ - dstar) ^ 2 ≤ centreSq c γ p}

/-- The active part of the collar region on `[a, b)`. -/
def collarActive (c : PDE.Vec n) (r₀ dstar : ℝ) (γ : ℝ → PDE.Vec n) (a b : ℝ) :
    Set (KineticPoint n) :=
  movingActiveSlab (PDE.euclideanBall c r₀) γ a b ∩ {p | (r₀ - dstar) ^ 2 < centreSq c γ p}

/-- The scaled supersolution `FB * w(d)/w(d_*)`, with `d = r₀ - |y - γ(σ) - c|`. -/
def collarSupersolution (c : PDE.Vec n) (r₀ dstar Lγ lam FB : ℝ)
    (γ : ℝ → PDE.Vec n) (p : KineticPoint n) : ℝ :=
  FB / barrierW (collarKappa Lγ lam) dstar *
    collarBarrier (collarKappa Lγ lam) r₀ (fun t => γ t + c) p

end

/-- The profile `w` is positive on positive arguments. -/
theorem barrierW_pos {κ t} (hκ : 0 < κ) (ht : 0 < t) : 0 < barrierW κ t := by
  have : Real.exp (-κ * t) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith
  exact div_pos (by linarith) hκ

section
variable {n : ℕ}

section
variable (c : PDE.Vec n)

/-- Continuity of the squared distance to the moving centre. -/
theorem continuous_centreSq {γ} (hγ : Continuous γ) :
    Continuous (centreSq c γ) := by
  have : centreSq c γ = fun p => ∑ i, (p.position i - (γ p.time + c) i) ^ 2 := by
    funext p
    unfold centreSq
    rw [PDE.vecNormSq_eq_sum_sq]
    rfl
  rw [this]
  refine continuous_finsetSum _ (fun i _ => ?_)
  exact ((continuous_apply i).comp
    (continuous_position.sub ((hγ.comp continuous_time).add continuous_const))).pow 2

/-- Continuity of the scaled collar supersolution. -/
theorem continuous_collarSupersolution r₀ dstar Lγ lam FB
    {γ} (hγ : Continuous γ) :
    Continuous (collarSupersolution c r₀ dstar Lγ lam FB γ) :=
  continuous_const.mul (by
      unfold collarBarrier collarProfile
      have h' : Continuous (fun p : KineticPoint n => PDE.vecNormSq (p.position - (γ p.time + c))) :=
        continuous_centreSq c hγ
      fun_prop)

end

/-- The collar barrier is nonnegative inside the closed ball. -/
theorem collarBarrier_nonneg {c} {κ r₀} (hκ : 0 < κ) (hr₀ : 0 ≤ r₀)
    {γ} {p : KineticPoint n} (hS : centreSq c γ p ≤ r₀ ^ 2) :
    0 ≤ collarBarrier κ r₀ (fun t => γ t + c) p := by
  have h1 : Real.sqrt (PDE.vecNormSq (p.position - (γ p.time + c))) ≤ r₀ :=
    Real.sqrt_le_iff.mpr ⟨hr₀, hS⟩
  have h2 : Real.exp (-κ * (r₀ - Real.sqrt (PDE.vecNormSq (p.position - (γ p.time + c))))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  exact div_nonneg (by linarith) hκ.le

/-- On the inner edge of the collar the supersolution equals `‖F‖`. -/
theorem collarSupersolution_inner {c} {r₀ dstar Lγ lam FB}
    (hd : dstar < r₀) (hκ : 0 < collarKappa Lγ lam) (hdpos : 0 < dstar)
    {γ} {p : KineticPoint n} (hS : centreSq c γ p = (r₀ - dstar) ^ 2) :
    collarSupersolution c r₀ dstar Lγ lam FB γ p = FB := by
  unfold collarSupersolution
  rw [show collarBarrier (collarKappa Lγ lam) r₀ (γ · + c) p = barrierW (collarKappa Lγ lam) dstar from by
      unfold collarBarrier collarProfile barrierW
      have h : PDE.vecNormSq (p.position - (γ p.time + c)) = (r₀ - dstar) ^ 2 := hS
      rw [h, Real.sqrt_sq (by linarith)]
      congr 3
      ring]
  have := (barrierW_pos hκ hdpos).ne'
  field_simp

end

end HypoellipticAleksandrov.KineticAleksandrov
