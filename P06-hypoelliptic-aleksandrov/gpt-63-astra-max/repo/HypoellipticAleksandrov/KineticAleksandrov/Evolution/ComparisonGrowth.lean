module

public import HypoellipticAleksandrov.KineticAleksandrov.EvolutionProblem
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Pointwise maximum calculus for the viscous transported operator

For `0 ≤ ε` the viscous transported operator is
`L_ε = ∂σ + B : D_y² + b(y) · ∇_z + ε Δ_z`.  This module proves the pointwise
sign of `L_ε w` at a point where `w` is `C²` and is maximal among all nearby
points of no earlier time.  This is the pointwise step of the usual maximum
argument used for Proposition 2.1.  No derivative of any
moving boundary curve is involved.

## Main definitions

* `viscousTransportedOperator`: the operator `L_ε`.
* `sliceHessian`: the Hessian matrix of a scalar function on `PDE.Vec n`, in the
  project's gradient convention.

## Main results

* `viscousTransportedOperator_nonpos_of_future_localMax`.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Filter Set Matrix
open scoped MatrixOrder Topology

section
variable {n : ℕ}

/-- The viscous transported operator `L_ε u = ∂σ u + B : D_y² u + b(y) · ∇_z u + ε Δ_z u`
at a kinetic point `(σ, y, z)`; `ε = 0` is `transportedForwardOperator`. -/
def viscousTransportedOperator (B : FullKineticCoefficient n)
    (b : PDE.Vec n → PDE.Vec n) (ε : ℝ) (u : KineticPoint n → ℝ)
    (p : KineticPoint n) : ℝ :=
  transportedForwardOperator B b u p +
    ε * ∑ i, kineticVelocityHessian u p i i

/-- Unfolding of `viscousTransportedOperator`. -/
theorem viscousTransportedOperator_apply B
    b ε u
    (p : KineticPoint n) :
    viscousTransportedOperator B b ε u p =
      transportedForwardOperator B b u p +
        ε * ∑ i, kineticVelocityHessian u p i i :=
  rfl

/-- At `ε = 0` the viscous operator is the transported forward operator. -/
@[simp] theorem viscousTransportedOperator_zero
    B b
    u (p : KineticPoint n) :
    viscousTransportedOperator B b 0 u p = transportedForwardOperator B b u p := by
  simp [viscousTransportedOperator]

/-- The ambient raw-coordinate form `(σ, (y, z)) ↦ u ⟨σ, y, z⟩` of a function on
kinetic points. -/
def rawLift (u : KineticPoint n → ℝ) :
    ℝ × (PDE.Vec n × PDE.Vec n) → ℝ :=
  fun q => u ⟨q.1, q.2.1, q.2.2⟩

/-- The Hessian matrix of a scalar function of a native vector, indexed as
`D_i (D_j g)`. -/
def sliceHessian (g : PDE.Vec n → ℝ) (x : PDE.Vec n) : PDE.Mat n :=
  fun i j =>
    (fderiv ℝ (fun y : PDE.Vec n => PDE.classicalGradient g y) x
      (PDE.basisVec i)) j

/-- `diffusedHessian` is the Hessian of the diffused slice. -/
theorem diffusedHessian_eq_sliceHessian u
    (p : KineticPoint n) :
    diffusedHessian u p =
      sliceHessian (fun y => u ⟨p.time, y, p.velocity⟩) p.position :=
  rfl

/-- `kineticVelocityHessian` is the Hessian of the transported slice. -/
theorem kineticVelocityHessian_eq_sliceHessian u
    (p : KineticPoint n) :
    kineticVelocityHessian u p =
      sliceHessian (fun z => u ⟨p.time, p.position, z⟩) p.velocity :=
  rfl

section
variable {g : PDE.Vec n → ℝ} {x : PDE.Vec n}

section
variable (hg : ContDiffAt ℝ 2 g x)
include hg

/-- Entries of `sliceHessian` are second Fréchet derivatives. -/
theorem sliceHessian_apply_eq_sndFDeriv (i j : Fin n) :
    sliceHessian g x i j =
      fderiv ℝ (fderiv ℝ g) x (PDE.basisVec i) (PDE.basisVec j) := by
  have hsecond :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hdiff : ∀ j,
      DifferentiableAt ℝ (fderiv ℝ g · (PDE.basisVec j)) x := by
    intro j
    exact (hsecond.clm_apply (hasFDerivAt_const (PDE.basisVec j) x)).differentiableAt
  change (fderiv ℝ (fun y => fun j =>
      fderiv ℝ g y (PDE.basisVec j)) x (PDE.basisVec i)) j = _
  rw [fderiv_pi hdiff]
  simpa using congrArg (· (PDE.basisVec i))
    (hsecond.clm_apply (hasFDerivAt_const (PDE.basisVec j) x)).fderiv

/-- The quadratic form of `sliceHessian` is the second Fréchet derivative. -/
theorem sliceHessian_quadratic_eq
    (q : PDE.Vec n) :
    dotProduct q ((sliceHessian g x).mulVec q) =
      fderiv ℝ (fderiv ℝ g) x q q := by
  let H := fderiv ℝ (fderiv ℝ g) x
  change (∑ i : Fin n, q i * ∑ j : Fin n, sliceHessian g x i j * q j) = _
  simp_rw [sliceHessian_apply_eq_sndFDeriv hg]
  calc
    (∑ i : Fin n, q i * ∑ j : Fin n,
        H (PDE.basisVec i) (PDE.basisVec j) * q j) =
        ∑ i : Fin n, q i * H (PDE.basisVec i)
          (∑ j : Fin n, q j • PDE.basisVec j) := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      rw [map_sum]
      simp
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i : Fin n, q i * H (PDE.basisVec i) q := by
      rw [PDE.sum_smul_basisVec]
    _ = H (∑ i : Fin n, q i • PDE.basisVec i) q := by simp
    _ = H q q := by rw [PDE.sum_smul_basisVec]

/-- `sliceHessian` of a `C²` function is symmetric. -/
theorem sliceHessian_isSymm :
    (sliceHessian g x).IsSymm := by
  refine Matrix.IsSymm.ext ?_
  intro i j
  rw [sliceHessian_apply_eq_sndFDeriv hg, sliceHessian_apply_eq_sndFDeriv hg]
  exact (hg.isSymmSndFDerivAt (by norm_num)).eq (PDE.basisVec j) (PDE.basisVec i)

end

/-- A positive semidefinite coefficient contracts the Hessian at a local maximum
to a nonpositive number. -/
theorem matrixContraction_sliceHessian_nonpos_of_localMax {A : PDE.Mat n}
    (hg : ContDiffAt ℝ 2 g x) (hmax : IsLocalMax g x) (hA : A.PosSemidef) :
    matrixContraction A (sliceHessian g x) ≤ 0 := by
  have htrace :=
    trace_mul_nonneg_of_posSemidef hA (show (-sliceHessian g x).PosSemidef from by
        apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        · apply Matrix.IsHermitian.ext
          intro i j
          simp only [star_trivial]
          exact congrArg Neg.neg ((sliceHessian_isSymm hg).apply i j)
        · intro q
          rw [neg_mulVec, dotProduct_neg]
          change -dotProduct q ((sliceHessian g x).mulVec q) ≥ 0
          rw [sliceHessian_quadratic_eq hg q]
          refine neg_nonneg.mpr
            (HypoellipticAleksandrov.Parabolic.fderiv_fderiv_apply_nonpos_of_isLocalMax_affineLine_of_continuous hg ?_)
          have hmaxAtLineZero : IsLocalMax g (x + (0 : ℝ) • q) := by
            simpa using hmax
          exact hmaxAtLineZero.comp_continuous
            (g := fun r => x + r • q)
            (HypoellipticAleksandrov.Parabolic.hasDerivAt_affine_line_of_continuous x q 0).continuousAt)
  rw [matrixContraction_eq_trace_mul_of_isSymm A _ (sliceHessian_isSymm hg)]
  calc
    (A * sliceHessian g x).trace = -(A * (-sliceHessian g x)).trace := by simp
    _ ≤ 0 := neg_nonpos.mpr htrace

/-- The gradient of a differentiable function vanishes at a local maximum. -/
theorem classicalGradient_eq_zero_of_localMax
    (hg : DifferentiableAt ℝ g x) (hmax : IsLocalMax g x) :
    PDE.classicalGradient g x = 0 := by
  ext i
  change fderiv ℝ g x (PDE.basisVec i) = 0
  rw [hmax.hasFDerivAt_eq_zero hg.hasFDerivAt]
  rfl

end

end

/-- One-sided time calculus: if `f` is differentiable at `t₀` and `f t ≤ f t₀` for
all `t ≥ t₀` near `t₀`, then `deriv f t₀ ≤ 0`. -/
theorem deriv_nonpos_of_future_localMax {f : ℝ → ℝ} {t₀}
    (hf : DifferentiableAt ℝ f t₀) (hmax : ∀ᶠ t in 𝓝 t₀, t₀ ≤ t → f t ≤ f t₀) :
    deriv f t₀ ≤ 0 := by
  have hmaxOn : IsLocalMaxOn f (Ici t₀) t₀ := by
    show ∀ᶠ t in 𝓝[Ici t₀] t₀, f t ≤ f t₀
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hmax] with t ht hti
    exact ht hti
  have h := hmaxOn.hasFDerivWithinAt_nonpos hf.hasDerivAt.hasFDerivAt.hasFDerivWithinAt (by
    apply mem_posTangentConeAt_of_segment_subset
    intro t ht
    exact (segment_subset_Icc (by linarith : t₀ ≤ t₀ + 1) ht).1)
  simpa using h

/-- Anisotropic pointwise regularity used by the maximum argument: differentiable in
time, `C²` in the diffused coordinate and `C²` in the transported coordinate.  No
joint or mixed regularity, and in particular no second time derivative, is required. -/
structure IsSliceRegularAt {n : ℕ} (w : KineticPoint n → ℝ) (p : KineticPoint n) : Prop where
  /-- Differentiability of the time slice. -/
  time : DifferentiableAt ℝ (fun t => w ⟨t, p.position, p.velocity⟩) p.time
  /-- `C²` regularity of the diffused-coordinate slice. -/
  position : ContDiffAt ℝ 2 (fun y => w ⟨p.time, y, p.velocity⟩) p.position
  /-- `C²` regularity of the transported-coordinate slice. -/
  velocity : ContDiffAt ℝ 2 (fun z => w ⟨p.time, p.position, z⟩) p.velocity

section
variable {n : ℕ} {w : KineticPoint n → ℝ} {p : KineticPoint n}

/-- Joint `C²` regularity in raw coordinates gives slice regularity. -/
theorem IsSliceRegularAt.of_contDiffAt
    (hw : ContDiffAt ℝ 2 (rawLift w) (p.time, p.position, p.velocity)) :
    IsSliceRegularAt w p := by
  refine ⟨?_, ?_, ?_⟩
  · exact (ContDiffAt.comp
      p.time hw (contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const))).differentiableAt (by norm_num)
  · exact ContDiffAt.comp (g := rawLift w)
      p.position hw (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
  · exact ContDiffAt.comp (g := rawLift w)
      p.velocity hw (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))

/-- Local maximum along a continuous curve through `p`. -/
theorem eventually_future_curve
    (hmax : ∀ᶠ q in 𝓝 p, p.time ≤ q.time → w q ≤ w p)
    {α : Type} [TopologicalSpace α] {a : α} {c}
    (hc : Continuous c) (hca : c a = p) :
    ∀ᶠ x in 𝓝 a, p.time ≤ (c x).time → w (c x) ≤ w p := by
  have h : Tendsto c (𝓝 a) (𝓝 p) := by
    rw [← hca]
    exact hc.continuousAt.tendsto
  exact h.eventually hmax

end

/-- Pointwise sign of the viscous transported operator at a maximum over all nearby
points of no earlier time.  The point needs only the anisotropic slice regularity
and a positive semidefinite coefficient matrix. -/
theorem viscousTransportedOperator_nonpos_of_future_localMax {n}
    {B} {b} {ε}
    {w} {p : KineticPoint n}
    (hε : 0 ≤ ε)
    (hw : IsSliceRegularAt w p)
    (hmax : ∀ᶠ q in 𝓝 p, p.time ≤ q.time → w q ≤ w p)
    (hB : (B p.time p.position p.velocity).PosSemidef) :
    viscousTransportedOperator B b ε w p ≤ 0 := by
  have hzmax : IsLocalMax (fun z => w ⟨p.time, p.position, z⟩) p.velocity := by
    have := eventually_future_curve hmax (a := p.velocity)
      (KineticPoint.continuous_mk continuous_const continuous_const continuous_id) rfl
    filter_upwards [this] with z hz
    exact hz le_rfl
  have htime : kineticTimeDerivative w p ≤ 0 :=
    deriv_nonpos_of_future_localMax (hw.time)
      (eventually_future_curve hmax
        (KineticPoint.continuous_mk continuous_id continuous_const continuous_const) rfl)
  have hdiff : matrixContraction (B p.time p.position p.velocity) (diffusedHessian w p) ≤ 0 := by
    rw [diffusedHessian_eq_sliceHessian]
    refine matrixContraction_sliceHessian_nonpos_of_localMax
      hw.position ?_ hB
    have := eventually_future_curve hmax
      (KineticPoint.continuous_mk continuous_const continuous_id continuous_const) rfl
    filter_upwards [this] with y hy
    exact hy le_rfl
  have hgrad : kineticVelocityGradient w p = 0 := classicalGradient_eq_zero_of_localMax
      (hw.velocity.differentiableAt (by norm_num)) hzmax
  have hlap : ∑ i, kineticVelocityHessian w p i i ≤ 0 := by
    let g := fun w_1 => w { time := p.time, position := p.position, velocity := w_1 }
    have h := matrixContraction_sliceHessian_nonpos_of_localMax hw.velocity hzmax
      (Matrix.PosSemidef.one (n := Fin n) (R := ℝ))
    have hc : matrixContraction (1 : PDE.Mat n) (sliceHessian g p.velocity) =
        ∑ i, sliceHessian g p.velocity i i := by
      simp [matrixContraction, Matrix.one_apply]
    rw [hc] at h
    exact h
  rw [viscousTransportedOperator_apply, transportedForwardOperator_apply, hgrad]
  simp [PDE.vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
    fullKineticCoefficientAt_apply]
  have := mul_nonneg hε (neg_nonneg.mpr hlap)
  linarith

/-!
# Linearity of the viscous transported operator

The operator `L_ε` is linear on functions that are slice regular at the point
in the sense of `IsSliceRegularAt`.  These identities are used to apply the
maximum argument to differences of a solution and a barrier.
-/

section
variable {n : ℕ}

/-- Additivity of the classical gradient. -/
theorem classicalGradient_add {g h} {x : PDE.Vec n}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    PDE.classicalGradient (fun y => g y + h y) x =
      PDE.classicalGradient g x + PDE.classicalGradient h x := by
  ext i
  simp
  rw [fderiv_fun_add hg hh]
  rfl

/-- Homogeneity of the classical gradient. -/
theorem classicalGradient_const_mul {g} {x : PDE.Vec n} c
    (hg : DifferentiableAt ℝ g x) :
    PDE.classicalGradient (fun y => c * g y) x = c • PDE.classicalGradient g x := by
  ext i
  simp
  rw [fderiv_const_mul hg]
  rfl

/-- Additivity of `sliceHessian` for `C²` functions. -/
theorem sliceHessian_add {g h} {x : PDE.Vec n}
    (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) :
    sliceHessian (fun y => g y + h y) x = sliceHessian g x + sliceHessian h x := by
  ext i j
  rw [sliceHessian_apply_eq_sndFDeriv (hg.add hh), Matrix.add_apply,
    sliceHessian_apply_eq_sndFDeriv hg, sliceHessian_apply_eq_sndFDeriv hh]
  have hev : fderiv ℝ (fun y => g y + h y) =ᶠ[𝓝 x]
      fun y => fderiv ℝ g y + fderiv ℝ h y := by
    filter_upwards [hg.eventually (by norm_num), hh.eventually (by norm_num)] with y hgy hhy
    exact fderiv_add (hgy.differentiableAt (by norm_num)) (hhy.differentiableAt (by norm_num))
  rw [hev.fderiv_eq, fderiv_fun_add
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))]
  rfl

/-- Homogeneity of `sliceHessian` for `C²` functions. -/
theorem sliceHessian_const_mul {g} {x : PDE.Vec n} c
    (hg : ContDiffAt ℝ 2 g x) :
    sliceHessian (fun y => c * g y) x = c • sliceHessian g x := by
  ext i j
  rw [sliceHessian_apply_eq_sndFDeriv (contDiffAt_const.mul hg), Matrix.smul_apply,
    sliceHessian_apply_eq_sndFDeriv hg]
  have hev : fderiv ℝ (c * g ·) =ᶠ[𝓝 x] fun y => c • fderiv ℝ g y := by
    filter_upwards [hg.eventually (by norm_num)] with y hgy
    exact fderiv_const_mul (hgy.differentiableAt (by norm_num)) c
  rw [hev.fderiv_eq, fderiv_fun_const_smul
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))]
  simp

/-- Slice regularity is preserved by sums. -/
theorem IsSliceRegularAt.add {u v} {p : KineticPoint n}
    (hu : IsSliceRegularAt u p) (hv : IsSliceRegularAt v p) :
    IsSliceRegularAt (fun q => u q + v q) p :=
  ⟨hu.time.add hv.time, hu.position.add hv.position, hu.velocity.add hv.velocity⟩

/-- Slice regularity is preserved by constant multiples. -/
theorem IsSliceRegularAt.const_mul {u} {p : KineticPoint n}
    c (hu : IsSliceRegularAt u p) :
    IsSliceRegularAt (fun q => c * u q) p :=
  ⟨hu.time.const_mul c, contDiffAt_const.mul hu.position, contDiffAt_const.mul hu.velocity⟩

/-- Slice regularity is preserved by differences. -/
theorem IsSliceRegularAt.sub {u v} {p : KineticPoint n}
    (hu : IsSliceRegularAt u p) (hv : IsSliceRegularAt v p) :
    IsSliceRegularAt (fun q => u q - v q) p :=
  ⟨hu.time.sub hv.time, hu.position.sub hv.position, hu.velocity.sub hv.velocity⟩

/-- Slice regularity is preserved by negation. -/
theorem IsSliceRegularAt.neg {u} {p : KineticPoint n}
    (hu : IsSliceRegularAt u p) : IsSliceRegularAt (fun q => -u q) p :=
  ⟨hu.time.neg, hu.position.neg, hu.velocity.neg⟩

/-- Constants are slice regular. -/
theorem IsSliceRegularAt.const c (p : KineticPoint n) :
    IsSliceRegularAt (fun _ => c) p :=
  ⟨differentiableAt_const c, contDiffAt_const, contDiffAt_const⟩

/-- Additivity of `L_ε` at a slice-regular point. -/
theorem viscousTransportedOperator_add {B}
    {b} {ε} {u v} {p : KineticPoint n}
    (hu : IsSliceRegularAt u p) (hv : IsSliceRegularAt v p) :
    viscousTransportedOperator B b ε (fun q => u q + v q) p =
      viscousTransportedOperator B b ε u p + viscousTransportedOperator B b ε v p := by
  have ht : kineticTimeDerivative (fun q => u q + v q) p =
      kineticTimeDerivative u p + kineticTimeDerivative v p := deriv_fun_add hu.time hv.time
  have hpos : diffusedHessian (fun q => u q + v q) p =
      diffusedHessian u p + diffusedHessian v p := sliceHessian_add hu.position hv.position
  have hvel : kineticVelocityGradient (fun q => u q + v q) p =
      kineticVelocityGradient u p + kineticVelocityGradient v p :=
    classicalGradient_add (hu.velocity.differentiableAt (by norm_num))
      (hv.velocity.differentiableAt (by norm_num))
  have hhess : kineticVelocityHessian (fun q => u q + v q) p =
      kineticVelocityHessian u p + kineticVelocityHessian v p := by
    simp only [kineticVelocityHessian_eq_sliceHessian]
    exact sliceHessian_add hu.velocity hv.velocity
  rw [viscousTransportedOperator_apply, viscousTransportedOperator_apply,
    viscousTransportedOperator_apply, transportedForwardOperator_apply,
    transportedForwardOperator_apply, transportedForwardOperator_apply, ht, hpos, hvel, hhess]
  simp only [matrixContraction_add_right, PDE.vecDot, Pi.add_apply, mul_add,
    Finset.sum_add_distrib, Matrix.add_apply]
  ring

/-- Homogeneity of `L_ε` at a slice-regular point. -/
theorem viscousTransportedOperator_const_mul {B}
    {b} {ε} {u} {p : KineticPoint n}
    c (hu : IsSliceRegularAt u p) :
    viscousTransportedOperator B b ε (fun q => c * u q) p =
      c * viscousTransportedOperator B b ε u p := by
  have ht : kineticTimeDerivative (c * u ·) p = c * kineticTimeDerivative u p := by
    unfold kineticTimeDerivative
    simp
  have hpos : diffusedHessian (fun q => c * u q) p = c • diffusedHessian u p := sliceHessian_const_mul c hu.position
  have hvel : kineticVelocityGradient (fun q => c * u q) p = c • kineticVelocityGradient u p :=
    classicalGradient_const_mul c (hu.velocity.differentiableAt (by norm_num))
  have hhess : kineticVelocityHessian (c * u ·) p = c • kineticVelocityHessian u p := by
    simp only [kineticVelocityHessian_eq_sliceHessian]
    exact sliceHessian_const_mul c hu.velocity
  rw [viscousTransportedOperator_apply, viscousTransportedOperator_apply,
    transportedForwardOperator_apply, transportedForwardOperator_apply, ht, hpos, hvel, hhess]
  simp only [matrixContraction_smul_right, PDE.vecDot, Pi.smul_apply, smul_eq_mul,
    Matrix.smul_apply]
  have hs : ∑ i, b p.position i * (c * kineticVelocityGradient u p i) =
      c * ∑ i, b p.position i * kineticVelocityGradient u p i := by
    rw [Finset.mul_sum]
    grind
  rw [hs, ((Finset.mul_sum _ _ _).symm)]
  ring

end

/-!
# Comparison on compact regions

This module proves the abstract maximum argument behind
Proposition 2.1.  On a compact region `K` with an active part `D`
(on which `w` has anisotropic slice regularity and the viscous operator is signed),
a bound `w ≤ 0` on `K \ D` propagates to `K`.  Absolute coordinates are used: no
straightening of the moving boundary, hence no derivative of the boundary curve,
enters the argument.

## Main results

* `le_zero_of_strict_viscous_compact`: strictly positive operator version.
* `le_zero_of_viscous_nonneg_compact`: nonnegative operator version, proved by the
  tilt `w + δ (σ - T)`, where `T` bounds the times of the region.
-/

section
variable {n : ℕ}

/-- Maximum principle on a compact region, strict version. -/
theorem le_zero_of_strict_viscous_compact {B}
    {b} {ε} {K D : Set (KineticPoint n)}
    {w} (hε : 0 ≤ ε) (hKc : IsCompact K)
    (hwc : ContinuousOn w K)
    (hfut : ∀ p ∈ D, ∀ᶠ q in 𝓝 p, p.time ≤ q.time → q ∈ K)
    (hreg : ∀ p ∈ D, IsSliceRegularAt w p)
    (hB : ∀ p ∈ D, (B p.time p.position p.velocity).PosSemidef)
    (hpos : ∀ p ∈ D, 0 < viscousTransportedOperator B b ε w p)
    (hbdry : ∀ p ∈ K, p ∉ D → w p ≤ 0) :
    ∀ p ∈ K, w p ≤ 0 := by
  intro p₀ hp₀
  by_contra hneg'
  obtain ⟨p, hpK, hpmax⟩ := hKc.exists_isMaxOn ⟨p₀, hp₀⟩ hwc
  have hpD : p ∈ D := by
    by_contra h
    exact absurd (hbdry p hpK h) (not_le.mpr (lt_of_lt_of_le (not_le.mp hneg') (hpmax hp₀)))
  refine absurd
    (viscousTransportedOperator_nonpos_of_future_localMax hε (hreg p hpD) ?_ (hB p hpD))
    (not_le.mpr (hpos p hpD))
  filter_upwards [hfut p hpD] with q hq hqt using hpmax (hq hqt)

/-- The time coordinate has `L_ε (σ - T) = 1`. -/
theorem viscousTransportedOperator_time_sub B
    b ε T (p : KineticPoint n) :
    viscousTransportedOperator B b ε (fun q => q.time - T) p = 1 := by
  have hh : ∀ x : PDE.Vec n, sliceHessian (fun _ => p.time - T) x = 0 := by
    intro x
    have hz : (PDE.classicalGradient (fun _ => p.time - T)) =
        fun _ => (0 : PDE.Vec n) := by
      funext y
      ext i
      simp
    ext i j
    simp only [sliceHessian, hz]
    simp
  have hg : kineticVelocityGradient (·.time - T) p = 0 := by
    ext i
    simp [kineticVelocityGradient]
  rw [viscousTransportedOperator_apply, transportedForwardOperator_apply]
  have h1 : kineticTimeDerivative (·.time - T) p = 1 := by
    unfold kineticTimeDerivative
    simp
  have h2 : diffusedHessian (·.time - T) p = 0 := hh _
  have h3 : kineticVelocityHessian (·.time - T) p = 0 := hh _
  rw [h1, h2, h3, hg]
  simp [PDE.vecDot]

/-- The time coordinate `σ - T` is slice regular everywhere. -/
theorem isSliceRegularAt_time_sub T p :
    IsSliceRegularAt (fun q : KineticPoint n => q.time - T) p :=
  ⟨differentiableAt_id.sub_const T,
    show ContDiffAt ℝ 2 (fun _ => p.time - T) p.position from contDiffAt_const,
    show ContDiffAt ℝ 2 (fun _ => p.time - T) p.velocity from contDiffAt_const⟩

/-- Maximum principle on a compact region for a subsolution `L_ε w ≥ 0`. -/
theorem le_zero_of_viscous_nonneg_compact {B}
    {b} {ε} {K D : Set (KineticPoint n)}
    {w} {T} (hε : 0 ≤ ε) (hKc : IsCompact K)
    (hKT : ∀ p ∈ K, p.time ≤ T) (hwc : ContinuousOn w K)
    (hfut : ∀ p ∈ D, ∀ᶠ q in 𝓝 p, p.time ≤ q.time → q ∈ K)
    (hreg : ∀ p ∈ D, IsSliceRegularAt w p)
    (hB : ∀ p ∈ D, (B p.time p.position p.velocity).PosSemidef)
    (hsub : ∀ p ∈ D, 0 ≤ viscousTransportedOperator B b ε w p)
    (hbdry : ∀ p ∈ K, p ∉ D → w p ≤ 0) :
    ∀ p ∈ K, w p ≤ 0 := by
  have hregT := isSliceRegularAt_time_sub (n := n) T
  have key : ∀ δ : ℝ, 0 < δ → ∀ p ∈ K, w p + δ * (p.time - T) ≤ 0 := by
    intro δ hδ
    refine le_zero_of_strict_viscous_compact (b := b) hε hKc ?_ hfut ?_ hB ?_ ?_
    · exact hwc.add (continuous_const.mul (continuous_time.sub continuous_const)).continuousOn
    · intro p hp
      exact (hreg p hp).add ((hregT p).const_mul δ)
    · intro p hp
      rw [viscousTransportedOperator_add (hreg p hp) ((hregT p).const_mul δ),
        viscousTransportedOperator_const_mul δ (hregT p),
        viscousTransportedOperator_time_sub]
      have := hsub p hp
      linarith
    · intro p hp hpD
      have h1 := hbdry p hp hpD
      have h2 :=
        mul_nonpos_of_nonneg_of_nonpos hδ.le (sub_nonpos.mpr (hKT p hp))
      linarith
  intro p hp
  by_contra hneg'
  have hneg := not_le.mp hneg'
  have hTp := sub_nonneg.mpr (hKT p hp)
  have hδ : 0 < w p / (2 * (T - p.time + 1)) := by positivity
  have := key _ hδ p hp
  have hden : 0 < 2 * (T - p.time + 1) := by positivity
  have hmul : w p / (2 * (T - p.time + 1)) * (p.time - T) =
      -(w p * (T - p.time) / (2 * (T - p.time + 1))) := by
    field_simp
    ring
  rw [hmul] at this
  have hfrac : w p * (T - p.time) / (2 * (T - p.time + 1)) < w p := by
    rw [div_lt_iff₀ hden]
    nlinarith
  linarith

end

/-!
# Moving slabs and their bounded truncations

Geometry of the moving cylinder `{(σ, y, z) : y ∈ γ(σ) + Ω}` used by the comparison
theorems: closures of moving domains, compactness of bounded truncations of the closed
slab `a ≤ σ ≤ b`, and the one-sided neighbourhood property of the active part.
-/

section
variable {n : ℕ}

/-- The squared Euclidean size `|y|² + |z|²` of the spatial coordinates of a kinetic
point. -/
def radialSq (p : KineticPoint n) : ℝ :=
  PDE.vecNormSq p.position + PDE.vecNormSq p.velocity

/-- The closed moving slab `{a ≤ σ ≤ b, y ∈ closure (γ(σ) + Ω)}` (all `z`). -/
def movingClosedSlab (Ω : Set (PDE.Vec n)) (γ : ℝ → PDE.Vec n) (a b : ℝ) :
    Set (KineticPoint n) :=
  {p | a ≤ p.time ∧ p.time ≤ b ∧ p.position ∈ closure (movingDomain Ω γ p.time)}

/-- The active part `{a ≤ σ < b, y ∈ γ(σ) + Ω}` of the moving slab. -/
def movingActiveSlab (Ω : Set (PDE.Vec n)) (γ : ℝ → PDE.Vec n) (a b : ℝ) :
    Set (KineticPoint n) :=
  {p | a ≤ p.time ∧ p.time < b ∧ p.position ∈ movingDomain Ω γ p.time}

/-- A point of the closed moving cylinder lies in `movingClosedSlab` exactly when its
position is in the closure of the moving domain. -/
theorem mem_closure_movingDomain_iff {Ω} {γ}
    {σ} {y : PDE.Vec n} :
    y ∈ closure (movingDomain Ω γ σ) ↔ y - γ σ ∈ closure Ω := by
  have h : movingDomain Ω γ σ = Homeomorph.subRight (γ σ) ⁻¹' Ω := by
    rw [movingDomain, ← PDE.preimage_subRight_eq_translateSet]
    rfl
  rw [h, ← Homeomorph.preimage_closure]
  rfl

/-- Membership in the moving domain. -/
theorem mem_movingDomain_iff {Ω} {γ}
    {σ} {y : PDE.Vec n} : y ∈ movingDomain Ω γ σ ↔ y - γ σ ∈ Ω :=
  PDE.mem_translateSet_iff_sub_mem

/-- The set of kinetic points whose position lies in the moving domain is open. -/
theorem isOpen_setOf_mem_movingDomain {Ω} (hΩ : IsOpen Ω)
    {γ} (hγ : Continuous γ) :
    IsOpen {p : KineticPoint n | p.position ∈ movingDomain Ω γ p.time} := by
  have := hΩ.preimage (continuous_position.sub (hγ.comp continuous_time))
  convert this using 1
  ext p
  exact mem_movingDomain_iff

/-- The set of kinetic points whose position lies in the closure of the moving domain
is closed. -/
theorem isClosed_setOf_mem_closure_movingDomain {Ω}
    {γ} (hγ : Continuous γ) :
    IsClosed {p : KineticPoint n | p.position ∈ closure (movingDomain Ω γ p.time)} := by
  have := (isClosed_closure (s := Ω)).preimage (continuous_position.sub (hγ.comp continuous_time))
  convert this using 1
  ext p
  exact mem_closure_movingDomain_iff

/-- Continuity of `|y|² + |z|²`. -/
theorem continuous_radialSq : Continuous (@radialSq n) := by
  unfold radialSq PDE.vecNormSq PDE.vecDot
  have h1 : Continuous (@KineticPoint.position n) := continuous_position
  have h2 : Continuous (@KineticPoint.velocity n) := continuous_velocity
  fun_prop

/-- A closed set of kinetic points with bounded times has compact bounded truncations. -/
theorem isCompact_inter_radialSq {K : Set (KineticPoint n)} (hK : IsClosed K)
    {a b} (hKt : ∀ p ∈ K, a ≤ p.time ∧ p.time ≤ b) R :
    IsCompact (K ∩ {p | radialSq p ≤ R ^ 2}) := by
  let Kbig :=
    KineticPoint.homeomorphProd n ⁻¹'
      (Icc a b ×ˢ (Metric.closedBall (0 : PDE.Vec n) |R| ×ˢ Metric.closedBall (0 : PDE.Vec n) |R|))
  have hKbig : IsCompact Kbig :=
    (KineticPoint.homeomorphProd n).isCompact_preimage.mpr
      (isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  refine hKbig.of_isClosed_subset (hK.inter (isClosed_le continuous_radialSq continuous_const)) ?_
  intro p hp
  obtain ⟨hpK, hr⟩ := hp
  obtain ⟨hat, htb⟩ := hKt p hpK
  have hbound : ∀ x : PDE.Vec n, PDE.vecNormSq x ≤ R ^ 2 →
      x ∈ Metric.closedBall 0 |R| := by
    intro x hx
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (abs_nonneg R)]
    intro i
    exact abs_le_of_sq_le_sq (by rw [sq_abs]; exact (PDE.sq_apply_le_vecNormSq x i).trans hx) (abs_nonneg R)
  have hr' : radialSq p ≤ R ^ 2 := hr
  have hpos := PDE.vecNormSq_nonneg p.position
  have hvel := PDE.vecNormSq_nonneg p.velocity
  refine ⟨⟨hat, htb⟩, hbound p.position ?_, hbound p.velocity ?_⟩
  · unfold radialSq at hr'; linarith
  · unfold radialSq at hr'; linarith

section
variable {Ω : Set (PDE.Vec n)}

section
variable {γ : ℝ → PDE.Vec n} (hγ : Continuous γ)
include hγ

/-- The closed moving slab is closed. -/
theorem isClosed_movingClosedSlab a b : IsClosed (movingClosedSlab Ω γ a b) := by
  have h1 : IsClosed {p : KineticPoint n | a ≤ p.time} :=
    isClosed_le continuous_const continuous_time
  have h2 : IsClosed {p : KineticPoint n | p.time ≤ b} :=
    isClosed_le continuous_time continuous_const
  have := (h1.inter h2).inter (isClosed_setOf_mem_closure_movingDomain (Ω := Ω) hγ)
  convert this using 1
  ext p
  simp only [movingClosedSlab, mem_inter_iff, Set.mem_ofPred_eq]
  tauto

/-- Bounded truncations of the closed moving slab are compact. -/
theorem isCompact_movingClosedSlab_inter a b R :
    IsCompact (movingClosedSlab Ω γ a b ∩ {p | radialSq p ≤ R ^ 2}) :=
  isCompact_inter_radialSq (isClosed_movingClosedSlab hγ a b) (fun _ hp => ⟨hp.1, hp.2.1⟩) R

end

section
variable (hΩ : IsOpen Ω) {γ : ℝ → PDE.Vec n}
include hΩ

/-- The active part of the moving slab has the one-sided neighbourhood property. -/
theorem eventually_future_mem_movingClosedSlab (hγ : Continuous γ) {a b} {p : KineticPoint n}
    (hp : p ∈ movingActiveSlab Ω γ a b) :
    ∀ᶠ q in 𝓝 p, p.time ≤ q.time → q ∈ movingClosedSlab Ω γ a b := by
  obtain ⟨hat, htb, hpm⟩ := hp
  filter_upwards [(isOpen_setOf_mem_movingDomain hΩ hγ).mem_nhds hpm, (isOpen_lt continuous_time continuous_const).mem_nhds htb] with q hq1 hq2 hqt
  exact ⟨hat.trans hqt, hq2.le, subset_closure hq1⟩

/-- A point of the closed moving slab that is not in the active part lies on the
terminal face or the lateral frontier. -/
theorem mem_boundary_of_movingClosedSlab {a b} {p : KineticPoint n}
    (hp : p ∈ movingClosedSlab Ω γ a b) (hnot : p ∉ movingActiveSlab Ω γ a b) :
    p.time = b ∨ p.position ∈ frontier (movingDomain Ω γ p.time) := by
  obtain ⟨hat, htb, hpc⟩ := hp
  by_cases h1 : p.time < b
  · by_cases h2 : p.position ∈ movingDomain Ω γ p.time
    · exact absurd ⟨hat, h1, h2⟩ hnot
    · right
      rw [(isOpen_movingDomain hΩ p.time).frontier_eq]
      exact ⟨hpc, h2⟩
  · left
    exact le_antisymm htb (not_lt.mp h1)

end

end

end

/-!
# Derivatives of radial functions

Functions of the form `y ↦ Ψ(|y - m|²)` of a native vector, together with their
gradients, Hessians, and the time derivative along a moving centre `m(σ)`.  Working with
the squared distance `|y - m|²` avoids square roots until the explicit barrier is
written down.  These formulas supply the growth barrier `Φ` of
Proposition 2.1 and the collar barrier `w(d)` of
Proposition 2.1.
-/

section
variable {n : ℕ}

section
variable (m x : PDE.Vec n)

/-- The squared distance to a fixed centre has the expected derivative. -/
theorem hasFDerivAt_vecNormSq_sub :
    HasFDerivAt (fun y : PDE.Vec n => PDE.vecNormSq (y - m))
      (∑ i, (2 * (x i - m i)) • (ContinuousLinearMap.proj i : PDE.Vec n →L[ℝ] ℝ)) x := by
  have hfun : (fun y => PDE.vecNormSq (y - m)) =
      fun y => ∑ i, (y i - m i) ^ 2 := by
    funext y
    rw [PDE.vecNormSq_eq_sum_sq]
    rfl
  rw [hfun]
  apply HasFDerivAt.fun_sum
  intro i _
  have h1 : HasFDerivAt (· i - m i)
      (ContinuousLinearMap.proj i : PDE.Vec n →L[ℝ] ℝ) x :=
    (hasFDerivAt_apply i x).sub_const (m i)
  have h2 := h1.pow 2
  convert h2 using 1
  simp

end

section
variable {Ψ : ℝ → ℝ} {m x : PDE.Vec n}

/-- Gradient of a function of the squared distance. -/
theorem classicalGradient_comp_vecNormSq_sub
    (hΨ : DifferentiableAt ℝ Ψ (PDE.vecNormSq (x - m))) :
    PDE.classicalGradient (fun y => Ψ (PDE.vecNormSq (y - m))) x =
      fun i => 2 * deriv Ψ (PDE.vecNormSq (x - m)) * (x i - m i) := by
  have h : HasFDerivAt (fun y => Ψ (PDE.vecNormSq (y - m)))
      (deriv Ψ (PDE.vecNormSq (x - m)) • (∑ i, (2 * (x i - m i)) •
        (ContinuousLinearMap.proj i : PDE.Vec n →L[ℝ] ℝ))) x :=
    hΨ.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_vecNormSq_sub m x)
  ext i
  rw [PDE.classicalGradient_apply, h.fderiv]
  simp
  ring

section
variable (hΨ : ContDiffAt ℝ 2 Ψ (PDE.vecNormSq (x - m)))
include hΨ

/-- Hessian of a function of the squared distance. -/
theorem sliceHessian_comp_vecNormSq_sub (i j : Fin n) :
    sliceHessian (fun y => Ψ (PDE.vecNormSq (y - m))) x i j =
      4 * deriv (deriv Ψ) (PDE.vecNormSq (x - m)) * (x i - m i) * (x j - m j) +
        (if i = j then 2 * deriv Ψ (PDE.vecNormSq (x - m)) else 0) := by
  set S : PDE.Vec n → ℝ := fun y => PDE.vecNormSq (y - m) with hS
  have hSc : Continuous S := by
    have : S = fun y => ∑ i, (y i - m i) ^ 2 := by
      funext y
      simp [hS]
      rw [PDE.vecNormSq_eq_sum_sq]
      rfl
    rw [this]
    fun_prop
  have hSd :=
    hasFDerivAt_vecNormSq_sub m x
  have hΨ2 : HasDerivAt (deriv Ψ) (deriv (deriv Ψ) (S x)) (S x) := (((hΨ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)).hasDerivAt
  have hgrad : (fun y => PDE.classicalGradient (fun y => Ψ (S y)) y) =ᶠ[𝓝 x]
      fun y => fun k => 2 * deriv Ψ (S y) * (y k - m k) := by
    filter_upwards [hSc.continuousAt.eventually
      (hΨ.eventually (by norm_num))] with y hy
    exact classicalGradient_comp_vecNormSq_sub (hy.differentiableAt (by norm_num))
  have hfj : ∀ k : Fin n, ∃ L : PDE.Vec n →L[ℝ] ℝ,
      HasFDerivAt (fun y => 2 * deriv Ψ (S y) * (y k - m k)) L x ∧
        ∀ i, L (PDE.basisVec i) =
          4 * deriv (deriv Ψ) (S x) * (x i - m i) * (x k - m k) +
            (if i = k then 2 * deriv Ψ (S x) else 0) := by
    intro k
    refine ⟨_, (((hΨ2.comp_hasFDerivAt x hSd).const_mul 2).mul ((hasFDerivAt_apply k x).sub_const (m k))), ?_⟩
    intro i
    by_cases h : i = k
    · subst h; simp; ring
    · have h' : k ≠ i := fun e => h e.symm
      simp [h, h']; ring
  choose L hL hLe using hfj
  unfold sliceHessian
  rw [hgrad.fderiv_eq]
  rw [fderiv_pi (fun k => (hL k).differentiableAt)]
  simp [ContinuousLinearMap.pi_apply]
  rw [(hL j).fderiv, hLe]

/-- Contraction of a matrix with the Hessian of a function of the squared distance. -/
theorem matrixContraction_sliceHessian_comp_vecNormSq_sub (A : PDE.Mat n) :
    matrixContraction A (sliceHessian (fun y => Ψ (PDE.vecNormSq (y - m))) x) =
      4 * deriv (deriv Ψ) (PDE.vecNormSq (x - m)) * dotProduct (x - m) (A.mulVec (x - m)) +
        2 * deriv Ψ (PDE.vecNormSq (x - m)) * A.trace := by
  unfold matrixContraction
  simp_rw [sliceHessian_comp_vecNormSq_sub hΨ]
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · simp [dotProduct, Matrix.mulVec, Pi.sub_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  · simp only [Matrix.trace, Matrix.diag, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [Finset.sum_congr rfl (fun i _ => by ring : ∀ i ∈ Finset.univ,
      A i i * (2 * deriv Ψ (PDE.vecNormSq (x - m))) =
        2 * deriv Ψ (PDE.vecNormSq (x - m)) * A i i)]
    rw [← Finset.mul_sum]

/-- The Laplacian of a function of the squared distance. -/
theorem sum_diag_sliceHessian_comp_vecNormSq_sub :
    ∑ i, sliceHessian (fun y => Ψ (PDE.vecNormSq (y - m))) x i i =
      4 * deriv (deriv Ψ) (PDE.vecNormSq (x - m)) * PDE.vecNormSq (x - m) +
        2 * n * deriv Ψ (PDE.vecNormSq (x - m)) := by
  simp_rw [sliceHessian_comp_vecNormSq_sub hΨ]
  simp [ite_true, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [PDE.vecNormSq_eq_sum_sq, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [Pi.sub_apply]
    ring
  · ring

end

end

/-- Time derivative of a function of the squared distance to a moving centre. -/
theorem hasDerivAt_comp_vecNormSq_sub_moving {Ψ} {m}
    {m' : PDE.Vec n} {σ : ℝ} y (hm : HasDerivAt m m' σ)
    (hΨ : DifferentiableAt ℝ Ψ (PDE.vecNormSq (y - m σ))) :
    HasDerivAt (fun t => Ψ (PDE.vecNormSq (y - m t)))
      (deriv Ψ (PDE.vecNormSq (y - m σ)) * (-2 * ∑ i, (y i - m σ i) * m' i)) σ := by
  have hi : ∀ i, HasDerivAt (fun t => (y i - m t i) ^ 2)
      (2 * (y i - m σ i) * (-m' i)) σ := by
    intro i
    have h2 := (((hasDerivAt_pi.1 hm) i).const_sub (y i)).pow 2
    convert h2 using 1
    norm_num
  have e : -2 * ∑ i, (y i - m σ i) * m' i = ∑ i, 2 * (y i - m σ i) * -m' i := by
    rw [Finset.mul_sum]
    ring
  rw [e]
  exact hΨ.hasDerivAt.comp σ (by
      have hfun : (fun t => PDE.vecNormSq (y - m t)) = fun t => ∑ i, (y i - m t i) ^ 2 := by
        funext t
        rw [PDE.vecNormSq_eq_sum_sq]
        rfl
      rw [hfun]
      exact HasDerivAt.fun_sum (fun i _ => hi i))

end

/-!
# The growth barrier

The function `Φ(σ, y, z) = exp (C (T - σ)) (1 + |y|² + |z|²)` and the computation of
`L_ε Φ` for the viscous transported operator.  For the explicit constant
`C = 2 n (|Λ| + 1) + |b 0| + |L_b| + 1`, one has `L_ε Φ ≤ -Φ` for every
`0 ≤ ε ≤ 1`.  This is the Lyapunov inequality of Proposition 2.1,
here in absolute coordinates, where no derivative of the moving boundary enters.
-/

/-- The growth barrier `Φ(σ, y, z) = exp (C (T - σ)) (1 + |y|² + |z|²)`. -/
def growthBarrier {n : ℕ} (C T : ℝ) (p : KineticPoint n) : ℝ :=
  Real.exp (C * (T - p.time)) * (1 + radialSq p)

/-- The explicit growth constant, depending only on `d`, `Λ`, `|b 0|` and `L_b`. -/
def growthConstant (n : ℕ) (Lam b0 Lb : ℝ) : ℝ :=
  2 * n * (|Lam| + 1) + b0 + |Lb| + 1

/-- The growth barrier is positive. -/
theorem growthBarrier_pos {n} C T (p : KineticPoint n) :
    0 < growthBarrier C T p := by
  unfold growthBarrier
  have : 0 ≤ radialSq p := add_nonneg (PDE.vecNormSq_nonneg _) (PDE.vecNormSq_nonneg _)
  positivity

/-- The growth barrier dominates `1 + |y|² + |z|²` for `σ ≤ T`. -/
theorem one_add_radialSq_le_growthBarrier {n} {C T} (hC : 0 ≤ C) {p : KineticPoint n}
    (hp : p.time ≤ T) : 1 + radialSq p ≤ growthBarrier C T p := by
  unfold growthBarrier
  have h1 := by
    apply Real.one_le_exp
    exact mul_nonneg hC (sub_nonneg.mpr hp)
  have h2 : 0 ≤ 1 + radialSq p := by
    have : 0 ≤ radialSq p := add_nonneg (PDE.vecNormSq_nonneg _) (PDE.vecNormSq_nonneg _)
    linarith
  nlinarith

/-- Derivative of an affine function of the squared distance. -/
theorem deriv_affine_weight c a :
    deriv (fun s : ℝ => c * (a + s)) = fun _ => c := by simp

/-- The squared distance to a fixed point is smooth. -/
theorem contDiff_vecNormSq_sub {n} m :
    ContDiff ℝ 2 (fun y : PDE.Vec n => PDE.vecNormSq (y - m)) := by
  have : (fun y => PDE.vecNormSq (y - m)) = fun y => ∑ i, (y i - m i) ^ 2 := by
    funext y
    rw [PDE.vecNormSq_eq_sum_sq]
    rfl
  rw [this]
  exact ContDiff.sum fun i _ => ((contDiff_apply ℝ ℝ i).sub contDiff_const).pow 2

section
variable {n : ℕ} (C T : ℝ) (p : KineticPoint n)

/-- The growth barrier is slice regular everywhere. -/
theorem isSliceRegularAt_growthBarrier :
    IsSliceRegularAt (growthBarrier C T) p := by
  have hpos := by
    simpa using contDiff_vecNormSq_sub (0 : PDE.Vec n)
  refine ⟨?_, ?_, ?_⟩
  · have : DifferentiableAt ℝ (fun t => Real.exp (C * (T - t)) * (1 + radialSq p)) p.time := by
      fun_prop
    exact this
  · have h : ContDiff ℝ 2 (fun y =>
        Real.exp (C * (T - p.time)) * (1 + (PDE.vecNormSq y + PDE.vecNormSq p.velocity))) :=
      contDiff_const.mul (contDiff_const.add (hpos.add contDiff_const))
    exact h.contDiffAt
  · have h : ContDiff ℝ 2 (fun z =>
        Real.exp (C * (T - p.time)) * (1 + (PDE.vecNormSq p.position + PDE.vecNormSq z))) :=
      contDiff_const.mul (contDiff_const.add (contDiff_const.add hpos))
    exact h.contDiffAt

/-- The time derivative of the growth barrier. -/
theorem kineticTimeDerivative_growthBarrier :
    kineticTimeDerivative (growthBarrier C T) p =
      Real.exp (C * (T - p.time)) * (-C * (1 + radialSq p)) := by
  show deriv (fun r => Real.exp (C * (T - r)) * (1 + radialSq p)) p.time = _
  have h1 : HasDerivAt (fun r : ℝ => C * (T - r)) (C * (-1)) p.time :=
    ((hasDerivAt_id p.time).const_sub T).const_mul C
  rw [((h1.exp).mul_const (1 + radialSq p)).deriv]
  ring

/-- The `y`-slice of the growth barrier, as a function of `|y|²`. -/
theorem growthBarrier_positionSlice :
    (fun y => growthBarrier C T ⟨p.time, y, p.velocity⟩) =
      fun y => (fun s => Real.exp (C * (T - p.time)) *
        ((1 + PDE.vecNormSq p.velocity) + s)) (PDE.vecNormSq (y - 0)) := by
  funext y
  simp only [growthBarrier, radialSq, sub_zero]
  ring

/-- The `z`-slice of the growth barrier, as a function of `|z|²`. -/
theorem growthBarrier_velocitySlice :
    (fun z => growthBarrier C T ⟨p.time, p.position, z⟩) =
      fun z => (fun s => Real.exp (C * (T - p.time)) *
        ((1 + PDE.vecNormSq p.position) + s)) (PDE.vecNormSq (z - 0)) := by
  funext z
  simp only [growthBarrier, radialSq, sub_zero]
  ring

end

/-- Affine functions are smooth. -/
theorem contDiffAt_affine_weight c a s :
    ContDiffAt ℝ 2 (fun s : ℝ => c * (a + s)) s :=
  (contDiff_const.mul (contDiff_const.add contDiff_id)).contDiffAt

section
variable {n : ℕ}

/-- The viscous operator applied to the growth barrier. -/
theorem viscousTransportedOperator_growthBarrier B
    b ε C T (p : KineticPoint n) :
    viscousTransportedOperator B b ε (growthBarrier C T) p =
      Real.exp (C * (T - p.time)) *
        (-C * (1 + radialSq p) + 2 * (B p.time p.position p.velocity).trace +
          2 * PDE.vecDot (b p.position) p.velocity + 2 * ε * n) := by
  set E := Real.exp (C * (T - p.time)) with hE
  have hdiff : matrixContraction (B p.time p.position p.velocity) (diffusedHessian
      (growthBarrier C T) p) = 2 * E * (B p.time p.position p.velocity).trace := by
    rw [diffusedHessian_eq_sliceHessian, growthBarrier_positionSlice,
      matrixContraction_sliceHessian_comp_vecNormSq_sub
        (contDiffAt_affine_weight E (1 + PDE.vecNormSq p.velocity) _),
      deriv_affine_weight, deriv_const']
    simp
  have hgrad : kineticVelocityGradient (growthBarrier C T) p =
      fun i => 2 * E * (p.velocity i - (0 : PDE.Vec n) i) := by
    show PDE.classicalGradient (growthBarrier C T ⟨p.time, p.position, ·⟩)
      p.velocity = _
    rw [growthBarrier_velocitySlice,
      classicalGradient_comp_vecNormSq_sub
        ((contDiffAt_affine_weight E (1 + PDE.vecNormSq p.position) _).differentiableAt
          (by norm_num)),
      deriv_affine_weight]
  have hlap : ∑ i, kineticVelocityHessian (growthBarrier C T) p i i = 2 * n * E := by
    rw [kineticVelocityHessian_eq_sliceHessian, growthBarrier_velocitySlice,
      sum_diag_sliceHessian_comp_vecNormSq_sub
        (contDiffAt_affine_weight E (1 + PDE.vecNormSq p.position) _),
      deriv_affine_weight, deriv_const']
    simp
  rw [viscousTransportedOperator_apply, transportedForwardOperator_apply]
  simp only [fullKineticCoefficientAt_apply]
  rw [kineticTimeDerivative_growthBarrier, hdiff, hgrad, hlap]
  have hdot : PDE.vecDot (b p.position) (fun i => 2 * E * (p.velocity i - (0 : PDE.Vec n) i)) =
      2 * E * PDE.vecDot (b p.position) p.velocity := by
    unfold PDE.vecDot
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by simp; ring)
  rw [hdot]
  ring

/-- Linear growth of a Lipschitz drift in the Euclidean norm. -/
theorem vecEuclideanNorm_le_of_lipschitz {b : PDE.Vec n → PDE.Vec n} {Lb}
    (hb : ∀ y y', PDE.vecEuclideanNorm (b y - b y') ≤ Lb * PDE.vecEuclideanNorm (y - y'))
    y :
    PDE.vecEuclideanNorm (b y) ≤ PDE.vecEuclideanNorm (b 0) + |Lb| * PDE.vecEuclideanNorm y := by
  have h1 := hb y 0
  have h2 := by
    have := PDE.vecEuclideanNorm_add_le (b y - b 0) (b 0)
    simpa using this
  have h3 : Lb * PDE.vecEuclideanNorm (y - 0) ≤ |Lb| * PDE.vecEuclideanNorm y := by
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_right (le_abs_self Lb) (PDE.vecEuclideanNorm_nonneg _)
  linarith

/-- The trace of a matrix bounded above by `Λ I` is at most `n Λ`. -/
theorem trace_le_of_le_smul_one {A} {Lam}
    (h : A ≤ Lam • (1 : PDE.Mat n)) : A.trace ≤ n * Lam := by
  have h2 := (Matrix.le_iff.mp h).trace_nonneg
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one] at h2
  simp only [Fintype.card_fin, smul_eq_mul] at h2
  linarith

/-- The Lyapunov inequality `L_ε Φ ≤ -Φ` for the growth barrier with the explicit
constant, for every `0 ≤ ε ≤ 1`, at every kinetic point. -/
theorem viscousTransportedOperator_growthBarrier_le {B}
    {b} {ε Lam Lb} (hε1 : ε ≤ 1)
    (hBLam : ∀ σ y z, B σ y z ≤ Lam • (1 : PDE.Mat n))
    (hb : ∀ y y', PDE.vecEuclideanNorm (b y - b y') ≤ Lb * PDE.vecEuclideanNorm (y - y'))
    T p :
    viscousTransportedOperator B b ε
        (growthBarrier (growthConstant n Lam (PDE.vecEuclideanNorm (b 0)) Lb) T) p ≤
      -growthBarrier (growthConstant n Lam (PDE.vecEuclideanNorm (b 0)) Lb) T p := by
  rw [viscousTransportedOperator_growthBarrier]
  set E := Real.exp (growthConstant n Lam (PDE.vecEuclideanNorm (b 0)) Lb * (T - p.time)) with hE
  unfold growthConstant at hE
  have hEpos : 0 < E := Real.exp_pos _
  set b0 := PDE.vecEuclideanNorm (b 0) with hb0
  have hb0nn : 0 ≤ b0 := PDE.vecEuclideanNorm_nonneg _
  have htr := trace_le_of_le_smul_one (hBLam p.time p.position p.velocity)
  have hr := PDE.vecEuclideanNorm_sq p.velocity
  set s := PDE.vecEuclideanNorm p.position
  set r := PDE.vecEuclideanNorm p.velocity
  have hsn : 0 ≤ s := PDE.vecEuclideanNorm_nonneg _
  have hrn : 0 ≤ r := PDE.vecEuclideanNorm_nonneg _
  have hdot : PDE.vecDot (b p.position) p.velocity ≤ (b0 + |Lb| * s) * r := by
    calc PDE.vecDot (b p.position) p.velocity ≤ |PDE.vecDot (b p.position) p.velocity| :=
          le_abs_self _
      _ ≤ PDE.vecEuclideanNorm (b p.position) * r := PDE.abs_vecDot_le_vecEuclideanNorm_mul _ _
      _ ≤ (b0 + |Lb| * s) * r :=
          mul_le_mul_of_nonneg_right (vecEuclideanNorm_le_of_lipschitz hb _) hrn
  have hLn : 0 ≤ |Lb| := abs_nonneg _
  have hq : 1 ≤ 1 + radialSq p := by
    have : 0 ≤ radialSq p := add_nonneg (PDE.vecNormSq_nonneg _) (PDE.vecNormSq_nonneg _)
    linarith
  have hradial : radialSq p = s ^ 2 + r ^ 2 := by
    unfold radialSq
    rw [← PDE.vecEuclideanNorm_sq p.position, ← hr]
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
        2 * PDE.vecDot (b p.position) p.velocity + 2 * ε * n ≤ -(1 + radialSq p) := by
    nlinarith
  calc E * (-(2 * n * (|Lam| + 1) + b0 + |Lb| + 1) * (1 + radialSq p) +
        2 * (B p.time p.position p.velocity).trace +
          2 * PDE.vecDot (b p.position) p.velocity + 2 * ε * n)
      ≤ E * (-(1 + radialSq p)) := mul_le_mul_of_nonneg_left hkey hEpos.le
    _ = -(E * (1 + radialSq p)) := by ring

end

end HypoellipticAleksandrov.KineticAleksandrov
