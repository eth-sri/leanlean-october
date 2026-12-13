module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Support
public import PDEFoundation.Sobolev.WeakDerivative.Product

/-!
# Representative-level `W^{1,p}`

This compatibility carrier stores concrete value and gradient representatives.
The later Banach carrier is the closed weak-gradient graph modulo a.e.
equality; the two layers intentionally serve different purposes.
-/

@[expose] public noncomputable section

open scoped ENNReal

namespace PDE

section
variable {d : ℕ}

/-- Scalar `L^p` membership on a restricted domain. -/
abbrev MemLpOn
    (U : Set (Vec d)) (p : ℝ≥0∞) (u : Vec d → ℝ) : Prop :=
  MeasureTheory.MemLp u p (volumeOn U)

/-- Coordinatewise gradient `L^p` membership, retained for exact LIH
compatibility. -/
def GradMemLpOn
    (U : Set (Vec d)) (p : ℝ≥0∞) (Du : Vec d → Vec d) : Prop :=
  ∀ i : Fin d, MemLpOn U p (fun x => Du x i)

end

/-- A concrete representative and a chosen coordinate weak gradient. -/
structure W1pFunction {d : ℕ} (U : Set (Vec d)) (p : ℝ≥0∞) where
  toFun : Vec d → ℝ
  grad : Vec d → Vec d
  memLp : MemLpOn U p toFun
  gradMemLp : GradMemLpOn U p grad
  hasWeakGradient : HasWeakGradientOn U toFun grad

instance {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞} :
    CoeFun (W1pFunction U p) (fun _ => Vec d → ℝ) where
  coe u := u.toFun

namespace W1pFunction

section
variable {d : ℕ}

variable {U : Set (Vec d)} {p : ℝ≥0∞}

variable (u : W1pFunction U p) (i : Fin d)

theorem hasWeakPartialDerivOn :
    HasWeakPartialDerivOn U i u.toFun (fun x => u.grad x i) :=
  u.hasWeakGradient i

theorem grad_memLp :
    MemLpOn U p (fun x => u.grad x i) :=
  u.gradMemLp i

end

end W1pFunction

end PDE

/-!
# Smooth functions on bounded Sobolev domains

This file packages globally `C¹` scalar functions as representative-level
`W^{1,p}` functions on bounded measurable domains. Compact support is not
required: continuity on the compact closure of the domain supplies uniform
bounds for the function and each coordinate of its classical gradient.

The stored weak gradient is exactly `classicalGradient`, so later smooth
approximation arguments can use the same gradient API as the quantitative
regularity estimates.
-/

open scoped ENNReal

namespace PDE

namespace W1pFunction

section
variable {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞}

/-- Package a globally `C¹` function as a `W^{1,p}` representative on a
bounded measurable domain. -/
def ofContDiffOnIsSobolevRegularDomain
    (hU : IsSobolevRegularDomain U) {f : Vec d → ℝ}
    (hf : ContDiff ℝ 1 f) : W1pFunction U p where
  toFun := f
  grad := classicalGradient f
  memLp := by
    have : MeasureTheory.IsFiniteMeasure (volumeOn U) :=
      hU.isFiniteMeasure_volumeOn
    have hfContinuous : Continuous f :=
      (hf.differentiable (by simp)).continuous
    have hclosureCompact : IsCompact (closure U) :=
      hU.isBoundedDomain.isBounded.isCompact_closure
    let C : ℝ :=
      Classical.choose
        (hclosureCompact.exists_bound_of_continuousOn
          hfContinuous.continuousOn)
    have hC : ∀ x ∈ closure U, ‖f x‖ ≤ C :=
      Classical.choose_spec
        (hclosureCompact.exists_bound_of_continuousOn
          hfContinuous.continuousOn)
    refine MeasureTheory.MemLp.of_bound
      (μ := volumeOn U) hfContinuous.aestronglyMeasurable C ?_
    rw [MeasureTheory.ae_restrict_iff' hU.measurableSet]
    exact Filter.Eventually.of_forall fun x hx =>
      hC x (subset_closure hx)
  gradMemLp := by
    have : MeasureTheory.IsFiniteMeasure (volumeOn U) :=
      hU.isFiniteMeasure_volumeOn
    have hclosureCompact : IsCompact (closure U) :=
      hU.isBoundedDomain.isBounded.isCompact_closure
    intro i
    have hgradContinuous :
        Continuous (fun x => classicalGradient f x i) := by
      simpa only [classicalGradient_apply] using
        (hf.continuous_fderiv (by simp)).clm_apply continuous_const
    let C : ℝ :=
      Classical.choose
        (hclosureCompact.exists_bound_of_continuousOn
          hgradContinuous.continuousOn)
    have hC :
        ∀ x ∈ closure U, ‖classicalGradient f x i‖ ≤ C :=
      Classical.choose_spec
        (hclosureCompact.exists_bound_of_continuousOn
          hgradContinuous.continuousOn)
    refine MeasureTheory.MemLp.of_bound
      (μ := volumeOn U) hgradContinuous.aestronglyMeasurable C ?_
    rw [MeasureTheory.ae_restrict_iff' hU.measurableSet]
    exact Filter.Eventually.of_forall fun x hx =>
      hC x (subset_closure hx)
  hasWeakGradient :=
    HasWeakGradientOn.of_contDiff hf

/-- Bounded open convex domains provide the bounded-domain smooth
`W^{1,p}` constructor. -/
def ofContDiffOnIsOpenBoundedConvexDomain
    (hU : IsOpenBoundedConvexDomain U) {f : Vec d → ℝ}
    (hf : ContDiff ℝ 1 f) : W1pFunction U p :=
  ofContDiffOnIsSobolevRegularDomain
    hU.isSobolevRegularDomain hf

end

end W1pFunction

end PDE

/-!
# Euclidean-gradient `L^p` representatives

The native gradient carrier `PDE.Vec d` has the finite-product supremum norm.
For Sobolev estimates, the gradient magnitude is instead the explicit
Euclidean norm `PDE.vecEuclideanNorm`.  This file transports native vector
fields to the internal Hilbert carrier and records the exact, factor-free
norm and `L^p` membership identities.

The coordinatewise predicate `PDE.GradMemLpOn` remains the compatibility
surface for existing developments.  Its equivalence with Hilbert-vector
`L^p` membership is exact and holds for every exponent.
-/

open scoped ENNReal

namespace PDE

open MeasureTheory

section
variable {d : ℕ}

/-- Reinterpret a native vector field in the internal Euclidean Hilbert
carrier. -/
def toHilbertVecField (F : Vec d → Vec d) :
    Vec d → HilbertVec d :=
  fun x => (F x).toHilbertVec

/-- The Hilbert norm of a lifted native field is exactly its explicit
Euclidean magnitude.  There is no dimension-dependent comparison factor. -/
theorem norm_toHilbertVecField_apply F
    (x : Vec d) :
    ‖toHilbertVecField F x‖ = vecEuclideanNorm (F x) :=
  (Vec.vecEuclideanNorm_eq_norm_toHilbertVec (F x)).symm

/-- The `L^p` seminorm of the Hilbert lift is exactly the scalar `L^p`
seminorm of the explicit Euclidean magnitude, for an a.e. strongly measurable
field. -/
theorem eLpNorm_toHilbertVecField_eq (μ : Measure (Vec d)) p
    F (hF : AEStronglyMeasurable F μ) :
    eLpNorm (toHilbertVecField F) p μ =
      eLpNorm (fun x => vecEuclideanNorm (F x)) p μ := by
  calc
    eLpNorm (toHilbertVecField F) p μ =
        eLpNorm (‖toHilbertVecField F ·‖) p μ :=
      (eLpNorm_norm (toHilbertVecField F)
        ((PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable hF)).symm
    _ = eLpNorm (fun x => vecEuclideanNorm (F x)) p μ := by
      apply eLpNorm_congr_ae
      exact Filter.Eventually.of_forall
        (norm_toHilbertVecField_apply F)

/-- Coordinatewise `L^p` membership of a native gradient is exactly
`L^p` membership of its Euclidean Hilbert lift. -/
theorem gradMemLpOn_iff_memLp_toHilbertVecField {U} {p}
    {Du : Vec d → Vec d} :
    GradMemLpOn U p Du ↔
      MemLp (toHilbertVecField Du) p (volumeOn U) := (memLp_piLp_iff
      (f := toHilbertVecField Du)
      (p := p) (μ := volumeOn U)).symm

end

namespace MemLpOn

/-- Promote a scalar representative on `U` to its quotient `L^p(U)` class. -/
def toScalarLp {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞} {u : Vec d → ℝ} (hu : MemLpOn U p u) :
    ScalarLp U p :=
  hu.toLp u

end MemLpOn

namespace GradMemLpOn

section
variable {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞} {Du : Vec d → Vec d}

/-- Promote a native gradient representative to Euclidean Hilbert-vector
`L^p(U)`. -/
def toHilbertVectorLp (hDu : GradMemLpOn U p Du) :
    HilbertVectorLp U p :=
  (gradMemLpOn_iff_memLp_toHilbertVecField.mp hDu).toLp
    (toHilbertVecField Du)

section
variable (hDu : GradMemLpOn U p Du)

/-- The Hilbert-vector quotient class agrees almost everywhere with the
lifted native gradient used to construct it. -/
theorem coeFn_toHilbertVectorLp :
    ⇑hDu.toHilbertVectorLp =ᵐ[volumeOn U] toHilbertVecField Du :=
  (gradMemLpOn_iff_memLp_toHilbertVecField.mp hDu).coeFn_toLp

end

end

end GradMemLpOn

end PDE

/-!
# Linear algebra for representative-level `W^{1,p}`

For `1 ≤ p`, every stored `L^p` value and gradient component is locally
integrable. The raw weak-derivative algebra therefore gives
`W1pFunction U p` its natural real module structure without adding
integrability assumptions to each operation.

The restriction `1 ≤ p` is analytically substantive: below that exponent the
stored `L^p` hypotheses do not imply the local integrability needed for
additivity of the distributional identities.
-/

open scoped ENNReal

namespace PDE

namespace W1pFunction

variable {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞}

section
variable [Fact (1 ≤ p)] (u : W1pFunction U p)

/-- The value representative of a `W1pFunction` is locally integrable with
respect to restricted volume when `1 ≤ p`. -/
theorem locallyIntegrable_toFun :
    MeasureTheory.LocallyIntegrable u.toFun (volumeOn U) :=
  u.memLp.locallyIntegrable Fact.out

/-- Every chosen gradient component of a `W1pFunction` is locally integrable
with respect to restricted volume when `1 ≤ p`. -/
theorem locallyIntegrable_grad i :
    MeasureTheory.LocallyIntegrable
      (fun x => u.grad x i) (volumeOn U) :=
  (u.gradMemLp i).locallyIntegrable Fact.out

end

instance [Fact (1 ≤ p)] : Sub (W1pFunction U p) where
  sub u v :=
    { toFun := u.toFun - v.toFun
      grad := u.grad - v.grad
      memLp := u.memLp.sub v.memLp
      gradMemLp := by
        intro i
        exact (u.gradMemLp i).sub (v.gradMemLp i)
      hasWeakGradient :=
        u.hasWeakGradient.sub v.hasWeakGradient
          u.locallyIntegrable_toFun v.locallyIntegrable_toFun
          u.locallyIntegrable_grad v.locallyIntegrable_grad }

section
variable [Fact (1 ≤ p)] (u v : W1pFunction U p)

@[simp]
theorem sub_toFun :
    (u - v).toFun = fun x => u x - v x :=
  rfl

@[simp]
theorem sub_grad :
    (u - v).grad = fun x => u.grad x - v.grad x :=
  rfl

end

end W1pFunction

end PDE
