module

public import HypoellipticAleksandrov.Ambient.MatrixContraction
public import HypoellipticAleksandrov.Coefficients.Ellipticity
public import HypoellipticAleksandrov.Measure.VaryingCenterIntervalUnion
public import HypoellipticAleksandrov.Parabolic.Derivatives
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.UrysohnsLemma

/-!
# Weak derivatives on time--velocity space

This module defines the representative-level anisotropic weak-derivative data
used for the time--velocity parabolic regularity surface.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

open MeasureTheory
open scoped ENNReal Topology

section
variable {d : ℕ}

/-- Product Lebesgue volume restricted to a time--velocity set. -/
abbrev timeVelocityVolumeOn (U : Set (TimeVelocity d)) :
    Measure (TimeVelocity d) :=
  (volume : Measure (TimeVelocity d)).restrict U

/-- Restricted-product-volume `L^p` membership on time--velocity space. -/
abbrev ParabolicMemLpOn (U : Set (TimeVelocity d)) (p : ℝ≥0∞)
    (f : TimeVelocity d → ℝ) : Prop :=
  MeasureTheory.MemLp f p (timeVelocityVolumeOn U)

/-- The distributional time derivative relation on a raw time--velocity set. -/
def HasWeakTimeDerivOn (U : Set (TimeVelocity d))
    (u du : TimeVelocity d → ℝ) : Prop :=
  ∀ φ : TimeVelocity d → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ →
    tsupport φ ⊆ U →
    (∫ z in U, u z * timeDerivative φ z ∂(volume : Measure (TimeVelocity d))) =
      -∫ z in U, du z * φ z ∂(volume : Measure (TimeVelocity d))

/-- The distributional derivative relation in one velocity coordinate on a raw
time--velocity set. -/
def HasWeakVelocityPartialDerivOn (U : Set (TimeVelocity d))
    (i : Fin d) (u dui : TimeVelocity d → ℝ) : Prop :=
  ∀ φ : TimeVelocity d → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ →
    tsupport φ ⊆ U →
    (∫ z in U, u z * velocityGradient φ z i
      ∂(volume : Measure (TimeVelocity d))) =
      -∫ z in U, dui z * φ z ∂(volume : Measure (TimeVelocity d))

end

/-- A representative-level anisotropic weak `W^{1,2,p}` jet on a raw
time--velocity set. -/
structure ParabolicW12Function (d : Nat) (U : Set (TimeVelocity d)) (p : ℝ≥0∞) where
  toFun : TimeVelocity d → ℝ
  timeDeriv : TimeVelocity d → ℝ
  velocityGrad : TimeVelocity d → PDE.Vec d
  velocityHessian : TimeVelocity d → PDE.Mat d
  memLp : ParabolicMemLpOn U p toFun
  timeDeriv_memLp : ParabolicMemLpOn U p timeDeriv
  velocityGrad_memLp : ∀ i : Fin d,
    ParabolicMemLpOn U p (fun z => velocityGrad z i)
  velocityHessian_memLp : ∀ i j : Fin d,
    ParabolicMemLpOn U p (fun z => velocityHessian z i j)
  hasWeakTimeDeriv : HasWeakTimeDerivOn U toFun timeDeriv
  hasWeakVelocityPartialDeriv : ∀ i : Fin d,
    HasWeakVelocityPartialDerivOn U i toFun (fun z => velocityGrad z i)
  hasWeakVelocitySecondPartialDeriv : ∀ i j : Fin d,
    HasWeakVelocityPartialDerivOn U j (fun z => velocityGrad z i)
      (fun z => velocityHessian z i j)

end HypoellipticAleksandrov.Parabolic

/-!
# Elementary locality for weak time--velocity derivatives

This module transports the raw weak-derivative predicates across restricted
domains and restricted-volume almost-everywhere representative changes.  It
also packages the corresponding local representative predicate.
-/

/-!
# Distributional uniqueness for weak time--velocity derivatives

This module proves uniqueness of locally integrable weak derivative
representatives on open time--velocity domains, and the resulting coherence
of the selected representatives in a parabolic weak jet.
-/

namespace HypoellipticAleksandrov.Parabolic

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ParabolicMemLpOn

/-- Restricted `L^p` membership with exponent at least one is locally
integrable on the underlying raw set. -/
theorem locallyIntegrableOn {d} {U}
    {p} {f : TimeVelocity d → ℝ}
    (hf : ParabolicMemLpOn U p f) (hp : 1 ≤ p) :
    LocallyIntegrableOn f U volume := locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable hp)

end ParabolicMemLpOn

namespace ParabolicW12Function

section
variable {d : ℕ}

variable {f : TimeVelocity d → ℝ} {i : Fin d}

theorem velocityGradient_contDiff_infty
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => velocityGradient f z i) := (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

theorem velocityGradient_hasCompactSupport
    (hf : HasCompactSupport f) :
    HasCompactSupport (fun z => velocityGradient f z i) := hf.fderiv_apply (𝕜 := ℝ)
    (0, Pi.single i 1)

end

end ParabolicW12Function

end HypoellipticAleksandrov.Parabolic

/-!
# Homogeneous weak parabolic equations

This module defines the almost-everywhere ellipticity and homogeneous forward
parabolic equation predicates for selected time--velocity weak jets, together
with their invariance under almost-everywhere changes of value representative.
-/

