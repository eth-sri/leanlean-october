module

public import HypoellipticAleksandrov.Parabolic.Jacobian
public import HypoellipticAleksandrov.Parabolic.ScalingMeasure
public import HypoellipticAleksandrov.Parabolic.WeakJetCutoff
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Selected parabolic smooth-jet norms

This module defines the selected smooth-jet `L^(d + 1)` norm used by the
parabolic Morrey program.  Its authoritative form is an `ENNReal` sum of the
value, time derivative, all velocity-gradient components, and all ordered
velocity-Hessian components.

## Main definitions

* `parabolicMorreyExponent` is the dimension-dependent excess
  `d / (d + 1)`.
* `parabolicSmoothJetELpNorm` is the authoritative extended-real selected-jet
  norm.
* `ParabolicSmoothJetMemLp` records componentwise finite `L^(d + 1)` norms.

## Main results

* Compactly supported `C²` functions satisfy `ParabolicSmoothJetMemLp`.
* `velocityGradient_pullbackScalar` gives the exact first-velocity scaling.

The module proves no Morrey, Poincare, Campanato, weak-jet, representative,
or PDE result.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

open MeasureTheory
open scoped ENNReal

open scoped BigOperators

/-!
# Derivative-only parabolic Morrey norms

This module records the raw `L^(d + 1)` norms of the time derivative and
ordered velocity-Hessian components used on the right-hand side of parabolic
Morrey dyadic estimates.  It also proves that these raw norms cannot increase
under restriction when the corresponding global `MemLp` certificates are
available.
-/

open Set

/-!
# Componentwise parabolic Morrey-norm scaling

This module records restricted `L^(d + 1)` scaling for the four selected
smooth scalar fields under positive parabolic affine pullback.  The primary
statements retain the inverse-Jacobian factor in `ENNReal`; real-valued
presentations are available only together with an explicit finiteness result.

There is deliberately no scaling statement for the full selected smooth jet:
its value, first-velocity, and second-order components have different factors.
-/

open Filter Function
open scoped Topology

/-!
This module fixes a normalized reference collar cutoff and derives its exact
selected-jet product estimate from the four restricted-component `MemLp`
certificates. It proves no Hölder, PDE, or representative theorem.
-/

theorem velocityHessian_tsupport_subset {d : ℕ} {i j}
    (eta : TimeVelocity d → Real) :
    tsupport (fun z => velocityHessian eta z i j) ⊆ tsupport eta := by
  have hsecond : tsupport (fderiv Real (fderiv Real eta)) ⊆ tsupport (fderiv Real eta) :=
    tsupport_fderiv_subset Real
  change closure (Function.support (fderiv Real (fderiv Real eta) · (0, Pi.single i 1) (0, Pi.single j 1))) ⊆ tsupport eta
  refine (closure_mono ?_).trans (hsecond.trans (tsupport_fderiv_subset Real))
  intro z hz
  rw [Function.mem_support] at hz ⊢
  intro hzero
  apply hz
  simp [hzero]

end HypoellipticAleksandrov.Parabolic
