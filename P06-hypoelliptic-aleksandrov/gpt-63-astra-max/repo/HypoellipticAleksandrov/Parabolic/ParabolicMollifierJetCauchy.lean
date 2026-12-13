module

public import HypoellipticAleksandrov.Parabolic.WeakJetMollifier
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Topology.MetricSpace.Thickening
public import PDEFoundation.Sobolev.W1p.ConvexApprox.SmoothRepresentative

/-!
# Native-norm parabolic mollifier kernels

This module constructs normalized smooth compactly supported kernels on the
time--velocity carrier.  Their balls use the inherited finite-product
norm; no Euclidean metric instance is introduced here.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

/-- The outer radius of the `n`th native-norm parabolic mollifier. -/
def parabolicMollifierScale (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1)

/-- A smooth bump with inner radius half of, and outer radius equal to, the
native-norm mollifier scale. -/
def parabolicMollifierBump (d n : ℕ) :
    ContDiffBump (0 : TimeVelocity d) :=
  ⟨parabolicMollifierScale n / 2, parabolicMollifierScale n,
    by
      unfold parabolicMollifierScale
      positivity,
    by
      apply half_lt_self
      unfold parabolicMollifierScale
      positivity⟩

/-- The normalized native-norm mollifier against the product volume. -/
def parabolicMollifier (d n : ℕ) : TimeVelocity d → ℝ :=
  (parabolicMollifierBump d n).normed (volume : Measure (TimeVelocity d))

/-- The native-norm mollifier scales converge to zero. -/
theorem tendsto_parabolicMollifierScale_zero :
    Tendsto parabolicMollifierScale atTop (nhds 0) := (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (nhds 0))

section
variable (d n : ℕ)

/-- Each normalized native-norm mollifier is smooth. -/
theorem contDiff_parabolicMollifier :
    ContDiff ℝ ∞ (parabolicMollifier d n) := (parabolicMollifierBump d n).contDiff_normed

/-- Each normalized native-norm mollifier has compact topological support. -/
theorem hasCompactSupport_parabolicMollifier :
    HasCompactSupport (parabolicMollifier d n) := (parabolicMollifierBump d n).hasCompactSupport_normed

end

/-!
# Localization for native-norm parabolic mollifiers

This module turns compact-in-open geometry into eventual support localization
for the right parabolic mollifier.  It uses only the native product
metric on `TimeVelocity d` and has no coefficient or PDE content.
-/

end HypoellipticAleksandrov.Parabolic

/-!
# Strong convergence of parabolic mollification

This module proves the finite-exponent approximate-identity theorem for the
right convolution fixed by `WeakJetMollifier`.
-/

namespace HypoellipticAleksandrov.Parabolic.ParabolicW12Function

open MeasureTheory
open Filter
open scoped BigOperators ENNReal Topology

/-!
# Cauchy selected jets of parabolic mollifications

This module assembles the already established componentwise strong
convergence of a global selected weak jet into the finite selected smooth-jet
norm used by the parabolic Morrey program.
-/

theorem parabolicExponent_ne_top d :
    parabolicExponent d ≠ ⊤ := by
  simp [parabolicExponent]

end HypoellipticAleksandrov.Parabolic.ParabolicW12Function
