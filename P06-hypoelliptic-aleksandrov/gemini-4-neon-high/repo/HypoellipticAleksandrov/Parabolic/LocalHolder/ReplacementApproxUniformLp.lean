module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import HypoellipticAleksandrov.Parabolic.Geometry
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.ContinuousMap.Compact

/-! # Local L2 convergence of continuous closed-cylinder limits

The ambient extension is used only to name the same continuous function on the closed
carrier. Uniform convergence there gives strong L2 convergence on every interior collar.
-/

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.Parabolic.LocalHolder
open Filter MeasureTheory Set
open scoped Topology

section
variable {d : ℕ} {K : Set (TimeVelocity d)} (V : C(K, ℝ))

/-- Extend a continuous closed-carrier function by zero to name its ambient values. -/
def continuousMapZeroExtension (z : TimeVelocity d) : ℝ := by
  classical
  exact if hz : z ∈ K then V ⟨z, hz⟩ else 0

/-- The ambient extension retains the prescribed continuous closed-carrier restriction. -/
theorem continuousOn_continuousMapZeroExtension : ContinuousOn (continuousMapZeroExtension V) K := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert V.continuous using 1
  funext z
  simp only [domRestrict_apply, continuousMapZeroExtension, dite_eq_left z.property]

end

end HypoellipticAleksandrov.Parabolic.LocalHolder
