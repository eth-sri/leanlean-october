module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Algebra.Star.Basic
public import RequestProject.TraceH1
@[expose] public section

noncomputable section

namespace PolyaNeumann

open Set MeasureTheory
open scoped Real InnerProductSpace ComplexConjugate

/-- The actual Helmholtz form operator on the shifted-energy H¹ space. -/
def h1HelmholtzForm (Ω : Set ℂ) (E : ℝ) : NeumannH1 Ω →L[ℂ] NeumannH1 Ω :=
  1 - ((E + 1 : ℝ) : ℂ) •
    ((ContinuousLinearMap.adjoint (h1Value Ω)).comp (h1Value Ω))

/-- Its inner product is the weak Neumann form minus the energy mass term. -/
theorem h1HelmholtzForm_inner (Ω : Set ℂ) (E : ℝ) (v u : NeumannH1 Ω) :
    ⟪v, h1HelmholtzForm Ω E u⟫_ℂ =
      (∑ i, ⟪h1Gradient Ω i v, h1Gradient Ω i u⟫_ℂ) -
        (E : ℂ) * ⟪h1Value Ω v, h1Value Ω u⟫_ℂ := by
  have key : ∀ (c : ℂ) (x : NeumannH1 Ω), ⟪v, c • x⟫_ℂ = c * ⟪v, x⟫_ℂ :=
    fun c x => by
      rw [Submodule.coe_inner, Submodule.coe_inner, Submodule.coe_smul, inner_smul_right]
  simp only [h1HelmholtzForm, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, inner_sub_right]
  rw [key, ContinuousLinearMap.adjoint_inner_right, h1_inner]
  push_cast
  ring

theorem h1HelmholtzForm_isSelfAdjoint (Ω : Set ℂ) (E : ℝ) :
    IsSelfAdjoint (h1HelmholtzForm Ω E) := by
  have hc : IsSelfAdjoint ((E + 1 : ℝ) : ℂ) := by
    simp [IsSelfAdjoint]
  have hId : IsSelfAdjoint (1 : NeumannH1 Ω →L[ℂ] NeumannH1 Ω) :=
    IsSelfAdjoint.one (NeumannH1 Ω →L[ℂ] NeumannH1 Ω)
  exact hId.sub
    (hc.smul (ContinuousLinearMap.isPositive_adjoint_comp_self (h1Value Ω)).isSelfAdjoint)

end PolyaNeumann
end
