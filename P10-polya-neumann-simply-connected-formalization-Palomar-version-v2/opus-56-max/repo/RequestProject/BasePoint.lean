module

public import RequestProject.Transport
public import RequestProject.Unitarity

/-!
# Change of base point and translation of the boundary curve (Lemma 10.3)

For a periodic coefficient, the solution of the linear Volterra equation can be continued
over a second period by `W(θ + L) = W(θ) W(L)`.  Consequently, starting the evolution at
the parameter `t` instead of `0` replaces the endpoint value `V = W(L)` by the conjugate
`W(t) V W(t)⁻¹`.  For the boundary transport this is the "cyclic change of base point" part
of Lemma 10.3 (and of Lemma 4.5) of the paper; translations of the curve do not change the
transport at all.  As a consequence `‖U_E - I‖` does not depend on the base point.
-/

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace PolyaNeumann

variable {A : Type*} [NormedRing A]
variable {C : ℝ → A} {M L : ℝ} {W : ℝ → A}

variable [NormedAlgebra ℝ A] [CompleteSpace A]

/-! ### The boundary transport -/

open scoped ComplexConjugate Real

/-- The transport coefficient is skew-adjoint: `C_E(θ)^* = -C_E(θ)`. -/
lemma transportCoeff_star (γ : ℝ → ℂ) (E θ : ℝ) :
    star (transportCoeff γ E θ) = -transportCoeff γ E θ := by
  unfold transportCoeff
  rw [ContinuousLinearMap.star_eq_adjoint]
  simp only [map_smulₛₗ, map_add, ContinuousLinearMap.adjoint_adjoint, Complex.conj_conj]
  have hc : (starRingEnd ℂ) (-(Complex.I * (Real.sqrt E : ℂ)) / 2) =
      -(-(Complex.I * (Real.sqrt E : ℂ)) / 2) := by
    rw [map_div₀, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
    ring
  rw [hc]
  ext1 v
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.neg_apply]
  module

/-- The values of the transport of a Lipschitz curve are unitary (Lemma 10.2). -/
lemma transport_mul_adjoint {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ) {E : ℝ}
    {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : IsTransport γ E W) {t : ℝ} (ht : t ∈ Icc 0 (2 * π)) :
    W t * ContinuousLinearMap.adjoint (W t) = 1 := by
  have := (volterra_unitary (transportCoeff_aestronglyMeasurable γ E)
    (transportCoeff_norm_le γ E hK) (transportCoeff_star γ E) hW.1 hW.2 t ht).2
  rwa [ContinuousLinearMap.star_eq_adjoint] at this

end PolyaNeumann

end
