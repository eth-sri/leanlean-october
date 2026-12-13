module
public import QuadraticSpectralComparison

@[expose] public section

set_option autoImplicit false
noncomputable section
open Finset InnerProductSpace
open scoped InnerProductSpace
namespace Montgomery.RationalMoment
open GuthMaynard.Improvement

/-- The literal finite quadratic large-value spectral inequality. The divisor witness,
both Gram positivities, continuous Schur norm, and the quadratic trace are discharged.
This uses the established comparison cutoff with plateau [1,4]. -/
theorem finite_quadratic_large_value_comparison (w : MathCollab.Density.ComparisonCutoff)
    {η : ℝ} (hη : 0 < η) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ N L : ℝ, 0 < N → N ≤ L →
      ∀ a : ℕ → ℂ, (∀ n ∈ amplifierSource N, ‖a n‖ ≤ 1) →
      ∀ (W : Finset ℝ) (V : ℝ), 0 ≤ V →
      (∀ t ∈ W, V ≤ ‖boundedPolynomial N a t‖) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      (L/(2*N))*(max (((W.card:ℝ)*V^2)/(A*(1+L)^η*(N+1))-D*L) 0)^2 ≤
        (Matrix.trace (cutoffCenteredMatrix w.toReflectionCutoff L W^2)).re := by
  exact finite_large_value_comparison_of w hη 2
    (fun L W => (Matrix.trace (cutoffCenteredMatrix w.toReflectionCutoff L W^2)).re)
    fun L W D r v M k _ hG hC hv hr hnorm hlevel => by
      have hspec := operator_finite_quadratic_comparison (EuclideanSpace.basisFun W ℂ)
        _ _ hG hC v hv (by simpa using hr) hnorm hlevel
      rw [(finite_matrix_operator_sub _ _).symm,← finite_matrix_operator_pow,
        finite_matrix_operator_trace] at hspec
      exact hspec


end Montgomery.RationalMoment
