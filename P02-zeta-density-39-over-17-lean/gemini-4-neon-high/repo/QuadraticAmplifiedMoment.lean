module
public import QuadraticScalarMass

@[expose] public section

set_option autoImplicit false
noncomputable section
open Finset
namespace Montgomery.RationalMoment
open GuthMaynard.Improvement

/-- The intended amplified fourth-moment comparison for the actual finite
polynomial and actual centered matrices. Every amplifier and operator input
is proved. The centered quadratic trace is retained. -/
theorem finite_quadratic_amplified_moment (w : MathCollab.Density.ComparisonCutoff)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ T N L : ℝ, 1 < T → 1 ≤ N → N ≤ L → L ≤ T →
      ∀ a : ℕ → ℂ, (∀ n ∈ amplifierSource N, ‖a n‖ ≤ 1) →
      ∀ (W : Finset ℝ) (V : ℝ), 0 ≤ V →
      (∀ t ∈ W, V ≤ ‖boundedPolynomial N a t‖) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      (W.card:ℝ)^2*V^4 ≤ C*T^η*((N*L)^2+(N^3/L)*
        (Matrix.trace (cutoffCenteredMatrix w.toReflectionCutoff L W^2)).re) := by
  simpa only [show ∀ V : ℝ, (V^2)^2 = V^4 by intro V; ring] using
    finite_amplified_moment_of hη 2 (by norm_num)
      (fun L W => (Matrix.trace (cutoffCenteredMatrix w.toReflectionCutoff L W^2)).re)
      (by simpa only [Nat.cast_ofNat] using finite_quadratic_large_value_comparison w (by positivity : 0 < η/2))
      (fun hx hP hy hk hg => quadratic_mass_scalar hx hP hy hk hg)

end Montgomery.RationalMoment
