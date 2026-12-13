module
public import SignedFiniteLargeValues

@[expose] public section

set_option autoImplicit false
noncomputable section
open Finset
namespace Montgomery.RationalMoment
open GuthMaynard.Improvement

/-- The intended amplified sixth-moment comparison for the actual finite
polynomial and actual centered matrices. Every amplifier and operator input
is proved. The signed cubic plus signed mixed trace is retained as a whole. -/
theorem finite_signed_amplified_moment (w : MathCollab.Density.ComparisonCutoff)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ T N L : ℝ, 1 < T → 1 ≤ N → N ≤ L → L ≤ T →
      ∀ a : ℕ → ℂ, (∀ n ∈ amplifierSource N, ‖a n‖ ≤ 1) →
      ∀ (W : Finset ℝ) (V : ℝ), 0 ≤ V →
      (∀ t ∈ W, V ≤ ‖boundedPolynomial N a t‖) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      (W.card:ℝ)^3*V^6 ≤ C*T^η*((N*L)^3+(N^4/L)*
        ((Matrix.trace (cutoffCenteredMatrix w.toReflectionCutoff L W^3)).re+
          (Matrix.trace (cutoffContinuousMatrix w.toReflectionCutoff L W*
            cutoffCenteredMatrix w.toReflectionCutoff L W^2)).re)) := by
  simpa only [show ∀ V : ℝ, (V^2)^3 = V^6 by intro V; ring] using
    finite_amplified_moment_of hη 3 (by norm_num)
      (fun L W => (Matrix.trace (cutoffCenteredMatrix w.toReflectionCutoff L W^3)).re+
        (Matrix.trace (cutoffContinuousMatrix w.toReflectionCutoff L W*
          cutoffCenteredMatrix w.toReflectionCutoff L W^2)).re)
      (by simpa only [Nat.cast_ofNat] using finite_signed_large_value_comparison w (by positivity : 0 < η/3))
      (fun hx hP hy hk hg => spectral_mass_scalar hx hP hy hk hg)

end Montgomery.RationalMoment
