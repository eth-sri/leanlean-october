module

public import Erdos821.Blueprint.Graph
public import Erdos821.Blueprint.Analytic

public section

namespace Erdos821.Blueprint.Graph

/-- §2 tilted reciprocal-prime law is uniformly close to the original. -/
theorem tilted_density_bound (p e : ℝ) (hp : 0 < p) (he : 0 ≤ e) (he' : 2 * e ≤ p) :
    0 < 1 - e / p ∧ 1 ≤ (1 - e / p)⁻¹ ∧ (1 - e / p)⁻¹ ≤ 1 + 2 * e / p := by
  have hep_nonneg : 0 ≤ e / p := by positivity
  have hep_le : e / p ≤ 1 / 2 := by
    rw [div_le_iff₀ hp]
    linarith
  have h1 : 0 < 1 - e / p := by linarith
  refine ⟨h1, ?_, ?_⟩
  · rw [one_le_inv_iff₀]
    grind
  · rw [inv_le_iff_one_le_mul₀ h1]
    have hexpand : (1 + 2 * e / p) * (1 - e / p) = 1 + e / p * (1 - 2 * (e / p)) := by
      ring
    nlinarith
