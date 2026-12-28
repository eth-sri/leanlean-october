module

public import Erdos821.P3Edge.PowRho
public import Mathlib.Algebra.Ring.IsFormallyReal

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

/-- Ordered-retrieval counts against input damping, uniformly for `a ≤ Amax`.
This is `eq:promotion-count`: `(Z')_a ρ^{Z'-a}` is majorized by all maps
`Z'^a` times the same damping, and the supremum over all `Z'` is finite
independently of `J`. -/
lemma promo_allmaps_bound (rho : ℝ) (hrho0 : 0 < rho) (hrho1 : rho < 1) (Amax : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z' a : ℕ), a ≤ Amax →
      (Z' : ℝ) ^ a * rho ^ (Z' - a) ≤ C := by
  classical
  obtain ⟨C₀, hC₀pos, hC₀⟩ := pow_mul_rho_bound rho hrho0 hrho1 Amax
  refine ⟨max (C₀ / rho ^ Amax) (Amax ^ Amax), ?_, fun Z' a ha => ?_⟩
  · positivity
  · by_cases hZa : a ≤ Z'
    · have hZX : a + (Z' - a) = Z' := Nat.add_sub_cancel' hZa
      have h1 : Z' ^ a * rho ^ Z' ≤ C₀ := hC₀ a ha Z'
      have h2 : rho ^ Amax ≤ rho ^ a :=
        pow_le_pow_of_le_one hrho0.le hrho1.le ha
      have h3 : (Z' ^ a * rho ^ Z') / rho ^ a ≤ C₀ / rho ^ Amax := by
        gcongr
      have hN : Z' ^ a * rho ^ (Z' - a)
          = (Z' ^ a * rho ^ Z') / rho ^ a := by
        rw [eq_div_iff (pow_ne_zero _ (ne_of_gt hrho0)), show rho ^ Z' = rho ^ a * rho ^ (Z' - a) by grind]
        ring
      grind
    · push Not at hZa
      have hle : Z' ≤ Amax := by omega
      rw [show Z' - a = 0 by omega, pow_zero, mul_one]
      have h1 : Z' ^ a ≤ (Amax : ℝ) ^ a :=
        by gcongr
      have h2 : (Amax : ℝ) ^ a ≤ (Amax : ℝ) ^ Amax := by
        by_cases hA : Amax = 0
        · omega
        · exact pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hA) ha
      grind

