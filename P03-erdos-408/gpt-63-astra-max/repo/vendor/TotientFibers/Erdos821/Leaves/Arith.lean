module

public import Erdos821.Blueprint.Graph
public import Erdos821.Blueprint.Analytic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Int.Star
public import Mathlib.GroupTheory.Nilpotent

@[expose] public section

namespace Erdos821.Blueprint.Graph

section

/-- §2 tilted reciprocal-prime law is uniformly close to the original. -/
theorem tilted_density_bound (p e : ℝ) (hp : 0 < p) (he : 0 ≤ e) (he' : 2 * e ≤ p) :
    0 < 1 - e / p ∧ 1 ≤ (1 - e / p)⁻¹ ∧ (1 - e / p)⁻¹ ≤ 1 + 2 * e / p := by
  have hep_nonneg := div_nonneg he <| le_of_lt hp
  have hep_le : e / p ≤ 1 / 2 := by
    rw [div_le_iff₀ hp]
    linarith
  have h1 : 0 < 1 - e / p := by linarith
  refine ⟨h1, ?_, ?_⟩
  · rw [one_le_inv_iff₀]
    exact ⟨h1, by linarith⟩
  · rw [inv_le_iff_one_le_mul₀ h1]
    have hexpand : (1 + 2 * e / p) * (1 - e / p) = 1 + e / p * (1 - 2 * (e / p)) := by
      ring
    nlinarith

/-- §2 compatibility of a prime active at both endpoints. -/
theorem active_both_divides_step (p : ℕ) (n k D : ℤ) (hp : Nat.Prime p)
    (hn : (p : ℤ) ∣ n) (hn' : (p : ℤ) ∣ n + k * D) (hk : ¬ (p : ℤ) ∣ k) :
    (p : ℤ) ∣ D := by
  have hsub := dvd_sub hn' hn
  rw [show n + k * D - n = k * D by ring, Prime.dvd_mul <| Nat.prime_iff_prime_int.mp hp] at hsub
  rcases hsub with h | h
  · exact absurd h hk
  · exact h

end
attribute [local instance] Classical.propDecidable

/-- §2 omission injection: at most one U per pending index (field argument). -/
theorem omission_congruence_unique (p : ℕ) (hp : Nat.Prime p)
    (r A : ZMod p) (hA : A ≠ 0) (U₁ U₂ : ℕ)
    (h₁ : 0 < U₁) (h₁p : U₁ < p) (h₂ : 0 < U₂) (h₂p : U₂ < p)
    (hc₁ : r * (U₁ : ZMod p) + A = 0) (hc₂ : r * (U₂ : ZMod p) + A = 0) :
    U₁ = U₂ := by
  have : Fact p.Prime := ⟨hp⟩
  have hr : r ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_add] at hc₁
    exact hA hc₁
  have hmul : r * (U₁ : ZMod p) = r * (U₂ : ZMod p) := by rw [eq_neg_of_add_eq_zero_left hc₁, eq_neg_of_add_eq_zero_left hc₂]
  have hcast := mul_left_cancel₀ hr hmul
  have hv2 := ZMod.val_natCast_of_lt h₂p
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt h₁p, hv2] at hval
  exact hval

end Erdos821.Blueprint.Graph
