module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Tactic.NormNum.Ineq

@[expose] public section

namespace ImprovedExponents

def shiftDiff (x y u ℓ : ℕ) : ℤ :=
  ((u / 2 ^ ℓ : ℕ) : ℤ) - ((x / 2 ^ ℓ : ℕ) : ℤ) - ((y / 2 ^ ℓ : ℕ) : ℤ)

theorem shiftDiff_succ_bounds (x y u ℓ : ℕ) :
    2 * shiftDiff x y u (ℓ + 1) - 2 ≤ shiftDiff x y u ℓ
      ∧ shiftDiff x y u ℓ ≤ 2 * shiftDiff x y u (ℓ + 1) + 1 := by
  have h (n : ℕ) : n / 2 ^ (ℓ + 1) = n / 2 ^ ℓ / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  unfold shiftDiff; rw [h x, h y, h u]
  generalize x / 2 ^ ℓ = X; generalize y / 2 ^ ℓ = Y; generalize u / 2 ^ ℓ = U; omega

theorem add_lt_iff_shiftDiff {b x y u : ℕ} (hx : x < 2 ^ b) (hy : y < 2 ^ b) (hu : u < 2 ^ b) :
    x + y < u ↔ shiftDiff x y u 0 = 1
      ∨ ∃ ℓ ≤ b, shiftDiff x y u ℓ = 2 ∨ shiftDiff x y u ℓ = 3 := by
  have h0 : shiftDiff x y u 0 = (u : ℤ) - x - y := by simp [shiftDiff]
  constructor
  · intro h
    by_cases h1 : shiftDiff x y u 0 = 1
    · exact Or.inl h1
    · refine Or.inr ?_
      have go : ∀ d ℓ, ℓ + d = b → 2 ≤ shiftDiff x y u ℓ →
          ∃ ℓ' ≤ b, shiftDiff x y u ℓ' = 2 ∨ shiftDiff x y u ℓ' = 3 := by
        intro d; induction d with
        | zero =>
          intro ℓ hℓ h2
          have : shiftDiff x y u ℓ = 0 := by
            have hp : 2 ^ b ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) (by omega)
            simp [shiftDiff, Nat.div_eq_of_lt (hx.trans_le hp), Nat.div_eq_of_lt (hy.trans_le hp),
              Nat.div_eq_of_lt (hu.trans_le hp)]
          omega
        | succ d ih =>
          intro ℓ hℓ h2
          by_cases h' : 2 ≤ shiftDiff x y u (ℓ + 1)
          · exact ih (ℓ + 1) (by omega) h'
          · have := (shiftDiff_succ_bounds x y u ℓ).2; exact ⟨ℓ, by omega, by omega⟩
      exact go b 0 (by omega) (by omega)
  · rintro (h1 | ⟨ℓ, -, h2⟩)
    · omega
    · have up : ∀ ℓ, 2 ≤ shiftDiff x y u ℓ → 2 ≤ shiftDiff x y u 0 := by
        intro ℓ; induction ℓ with
        | zero => exact id
        | succ ℓ ih => intro h; exact ih (by have := (shiftDiff_succ_bounds x y u ℓ).1; omega)
      have := up ℓ (by omega); omega

end ImprovedExponents
