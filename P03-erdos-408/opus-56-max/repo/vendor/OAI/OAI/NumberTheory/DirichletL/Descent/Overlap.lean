module

public import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

public section

namespace OAI.SevenEighths.InverseMoment

open UniqueFactorizationMonoid

section

variable {M : Type*} [CommMonoidWithZero M] [UniqueFactorizationMonoid M]

theorem moebius_character_overlap (ψ : M →* ℂ) {j n₀ P₀ : M}
    (hjn : IsRelPrime j n₀) (hnP : IsRelPrime n₀ P₀) (hP : Squarefree P₀) :
    (moebius (j * n₀) : ℂ) * ψ (j * n₀) * ψ (j * P₀) =
      (moebius j : ℂ) * (moebius P₀ : ℂ) * (moebius (n₀ * P₀) : ℂ) *
        ψ j ^ 2 * ψ (n₀ * P₀) := by
  rw [hjn.moebius_mul, Int.cast_mul, map_mul, map_mul, map_mul, show (moebius n₀ : ℂ) = moebius (n₀ * P₀) * moebius P₀ by exact_mod_cast (by
      rw [hnP.moebius_mul, mul_assoc, ← pow_two, show moebius P₀ ^ 2 = 1 by
          rw [hP.moebius_eq, ← pow_mul, mul_comm _ 2, pow_mul]
          norm_num, mul_one])]
  ring

end

theorem inverse_eq_square_of_fourth_eq {z : ℂ} (hz : z ^ 4 = z) :
    z⁻¹ = z ^ 2 := by
  grind

theorem inverse_square_cube_mask {M } [Monoid M]
    (ψ : M →* ℂ) (n b) (h : ψ b ^ 6 = 0 ∨ ψ b ^ 6 = 1) :
    (ψ (n * b ^ 3))⁻¹ ^ 2 = (ψ n)⁻¹ ^ 2 * ψ b ^ 6 := by
  grind
