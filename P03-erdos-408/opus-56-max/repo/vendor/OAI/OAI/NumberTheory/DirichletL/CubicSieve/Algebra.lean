module

public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

public section

namespace OAI.SevenEighths.CubicSieve

open scoped Classical

noncomputable section

theorem square_eq_star_of_fourth_eq (z : ℂ) (hz : z ^ 4 = z) : z ^ 2 = star z := by
  by_cases h0 : z = 0
  · grind
  have hn := Complex.norm_eq_one_of_pow_eq_one (show z ^ 3 = 1 by grind) (by decide)
  change z ^ 2 = (starRingEnd ℂ) z
  rw [← Complex.inv_eq_conj hn]
  grind

variable {R : Type*} [CommRing R] [Finite Rˣ]

omit [Finite Rˣ] in
theorem cubic_cube_eq_mask (χ : MulChar R ℂ) (hχ : χ ^ 3 = 1) (x) :
    χ (x ^ 3) = if IsUnit x then 1 else 0 := by
  classical
  rw [map_pow, ← MulChar.pow_apply' χ (by decide), hχ]
  by_cases hx : IsUnit x
  · rw [ite_eq_left hx, MulChar.one_apply hx]
  · rw [ite_eq_right hx, MulChar.map_nonunit _ hx]
