module

public import OAI.NumberTheory.DirichletL.EisensteinTheta
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
public import Mathlib.Algebra.Order.Star.Real

public section

namespace OAI.SevenEighths.LatticeSummability

open EisensteinTheta

variable (x y : ℝ)

theorem normForm_nonneg : 0 ≤ normForm x y := by
  unfold normForm
  nlinarith

theorem normForm_eq_zero_iff : normForm x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    unfold normForm at h
    have hx : x ^ 2 = 0 := by
      nlinarith
    grind
  · rintro ⟨rfl, rfl⟩
    simp [normForm]
