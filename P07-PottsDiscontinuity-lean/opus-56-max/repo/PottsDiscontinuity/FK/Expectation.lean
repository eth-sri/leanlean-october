/- Adapted from an earlier, unpublished formalization of the planar FK model by the same author.
Parameter generalization: independent 0 < p < 1 and 1 ≤ q, with no upper bound on q. -/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Real expectations of finite probability mass functions

These are the literal finite weighted sums. The bind identity is used for
actual conditional FK mixtures, without any independence premise.
-/

@[expose] public section

namespace PottsDiscontinuity.FK.FiniteProbability

open scoped BigOperators
noncomputable section
variable {α β : Type*} [Fintype α] [Fintype β]

/-- Real expectation on a finite sample space. -/
def expectation (p : PMF α) (f : α → ℝ) : ℝ := ∑ a, (p a).toReal * f a

theorem sum_mass_toReal (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  have hs : ∑ a, p a = 1 := by simpa  using p.tsum_coe
  rw [← ENNReal.toReal_sum fun a _ => p.apply_ne_top a,
    hs, ENNReal.toReal_one]

theorem expectation_const (p : PMF α) (c : ℝ) : expectation p (fun _ => c) = c := by
  rw [expectation, ← Finset.sum_mul, sum_mass_toReal, one_mul]

theorem expectation_mono (p : PMF α) (f g : α → ℝ) (h : ∀ a, f a ≤ g a) :
    expectation p f ≤ expectation p g :=
  Finset.sum_le_sum (by simp_all [mul_le_mul_of_nonneg_left])

/-- Conditional expectations are averaged against the actual outer PMF. -/
theorem expectation_bind (p : PMF α) (q : α → PMF β) (f : β → ℝ) :
    expectation (p.bind q) f = expectation p fun a => expectation (q a) f := by
  unfold expectation
  simp_rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun a _ => ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top _),
    ENNReal.toReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  grind [Finset.mul_sum]

@[simp] theorem expectation_pure (a : α) (f : α → ℝ) :
    expectation (PMF.pure a) f = f a := by
  classical
  simp [expectation, apply_ite, ite_mul]

/-- Pushforward expectations retain the original random variable exactly. -/
theorem expectation_map (p : PMF α) (g : α → β) (f : β → ℝ) :
    expectation (p.map g) f = expectation p fun a => f (g a) := by
  simp_all [PMF.map, expectation_bind]

/-- Any proved lower bound for every genuine conditional law bounds the mixture. -/
theorem le_expectation_bind (p : PMF α) (q : α → PMF β) (f : β → ℝ)
    (c : ℝ) (h : ∀ a, c ≤ expectation (q a) f) : c ≤ expectation (p.bind q) f := by
  rw [expectation_bind, ← expectation_const p c]
  grind [expectation_mono]

/-- A proved upper bound for every genuine conditional law bounds the mixture. -/
theorem expectation_bind_le (p : PMF α) (q : α → PMF β) (f : β → ℝ)
    (c : ℝ) (h : ∀ a, expectation (q a) f ≤ c) : expectation (p.bind q) f ≤ c := by
  rw [expectation_bind, ← expectation_const p c]
  grind [expectation_mono]

end
end PottsDiscontinuity.FK.FiniteProbability
