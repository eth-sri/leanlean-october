module

public import Erdos821.S2Empty.SmallFactor
public import Mathlib.Algebra.Order.Star.Real

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Empty

open Erdos821.Blueprint.Graph

abbrev BigLabels (P : PrimeGroups) (M) :=
  (g : P.BigGroup) → Fin M → P.Prime g.val

theorem big_label_product_le_two (P : PrimeGroups) (M : ℕ) (e : ℝ)
    (he1 : e ≤ 1 / 2)
    (hbudget : (M : ℝ) * Fintype.card P.BigGroup * e ≤ 1 / 2)
    (S : P.BigGroup → ℝ)
    (hS : ∀ g, 0 ≤ S g ∧ S g ≤ (1 - e)⁻¹) :
    ∏ g : P.BigGroup, S g ^ M ≤ 2 := by
  classical
  have hpow :
      ∏ g : P.BigGroup, S g ^ M ≤
        (1 - e)⁻¹ ^ (M * Fintype.card P.BigGroup) := by
    calc
      _ ≤ ∏ g : P.BigGroup, (1 - e)⁻¹ ^ M := by
        apply Finset.prod_le_prod₀
        · intro g _
          exact pow_nonneg (hS g).1 _
        · intro g _
          exact pow_le_pow_left₀ (hS g).1 (hS g).2 _
      _ = _ := by simp [pow_mul]
  let K : ℕ := M * Fintype.card P.BigGroup
  have hKe : K * e ≤ 1 / 2 := by
    grind
  have hbern := show 1 - (K : ℝ) * e ≤ (1 - e) ^ K by
      induction K with
      | zero => simp
      | succ K ih =>
        calc
          _ ≤ _ := by
            push_cast
            nlinarith [mul_nonneg (Nat.cast_nonneg K) (sq_nonneg e)]
          _ ≤ _ := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (by linarith : e ≤ 1))
          _ = _ := (pow_succ _ _).symm
  have hinv : (1 - e)⁻¹ ^ K ≤ 2 := by
    rw [inv_pow]
    apply (inv_le_iff_one_le_mul₀ (by linarith)).2
    linarith
  linarith
