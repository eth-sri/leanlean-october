module

public import OAI.NumberTheory.DirichletL.Descent.Quotients

public section

namespace OAI.SevenEighths.InverseMoment

open IdealMobiusDivisorSum

open scoped Classical

noncomputable section

theorem double_divisor_row_reindex {A } [AddCommMonoid A]
    (rows : Finset (Ideal Eis)) (hrows : ∀ k ∈ rows, k ≠ 0)
    (R r : Ideal Eis) (hRr : IsCoprime R r) (F : Ideal Eis → A) :
    (∑ k ∈ rows, if (R, r) ∈ idealDivisors k ×ˢ idealDivisors k then F k else 0) =
      ∑ k ∈ quotientSupport (R * r) rows, F (R * r * k) := by
  have hsel (k : Ideal Eis) (hk : k ∈ rows) :
      (R, r) ∈ idealDivisors k ×ˢ idealDivisors k ↔ R * r ∣ k := by
    rw [Finset.mem_product, mem_idealDivisors (hrows k hk), mem_idealDivisors (hrows k hk)]
    exact ⟨fun h => hRr.mul_dvd h.1 h.2,
      fun h => ⟨dvd_trans (dvd_mul_right R r) h, dvd_trans (dvd_mul_left r R) h⟩⟩
  calc
    _ = _ := by
      apply Finset.sum_congr rfl
      grind
    _ = _ := (Finset.sum_filter _ _).symm
    _ = _ := sum_quotientSupport (R * r) rows F
