module

public import OAI.NumberTheory.DirichletL.Foundation
public import OAI.NumberTheory.DirichletL.Descent.Marks
public import OAI.NumberTheory.DirichletL.Descent.Overlap

public section

namespace OAI.SevenEighths.InverseMoment

open ActualEisensteinCubic UniqueFactorizationMonoid IdealMobiusDivisorSum

open scoped Classical

theorem ideal_coprime_mobius (K P : Ideal ActualEisensteinCubic.O) (hK : K ≠ 0) :
    (if IsCoprime K P then 1 else 0) =
      ∑ R ∈ idealDivisors K, if R ∣ P then (moebius R : ℂ) else 0 := by
  let G := K ⊔ P
  have hG : G ≠ 0 := by
    intro hz
    apply hK
    exact le_antisymm (hz ▸ le_sup_left) bot_le
  rw [← Finset.sum_filter, show (idealDivisors K).filter (fun R => R ∣ P) = idealDivisors G by
      ext R
      simp only [Finset.mem_filter, mem_idealDivisors hK, mem_idealDivisors hG,
        Ideal.dvd_iff_le, G, sup_le_iff], sum_moebius_divisors G hG]
  simp only [Ideal.isCoprime_iff_sup_eq, G]

theorem scaled_product_fiber_card
    (pairs : Finset (Ideal ActualEisensteinCubic.O × Ideal ActualEisensteinCubic.O))
    (B J : Ideal ActualEisensteinCubic.O) (hJ : J ≠ 0) :
    (pairs.filter (fun p => p.2 * (B * p.1) = J)).card ≤ (idealDivisors J).card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro p hp
    apply (mem_idealDivisors hJ).mpr
    refine ⟨p.2 * B, ?_⟩
    grind
  · intro p hp q hq hpq
    have hep := (Finset.mem_filter.mp hp).2
    have heq := (Finset.mem_filter.mp hq).2
    apply Prod.ext hpq
    apply mul_right_cancel₀ (show B * p.1 ≠ 0 by
        intro hz
        apply hJ
        rw [← hep, hz, mul_zero])
    grind
