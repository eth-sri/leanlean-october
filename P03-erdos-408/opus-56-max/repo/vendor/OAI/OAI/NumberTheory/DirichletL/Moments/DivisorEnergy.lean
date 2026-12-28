module

public import OAI.NumberTheory.DirichletL.Moments.DivisorExtraction

public section

namespace OAI.SevenEighths.CenteredMomentDivisorEnergy

open IdealMobiusDivisorSum CenteredMomentDivisorAllocation

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [DecidableEq ι]

theorem allocation_card_small_power (N) (hN : 0 < N) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Ideal O), D ≠ 0 → ∀ s : Finset ι, s.card ≤ N →
      Fintype.card (Allocation D s) ≤ C* Ideal.absNorm D ^ε := by
  obtain ⟨C,hC,hb⟩ := SquarefreeDivisorBound.prime_support_subsets_bound
    (ε/N) (div_pos hε (by exact_mod_cast hN))
  refine ⟨C^N,pow_pos hC _,?_⟩
  intro D hD s hs
  calc
    _ ≤ ((2:ℝ)^(primeSupport D).card)^s.card := by exact_mod_cast (by
        simp only [Fintype.card_fun,Fintype.card_coe]
        calc
          _ ≤ _ := Nat.pow_le_pow_left (by
              simpa only [nonemptySelections,Finset.card_powerset] using
                Finset.card_erase_le (s := s.powerset) (a := (∅:Finset ι))) _
          _ = _ := by ring)
    _ ≤ _ := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hs
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (hb D hD) N
    _ = _ := by
      rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      congr 2
      field_simp
