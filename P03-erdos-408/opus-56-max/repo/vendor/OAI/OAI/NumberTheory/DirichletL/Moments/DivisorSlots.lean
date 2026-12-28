module

public import OAI.NumberTheory.DirichletL.Moments.DivisorTensor

public section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentDivisorSlots

open CenteredMomentHeckeExpansion CenteredMomentHeckeSlots HeckeFamily

local notation "O" => ActualEisensteinCubic.O

theorem selected_slot_bound (η) (m A z) (t)
    (D P) (hP : Prime P) (hPD : P∣D)
    (S) (hS : ∀ I ∈ S, Prime I)
    (β : Ideal O → ℂ) (M) (hM : 0 ≤ M) (hβ : ∀ I ∈ S, ‖β I‖ ≤ M) :
    ‖rowSlot η m A z S (fun I => if D∣I then β I else 0) t‖ ≤ M := by
  rw [show rowSlot η m A z S (fun I => if D∣I then β I else 0) t = if P ∈ S ∧ D∣P then β P*rowWeight η m A z t P else 0 by
      rw [rowSlot_eq_weight]
      have hz (I : Ideal O) (hI : I ∈ S) (hne : I ≠ P) :
          (if D∣I then β I else 0)*rowWeight η m A z t I=0 := by
        have hnd : ¬D∣I := fun hd => hne ((prime_dvd_prime_iff_eq hP (hS I hI)).mp (hPD.trans hd)).symm
        grind
      by_cases hmem : P ∈ S
      · rw [Finset.sum_eq_single P (fun I hI hne => hz I hI hne) (fun h => (h hmem).elim)]
        grind
      · rw [Finset.sum_eq_zero (fun I hI => hz I hI (fun he => hmem (he ▸ hI)))]
        grind]
  split_ifs with h
  · rw [norm_mul]
    exact (mul_le_mul (hβ P h.1) (row_twisted_coefficient_norm η m A z t P hP.ne_zero)
      (norm_nonneg _) hM).trans_eq (mul_one M)
  · simpa  using hM
