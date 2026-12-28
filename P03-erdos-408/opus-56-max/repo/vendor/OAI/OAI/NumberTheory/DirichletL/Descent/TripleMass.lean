module

public import OAI.NumberTheory.DirichletL.Descent.SecondEnergy

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open SevenEighths.InverseSecondFibers IdealMobiusDivisorSum

noncomputable section

section
variable (K : ℕ) (γ : OuterTriple)

def tripleDivisorWeight  :=
  (idealDivisors γ.q0).card ^(5+2*K) *
    (idealDivisors γ.quotient).card ^(2*K) *
    ((idealDivisors γ.residual).card : ℝ)^(2*K)

lemma tripleDivisorWeight_nonneg :
    0 ≤ tripleDivisorWeight K γ := by unfold tripleDivisorWeight; positivity

end

theorem ideal_divisor_power_small (j) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ I : Ideal Eis, I ≠ 0 →
      (idealDivisors I).card ^j ≤ C* Ideal.absNorm I ^ε := by
  obtain ⟨C,hC,hb⟩ := IdealDivisorBound.ideal_divisor_small_power (ε/(j+1)) (div_pos hε (by positivity))
  refine ⟨C^(j+1), by positivity, ?_⟩
  intro I hI
  have hcard : (1 : ℝ) ≤ (idealDivisors I).card := by
    exact_mod_cast InverseInitialFibers.divisor_card_pos I hI
  calc
    _ ≤ ((idealDivisors I).card : ℝ)^(j+1) := pow_le_pow_right₀ hcard (by omega)
    _ ≤ _ :=
      pow_le_pow_left₀ (by positivity) (hb I hI) _
    _ = _ := by
      rw [mul_pow]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      grind
