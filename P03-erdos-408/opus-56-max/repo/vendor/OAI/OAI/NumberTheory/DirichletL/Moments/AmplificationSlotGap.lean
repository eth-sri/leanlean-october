module

public import OAI.NumberTheory.DirichletL.Moments.AmplificationEligibility

public section

namespace OAI.SevenEighths.CenteredMomentAmplificationSlotGap

local notation "O" => ActualEisensteinCubic.O

theorem amplifier_not_dvd_slot (P Q : Ideal O) (hP : Prime P) (hQ : Prime Q)
    (Z ell η b : ℝ) (hgap : b*Z^η < Z^ell)
    (hPN : Z^ell ≤ (Ideal.absNorm P:ℝ)) (hQN : (Ideal.absNorm Q:ℝ) ≤ b*Z^η) :
    ¬P∣Q := by
  intro hd
  have he := (prime_dvd_prime_iff_eq hP hQ).mp hd
  subst Q
  linarith
