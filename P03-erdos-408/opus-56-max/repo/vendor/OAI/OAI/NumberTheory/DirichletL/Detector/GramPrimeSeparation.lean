module

public import OAI.NumberTheory.DirichletL.Detector.GramJointPeriod

public section

namespace OAI.SevenEighths.ProbeGramCommon

open UniqueFactorizationMonoid

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

lemma maximal_coprime_of_not_dvd (p J : Id) [p.IsMaximal] (h : ¬p∣J) : IsCoprime J p := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra htop
  apply h
  apply Ideal.dvd_iff_le.mpr
  rw [Ideal.IsMaximal.eq_of_le inferInstance htop le_sup_right]
  exact le_sup_left

theorem exists_nonexceptional_separation (L R I p : Id) (hI : I≠0)
    [p.IsMaximal] (hp0 : p≠0) (hL : ¬p∣L) (hR : ¬p∣R) :
    ∃J,I=J*p^ (normalizedFactors I).count p ∧
      IsCoprime (L*R*J) (p^ (normalizedFactors I).count p) ∧ J≠0 := by
  obtain ⟨J,hJ,hcop,hJ0⟩ := show ∃J : Id,I=J*p^ (normalizedFactors I).count p ∧ IsCoprime J p ∧ J≠0 by
      have hp := Ideal.prime_of_isPrime hp0 inferInstance
      obtain ⟨J,hJ,hnd⟩ := (FiniteMultiplicity.of_prime_left hp hI).exists_eq_pow_mul_and_not_dvd
      refine ⟨J,?_,maximal_coprime_of_not_dvd p J hnd,?_⟩
      · rwa [←show multiplicity p I=(normalizedFactors I).count p by simpa  using multiplicity_eq_count_normalizedFactors hp.irreducible hI,mul_comm]
      grind
  exact ⟨J,hJ,((maximal_coprime_of_not_dvd p L hL).mul_left
    (maximal_coprime_of_not_dvd p R hR)).mul_left hcop |>.pow_right,hJ0⟩
