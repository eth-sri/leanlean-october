module

public import OAI.NumberTheory.DirichletL.CubicSieve.Dyadic
public import OAI.NumberTheory.DirichletL.Descent.IdealMasks

@[expose] public section

namespace OAI.SevenEighths.CubicSieve

open CompletedGauss ConcreteTraceCRT

open scoped Classical

open CanonicalQuadraticSieve (idealQuotient totalQuotient)

noncomputable section

local notation "O" => ActualEisensteinCubic.O

section
variable (I : Ideal O)

def cubicRow (z : O)  :=
  eisEmbedding (CubicJacobiGlobal.idealSymbol I z)

lemma cubicRow_mul (J) (z) :
    cubicRow (I * J) z = cubicRow I z * cubicRow J z := by
  simp only [cubicRow, ← CanonicalRowCompletion.idealRowHom_square, map_mul, mul_pow]

lemma cubicRow_square_eq_star (z) :
    cubicRow I z ^ 2 = star (cubicRow I z) :=
  square_eq_star_of_fourth_eq _ (idealSymbol_fourth I z)

end

section
variable (D : Ideal O) (hD : primaryGenerator D ≠ 0) (z : O)
include hD

lemma cubicRow_common_mask :
    star (cubicRow D z) * cubicRow D z =
      if IsCoprime D (Ideal.span {z}) then 1 else 0 := by
  rw [← cubicRow_square_eq_star]
  calc
    _ = cubicRow D z ^ 3 := by ring
    _ = _ := idealSymbol_cube_mask D z hD

lemma cubicRow_common_mobius :
    star (cubicRow D z) * cubicRow D z =
      ∑ E ∈ IdealMobiusDivisorSum.idealDivisors D,
        if E ∣ Ideal.span {z} then (UniqueFactorizationMonoid.moebius E : ℂ) else 0 := by
  rw [cubicRow_common_mask D hD z]
  exact SevenEighths.InverseMoment.ideal_coprime_mobius D _ (primaryGenerator_ne_zero_ideal D hD)

end

section
variable {I D : Ideal O} (hI : Admissible I) (hD : D ∣ I)
include I hI hD

lemma cubic_admissible_of_dvd :
    Admissible D := by
  refine ⟨hI.1.squarefree_of_dvd hD, ?_⟩
  obtain ⟨J, he⟩ := hD
  have hp := hI.2
  rw [he, primaryGenerator_mul] at hp
  grind

lemma cubic_admissible_quotient :
    Admissible (idealQuotient D I) :=
  cubic_admissible_of_dvd hI (CanonicalQuadraticSieve.idealQuotient_dvd hD)

end

lemma cubicRow_divisor_factor (D I) (hDI : D ∣ I) (z) :
    cubicRow I z = cubicRow D z * cubicRow (idealQuotient D I) z := by
  conv_lhs => rw [← CanonicalQuadraticSieve.idealQuotient_mul hDI]
  exact cubicRow_mul _ _ _

variable {n : Type*} (D : Ideal O)

def cubicGcdTerm (cols : n → Ideal O)
    (a : n → ℂ) (z) (j k)  :=
  if gcd (cols j) (cols k) = D then
    star (cubicRow (cols j) z * a j) * (cubicRow (cols k) z * a k) else 0

theorem cubicGcdTerm_eq_quotient (hD : D ≠ 0) (cols : n → Ideal O)
    (a : n → ℂ) (z) (j k : n) :
    cubicGcdTerm D cols a z j k =
      star (cubicRow D z) * cubicRow D z *
      if IsCoprime (totalQuotient D (cols j)) (totalQuotient D (cols k)) then
        star (cubicRow (totalQuotient D (cols j)) z * if D ∣ cols j then a j else 0) *
          (cubicRow (totalQuotient D (cols k)) z * if D ∣ cols k then a k else 0) else 0 := by
  by_cases hj : D ∣ cols j
  · by_cases hk : D ∣ cols k
    · simp only [cubicGcdTerm, totalQuotient, ite_eq_left hj, ite_eq_left hk]
      rw [← CanonicalQuadraticSieve.gcd_eq_iff_quotient_coprime D (cols j) (cols k) hD hj hk]
      by_cases hg : gcd (cols j) (cols k) = D
      · rw [ite_eq_left hg, ite_eq_left hg, cubicRow_divisor_factor D _ hj,
          cubicRow_divisor_factor D _ hk]
        simp only [star_mul]
        ring
      grind
    · simp only [cubicGcdTerm, ite_eq_right (show gcd (cols j) (cols k) ≠ D by
          intro he
          exact hk (he ▸ gcd_dvd_right (cols j) (cols k)))]
      grind
  · simp only [cubicGcdTerm, ite_eq_right (show gcd (cols j) (cols k) ≠ D by
        intro he
        exact hj (he ▸ gcd_dvd_left (cols j) (cols k)))]
    grind
