module

public import OAI.NumberTheory.DirichletL.CubicSieve.SquarefreeTransfer
public import OAI.NumberTheory.DirichletL.CubicSieve.CubeBlocks

@[expose] public noncomputable section

namespace OAI

open Filter Finset Complex ActualEisensteinCubic EisensteinEmbedding Ideal NumberField UniqueFactorizationMonoid Set

open scoped Classical

namespace CompletedGauss

section

open CanonicalQuadraticSieve QuadraticSquarefreeKernel

variable (I : Ideal O)

def rowPowerfulPart  :=
  ((normalizedFactors I).filter (fun P => 2≤(normalizedFactors I).count P)).prod

def rowSimplePart  :=
  ((normalizedFactors I).filter (fun P => ¬2≤(normalizedFactors I).count P)).prod

theorem rowPowerfulPart_ne_zero : rowPowerfulPart I≠0 :=
  Multiset.prod_ne_zero (fun h => zero_notMem_normalizedFactors I (Multiset.mem_filter.mp h).1)

theorem rowSimplePart_ne_zero : rowSimplePart I≠0 :=
  Multiset.prod_ne_zero (fun h => zero_notMem_normalizedFactors I (Multiset.mem_filter.mp h).1)

theorem normalizedFactors_rowPowerfulPart :
    normalizedFactors (rowPowerfulPart I)=
      (normalizedFactors I).filter (fun P => 2≤(normalizedFactors I).count P) :=
  normalizedFactors_prod_of_prime (fun P hP => prime_of_normalized_factor P (Multiset.mem_filter.mp hP).1)

theorem normalizedFactors_rowSimplePart :
    normalizedFactors (rowSimplePart I)=
      (normalizedFactors I).filter (fun P => ¬2≤(normalizedFactors I).count P) :=
  normalizedFactors_prod_of_prime (fun P hP => prime_of_normalized_factor P (Multiset.mem_filter.mp hP).1)

theorem rowPowerfulPart_powerful : PowerfulIdeal (rowPowerfulPart I) := by
  refine ⟨rowPowerfulPart_ne_zero I,?_⟩
  intro P hP
  rw [normalizedFactors_rowPowerfulPart] at hP ⊢
  have hp := (Multiset.mem_filter.mp hP).2
  rwa [Multiset.count_filter,ite_eq_left hp]

theorem rowSimplePart_squarefree : Squarefree (rowSimplePart I) := by
  apply (squarefree_iff_nodup_normalizedFactors (rowSimplePart_ne_zero I)).mpr
  rw [normalizedFactors_rowSimplePart]
  apply Multiset.nodup_iff_count_le_one.mpr
  intro P
  rw [Multiset.count_filter]
  grind

theorem row_powerful_simple_product (hI : I≠0) :
    rowPowerfulPart I*rowSimplePart I=I := by
  rw [rowPowerfulPart,rowSimplePart,←Multiset.prod_add,Multiset.filter_add_not]
  exact Ideal.prod_normalizedFactors_eq_self hI

end

open CanonicalQuadraticSieve

variable (I R : Ideal O)

def squarefreeMaskPart  :=
  ((normalizedFactors I).filter (fun P => P∣R)).prod

def squarefreeResidualPart  :=
  ((normalizedFactors I).filter (fun P => ¬P∣R)).prod

theorem squarefreeMaskPart_ne_zero : squarefreeMaskPart I R≠0 :=
  Multiset.prod_ne_zero (fun h => zero_notMem_normalizedFactors I (Multiset.mem_filter.mp h).1)

theorem squarefreeResidualPart_ne_zero : squarefreeResidualPart I R≠0 :=
  Multiset.prod_ne_zero (fun h => zero_notMem_normalizedFactors I (Multiset.mem_filter.mp h).1)

theorem normalizedFactors_squarefreeMaskPart :
    normalizedFactors (squarefreeMaskPart I R)=(normalizedFactors I).filter (fun P => P∣R) :=
  normalizedFactors_prod_of_prime (fun P hP => prime_of_normalized_factor P (Multiset.mem_filter.mp hP).1)

theorem normalizedFactors_squarefreeResidualPart :
    normalizedFactors (squarefreeResidualPart I R)=(normalizedFactors I).filter (fun P => ¬P∣R) :=
  normalizedFactors_prod_of_prime (fun P hP => prime_of_normalized_factor P (Multiset.mem_filter.mp hP).1)

theorem squarefreeResidualPart_coprime : IsCoprime (squarefreeResidualPart I R) R := by
  apply ideals_coprime_of_relprime
  apply (isRelPrime_iff_no_prime_factors (squarefreeResidualPart_ne_zero I R)).mpr
  intro P hp hr hP
  have hm := (UniqueFactorizationMonoid.mem_normalizedFactors_iff (squarefreeResidualPart_ne_zero I R)).mpr ⟨hP,hp⟩
  rw [normalizedFactors_squarefreeResidualPart] at hm
  exact (Multiset.mem_filter.mp hm).2 hr

def rowMaskPart  := squarefreeMaskPart (rowSimplePart I) R

def rowResidualPart  := squarefreeResidualPart (rowSimplePart I) R

theorem row_powerful_mask_residual_product (hI : I≠0) :
    rowPowerfulPart I*rowMaskPart I R*rowResidualPart I R=I := by
  rw [mul_assoc,rowMaskPart,rowResidualPart, show squarefreeMaskPart (OAI.CompletedGauss.rowSimplePart I) R*squarefreeResidualPart (OAI.CompletedGauss.rowSimplePart I) R= OAI.CompletedGauss.rowSimplePart I by
      rw [squarefreeMaskPart,squarefreeResidualPart,←Multiset.prod_add,Multiset.filter_add_not]
      exact Ideal.prod_normalizedFactors_eq_self (rowSimplePart_ne_zero I),
    row_powerful_simple_product I hI]

theorem rowMaskPart_dvd : rowMaskPart I R∣R :=
  by
      have hI := (rowSimplePart_squarefree I)
      by_cases hR : R=0
      · rw [hR]; exact dvd_zero _
      apply (dvd_iff_normalizedFactors_le_normalizedFactors (squarefreeMaskPart_ne_zero (OAI.CompletedGauss.rowSimplePart I) R) hR).mpr
      rw [normalizedFactors_squarefreeMaskPart]
      apply Multiset.le_iff_count.mpr
      intro P
      rw [Multiset.count_filter]
      split_ifs with hp
      · have hn := Multiset.nodup_iff_count_le_one.mp ((squarefree_iff_nodup_normalizedFactors hI.ne_zero).mp hI) P
        by_cases hz : (normalizedFactors (OAI.CompletedGauss.rowSimplePart I)).count P=0
        · omega
        · have hc := Multiset.count_pos.mpr ((UniqueFactorizationMonoid.mem_normalizedFactors_iff hR).mpr ⟨prime_of_normalized_factor P (Multiset.count_pos.mp (Nat.pos_of_ne_zero hz)),hp⟩)
          omega
      · omega

theorem rowResidualPart_admissible (hbad : ∀P∈fixedBadPrimes,P∣R) :
    Admissible (rowResidualPart I R) :=
  admissible_of_squarefree_coprime_bad _ R (by
      have hI := (rowSimplePart_squarefree I)
      apply (squarefree_iff_nodup_normalizedFactors (squarefreeResidualPart_ne_zero (OAI.CompletedGauss.rowSimplePart I) R)).mpr
      rw [normalizedFactors_squarefreeResidualPart]
      exact ((squarefree_iff_nodup_normalizedFactors hI.ne_zero).mp hI).filter _)
    (squarefreeResidualPart_coprime _ R) hbad

theorem rowResidualPart_prime_exponent (P)
    (hP : P∈normalizedFactors (rowResidualPart I R)) :
    P∈normalizedFactors I ∧ (normalizedFactors I).count P=1 ∧ ¬P∣R := by
  rw [rowResidualPart,normalizedFactors_squarefreeResidualPart] at hP
  obtain ⟨hs,hr⟩ := Multiset.mem_filter.mp hP
  rw [normalizedFactors_rowSimplePart] at hs
  obtain ⟨hi,hcount⟩ := Multiset.mem_filter.mp hs
  exact ⟨hi,by have hp := Multiset.count_pos.mpr hi; omega,hr⟩

theorem rowResidualPart_norm (hI : I≠0) :
    Ideal.absNorm (rowResidualPart I R) = Ideal.absNorm I /
      (Ideal.absNorm (rowPowerfulPart I) *(Ideal.absNorm (rowMaskPart I R):ℝ)) := by
  have hp : (Ideal.absNorm (rowPowerfulPart I):ℝ)≠0 := by
    exact_mod_cast fun hz => rowPowerfulPart_ne_zero I (Ideal.absNorm_eq_zero_iff.mp hz)
  have ht : (Ideal.absNorm (rowMaskPart I R):ℝ)≠0 := by
    exact_mod_cast fun hz => squarefreeMaskPart_ne_zero (rowSimplePart I) R (Ideal.absNorm_eq_zero_iff.mp hz)
  apply (eq_div_iff (mul_ne_zero hp ht)).mpr
  simpa only [map_mul,Nat.cast_mul,mul_comm] using congrArg (fun J : Ideal O => (Ideal.absNorm J:ℝ)) (row_powerful_mask_residual_product I R hI)
