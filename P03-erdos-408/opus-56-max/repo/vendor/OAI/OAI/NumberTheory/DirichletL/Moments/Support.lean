module

public import OAI.NumberTheory.DirichletL.Moments.SupportedCorrelation

@[expose] public noncomputable section

namespace OAI

local notation "O" => ActualEisensteinCubic.O

namespace SevenEighths.CenteredMomentSupport

open UniqueFactorizationMonoid IdealMobiusDivisorSum CanonicalQuadraticSieve

section
variable (I : Ideal O)

section
variable (S : Finset (Ideal O))

def supportExtract  :=
  ((normalizedFactors I).filter (fun P => P ∈ S)).prod

def supportResidual  :=
  ((normalizedFactors I).filter (fun P => P ∉ S)).prod

theorem supportExtract_factors :
    normalizedFactors (supportExtract I S) = (normalizedFactors I).filter (fun P => P ∈ S) :=
  normalizedFactors_prod_eq_self_of_subset (fun _ h => (Multiset.mem_filter.mp h).1)

theorem supportResidual_factors :
    normalizedFactors (supportResidual I S) = (normalizedFactors I).filter (fun P => P ∉ S) :=
  normalizedFactors_prod_eq_self_of_subset (fun _ h => (Multiset.mem_filter.mp h).1)

theorem supportExtract_ne_zero : supportExtract I S ≠ 0 :=
  prod_ne_zero_of_subset_normalizedFactors (fun _ h => (Multiset.mem_filter.mp h).1)

theorem supportResidual_ne_zero : supportResidual I S ≠ 0 :=
  prod_ne_zero_of_subset_normalizedFactors (fun _ h => (Multiset.mem_filter.mp h).1)

end

theorem support_reconstruct (hI : I ≠ 0) (S) :
    supportExtract I S * supportResidual I S = I := by
  rw [supportExtract, supportResidual, ← Multiset.prod_add, Multiset.filter_add_not]
  exact Ideal.prod_normalizedFactors_eq_self hI

section
variable (S : Finset (Ideal O))

theorem supportExtract_support :
    primeSupport (supportExtract I S) = primeSupport I ∩ S := by
  ext P
  simp [primeSupport, supportExtract_factors]

theorem supportResidual_support :
    primeSupport (supportResidual I S) = primeSupport I \ S := by
  ext P
  simp [primeSupport, supportResidual_factors]

end

section
variable (J : Ideal O)

theorem extracted_residual_coprime (S) :
    IsCoprime (supportExtract I S) (supportResidual J S) := by
  apply (IdealCoprimeSieveOperator.primeSupport_disjoint_iff
    (supportExtract_ne_zero I S) (supportResidual_ne_zero J S)).mp
  rw [supportExtract_support, supportResidual_support]
  exact Finset.disjoint_left.mpr (by
    grind)

theorem common_support_residual_coprime :
    let S := primeSupport I ∩ primeSupport J
    IsCoprime (supportResidual I S) (supportResidual J S) := by
  dsimp only
  apply (IdealCoprimeSieveOperator.primeSupport_disjoint_iff
    (supportResidual_ne_zero I _) (supportResidual_ne_zero J _)).mp
  rw [supportResidual_support, supportResidual_support]
  apply Finset.disjoint_left.mpr
  grind

theorem supportExtract_mul (hI : I ≠ 0) (hJ : J ≠ 0)
    (S) :
    supportExtract (I * J) S = supportExtract I S * supportExtract J S := by
  simp only [supportExtract, normalizedFactors_mul hI hJ, Multiset.filter_add, Multiset.prod_add]

end

end

theorem supportExtract_prime (P) (hP : Prime P) (S) :
    supportExtract P S = if P ∈ S then P else 1 := by
  simp only [supportExtract, by
      simpa using normalizedFactors_prod_of_prime (m := ({P} : Multiset (Ideal O)))
        (by intro Q hQ; simpa only [Multiset.mem_singleton.mp hQ] using hP), Multiset.filter_singleton]
  split_ifs <;> simp

section
variable {ι : Type*} (T : Finset ι) (p : ι → Ideal O) (hp : ∀ i ∈ T, p i ≠ 0) (S : Finset (Ideal O))
include hp

theorem supportExtract_prod :
    supportExtract (∏ i ∈ T, p i) S = ∏ i ∈ T, supportExtract (p i) S := by
  induction T using Finset.cons_induction with
  | empty => simp only [Finset.prod_empty, supportExtract, normalizedFactors_one, Multiset.filter_zero, Multiset.prod_zero]
  | cons i T hi ih =>
    rw [Finset.prod_cons, Finset.prod_cons,
      supportExtract_mul _ _ (hp i (Finset.mem_cons_self _ _))
        (Finset.prod_ne_zero_iff.mpr (fun j hj => hp j (Finset.mem_cons_of_mem hj))) S,
      ih (fun j hj => hp j (Finset.mem_cons_of_mem hj))]

theorem supportResidual_prod :
    supportResidual (∏ i ∈ T, p i) S = ∏ i ∈ T, supportResidual (p i) S := by
  induction T using Finset.cons_induction with
  | empty => simp only [Finset.prod_empty, supportResidual, normalizedFactors_one, Multiset.filter_zero, Multiset.prod_zero]
  | cons i T hi ih =>
    rw [Finset.prod_cons, Finset.prod_cons,
      show supportResidual (p i * ∏ x ∈ T, p x) S = supportResidual (p i) S * supportResidual (∏ x ∈ T, p x) S by simp only [supportResidual, normalizedFactors_mul (hp i (Finset.mem_cons_self _ _)) (Finset.prod_ne_zero_iff.mpr (fun j hj => hp j (Finset.mem_cons_of_mem hj))), Multiset.filter_add, Multiset.prod_add],
      ih (fun j hj => hp j (Finset.mem_cons_of_mem hj))]

end

open CompletedGauss hiding primeSupport

open CenteredMomentSupportedCorrelation

def idealCorrelation (I J : Ideal O) (hI : Supported I) (hJ : Supported J) (j)  :=
  actualCorrelation (primaryGenerator I) (primaryGenerator J)
    ((supported_span_primaryGenerator_iff I).mpr hI) ((supported_span_primaryGenerator_iff J).mpr hJ) j
