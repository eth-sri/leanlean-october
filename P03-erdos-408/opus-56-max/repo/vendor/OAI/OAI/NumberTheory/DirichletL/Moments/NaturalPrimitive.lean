module

public import OAI.NumberTheory.DirichletL.Hecke.ModulusRefinement
public import OAI.NumberTheory.DirichletL.Hecke.Dyadic

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentNaturalPrimitive

open IdealMobiusDivisorSum UniqueFactorizationMonoid

local notation "O" => HeckeFamily.O

section
variable (M C : Ideal O)

def redundantSet : Finset (Ideal O) := primeSupport M\primeSupport C

def redundantIdeal  := ∏P∈redundantSet M C,P

lemma redundantSet_prime : ∀P∈redundantSet M C,Prime P :=
  fun _ h=>support_prime (Finset.mem_sdiff.mp h).1

lemma redundantSet_subset : redundantSet M C⊆primeSupport M :=
  Finset.sdiff_subset

lemma redundantIdeal_support : primeSupport (redundantIdeal M C)=redundantSet M C := by
  unfold primeSupport redundantIdeal
  rw [factors_support_product (redundantSet_subset M C)]
  exact Finset.val_toFinset _

lemma redundantIdeal_coprime (hC : C≠0) : IsCoprime (redundantIdeal M C) C := by
  apply (IdealCoprimeSieveOperator.primeSupport_disjoint_iff (show redundantIdeal M C≠0 from support_product_ne_zero (redundantSet_subset M C)) hC).mp
  rw [redundantIdeal_support]
  exact Finset.disjoint_left.mpr (fun P hp hc=>(Finset.mem_sdiff.mp hp).2 hc)

lemma primitive_redundant_dvd (hM : M≠0) (hC : C≠0) (hCM : C∣M) :
    C*redundantIdeal M C∣M := (redundantIdeal_coprime M C hC).symm.mul_dvd hCM
    (support_product_dvd hM (redundantSet_subset M C))

end

variable (I M : Ideal O)

lemma coprime_support_iff (hM : M≠0) :
    IsCoprime I M ↔ ∀P∈primeSupport M,IsCoprime I P := by
  have hprod (s : Multiset (Ideal O)) : IsCoprime I s.prod ↔ ∀P∈s,IsCoprime I P := by
    induction s using Multiset.induction_on with
    | empty => simpa using (isCoprime_one_right : IsCoprime I 1)
    | cons a s ih => simp only [Multiset.prod_cons,IsCoprime.mul_right_iff,Multiset.mem_cons,
        forall_eq_or_imp,ih]
  calc
    _ ↔ IsCoprime I (normalizedFactors M).prod := by rw [Ideal.prod_normalizedFactors_eq_self hM]
    _ ↔ _ := by simpa only [primeSupport,Multiset.mem_toFinset] using hprod _

lemma coprime_original_iff (C) (hM : M≠0) (hC : C≠0) (hCM : C∣M) :
    IsCoprime I M ↔ IsCoprime I C ∧ ∀P∈redundantSet M C,IsCoprime I P := by
  constructor
  · intro h
    refine ⟨h.of_isCoprime_of_dvd_right hCM,?_⟩
    grind [coprime_support_iff, redundantSet_subset]
  · rintro ⟨hIC,hIR⟩
    apply (coprime_support_iff I M hM).mpr
    intro P hP
    by_cases hPC : P∈primeSupport C
    · exact (coprime_support_iff I C hC).mp hIC P hPC
    · exact hIR P (Finset.mem_sdiff.mpr ⟨hP,hPC⟩)
