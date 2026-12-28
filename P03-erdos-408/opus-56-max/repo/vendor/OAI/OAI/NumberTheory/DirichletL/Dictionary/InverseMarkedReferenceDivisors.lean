module

public import OAI.NumberTheory.DirichletL.Dictionary.InverseMarkedReferenceCoefficients
public import OAI.NumberTheory.DirichletL.Inversion.InitialExcludedPolynomial

public section

namespace OAI

open scoped Classical

namespace SevenEighths.DetectorDictionaryInverseMarkedReference

open HeckeFamily IdealMobiusDivisorSum UniqueFactorizationMonoid

local notation "O"=>HeckeFamily.O

variable {ι:Type*}[Fintype ι][DecidableEq ι]

variable (P : ι→Ideal O) (hP : ∀i,Prime (P i)) (hinj : Function.Injective P)
include hP hinj

omit [DecidableEq ι] in
theorem tuple_product_squarefree : Squarefree (∏i,P i) := by
  rw [←show ∏Q∈Finset.univ.image P,Q =∏i,P i from Finset.prod_image (fun i hi j hj h=>hinj h)]
  exact InverseInitialExcludedPolynomial.prime_product_squarefree _ (by grind)

omit [Fintype ι] in
theorem tuple_subset_product_injective : Function.Injective (fun J =>∏i∈J,P i) := by
  let:∀i,(P i).IsMaximal:=fun i=>(Ideal.isPrime_of_prime (hP i)).isMaximal (hP i).ne_zero
  exact FirstCauchyArithmetic.family_product_injective P hinj

theorem sum_tuple_divisors(f:Ideal O→ℂ) :
    ∑j∈idealDivisors (∏i,P i),f j =∑J∈Finset.univ.powerset,f (∏i∈J,P i) := by
  rw [show idealDivisors (∏i,P i)=Finset.univ.powerset.image (fun J:Finset ι=>∏i∈J,P i) by
      have hs:=tuple_product_squarefree P hP hinj
      rw [←show (idealDivisors (∏i,P i)).filter Squarefree=idealDivisors (∏i,P i) by
          apply Finset.filter_eq_self.mpr
          intro J hJ
          exact hs.squarefree_of_dvd ((mem_idealDivisors hs.ne_zero).mp hJ),squarefree_divisors_eq_image _ hs.ne_zero, show primeSupport (∏i,P i)=Finset.univ.image P by
              ext Q
              rw [primeSupport,Multiset.mem_toFinset,mem_normalizedFactors_iff (Finset.prod_ne_zero_iff.mpr (fun i hi=>(hP i).ne_zero)),Finset.mem_image]
              constructor
              · rintro ⟨hQ,hd⟩
                obtain ⟨i,hi,hd⟩:=(hQ.dvd_finsetProd_iff P).mp hd
                have he:Q=P i:=associated_iff_eq.mp (hQ.associated_of_dvd (hP i) hd)
                grind
              · rintro ⟨i,hi,rfl⟩
                exact ⟨hP i,Finset.dvd_prod_of_mem P hi⟩,
        Finset.powerset_image,Finset.image_image]
      congr 1
      funext J
      exact Finset.prod_image (fun i hi j hj h=>hinj h),Finset.sum_image
    (fun J hJ K hK he=>tuple_subset_product_injective P hP hinj he)]
