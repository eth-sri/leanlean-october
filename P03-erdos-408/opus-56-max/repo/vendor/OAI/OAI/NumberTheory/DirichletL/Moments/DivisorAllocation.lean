module

public import OAI.NumberTheory.DirichletL.Moments.HeckeExpansion
public import OAI.NumberTheory.DirichletL.Moments.MobiusRegroup

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentDivisorAllocation

open IdealMobiusDivisorSum UniqueFactorizationMonoid

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [DecidableEq ι]

def nonemptySelections (s : Finset ι)  := s.powerset.erase ∅

theorem prime_factor_allocation (P) (hP : Prime P)
    (s) (v : ι → Ideal O) :
    (if P ∣ ∏ i ∈ s,v i then (1:ℂ) else 0) =
      ∑ J ∈ nonemptySelections s, (-1:ℂ)^(J.card+1)*
        ∏ i ∈ J, if P ∣ v i then (1:ℂ) else 0 := by
  let f := fun J => (-1)^J.card*∏ i ∈ J,if P∣v i then (1:ℂ) else 0
  have he : ∑ J ∈ nonemptySelections s,f J +1 =
      if P ∣ ∏ i ∈ s,v i then (0:ℂ) else 1 := by
    have hr := Finset.sum_erase_add s.powerset f (Finset.mem_powerset.mpr (Finset.empty_subset s))
    have hh := Finset.prod_sub (fun _i : ι => (1:ℂ))
      (fun i => if P∣v i then (1:ℂ) else 0) s
    simp only [Finset.prod_const_one,mul_one] at hh
    rw [show ∏ i ∈ s, (1- if P ∣ v i then (1:ℂ) else 0) = if P ∣ ∏ i ∈ s,v i then 0 else 1 by
        by_cases h : P ∣ ∏ i ∈ s,v i
        · rw [ite_eq_left h]
          obtain ⟨i,hi,hd⟩ := (hP.dvd_finsetProd_iff v).mp h
          exact Finset.prod_eq_zero hi (by grind)
        · rw [ite_eq_right h]
          apply Finset.prod_eq_one
          intro i hi
          have hd : ¬P∣v i := fun hh => h ((hP.dvd_finsetProd_iff v).mpr ⟨i,hi,hh⟩)
          grind] at hh
    simpa only [nonemptySelections,f,Finset.card_empty,pow_zero,Finset.prod_empty,one_mul] using hr.trans hh.symm
  have hn : (∑ J ∈ nonemptySelections s, (-1)^(J.card+1)*
      ∏ i ∈ J,if P∣v i then (1:ℂ) else 0) = - ∑ J ∈ nonemptySelections s,f J := by
    rw [← Finset.sum_neg_distrib]
    grind
  grind

theorem squarefree_dvd_iff (D I : Ideal O) (hD : Squarefree D) :
    D∣I ↔ ∀ P ∈ primeSupport D,P∣I := by
  constructor
  · intro hd P hP
    exact (dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hP)).trans hd
  · intro h
    rw [← squarefree_support_product_self hD]
    apply Finset.prod_dvd_of_coprime ?_ h
    intro P hP Q hQ hne
    let : P.IsMaximal := (Ideal.isPrime_of_prime (support_prime hP)).isMaximal (support_prime hP).ne_zero
    let : Q.IsMaximal := (Ideal.isPrime_of_prime (support_prime hQ)).isMaximal (support_prime hQ).ne_zero
    exact Ideal.isCoprime_of_isMaximal hne

abbrev Allocation (D : Ideal O) (s : Finset ι) :=
  (P : primeSupport D) → nonemptySelections s

variable (D : Ideal O)

def allocationTerm (s : Finset ι) (v : ι → Ideal O)
    (a : Allocation D s)  :=
  ∏ P : primeSupport D, (-1)^((a P).val.card+1)*
    ∏ i ∈ (a P).val, if (P:Ideal O)∣v i then (1:ℂ) else 0

theorem squarefree_mask_allocation (hD : Squarefree D)
    (s : Finset ι) (v) :
    (if D∣∏ i ∈ s,v i then (1:ℂ) else 0) =
      ∑ a : Allocation D s, allocationTerm D s v a := by
  rw [show (if D∣∏ i ∈ s,v i then (1:ℂ) else 0) = ∏ P : primeSupport D, if (P:Ideal O)∣∏ i ∈ s,v i then (1:ℂ) else 0 by
      by_cases hd : D∣∏ i ∈ s,v i
      · rw [ite_eq_left hd]
        symm
        apply Finset.prod_eq_one
        grind [squarefree_dvd_iff]
      · rw [ite_eq_right hd]
        obtain ⟨P,hP,hnd⟩ := not_forall.mp (fun h => hd ((squarefree_dvd_iff _ _ hD).mpr h))
          |> fun h => by simpa  using h
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨P,hP⟩) (by grind)]
  have hl (P : primeSupport D) :
      (if (P:Ideal O)∣∏ i ∈ s,v i then (1:ℂ) else 0) =
      ∑ J : nonemptySelections s, (-1:ℂ)^(J.val.card+1)*
        ∏ i ∈ J.val, if (P:Ideal O)∣v i then (1:ℂ) else 0 := by
    rw [prime_factor_allocation P (support_prime P.property) s v]
    exact (Finset.sum_coe_sort (nonemptySelections s) (fun J =>
      (-1)^(J.card+1)*∏ i ∈ J,if (P:Ideal O)∣v i then (1:ℂ) else 0)).symm
  simp_rw [hl]
  exact Fintype.prod_sum _
