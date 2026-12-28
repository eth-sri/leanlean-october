module

public import OAI.NumberTheory.DirichletL.Reflection.MarkedRow

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CompletedGauss CanonicalQuadraticSieve CanonicalRowCompletion InverseMoment

open scoped Classical

noncomputable section

lemma freePrimeRow_zero_at_prime (I Q : Ideal Eis) (hI : Supported I)
    (P : FreePrimeIndex I Q) (n : Eis) (hn : n∈P.val.val) : freePrimeRow I hI Q n=0 := by
  unfold freePrimeRow
  apply Finset.prod_eq_zero (Finset.mem_univ P)
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hn,MulChar.map_zero]

lemma primaryGenerator_mem_of_ideal_dvd (P A : Ideal Eis) (hPA : P∣A) : primaryGenerator A∈P := by
  by_cases hz : primaryGenerator A=0
  · rw [hz]
    exact Ideal.zero_mem _
  exact (Ideal.dvd_iff_le.mp hPA) (((primaryGenerator_spec A hz).1.le) (by simp))

variable {σ : Type*} [Fintype σ] (I Q : Ideal Eis) (hI : Supported I) (S : PrimeFamily σ) (P : FreePrimeIndex I Q) (i : σ) (heq : S.ideal i=P.val.val)
include P i heq

lemma free_row_whole_mark_overlap (A : Ideal Eis) :
    freePrimeRow I hI Q (primaryGenerator A)*
      (∏ j, if S.ideal j∣A then 1 else 0)=0 := by
  by_cases hd : S.ideal i∣A
  · grind [primaryGenerator_mem_of_ideal_dvd, freePrimeRow_zero_at_prime]
  · have hz : (∏ j, if S.ideal j∣A then (1:ℂ) else 0)=0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      grind
    grind

theorem markedCompletedT_free_overlap_zero
    (φ) (W) (X) :
    markedCompletedT (φ*freePrimeRow I hI Q) W X
      (fun A => ∏ j, if S.ideal j∣A then 1 else 0)=0 := by
  unfold markedCompletedT
  calc
    _ = ∑' n : Ideal Eis, ∑' b : Ideal Eis, (0:ℂ) := by
      apply tsum_congr
      intro n
      apply tsum_congr
      intro b
      rw [mul_comm φ (freePrimeRow I hI Q),summand_mul_fixed_twist]
      have hgen : primaryGenerator (n*b^3)=primaryGenerator n* primaryGenerator b ^3 := by
        rw [primaryGenerator_mul,show primaryGenerator (b^3)=primaryGenerator b^3 from map_pow primaryGeneratorHom b 3]
      grind [free_row_whole_mark_overlap]
    _ = 0 := by simp
