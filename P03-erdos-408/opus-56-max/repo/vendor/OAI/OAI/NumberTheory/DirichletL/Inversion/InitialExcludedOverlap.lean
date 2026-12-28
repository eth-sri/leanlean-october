module

public import OAI.NumberTheory.DirichletL.Inversion.InitialExcludedPool

public section

namespace OAI

open CanonicalQuadraticSieve

open scoped Classical

namespace SevenEighths.InverseInitialExcludedOverlap

open InverseInitialOverlap InverseInitialPoissonBridge InverseInitialExcludedPool HeckeFamily

local notation "O"=>ActualEisensteinCubic.O

theorem columns_filter (A E){P j }
    (hE:∀Q∈E,Prime Q)(hPs:Squarefree P)(hj:j∣P)(hP:outside E P):
    columns (originalOutside A E) P j=(columns A P j).filter (outside E) := by
  ext c
  constructor
  · intro hc
    have hd:=(mem_columns hPs hj).mp hc
    apply Finset.mem_filter.mpr
    refine ⟨(mem_columns hPs hj).mpr ⟨hd.1,hd.2.1,hd.2.2.1, (Finset.mem_filter.mp hd.2.2.2).1⟩, column_outside _ E hE hj hP (fun n hn=>(Finset.mem_filter.mp hn).2) hc⟩
    
  · intro hc
    obtain ⟨hcA,hout⟩:=Finset.mem_filter.mp hc
    obtain ⟨hcs,hcj,hres,hnA⟩:=(mem_columns hPs hj).mp hcA
    exact (mem_columns hPs hj).mpr ⟨hcs,hcj,hres,
      Finset.mem_filter.mpr ⟨hnA,by
          intro Q hQ hQn
          rcases (hE Q hQ).dvd_mul.mp hQn with hQj|hQc
          · exact hP Q hQ (hQj.trans hj)
          · exact hout Q hQ (hQc.trans (idealQuotient_dvd hres))⟩⟩

theorem deleted_zero_outside (χ:Character)(E:Finset (Ideal O))
    (hE:∀Q∈E,Prime Q)(I:Ideal O)(hn:¬outside E I):
    idealCoeff (χ.excludePrimes E hE) I=0 := by
  rw [idealCoeff_excludePrimes]
  apply ite_eq_right
  intro hc
  apply hn
  intro Q hQ hd
  exact (hE Q hQ).not_isUnit ((hc Q hQ).isRelPrime hd (dvd_refl Q))

theorem residual_filtered (A E){P j }
    (hE:∀Q∈E,Prime Q)(hPs:Squarefree P)(hj:j∣P)(hP:outside E P)
    (η)(hη:∀I,¬outside E I→η I=0)
    (a)(W)(Z r z G)(u):
    residualNormalizedPolynomial A P j η a W Z r z G u=
    residualNormalizedPolynomial (originalOutside A E) P j η a W Z r z G u := by
  unfold residualNormalizedPolynomial
  rw [columns_filter A E hE hPs hj hP,Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  by_cases hout:outside E c
  · grind
  · rw [ite_eq_right hout]
    simp only [overlapResidualCoefficient,hη c hout,mul_zero,zero_mul]
