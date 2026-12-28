module

public import OAI.NumberTheory.DirichletL.Reflection.PunctureAbsorption

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CompletedGauss CanonicalRowCompletion InverseMoment

open scoped Classical

noncomputable section

lemma markedCompletedT_zero_punctured (Ψ) (m f z)
    (P) (hP : Prime P) (hm : m∈P)
    (W) (X) (d) (hd : ∀ A,¬P∣A → d A=0) :
    markedCompletedT (rowTwist Ψ m f z) W X d=0 := by
  have hz (I J : Ideal Eis) : summand (rowTwist Ψ m f z) W X I J*d (I*J^3)=0 := by
    by_cases hdiv : P∣I*J^3
    · rcases hP.dvd_mul.mp hdiv with hI|hJ
      · simp only [summand,CanonicalRowCompletion.columnWeight_zero_of_mask Ψ m f z hP hI hm,zero_div,zero_mul]
      · simp only [summand,cubeWeight_zero_of_prime_mask Ψ m f z hP (hP.dvd_of_dvd_pow hJ) hm,mul_zero,zero_mul]
    grind
  simp only [markedCompletedT,hz,tsum_zero]
