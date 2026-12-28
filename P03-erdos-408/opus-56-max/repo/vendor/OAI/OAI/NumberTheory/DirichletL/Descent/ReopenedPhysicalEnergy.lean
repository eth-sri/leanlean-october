module

public import OAI.NumberTheory.DirichletL.Descent.ReopenedPhysicalSplit

public section

namespace OAI.SevenEighths.InverseMoment

open ActualEisensteinCubic SecondPassArithmetic

open ConcreteTraceCRT (eisEmbedding)

local notation "O" => ActualEisensteinCubic.O

theorem rowFamilyEnergy_le_of_full_split (labels)
    (P) (K) (hK : 0<K) (A B C)
    (he : ∑ I∈labels,∑' z:O,rowMajorant (‖eisEmbedding z‖^2/K)*(‖P I z‖^2:ℝ) =A+B+C) :
    CanonicalRowCompletion.rowFamilyEnergy labels P K ≤ ‖A‖+‖B‖+‖C‖ := by
  unfold CanonicalRowCompletion.rowFamilyEnergy
  simp only [nonzeroRowMajorantSum_eq_sub _ K hK,Finset.sum_sub_distrib,Complex.sub_re]
  rw [he]
  have hn : 0≤(∑ I∈labels,((‖P I 0‖^2:ℝ):ℂ)).re := by
    simp only [Complex.re_sum,Complex.ofReal_re]
    positivity
  simp only [Complex.add_re]
  linarith [Complex.re_le_norm A,Complex.re_le_norm B,Complex.re_le_norm C]
