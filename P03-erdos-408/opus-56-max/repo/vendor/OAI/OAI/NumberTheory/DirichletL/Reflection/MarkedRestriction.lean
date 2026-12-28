module

public import OAI.NumberTheory.DirichletL.Reflection.MarkedSource
public import OAI.NumberTheory.DirichletL.Descent.ReflectedDual

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open InverseMoment

open scoped Classical

noncomputable section

variable {ι : Type*} [Fintype ι]

section
variable (A S : Finset ι)

def activeMarks : Finset A := Finset.univ.filter (fun i => i.val∈S)

omit [Fintype ι] in
lemma mem_activeMarks (i) : i∈activeMarks A S ↔ i.val∈S := by
  simp [activeMarks]

end

omit [Fintype ι] in
lemma localActiveWeight_restrict (P : PrimeFamily ι) (j : ι→ℕ) (A S : Finset ι)
    (v : ∀ i : A, (Eis⧸Ideal.span {P.generator i.val})ˣ) :
    localActiveWeight P.generator P.generator_ne_zero
      (mixedPrimeFunction P.generator P.generator_good j S) A v =
    fullLocalFourierWeight (P.restrict A).generator_ne_zero
      (mixedPrimeFunction (P.restrict A).generator (P.restrict A).generator_good
        (fun i => j i.val) (activeMarks A S)) v := by
  unfold localActiveWeight fullLocalFourierWeight
  apply Finset.prod_congr rfl
  intro i hi
  congr 1
  funext x
  exact (show mixedPrimeFunction (P.restrict A).generator (P.restrict A).generator_good (fun i => j i.val) (activeMarks A S) i x = mixedPrimeFunction P.generator P.generator_good j S i.val x by
      simp only [mixedPrimeFunction,mem_activeMarks]
      rfl).symm
