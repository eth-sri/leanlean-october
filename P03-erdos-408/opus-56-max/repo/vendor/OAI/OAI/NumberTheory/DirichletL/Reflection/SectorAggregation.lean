module

public import OAI.NumberTheory.DirichletL.Reflection.InactiveEnergy
public import OAI.NumberTheory.DirichletL.Reflection.FixedLevel

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open ActualEisensteinCubic CubicEisenstein CompletedGauss

open scoped Classical

noncomputable section

def fullRaySector (N : Eis) (rows : Finset (Ideal Eis)) (r : Eis⧸Ideal.span {N^2}) : Finset (Ideal Eis) :=
  rows.filter (fun K => Ideal.Quotient.mk (Ideal.span {N^2}) (primaryGenerator K)=r)

lemma sum_fullRaySectors {M } [AddCommMonoid M] (N)
    [Fintype (Eis⧸Ideal.span {N^2})] (rows) (f : Ideal Eis→M) :
    ∑ r : Eis⧸Ideal.span {N^2}, ∑ K∈fullRaySector N rows r,f K =∑ K∈rows,f K :=
  Finset.sum_fiberwise rows (fun K => Ideal.Quotient.mk (Ideal.span {N^2}) (primaryGenerator K)) f
