module

public import OAI.NumberTheory.DirichletL.Reflection.PunctureLists
public import OAI.NumberTheory.DirichletL.Reflection.CanonicalPool

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open scoped Classical

noncomputable section

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def actualPuncturePrimes (lists : σ→Finset (Ideal Eis)) (m)  :=
  (Finset.univ.biUnion lists).filter (fun P => m∈P)

lemma puncture_period_coprime (Q) (m) (hQ : Q∣Ideal.span {m})
    (P : Ideal Eis) (hP : P.IsMaximal) (hm : m∉P) : IsCoprime Q P := by
  let : P.IsMaximal := hP
  have hp : ¬P∣Ideal.span {m} := by
    intro h
    exact hm ((Ideal.dvd_iff_le.mp h) (Ideal.subset_span (Set.mem_singleton m)))
  exact (maximal_coprime_of_not_dvd P (Ideal.span {m}) hp).symm.of_isCoprime_of_dvd_left hQ
