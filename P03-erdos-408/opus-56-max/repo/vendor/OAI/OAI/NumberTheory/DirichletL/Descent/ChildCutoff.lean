module

public import OAI.NumberTheory.DirichletL.Descent.PoissonTails

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open SecondPassArithmetic

open scoped Classical

open ConcreteTraceCRT (eisEmbedding)

noncomputable section

variable (a : Eis)

def childFrequencyBall (R : ℝ) : Finset Eis :=
  (secondFrequencyCutoff (‖eisEmbedding a‖^2) R).filter
    (fun k => ‖eisEmbedding (a*k)‖^2 ≤ R)

lemma mem_childFrequencyBall (ha : a ≠ 0) (R) (k) :
    k ∈ childFrequencyBall a R ↔ ‖eisEmbedding (a*k)‖^2 ≤ R := by
  have hn : 0 < ‖eisEmbedding a‖^2 := sq_pos_of_pos
    (norm_pos_iff.mpr (ConcreteTraceCRT.eisEmbedding_ne_zero ha))
  simp only [childFrequencyBall, Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
  apply mem_secondFrequencyCutoff
  apply (le_div_iff₀ hn).mpr
  simpa only [map_mul, norm_mul, mul_pow, mul_comm] using h

def nonzeroChildFrequencyBall (R)  :=
  (childFrequencyBall a R).erase 0

lemma mem_nonzeroChildFrequencyBall (ha : a ≠ 0) (R) (k) :
    k ∈ nonzeroChildFrequencyBall a R ↔
      0 < ‖eisEmbedding (a*k)‖^2 ∧ ‖eisEmbedding (a*k)‖^2 ≤ R := by
  simp only [nonzeroChildFrequencyBall, Finset.mem_erase,
    mem_childFrequencyBall a ha, show 0 < ‖eisEmbedding (a*k)‖^2 ↔ k ≠ 0 by
        rw [sq_pos_iff, norm_ne_zero_iff]
        constructor
        · grind
        · intro hk; exact ConcreteTraceCRT.eisEmbedding_ne_zero (mul_ne_zero ha hk)]
