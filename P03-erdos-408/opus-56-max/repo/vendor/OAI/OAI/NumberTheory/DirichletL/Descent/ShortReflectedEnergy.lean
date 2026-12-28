module

public import OAI.NumberTheory.DirichletL.Descent.ShortCompletionEnergy
public import OAI.NumberTheory.DirichletL.Reflection.CubeCompletedEnergy

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.InverseMoment

universe v

variable {σ : Type v} [Fintype σ] [DecidableEq σ] (lists : σ→Finset (Ideal Eis)) (w : ∀i,lists i→ℂ)

def tupleDivisibilityMark (A) :=
  ∑p:∀i,lists i,(∏i,w i (p i))*∏i,if (p i).val∣A then 1 else 0

theorem completed_tuple_mark
    (Ψ) (W) (hW:HasCompactSupport W)
    (X) (hX:0<X) (H):
    markedCompletedT Ψ W X (fun A=>tupleDivisibilityMark lists w (H^3*A))=
      ∑p:∀i,lists i,(∏i,w i (p i))*markedCompletedT Ψ W X
        (fun A=>∏i,if (p i).val∣H^3*A then 1 else 0) := by
  unfold tupleDivisibilityMark
  rw [markedCompletedT_finset_sum Finset.univ Ψ W hW X hX]
  simp only [markedCompletedT_const_mul]
