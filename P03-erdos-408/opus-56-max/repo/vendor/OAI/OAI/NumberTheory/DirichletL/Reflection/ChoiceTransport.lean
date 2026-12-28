module

public import OAI.NumberTheory.DirichletL.Reflection.FixedTuples
public import OAI.NumberTheory.DirichletL.Reflection.OriginalTransport

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

variable (L : σ→Finset (Ideal Eis)) (w : ∀ i,L i→ℂ)

def fixedTupleCoefficient (p : σ→Ideal Eis)  :=
  if hp:∀ i,p i∈L i then ∏ i,w i ⟨p i,hp i⟩ else 0

omit [DecidableEq σ] in
lemma fixedTupleCoefficient_at (p : ∀ i,L i) :
    fixedTupleCoefficient L w (fun i => (p i).val)=∏ i,w i (p i) := by
  simp only [fixedTupleCoefficient,dite_eq_left (fun i => (p i).property)]

omit [DecidableEq σ] in
lemma fixedTupleCoefficient_norm
    (hw : ∀ i P,‖w i P‖≤1) (p) : ‖fixedTupleCoefficient L w p‖≤1 := by
  unfold fixedTupleCoefficient
  split
  · exact slot_coefficient_norm L w hw _
  · simp
