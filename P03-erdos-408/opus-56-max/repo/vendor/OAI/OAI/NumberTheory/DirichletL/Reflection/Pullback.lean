module

public import OAI.NumberTheory.DirichletL.Reflection.OriginalTransport

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CubicEisenstein InverseMoment

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ι→Eis} {q : κ→Eis}
    {N a c : Eis} {mode : Bool}

section
variable (e : κ≃ι)

omit [Fintype ι] [Fintype κ] in
lemma pullback_generator_eq (h : (fun k => p (e k))=q) :
    (fun i => q (e.symm i))=p := by
  grind

def pullbackControlled (h : (fun k => p (e k))=q)
    (D : ControlledStratumArithmetic q N a c mode)  :=
  castControlled (pullback_generator_eq e h) (reindexControlled D e.symm)

lemma reindexMarks_symm (S) :
    reindexMarks e.symm (reindexMarks e S)=S := by
  ext i
  simp only [mem_reindexMarks,Equiv.apply_symm_apply]

end

theorem mixedReflectedValue_pullback
    [∀ i, (Ideal.span {p i}).IsMaximal] [∀ k, (Ideal.span {q k}).IsMaximal]
    (e : κ≃ι) (h : (fun k => p (e k))=q)
    (D : ControlledStratumArithmetic q N a c mode)
    (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode))
    (hp : ∀ i, p i≠0) (hq : ∀ k, q k≠0) (hc : c≠0)
    (hgp : ∀ i, λ₀∉Ideal.span {p i}) (hgq : ∀ k, λ₀∉Ideal.span {q k})
    (j) (S) (W) (X : ℝ) :
    mixedReflectedValue (pullbackControlled e h D) s hp hc hgp j S W X=
      mixedReflectedValue D s hq hc hgq (fun k => j (e k)) (reindexMarks e S) W X := by
  unfold pullbackControlled
  rw [mixedReflectedValue_cast _ _ s (fun i => hq _) hp hc
    (fun i => hgq _) hgp]
  have he := mixedReflectedValue_reindex D e.symm s hq hc hgq
    (fun k => j (e k)) (reindexMarks e S) W X
  rwa [show (fun i => j _)=j by simp,reindexMarks_symm] at he
