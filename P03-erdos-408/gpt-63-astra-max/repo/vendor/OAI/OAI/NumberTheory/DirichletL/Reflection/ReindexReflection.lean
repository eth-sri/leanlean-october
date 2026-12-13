module

public import OAI.NumberTheory.DirichletL.Reflection.MarkedSource

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

section
open scoped Classical MatrixGroups
open CubicEisenstein FiniteGaussPhase ShortDraftCRT
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

section
variable (a c l : Eis) (p : ι→Eis) (e : κ≃ι)

lemma cofactor_reindex (k : κ) :
    cofactor (fun k => p <| e k) k=cofactor p (e k) := by
  unfold cofactor
  apply Finset.prod_equiv e
  · simp
  simp

lemma finiteCrossNumerator_reindex (h : ι→Eis) :
    finiteCrossNumerator a c l (fun k => p <| e k) (fun k => h <| e k)=
      finiteCrossNumerator a c l p h := by
  unfold finiteCrossNumerator
  simp_rw [cofactor_reindex]
  rw [e.prod_comp,e.sum_comp fun i => h i*cofactor p i]

end

section
variable (p : ι→Eis) (e : κ≃ι)

def unitFrequencyEquiv :
    (∀ k, (Eis⧸⟮p (e k)⟯)ˣ)≃(∀ i, (Eis⧸⟮p i⟯)ˣ) :=
  Equiv.piCongrLeft (fun i => (Eis⧸⟮p i⟯)ˣ) e

omit [Fintype ι] [Fintype κ] in
lemma unitFrequencyEquiv_apply (v : ∀ k, (Eis⧸⟮p (e k)⟯)ˣ) (k : κ) :
    unitFrequencyEquiv p e v (e k)=v k := Equiv.piCongrLeft_apply_apply _ _ _ _

omit [Fintype ι] [Fintype κ] in
lemma unitFrequencyEquiv_one :
    unitFrequencyEquiv p e (fun _ => 1)=(fun _ => 1) := by
  funext i
  obtain ⟨k,rfl⟩ := e.surjective i
  apply unitFrequencyEquiv_apply

end

def reindexControlled {p : ι→Eis} {N a c : Eis} {mode : Bool}
    (D : ControlledStratumArithmetic p N a c mode) (e : κ≃ι) :
    ControlledStratumArithmetic (fun k => p <| e k) N a c mode where
  lift v k := D.lift (unitFrequencyEquiv p e v) <| e k
  lift_period v k := D.lift_period _ _
  lift_residue v k := D.lift_residue _ _ |>.trans <| congrArg Units.val <| unitFrequencyEquiv_apply p e v k
  U := D.U
  w := D.w
  bezout := by simpa only [e.prod_comp] using D.bezout
  sigma k := D.sigma <| e k
  epsilon k := D.epsilon <| e k
  sigma_value k := by simpa only [cofactor_reindex] using D.sigma_value <| e k
  epsilon_value k := by simpa only [cofactor_reindex] using D.epsilon_value <| e k
  matrix v := D.matrix <| unitFrequencyEquiv p e v
  numerator v := by
    rw [D.numerator,finiteCrossNumerator_reindex]
  denominator v := by simpa only [e.prod_comp] using D.denominator <| unitFrequencyEquiv p e v
  matrix_fixed v i j := by
    simpa only [unitFrequencyEquiv_one] using D.matrix_fixed (unitFrequencyEquiv p e v) i j
  conditions v := D.conditions <| unitFrequencyEquiv p e v

end
open scoped Classical
open CubicEisenstein InverseMoment
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ι→Eis} {N a c : Eis} {mode : Bool}

section
variable (D : ControlledStratumArithmetic p N a c mode) (e : κ≃ι)

lemma reindexControlled_matrix_one :
    (reindexControlled D e).matrix (fun _ => 1)=D.matrix (fun _ => 1) := by
  change D.matrix (unitFrequencyEquiv p e fun _ => 1)=_
  rw [unitFrequencyEquiv_one]

lemma reindexControlled_fixedFactor :
    (reindexControlled D e).fixedFactor=D.fixedFactor := by
  unfold ControlledStratumArithmetic.fixedFactor
  rw [reindexControlled_matrix_one]

lemma reindexControlled_U :
    (reindexControlled D e).U=D.U := rfl

end

section
variable (e : κ≃ι) (S : Finset ι)

def reindexMarks : Finset κ := Finset.univ.filter fun k => e k∈S

omit [Fintype ι] in
lemma mem_reindexMarks (k : κ) : k∈reindexMarks e S ↔ e k∈S := by
  simp [reindexMarks]

end

variable [MaximalSpans p] (D : ControlledStratumArithmetic p N a c mode)
  (e : κ≃ι) (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode)
  (hp : ∀ i, p i≠0) (hc : c≠0) (hg : ∀ i, λ₀∉⟮p i⟯) (j : ι→ℕ) (S : Finset ι)

lemma mixedActiveBracket_reindex (k : κ) (x : Eis) :
    mixedActiveBracket (fun k => hp <| e k) (fun k => hg <| e k) (fun k => j <| e k)
      (reindexMarks e S) (reindexControlled D e) k x =mixedActiveBracket hp hg j S D (e k) x := by
  simp only [mixedActiveBracket,mem_reindexMarks]
  rfl

theorem mixedReflectedValue_reindex (W : ℝ→ℂ) (X : ℝ) :
    mixedReflectedValue (reindexControlled D e) s (fun k => hp <| e k) hc (fun k => hg <| e k)
      (fun k => j <| e k) (reindexMarks e S) W X =mixedReflectedValue D s hp hc hg j S W X := by
  have hprod (x : Eis) :
      (∏ k, mixedActiveBracket (fun k => hp <| e k) (fun k => hg <| e k) (fun k => j <| e k)
        (reindexMarks e S) (reindexControlled D e) k x)=∏ i, mixedActiveBracket hp hg j S D i x := by
    simp_rw [mixedActiveBracket_reindex]
    exact e.prod_comp (mixedActiveBracket hp hg j S D · x)
  simp only [mixedReflectedValue,e.prod_comp p,reindexControlled_fixedFactor,
    reindexControlled_matrix_one,reindexControlled_U,hprod]

end OAI.SevenEighths.InverseReflectedPhase
