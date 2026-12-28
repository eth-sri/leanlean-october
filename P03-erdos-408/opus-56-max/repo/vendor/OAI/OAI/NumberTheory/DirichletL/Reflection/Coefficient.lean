module

public import OAI.NumberTheory.DirichletL.Reflection.IdealBridge
public import OAI.NumberTheory.DirichletL.Reflection.Norms
public import OAI.NumberTheory.DirichletL.Reflection.FrozenSplit

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CubicEisenstein CompletedGauss LocalReflectionBrackets

open scoped Classical

noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Eis} {N a c : Eis} {mode : Bool}

noncomputable local instance coefficientFinite (P : Ideal Eis) [P.IsMaximal] : Fintype (Eis ⧸ P) := Fintype.ofFinite _

variable [∀ i, (Ideal.span {p i}).IsMaximal]

section
variable (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode)) (hp : ∀ i, p i ≠ 0) (hg : ∀ i, λ₀ ∉ Ideal.span {p i}) (j : ι → ℕ)

def sourceRowPhase (R F) (u) (m)  :=
  residualWithFrozen hp hg c R F * ramifiedBlock hg (fun _ => 1) R
    (sourcePhaseUnit s.index s.phaseUpperUnit u) (sourcePhaseExponent s.index m) * frozenArgument hg j F (∏ i ∈ R, p i)

def sourceSlotPhase (S F) (u) (m)  :=
  markedWithFrozen hp hg c S F * ramifiedBlock hg (fun _ => 0) S
    (sourcePhaseUnit s.index s.phaseUpperUnit u) (sourcePhaseExponent s.index m) * frozenArgument hg j F (∏ i ∈ S, p i)

end

variable (D : ControlledStratumArithmetic p N a c mode) (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode))

def sourceFrozenPhase
    (hp : ∀ i, p i ≠ 0) (hg : ∀ i, λ₀ ∉ Ideal.span {p i})
    (j) (F) (u) (m)  :=
  star D.fixedFactor * frozenCore hp hg c j F * ramifiedBlock hg j F
    (sourcePhaseUnit s.index s.phaseUpperUnit u) (sourcePhaseExponent s.index m)

def sourceColumn (hc : c ≠ 0)
    (hg : ∀ i, λ₀ ∉ Ideal.span {p i}) (j : ι → ℕ) (F)
    (u) (m) (n b)  :=
  fixedCuspArrayWithPhase s.index u
    (s.reflectionStaticPhase c hc (Ideal.Quotient.mk _ (- D.matrix (fun _ => 1) 1 1 *D.U))
      (s.modelDualNumerator u) u) m n b *
  ∏ i ∈ F, bracket (actualSextic (Ideal.span {p i}) (hg i)) (j i)
    (Ideal.Quotient.mk _ (primaryGenerator n* primaryGenerator b ^3))
