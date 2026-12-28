module

public import OAI.NumberTheory.DirichletL.Dictionary.InverseMarkedReferenceDeleted
public import OAI.NumberTheory.DirichletL.Dictionary.InverseMarkedUniform
public import OAI.NumberTheory.DirichletL.Dictionary.InverseMarkedReferenceShift

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.DetectorDictionaryInverseMarkedPhysicalRows

open HeckeInverseAmplification HeckeDetectorRawFiber HeckeDetectorCoefficientTransfer InverseMoment

local notation "O"=>HeckeFamily.O

def actualRow (u:FreeRow):NonzeroElement:=⟨u.val,u.property.1⟩

theorem actualRow_injective:Function.Injective actualRow:=by
  intro u v he
  exact Subtype.ext (congrArg (fun w=>w.val) he)

theorem actual_rows_sum (rows)(f:NonzeroElement→ℝ):
    ∑u∈rows.image actualRow,f u =∑u∈rows,f (actualRow u) :=
  Finset.sum_image (fun _u _ _v _ h=>actualRow_injective h)

theorem oriented_child (reverse)(W)(v):
    orientedProfile reverse (childLogTest W v)=
      childLogTest (orientedProfile reverse W) (orientedFrequency reverse v) :=by
  cases reverse
  · rfl
  · exact DetectorDictionaryInverseRawConjugateGates.childLogTest_conjugate W v

variable {M:Ideal O}[NeZero M]{H:Subgroup (O⧸M)ˣ}{Label Slot:Type*}
  {U a ε tstar T allowance:ℝ}{i:ℕ}

omit [NeZero M] in
theorem physicalProduct_eq (F:Fiber M H Label Slot U a ε tstar T allowance i)
    (selected:Finset Slot)(u:FreeRow):
    F.physicalProduct selected u=
      ∏s:selected,HeckePrimeRow.canonicalPrimeAmplitude M H u.val
        (F.profile s) (F.upper s) (U^ F.widths s) (F.external s):=by
  exact (Finset.prod_coe_sort selected _).symm
