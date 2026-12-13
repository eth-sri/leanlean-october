module

public import OAI.NumberTheory.DirichletL.Dictionary.InverseMarkedReferenceEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.DetectorDictionaryInverseMarkedReference
open scoped Classical
open HeckeFamily HeckeDetectorRawFiber InverseInitialPhysicalSlots
variable {M:HeckeIdeal}[NeZero M]{H:Subgroup (HeckeO⧸M)ˣ}{Label Slot:Type*}
  {U a ε tstar T allowance:ℝ}{i:ℕ}

def fiberLists (F:Fiber M H Label Slot U a ε tstar T allowance i)(selected:Finset Slot)
    (s:selected) : HeckeIdeals :=
  livePrimes M H (F.profile s) (F.upper s) <| U^F.widths s

end OAI.SevenEighths.DetectorDictionaryInverseMarkedReference
