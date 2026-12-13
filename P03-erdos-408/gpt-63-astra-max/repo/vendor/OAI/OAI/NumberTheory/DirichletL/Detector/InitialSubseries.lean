module

public import OAI.NumberTheory.DirichletL.Detector.InitialIntegral
public import OAI.NumberTheory.DirichletL.Detector.InitialScales

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

abbrev RawHighIndex := NonzeroFrequency×(EisIdeal×EisIdeal)×EisIdeal
def rawHighEmbedding (p : RawHighIndex) : FullHighIndex := (p.1,(p.2.1,(p.2.2,1)))

lemma rawHighEmbedding_injective : Function.Injective rawHighEmbedding := by
  rintro ⟨h,⟨ij,k⟩⟩ ⟨h',⟨ij',k'⟩⟩ he
  simpa only [rawHighEmbedding,Prod.mk.injEq,and_true] using he

end OAI.SevenEighths.ProbePhysical
