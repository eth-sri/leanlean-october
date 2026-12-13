module

public import OAI.NumberTheory.DirichletL.Moments.DetectorDictionaryUniformTests

@[expose] public noncomputable section

namespace OAI.SevenEighths.DetectorDictionaryInverseUniform
open scoped Classical SchwartzMap
open HeckeInverseAmplification

def scaleCLM : 𝒮ℂ→L[ℝ]𝒮ℂ :=
  (-1/2:ℝ) • ContinuousLinearMap.id ℝ 𝒮ℂ-
    (SchwartzMap.smulLeftCLM ℂ fun x : ℝ=>x).comp (SchwartzMap.derivCLM ℝ ℂ)

lemma scaleCLM_apply (W : 𝒮ℂ) (x : ℝ) : scaleCLM W x=scaleProfile W x := by
  simp only [scaleCLM,sub_apply,smul_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply,
    SchwartzMap.smulLeftCLM_apply_apply Function.HasTemperateGrowth.id',
    SchwartzMap.derivCLM_apply,Complex.real_smul,scaleProfile]
  push_cast
  ring

end OAI.SevenEighths.DetectorDictionaryInverseUniform
