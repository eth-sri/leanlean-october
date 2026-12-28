module

public import OAI.NumberTheory.DirichletL.Moments.DetectorDictionaryUniformTests

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.DetectorDictionaryInverseUniform

open HeckeInverseAmplification

def scaleCLM  :=
  (-1/2:ℝ) • ContinuousLinearMap.id ℝ (𝓢(ℝ,ℂ))-
    (SchwartzMap.smulLeftCLM ℂ (fun x =>x)).comp (SchwartzMap.derivCLM ℝ ℂ)

lemma scaleCLM_apply (W) (x) : scaleCLM W x=scaleProfile W x := by
  simp only [scaleCLM,sub_apply,smul_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply,
    SchwartzMap.smulLeftCLM_apply_apply Function.HasTemperateGrowth.id',
    SchwartzMap.derivCLM_apply,Complex.real_smul,scaleProfile]
  push_cast
  ring
