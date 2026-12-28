module

public import OAI.NumberTheory.DirichletL.Moments.ReflectedNormalization
public import OAI.NumberTheory.DirichletL.Moments.FrequencyScaleSupremum
public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationConjugation

public section

namespace OAI

open Set

namespace SevenEighths.CenteredMomentOneReflectionScaleEnergy

open CenteredMomentSectorLocalization

lemma annulus_complex_support :
    Function.support (fun x =>(annulus x:ℂ))⊆Icc (1/4) 1 := by
  intro x hx
  have hn : annulus x≠0 := by simpa using hx
  exact ⟨(lt_of_not_ge (fun h=>hn (annulus_zero_low x h))).le,
    (lt_of_not_ge (fun h=>hn (annulus_zero_high x h))).le⟩
