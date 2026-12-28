module

public import OAI.NumberTheory.DirichletL.Moments.SecondSquarefreeBlock
public import OAI.NumberTheory.DirichletL.Moments.MobiusHarmonicMass

public section

namespace OAI.SevenEighths.CenteredMomentSecondHarmonicBudget

open CenteredMomentSecondWindowBudget

lemma paired_divisor (J₁ J₂) (t E₁ E₂ n) (hn:0≤n) :
    windowBudget J₁ t (E₁/n)*windowBudget J₂ t (E₂/n)=
      windowBudget J₁ t E₁*windowBudget J₂ t E₂ /n := by
  simp only [windowBudget,Real.sqrt_div' _ hn]
  grind
