module

public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalStability
public import OAI.NumberTheory.DirichletL.Moments.ScaleSupremum

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentEnergyProfiles

open CenteredMomentScaleSupremum

structure Test (a b:ℝ) where
  profile : 𝓢(ℝ,ℂ)
  support : Function.support (profile:ℝ→ℂ)⊆Set.Icc a b

def lower (a b:ℝ):ℕ→ℝ
  | 0=>a
  | n+1=>lower a b n/max 1 b

lemma lower_pos (a b)(ha:0<a)(n):0<lower a b n :=by
  induction n with
  | zero=>exact ha
  | succ n ih=>exact div_pos ih (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

section
variable (W : 𝓢(ℝ,ℂ)) (j : Fin 2)

def derivativeChoice :=
  if j=0 then W else DetectorDictionaryInverseUniform.scaleCLM W

lemma derivativeChoice_apply:
    derivativeChoice W j =scaleTest W j :=by
  unfold derivativeChoice scaleTest
  split_ifs
  · rfl
  · exact funext (DetectorDictionaryInverseUniform.scaleCLM_apply W)

end

section
variable (a b : ℝ)

lemma derivativeChoice_support(W:𝓢(ℝ,ℂ))
    (hs:Function.support W ⊆Set.Icc a b)(j):
    Function.support (derivativeChoice W j:ℝ→ℂ)⊆Set.Icc a b :=by
  rw [derivativeChoice_apply]
  exact scaleTest_support W a b hs j

lemma lower_antitone(ha:0<a):Antitone (lower a b):=by
  apply antitone_nat_of_succ_le
  intro n
  exact div_le_self (lower_pos a b ha n).le (le_max_left _ _)

end

open CenteredMomentSectorLocalization in
lemma annulus_support : Function.support (fun x =>(annulus x:ℂ))⊆Set.Icc (1/4) 1 :=by
  intro x hx
  have hn:annulus x≠0:=by simpa using hx
  exact ⟨(lt_of_not_ge (fun h=>hn (annulus_zero_low x h))).le,
    (lt_of_not_ge (fun h=>hn (annulus_zero_high x h))).le⟩

def annulusTemplate:Test (1/4) 1 where
  profile:=(HasCompactSupport.of_support_subset_isCompact isCompact_Icc annulus_support).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp CenteredMomentSectorLocalization.annulus_smooth)
  support:=annulus_support

lemma annulusTemplate_apply (x):annulusTemplate.profile x= CenteredMomentSectorLocalization.annulus x :=rfl

def annulusSeed (a b)(ha:a≤1/4)(hb:1≤b):Test a b where
  profile:=annulusTemplate.profile
  support:=fun _x hx=>⟨ha.trans (annulusTemplate.support hx).1,
    (annulusTemplate.support hx).2.trans hb⟩
