module

public import OAI.NumberTheory.DirichletL.Moments.SecondSummedBlock
public import OAI.NumberTheory.DirichletL.Moments.CommonHeightEnvelope
public import OAI.NumberTheory.DirichletL.Moments.SourceAbsoluteEnvelope
public import OAI.NumberTheory.DirichletL.Moments.WholeDivisorShell
public import OAI.NumberTheory.DirichletL.Moments.SecondMaskedWindow
public import OAI.NumberTheory.DirichletL.Moments.SecondRadicalColumns
public import OAI.NumberTheory.DirichletL.Moments.SecondWindowBudget

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentSecondOriginalChildren

open CenteredMomentSectorLocalization

local notation "O" => ActualEisensteinCubic.O

open CenteredMomentCommonHeightEnvelope CenteredMomentCommonRadialData CenteredMomentCommonRadialPointwise CenteredMomentRadialEligibleEnergy

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

section
variable (s : Input ι) (C : Ideal O)

def core (C0 Z δ E:ℝ)  :=
  C0*Z^δ*(profileCost s*E)*(s.X₁*s.X₂*∏i,s.P i)/ Ideal.absNorm C

omit [DecidableEq ι] in
lemma envelope_eq_core (L) (C0 Z δ E) :
    envelope s C L C0 Z δ E=core s C C0 Z δ E/ Ideal.absNorm L :=by
  unfold envelope core;ring

end

def sourceRadial (keep:O→Prop) (Φ:𝓢(ℝ,ℂ)) (H:ℝ) (hH:0<H)
    (hΦ:∀z:O,0≤(Φ (normValue z/H)).re) : Radial :=
  ⟨keep,Φ,H,hH,fun z=>by simpa only [normValue_eq_embedding] using hΦ z⟩
