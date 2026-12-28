module

public import OAI.NumberTheory.DirichletL.Moments.NaturalFixedRaySourceSupport

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentNaturalFixedRaySource

open HeckeFamily HeckeInverseAmplification CenteredExceptionalProfile CenteredMomentSecondHeightFamily ConcretePrimeRowBridge

local notation "O" => HeckeFamily.O

variable {Δ : ℝ} {D : Parameters.HighData Δ}

variable (F : ProbeFinalAssembly.SourceData D)

def sourceFixedIdeal  :=
  F.modulus⊓Ideal.span { 72 }

lemma sourceFixedIdeal_ne_zero : sourceFixedIdeal F≠0 :=
  Ideal.inf_ne_bot_of_ne_bot (NeZero.ne F.modulus)
    (Ideal.span_singleton_eq_bot.not.mpr (by norm_num))

lemma sourceFixedIdeal_ne_top : sourceFixedIdeal F≠⊤ := by
  have hmem : Ideal.span {goodLambda}∈F.S := by
    apply F.exclusions.bad
    change Ideal.span {goodLambda}∈ {Ideal.span {goodLambda},Ideal.span {2}}
    simp
  intro h
  exact ((F.maximal _ hmem).isPrime).ne_top (top_le_iff.mp (h ▸ inf_le_left.trans (by
      apply Ideal.dvd_iff_le.mp
      exact Finset.dvd_prod_of_mem (fun P=>P) hmem)))

lemma sourceFixedIdeal_le_modulus : sourceFixedIdeal F≤F.modulus := inf_le_left

lemma sourceFixedIdeal_le_72 : sourceFixedIdeal F≤Ideal.span { 72 } := inf_le_right

def sourceExceptional (η) (u : FreeRow)  :=
  FixedInducingRow η (internalQ (sourceFixedIdeal F) η)
    (fixedBadMask*idealGenerator 1) 1 u.val
