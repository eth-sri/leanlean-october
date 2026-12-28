module

public import OAI.NumberTheory.DirichletL.Moments.RetainedReflection
public import OAI.NumberTheory.DirichletL.Moments.ReflectedNormalization

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentOriginalReflectionApproximation

open HeckeFamily CenteredMomentReflectionDeletion CenteredMomentReflectionMass CenteredMomentSectorLocalization CenteredMomentReflectedTruncation CenteredMomentReflectedAnnuli CenteredMomentNaturalPrimitive EisensteinSchwartzPoisson

section
variable (η : Character) (F : ℝ→ℂ)

def finiteAnnularColumn (R Y)  :=
  if hY : 0<Y then ∑n∈retainedAnnuli R Y hY, Real.sqrt (dyadicScale n) *
    HeckeDyadic.polynomial η false (annularProfile F (dyadicScale n)) (dyadicScale n*Y) 0 0 else 0

lemma finiteAnnularColumn_eq (hF : DecayTwo F)
    (R Y) (hY : 0<Y) : finiteAnnularColumn η F R Y=
      HeckeDyadic.polynomial η false (fun x=> retainedWeight R x *F x) Y 0 0 := by
  rw [finiteAnnularColumn,dite_eq_left hY]
  exact (retained_finite_series η F hF R Y hY).symm

end

variable (χ ψ : Character)

def retainedOriginal (W) (X R t)  :=
  let S := redundantSet χ.modulus ψ.modulus
  ∑D∈S.powerset,∑'H : SmoothIdeal S,coefficient ψ ψ.inverse S D H*
    finiteAnnularColumn χ.inverse
      (paperRadialFourier (CompletedHeight.normTwistedSource W t)) R
      (ψ.modulus.absNorm * Ideal.absNorm (∏P∈D,P) /(X*norm H.val))

lemma radical_le_original
    (hcap : ψ.modulus.absNorm*(redundantIdeal χ.modulus ψ.modulus).absNorm≤χ.modulus.absNorm) :
    Ideal.absNorm (redundantIdeal χ.modulus ψ.modulus) ≤(χ.modulus.absNorm:ℝ) := by
  have hp : 1≤ψ.modulus.absNorm := Nat.one_le_iff_ne_zero.mpr
    (Ideal.absNorm_eq_zero_iff.not.mpr ψ.modulus_ne_bot)
  exact_mod_cast by
    nlinarith
