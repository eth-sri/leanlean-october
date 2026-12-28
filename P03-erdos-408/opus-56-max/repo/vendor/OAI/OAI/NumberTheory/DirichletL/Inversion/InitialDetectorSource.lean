module

public import OAI.NumberTheory.DirichletL.Inversion.InitialRawDictionary
public import OAI.NumberTheory.DirichletL.Hecke.DetectorCoefficientTransfer
public import OAI.NumberTheory.DirichletL.Hecke.DetectorRelativePrime
public import OAI.NumberTheory.DirichletL.Detector.RayPoolGood

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialDetectorSource

open HeckeFamily HeckeInverseAmplification InverseInitialRawDictionary

section
variable (data : RowData)

def baseCharacter  := data.character ⟨1,one_ne_zero⟩

theorem baseCharacter_coeff (I) :
    idealCoeff (baseCharacter data) I=fixedBase data.η data.m data.f I := by
  rw [HeckeRowClosure.idealCoeff_eq_row data.η (baseCharacter data) data.m data.f 1
    (data.character_spec ⟨1,one_ne_zero⟩),mul_one]
  rfl

theorem base_nonzero_prime (P) (hP : Prime P)
    (hN : (baseCharacter data).modulus.absNorm <(P.absNorm:ℝ)) :
    fixedBase data.η data.m data.f P≠0 := by
  rw [←baseCharacter_coeff]
  exact HeckeDetectorRelativePrime.idealCoeff_ne_zero_of_coprime _ P hP.ne_zero
    (ProbeRaySlots.prime_coprime_of_norm_gt (baseCharacter data) ⟨P,hP⟩ hN)

end

def primeProfile (V : ℝ→ℂ) (D) (ζ : ℂ) (P : Ideal O)  :=
  V (P.absNorm /D)* (P.absNorm /D:ℝ) ^(ζ-1)
