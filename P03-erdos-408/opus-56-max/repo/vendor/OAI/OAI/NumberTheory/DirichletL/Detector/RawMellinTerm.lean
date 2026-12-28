module

public import OAI.NumberTheory.DirichletL.Detector.InitialSubseries
public import OAI.NumberTheory.DirichletL.Detector.ContourShear

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

open CompletedGauss CanonicalQuadraticSieve CubicEisenstein EisensteinSchwartzPoisson

local notation "O" => ActualEisensteinCubic.O

variable (η : HeckeFamily.Character)

def rawPhysicalMellinTerm (C)
    (S) (D I J K : Ideal O) (hK : Supported K)
    (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z : ℝ) (H) (t w z)  :=
  physicalMellinCoefficientTerm η C S D I J (primaryGenerator K)
    ((supported_span_primaryGenerator_iff K).mpr hK) X H t z *fullIdealWeight w K*
    Y ^(w-1)* Z ^t*Complex.exp (t^2)*mellin (paperRadialFourier W0) z*mellin W1 w

theorem rawPhysicalMellinTerm_eq_source
    (S : Finset (Ideal O)) (hS : ∀P∈S,P.IsMaximal) (hpS : ∀P∈S,Prime P)
    (hbad : fixedBadPrimes⊆S) (D I J K : Ideal O) (hK : Supported K)
    (hKS : ∀P∈S,¬P∣K) (W0 W1)
    (X Y Z) (hX : 0<X) (H) (t w z) :
    rawPhysicalMellinTerm η (calibrationForSet S hS) S D I J K hK W0 W1 X Y Z H.val t w z=
      sourceMellinWeight W0 W1 X Y Z (t+1-z) w z *
        fullHighCoefficient S D η (fun h=>star ((calibrationForSet S hS).residueMonoid h.val))
          (t+1-z) w z (rawHighEmbedding (H,((I,J),K))) := by
  unfold rawPhysicalMellinTerm
  rw [physicalMellinCoefficientTerm_eq_guarded η S hS hbad D I J (primaryGenerator K)
    ((supported_span_primaryGenerator_iff K).mpr hK) (by
        apply calibrationForSet_coprime_of_excluded S hS
        rwa [(primaryGenerator_spec K (supported_primaryGenerator_ne_zero K hK)).1]) X hX H.val H.property t z,
    guardedHighMellinCoefficient_eq_high η (calibrationForSet S hS) S hpS D I J K hK hKS X H.val
      (t+1-z) w z,sourceMellinWeight_shear]
  simp only [fullHighCoefficient,frequencyWeight,rawHighEmbedding]
  ring
