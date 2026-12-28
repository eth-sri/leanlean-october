module

public import OAI.NumberTheory.DirichletL.Detector.RadialSpectral
public import OAI.NumberTheory.DirichletL.Detector.Transformed

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePhysical

open CompletedGauss CanonicalQuadraticSieve

local notation "O" => ActualEisensteinCubic.O

def radialMellinPhysicalProbe (η) (C)
    (D) (W0) (W1 : ℝ→ℂ) (X Y Z σ : ℝ)  :=
  (Y:ℂ)⁻¹*∑'s : {I : Ideal O // Supported I},
    if ∀P∈C.excluded,¬P∣s.val then
      let a := primaryGenerator s.val
      let has := (supported_span_primaryGenerator_iff s.val).mpr s.property
      let qs : ℝ := Ideal.absNorm s.val
      W1 (qs/Y)*CanonicalRowCompletion.idealRowHom C.generator s.val /
        (C.tau*C.residueMonoid a* Real.sqrt (elementNorm C.generator*qs*X))*
      verticalIntegral 4 (fun t=>(Real.sqrt qs:ℂ)⁻¹*(Z ^t*Complex.exp (t^2))*
        ∑'p : Ideal O×Ideal O,radialMellinSpectralTerm η C C.excluded D a has W0
          (elementNorm C.generator*qs*X) σ t p.1 p.2)
    else 0
