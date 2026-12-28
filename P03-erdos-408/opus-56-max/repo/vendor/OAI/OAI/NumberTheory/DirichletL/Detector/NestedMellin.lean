module

public import OAI.NumberTheory.DirichletL.Detector.PhysicalRadial
public import OAI.NumberTheory.DirichletL.Detector.OuterMellin

@[expose] public noncomputable section

namespace OAI

open MeasureTheory

open scoped Classical

namespace SevenEighths.ProbePhysical

open CompletedGauss CanonicalQuadraticSieve

local notation "O" => ActualEisensteinCubic.O

def nestedMellinPhysicalProbe (η) (C)
    (D) (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z ξ υ : ℝ)  :=
  ∑'s : {I : Ideal O // Supported I},
    if ∀P∈C.excluded,¬P∣s.val then
      let a := primaryGenerator s.val
      let has := (supported_span_primaryGenerator_iff s.val).mpr s.property
      let qs : ℝ := Ideal.absNorm s.val
      verticalIntegral υ (fun w=> Y ^(w-1)* qs ^(-w)*mellin W1 w*
        (CanonicalRowCompletion.idealRowHom C.generator s.val /
          (C.tau*C.residueMonoid a* Real.sqrt (elementNorm C.generator*qs*X)))*
        verticalIntegral 4 (fun t=>(Real.sqrt qs:ℂ)⁻¹*(Z ^t*Complex.exp (t^2))*
          ∑'p : Ideal O×Ideal O,radialMellinSpectralTerm η C C.excluded D a has W0
            (elementNorm C.generator*qs*X) ξ t p.1 p.2))
    else 0

lemma verticalIntegral_mul_const (σ) (F) (c) :
    verticalIntegral σ (fun s=>F s*c)=verticalIntegral σ F*c := by
  unfold verticalIntegral
  rw [integral_mul_const,mul_assoc]
