module

public import OAI.NumberTheory.DirichletL.Reciprocity.RamifiedSymbol
public import OAI.NumberTheory.DirichletL.CubicSieve.KernelEnergy

@[expose] public noncomputable section

namespace OAI

open AddChar Filter ActualEisensteinCubic EisensteinEmbedding Ideal NumberField Set

namespace FirstPassCubeLabels

open FirstCauchyArithmetic RayFourExpansion

section
variable {ι : Type*} (p : ι → ActualEisensteinCubic.O) (χ : RayCharacter)

theorem supportRay_star (S) :
    supportRay p (star χ) S = star (supportRay p χ S) := by
  simp only [supportRay, rayCharacter, MulChar.star_apply]

theorem supportRay_mul (η) (S) :
    supportRay p (χ * η) S = supportRay p χ S * supportRay p η S := by
  simp only [supportRay, rayCharacter, MulChar.mul_apply]

end

def coreRayCharacter (negative : Bool) (χ ξ : RayCharacter)  :=
  (if negative then star χ else χ) * ξ

def coreRayCoefficient {ι } (p : ι → ActualEisensteinCubic.O) (F) (negative : Bool)
    (χ η ξ)  :=
  (if negative then star (crossCoeff χ η * supportRay p η F)
    else crossCoeff χ η * supportRay p η F) * gCoeff ξ

def coreRayTwist (negative : Bool) (χ ξ : RayCharacter) : ActualEisensteinCubic.O →* ℂ where
  toFun a := rayCharacter (coreRayCharacter negative χ ξ) a
  map_one' := by simp [rayCharacter]
  map_mul' a b := rayCharacter_mul _ a b

@[simp] theorem coreRayTwist_prod {ι : Type*} (p : ι → ActualEisensteinCubic.O)
    (S : Finset ι) (negative : Bool) (χ ξ : RayCharacter) :
    coreRayTwist negative χ ξ (∏ i ∈ S, p i) =
      supportRay p (coreRayCharacter negative χ ξ) S := rfl

end FirstPassCubeLabels

namespace FirstPassCubeLabels

open RayFourExpansion (RayCharacter)

section

variable {ι : Type*} [DecidableEq ι]
  (p : ι → O) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]
  (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
  (hg : ∀ i, lambda ∉ Ideal.span {p i})
  (F D B : Finset ι) (v : ι → ℕ) (ε₁ ε₂ : ι → Bool)
  (negative : Bool) (χ : RayCharacter) (C : Finset ι → ℂ)
  (V : ℝ → ℂ) (y : Finset ι → ℝ) (c d : O)

def dilatedCoreRow (t) (z)  :=
  dilatedRayColumn p hg F D (cubeCoreCoefficient p hp hcop hg B v ε₁ ε₂ negative C V y t)
    negative χ p B v ε₁ ε₂ c d z
