module

public import OAI.NumberTheory.DirichletL.Reflection.ThreeBlocks

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CubicEisenstein CompletedGauss FiniteGaussPhase

open scoped Classical

noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Eis} {N a c : Eis} {mode : Bool}

noncomputable local instance frozenSplitFinite (P : Ideal Eis) [P.IsMaximal] : Fintype (Eis ⧸ P) := Fintype.ofFinite _

section
variable [∀ i, (Ideal.span {p i}).IsMaximal]

def frozenArgument
    (hg : ∀ i, λ₀ ∉ Ideal.span {p i}) (j : ι → ℕ) (F)  :=
  ∏ i ∈ F, frozenCofactorCharacter (Ideal.span {p i}) (hg i) (j i)

def frozenCore
    (hp : ∀ i, p i ≠ 0) (hg : ∀ i, λ₀ ∉ Ideal.span {p i}) (c)
    (j : ι → ℕ) (F)  :=
  ∏ i ∈ F, frozenPrimeScalar (p i) c (hp i) (hg i) (j i) *
    frozenCofactorCharacter (Ideal.span {p i}) (hg i) (j i) (∏ k ∈ F.erase i, p k)

end

theorem frozen_cofactor_split (hp : ∀ i, p i ≠ 0) (R S F)
    (hRS : Disjoint R S) (hF : Disjoint (R ∪ S) F) (hu : R ∪ S ∪ F = Finset.univ)
    (i) (hi : i ∈ F) :
    cofactor p i = (∏ k ∈ F.erase i, p k)*(∏ k ∈ R, p k)* ∏ k ∈ S, p k := by
  apply mul_left_cancel₀ (hp i)
  rw [prime_mul_cofactor,← hu,Finset.prod_union hF,Finset.prod_union hRS,
    ← Finset.mul_prod_erase F p hi]
  ring

variable [∀ i, (Ideal.span {p i}).IsMaximal]

theorem frozenPhase_split
    (D : ControlledStratumArithmetic p N a c mode)
    (hp : ∀ i, p i ≠ 0) (hg : ∀ i, λ₀ ∉ Ideal.span {p i}) (j)
    (R S F) (hRS : Disjoint R S) (hF : Disjoint (R ∪ S) F)
    (hu : R ∪ S ∪ F = Finset.univ) :
    frozenPhase D hp hg j F = frozenCore hp hg c j F *
      frozenArgument hg j F (∏ i ∈ R, p i) * frozenArgument hg j F (∏ i ∈ S, p i) := by
  unfold frozenPhase
  simp_rw [controlled_frozen_phase]
  have he (i : ι) (hi : i ∈ F) :
      frozenPrimeScalar (p i) c (hp i) (hg i) (j i)*
        frozenCofactorCharacter (Ideal.span {p i}) (hg i) (j i) (cofactor p i) =
      frozenPrimeScalar (p i) c (hp i) (hg i) (j i)*
        frozenCofactorCharacter (Ideal.span {p i}) (hg i) (j i) (∏ k ∈ F.erase i, p k) *
      frozenCofactorCharacter (Ideal.span {p i}) (hg i) (j i) (∏ k ∈ R, p k)*
      frozenCofactorCharacter (Ideal.span {p i}) (hg i) (j i) (∏ k ∈ S, p k) := by
    grind [frozen_cofactor_split]
  rw [Finset.prod_congr rfl he]
  simp only [Finset.prod_mul_distrib,frozenCore,frozenArgument,MonoidHom.finsetProd_apply]

omit [Fintype ι] in
theorem frozenArgument_norm_le_one
    (hg : ∀ i, λ₀ ∉ Ideal.span {p i}) (j) (F) (z) :
    ‖frozenArgument hg j F z‖ ≤ 1 := by
  simp only [frozenArgument,MonoidHom.finsetProd_apply,norm_prod]
  apply Finset.prod_le_one₀
  · simp
  · intro i hi
    unfold frozenCofactorCharacter
    split_ifs
    · exact FiniteRayExpansion.norm_char_le_one ((actualSextic (Ideal.span {p i}) (hg i))⁻¹ ^2)
        (Ideal.Quotient.mk (Ideal.span {p i}) z)
    · exact FiniteRayExpansion.norm_char_le_one (actualSextic (Ideal.span {p i}) (hg i) ^(2*j i+2))
        (Ideal.Quotient.mk (Ideal.span {p i}) z)
