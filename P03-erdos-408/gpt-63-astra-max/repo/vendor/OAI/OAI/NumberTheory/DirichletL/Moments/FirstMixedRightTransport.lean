module

public import OAI.NumberTheory.DirichletL.Moments.FirstMixedNormalizationActual

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstMixedRightTransport
open scoped Classical
open ActualEisensteinCubic HeckeFamily CanonicalQuadraticSieve CenteredMomentSecondHeightFamily
open CenteredMomentCanonicalFirst CenteredMomentCompleteCommon CenteredMomentFirstPhysicalSource
open CenteredMomentFirstMixedRoot CenteredMomentFirstScale

section
variable (C D : EisIdeal)

def swapIndex : CommonIndex C D ≃ CommonIndex D C where
  toFun P := ⟨P.val,by rw [commonSupport_comm];exact P.property⟩
  invFun P := ⟨P.val,by rw [commonSupport_comm];exact P.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma swapIndex_val (P : CommonIndex C D) :
    (swapIndex C D P).val=P.val := rfl

variable (E : Finset <| CommonIndex C D)

def swapSubset :
    Finset <| CommonIndex D C := E.map (swapIndex C D).toEmbedding

lemma swapSubset_product :
    (∏P∈swapSubset C D E,P.val)=∏P∈E,P.val := by
  simp only [swapSubset,Finset.prod_map,Equiv.toEmbedding_apply,swapIndex_val]

lemma swapSubset_generator :
    primeSubsetGenerator (fun P : CommonIndex D C=>P.val) (swapSubset C D E)=
      primeSubsetGenerator (fun P : CommonIndex C D=>P.val) E := by
  unfold primeSubsetGenerator
  rw [swapSubset_product]

lemma swapped_modulus_factor :
    ⟮primeSubsetGenerator (fun P : CommonIndex D C=>P.val)
      (swapSubset C D E)*activeConductor D C⟯=
    ⟮primeSubsetGenerator (fun P : CommonIndex C D=>P.val) E*activeConductor C D⟯ := by
  rw [swapSubset_generator,←Ideal.span_singleton_mul_span_singleton,
    ←Ideal.span_singleton_mul_span_singleton,active_span_swap]

end

theorem right_modulus (η : Character) (C D : EisIdeal) (hC : Supported C)
    (E : Finset <| CommonIndex C D) (ξ₁ ξ₂ : RayFourExpansion.RayCharacter)
    (F : FixedPair η C D hC E ξ₁ ξ₂) :
    F.right.modulus=η.modulus*⟮fixedBadMask⟯*⟮(72:Eis)⟯*
      ⟮primeSubsetGenerator (fun P : CommonIndex D C=>P.val)
        (swapSubset C D E)*activeConductor D C⟯ := by
  rw [swapped_modulus_factor]
  exact F.right_modulus

lemma nominal_swap (C D E : EisIdeal) (K X : ℝ) :
    firstNominalScale D C E K X=firstNominalScale C D E K X := by
  unfold firstNominalScale
  rw [active_span_swap]
  congr 1
  ring

end OAI.SevenEighths.CenteredMomentFirstMixedRightTransport
