module

public import OAI.NumberTheory.DirichletL.Moments.FirstSectorEnergy
public import OAI.NumberTheory.DirichletL.Moments.FirstCanonicalFamily

public section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentFirstSectorTransform

open CanonicalQuadraticSieve CenteredMomentSourceRow CenteredMomentFirstSectors CenteredMomentCompleteCommon

local notation "O" => ActualEisensteinCubic.O

theorem residualPool_supported (C : Ideal O) (hC : C≠0) (S : Finset (Ideal O))
    (a : residualPool C hC (supportedColumns S)) : Supported (a:Ideal O) := ((supported_mul_iff C a).mp ((Finset.mem_filter.mp ((mem_residualPool C hC (supportedColumns S) a).mp a.property)).2)).2

theorem commonLabels_supported (S)
    (p : commonLabels (supportedColumns S) (supportedColumns S)) :
    Supported p.val.1 ∧ Supported p.val.2 := by
  obtain ⟨q,hq,he⟩ := Finset.mem_image.mp p.property
  rw [← he]
  exact ⟨commonPart_supported _ _ ((Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2),commonPart_supported _ _ ((Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2)⟩
