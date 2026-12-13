module

public import OAI.NumberTheory.DirichletL.Moments.FirstSectorEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstSectorTransform
open scoped Classical
open ActualEisensteinCubic CanonicalQuadraticSieve CenteredMomentSourceRow
open CenteredMomentFirstSectors CenteredMomentCompleteCommon

theorem residualPool_supported (C : EisIdeal) (hC : C≠0) (S : EisIdeals)
    (a : residualPool C hC <| supportedColumns S) : Supported (a:EisIdeal) := by
  exact supported_mul_iff C a |>.mp (Finset.mem_filter.mp <| mem_residualPool C hC (supportedColumns S) a |>.mp a.property).2 |>.2

theorem commonLabels_supported (S : EisIdeals)
    (p : commonLabels (supportedColumns S) <| supportedColumns S) :
    Supported p.val.1 ∧ Supported p.val.2 := by
  obtain ⟨q,hq,he⟩ := Finset.mem_image.mp p.property
  have hq₁ := Finset.mem_filter.mp (Finset.mem_product.mp hq).1 |>.2
  have hq₂ := Finset.mem_filter.mp (Finset.mem_product.mp hq).2 |>.2
  rw [← he]
  exact ⟨commonPart_supported _ _ hq₁,commonPart_supported _ _ hq₂⟩

end OAI.SevenEighths.CenteredMomentFirstSectorTransform
