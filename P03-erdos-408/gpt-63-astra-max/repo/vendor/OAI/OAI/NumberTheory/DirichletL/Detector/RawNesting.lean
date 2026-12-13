module

public import OAI.NumberTheory.DirichletL.Detector.RawIndexGrouping

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open MeasureTheory ProbeMellinBoundary CanonicalQuadraticSieve

local instance : Countable Eis := ActualEisensteinCubic.latticeCoordEquiv.injective.countable
local instance : Countable EisIdeal := ConcretePrimeRowBridge.idealGenerator_injective.countable
local instance : MeasurableSpace Eis := ⊤
local instance : MeasurableSingletonClass Eis := ⟨fun _=>trivial⟩
local instance : MeasurableSpace EisIdeal := ⊤
local instance : MeasurableSingletonClass EisIdeal := ⟨fun _=>trivial⟩
local instance (S : EisIdeals) : MeasurableSpace <| SourceRawIndex S := ⊤
local instance (S : EisIdeals) : MeasurableSingletonClass <| SourceRawIndex S := ⟨fun _=>trivial⟩

section
variable (S : EisIdeals)

abbrev PhysicalNestedSpace := SourceOuter S×ℝ×ℝ×CompletedPair×ℝ×NonzeroFrequency

def physicalRawNesting : SourceRawIndex S×HeightSpace ≃ᵐ PhysicalNestedSpace S :=
  sourceRawGroupingMeasurable S |>.prodCongr (MeasurableEquiv.refl HeightSpace) |>.trans physicalNestingEquiv

lemma physicalRawNesting_preserving :
    MeasurePreserving (physicalRawNesting S)
      ((Measure.count:Measure (SourceRawIndex S)).prod heightMeasure)
      <| (Measure.count:Measure (SourceOuter S)).prod <| volume.prod <| volume.prod
        <| (Measure.count:Measure CompletedPair).prod <| volume.prod (Measure.count:Measure NonzeroFrequency) := physicalNesting_preserving Measure.count Measure.count Measure.count volume volume volume |>.comp
    <| sourceRawGrouping_preserving S |>.prod <| MeasurePreserving.id heightMeasure

end

variable (η : HeckeFamily.Character) (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal)
  (hpS : ∀P∈S,Prime P) (hbad : fixedBadPrimes⊆S) (D : EisIdeal) (W0 W1 : 𝒮ℂ)
  (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1) (hW0 : Function.support W0⊆Set.Icc a0 b0)
  (hW1 : Function.support W1⊆Set.Icc a1 b1) (X Y Z : ℝ)

def originalNestedOnLines (p : PhysicalNestedSpace S) : ℂ :=
  originalRawOnLines η S hS D W0 W1 X Y Z
    ⟨(p.2.2.2.2.2,(p.2.2.2.1,p.1.val)),p.1.property⟩ ((p.2.2.1,p.2.2.2.2.1),p.2.1)

include hpS hbad ha0 ha1 hW0 hW1 in
theorem originalRaw_integral_eq_nesting (hX : 0<X) (hY : 0<Y) (hZ : 0<Z) :
    (∫p : SourceRawIndex S×HeightSpace,originalRawOnLines η S hS D W0 W1 X Y Z p.1 p.2
      ∂((Measure.count:Measure (SourceRawIndex S)).prod heightMeasure))=
    ∑'K : SourceOuter S,∫w : ℝ,∫t : ℝ,∑'IJ : CompletedPair,∫z : ℝ,∑'H : NonzeroFrequency,
      originalNestedOnLines η S hS D W0 W1 X Y Z (K,(w,(t,(IJ,(z,H))))) := by
  have hi := originalRaw_counting_product_integrable η S hS hpS hbad D W0 W1 a0 b0 a1 b1
    ha0 ha1 hW0 hW1 X Y Z hX hY hZ
  have hp := physicalRawNesting_preserving S
  have hj := hp.symm (physicalRawNesting S) |>.integrable_comp_of_integrable hi
  have he := hp.integral_comp' <| originalNestedOnLines η S hS D W0 W1 X Y Z
  have he' : (∫p : SourceRawIndex S×HeightSpace,originalRawOnLines η S hS D W0 W1 X Y Z p.1 p.2
      ∂((Measure.count:Measure (SourceRawIndex S)).prod heightMeasure))=
      ∫p : PhysicalNestedSpace S,originalNestedOnLines η S hS D W0 W1 X Y Z p
        ∂((Measure.count:Measure (SourceOuter S)).prod <| volume.prod <| volume.prod
          <| (Measure.count:Measure CompletedPair).prod <| volume.prod (Measure.count:Measure NonzeroFrequency)) := he
  rw [he']
  apply integral_physical_nesting
  exact hj

end OAI.SevenEighths.ProbePhysical
