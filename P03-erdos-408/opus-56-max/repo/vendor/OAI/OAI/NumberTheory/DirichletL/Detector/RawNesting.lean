module

public import OAI.NumberTheory.DirichletL.Detector.RawIndexGrouping

@[expose] public noncomputable section

namespace OAI

open MeasureTheory

namespace SevenEighths.ProbePhysical

open ProbeMellinBoundary CanonicalQuadraticSieve

local notation "O" => ActualEisensteinCubic.O

local instance : Countable O := ActualEisensteinCubic.latticeCoordEquiv.injective.countable

local instance : Countable (Ideal O) := ConcretePrimeRowBridge.idealGenerator_injective.countable

local instance : MeasurableSpace O := ⊤

local instance : MeasurableSingletonClass O := ⟨fun _=>trivial⟩

local instance : MeasurableSpace (Ideal O) := ⊤

local instance : MeasurableSingletonClass (Ideal O) := ⟨fun _=>trivial⟩

local instance (S : Finset (Ideal O)) : MeasurableSpace (SourceRawIndex S) := ⊤

local instance (S : Finset (Ideal O)) : MeasurableSingletonClass (SourceRawIndex S) := ⟨fun _=>trivial⟩

abbrev PhysicalNestedSpace (S) := SourceOuter S× ℝ× ℝ× CompletedPair× ℝ×NonzeroFrequency

def physicalRawNesting (S : Finset (Ideal O)) : SourceRawIndex S×HeightSpace ≃ᵐ PhysicalNestedSpace S :=
  ((sourceRawGroupingMeasurable S).prodCongr (MeasurableEquiv.refl HeightSpace)).trans physicalNestingEquiv

def originalNestedOnLines (η) (S)
    (hS : ∀P∈S,P.IsMaximal) (D) (W0 W1) (X Y Z)
    (p : PhysicalNestedSpace S)  :=
  originalRawOnLines η S hS D W0 W1 X Y Z
    ⟨(p.2.2.2.2.2,(p.2.2.2.1,p.1.val)),p.1.property⟩ ((p.2.2.1,p.2.2.2.2.1),p.2.1)

theorem originalRaw_integral_eq_nesting (η : HeckeFamily.Character)
    (S : Finset (Ideal O)) (hS : ∀P∈S,P.IsMaximal) (hpS : ∀P∈S,Prime P)
    (hbad : fixedBadPrimes⊆S) (D : Ideal O) (W0 W1 : SchwartzMap ℝ ℂ)
    (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (X Y Z : ℝ) (hX : 0<X) (hY : 0<Y) (hZ : 0<Z) :
    ∫p : SourceRawIndex S×HeightSpace,originalRawOnLines η S hS D W0 W1 X Y Z p.1 p.2
      ∂ (Measure.count:Measure (SourceRawIndex S)).prod heightMeasure =
    ∑'K : SourceOuter S,∫w : ℝ,∫t : ℝ,∑'IJ : CompletedPair,∫z : ℝ,∑'H : NonzeroFrequency,
      originalNestedOnLines η S hS D W0 W1 X Y Z (K,(w,(t,(IJ,(z,H))))) := by
  have hp := show MeasurePreserving (physicalRawNesting S) ((Measure.count:Measure (SourceRawIndex S)).prod heightMeasure) ((Measure.count:Measure (SourceOuter S)).prod (volume.prod (volume.prod ((Measure.count:Measure CompletedPair).prod (volume.prod (Measure.count:Measure NonzeroFrequency)))))) from (((MeasurePreserving.id Measure.count).prod
              (((MeasurePreserving.id volume).prod ((measurePreserving_prodAssoc volume Measure.count (volume.prod Measure.count)).comp (((Measure.measurePreserving_swap (μ:=Measure.count) (ν:=volume)).prod
                    (Measure.measurePreserving_swap (μ:=Measure.count) (ν:=volume))).comp (((measurePreserving_prodAssoc Measure.count volume (Measure.count.prod volume)).symm MeasurableEquiv.prodAssoc).comp (((MeasurePreserving.id Measure.count).prod (measurePreserving_prodAssoc volume Measure.count volume)).comp (((MeasurePreserving.id Measure.count).prod
                            ((Measure.measurePreserving_swap (μ:=Measure.count) (ν:=volume)).prod (MeasurePreserving.id volume))).comp (((MeasurePreserving.id Measure.count).prod ((measurePreserving_prodAssoc Measure.count volume volume).symm MeasurableEquiv.prodAssoc)).comp (measurePreserving_prodAssoc Measure.count Measure.count (volume.prod volume))))))))).comp ((Measure.measurePreserving_swap (μ:=(Measure.count.prod Measure.count).prod (volume.prod volume)) (ν:=volume)).comp
                    ((measurePreserving_prodAssoc (Measure.count.prod Measure.count) (volume.prod volume) volume).symm MeasurableEquiv.prodAssoc)))).comp (measurePreserving_prodAssoc Measure.count (Measure.count.prod Measure.count) ((volume.prod volume).prod volume))).comp
      ((show MeasurePreserving (sourceRawGroupingMeasurable S) Measure.count ((Measure.count:Measure (SourceOuter S)).prod ((Measure.count:Measure CompletedPair).prod (Measure.count:Measure NonzeroFrequency))) by
          rw [count_product,count_product]
          refine ⟨(OAI.SevenEighths.ProbePhysical.sourceRawGroupingMeasurable S).measurable,?_⟩
          apply Measure.ext_of_singleton
          intro b
          rw [Measure.map_apply (OAI.SevenEighths.ProbePhysical.sourceRawGroupingMeasurable S).measurable (measurableSet_singleton b), show OAI.SevenEighths.ProbePhysical.sourceRawGroupingMeasurable S ⁻¹' {b}={(OAI.SevenEighths.ProbePhysical.sourceRawGroupingMeasurable S).symm b} by
              ext a
              simp [(OAI.SevenEighths.ProbePhysical.sourceRawGroupingMeasurable S).eq_symm_apply]]
          simp).prod (MeasurePreserving.id heightMeasure))
  rw [show ∫p : SourceRawIndex S×HeightSpace,originalRawOnLines η S hS D W0 W1 X Y Z p.1 p.2 ∂ Measure.count.prod heightMeasure = ∫p : PhysicalNestedSpace S,originalNestedOnLines η S hS D W0 W1 X Y Z p ∂ Measure.count.prod (volume.prod (volume.prod (Measure.count.prod (volume.prod Measure.count)))) by exact hp.integral_comp' (originalNestedOnLines η S hS D W0 W1 X Y Z)]
  apply integral_physical_nesting
  exact (hp.symm (physicalRawNesting S)).integrable_comp_of_integrable (originalRaw_counting_product_integrable η S hS hpS hbad D W0 W1 a0 b0 a1 b1
        ha0 ha1 hW0 hW1 X Y Z hX hY hZ)
