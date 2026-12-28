module

public import OAI.NumberTheory.DirichletL.Detector.InitialProduct
public import OAI.NumberTheory.DirichletL.Detector.RawMellinTerm

@[expose] public noncomputable section

namespace OAI

open MeasureTheory

namespace SevenEighths.ProbePhysical

open ProbeMellinBoundary CanonicalQuadraticSieve

local notation "O" => ActualEisensteinCubic.O

local instance : Countable O := ActualEisensteinCubic.latticeCoordEquiv.injective.countable

local instance : Countable (Ideal O) := ConcretePrimeRowBridge.idealGenerator_injective.countable

def SourceRawIndex (S : Finset (Ideal O)) :=
  {p : RawHighIndex // Supported p.2.2 ∧ ∀P∈S,¬P∣p.2.2}

instance (S : Finset (Ideal O)) : Countable (SourceRawIndex S) := inferInstanceAs (Countable {_p : RawHighIndex // _})

section
variable (S : Finset (Ideal O))

def sourceRawEmbedding (i : SourceRawIndex S)  :=
  rawHighEmbedding i.val

lemma sourceRawEmbedding_injective : Function.Injective (sourceRawEmbedding S) :=
  rawHighEmbedding_injective.comp Subtype.val_injective

end

variable (η : HeckeFamily.Character) (S : Finset (Ideal O)) (hS : ∀P∈S,P.IsMaximal)

def originalRawOnLines (D) (W0 W1) (X Y Z)
    (i : SourceRawIndex S) (p : HeightSpace)  :=
  rawPhysicalMellinTerm η (calibrationForSet S hS) S D i.val.2.1.1 i.val.2.1.2 i.val.2.2 i.property.1
    W0 W1 X Y Z i.val.1.val (4 +p.1.1*Complex.I)
      (3 +p.2*Complex.I) (2 +p.1.2*Complex.I)

theorem originalRaw_counting_product_integrable (hpS : ∀P∈S,Prime P)
    (hbad : fixedBadPrimes⊆S) [MeasurableSpace (SourceRawIndex S)] [MeasurableSingletonClass (SourceRawIndex S)]
    (D) (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1)
    (ha0 : 0<a0) (ha1 : 0<a1) (hW0 : Function.support W0⊆Set.Icc a0 b0)
    (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (X Y Z) (hX : 0<X) (hY : 0<Y) (hZ : 0<Z) :
    Integrable (fun p : SourceRawIndex S×HeightSpace=>originalRawOnLines η S hS D W0 W1 X Y Z p.1 p.2)
      ((Measure.count:Measure (SourceRawIndex S)).prod heightMeasure) := by
  let mask := fun H : NonzeroFrequency=>star ((calibrationForSet S hS).residueMonoid H.val)
  have hm (H : NonzeroFrequency) : ‖mask H‖≤1 := by
    simpa only [mask,norm_star] using (calibrationForSet S hS).residueMonoid_norm_le_one H.val
  let T := fun p : HeightSpace=>sourceMellinWeight W0 W1 X Y Z
    ((3:ℂ)+p.1.1*Complex.I) ((3:ℂ)+p.2*Complex.I) ((2:ℂ)+p.1.2*Complex.I)
  have hi := initialHigh_counting_product_integrable (sourceRawEmbedding S) (sourceRawEmbedding_injective S)
    S D η mask hm 3 3 2 (by norm_num) (by norm_num) (by norm_num) T (sourceMellinWeight_initial_integrable W0 W1 a0 b0 a1 b1
          ha0 ha1 hW0 hW1 X Y Z hX hY hZ 3 2 3 (by norm_num)) (sourceMellinWeight_initial_continuous W0 W1 a1 b1 ha1 hW1
          X Y Z hX hY hZ 3 2 3 (by norm_num))
  apply (((MeasurePreserving.id (Measure.count:Measure (SourceRawIndex S))).prod
        (sourceHeightShear_preserving.symm sourceHeightShear)).integrable_comp_of_integrable hi).congr
  apply Filter.Eventually.of_forall
  intro p
  dsimp only [Function.comp_def,Prod.map]
  rw [originalRawOnLines,rawPhysicalMellinTerm_eq_source η S hS hpS hbad D _ _ _ p.1.property.1
    p.1.property.2 W0 W1 X Y Z hX p.1.val.1]
  simp only [show 4+p.2.1.1*Complex.I+1-(2+p.2.1.2*Complex.I)= 3+(p.2.1.1-p.2.1.2:ℝ)*Complex.I by
      push_cast
      ring,initialHighOnLines,T,show sourceHeightShear.symm p.2=((p.2.1.1-p.2.1.2,p.2.1.2),p.2.2) from rfl,sourceRawEmbedding,mask,id_eq,Complex.ofReal_ofNat]
  ring
