module

public import OAI.NumberTheory.DirichletL.Detector.PhysicalRawIntegral
public import OAI.NumberTheory.DirichletL.Detector.RawArithmetic

@[expose] public noncomputable section

namespace OAI

open MeasureTheory

namespace SevenEighths.ProbePhysical

open ProbeMellinBoundary CanonicalQuadraticSieve

local notation "O" => ActualEisensteinCubic.O

local instance (S : Finset (Ideal O)) : MeasurableSpace (SourceRawIndex S) := ⊤

local instance (S : Finset (Ideal O)) : MeasurableSingletonClass (SourceRawIndex S) := ⟨fun _=>trivial⟩

def rawSourceOnLines (η) (S)
    (hS : ∀P∈S,P.IsMaximal) (D) (W0 W1) (X Y Z)
    (i : SourceRawIndex S) (p)  :=
  initialHighOnLines S D η (fun H=>star ((calibrationForSet S hS).residueMonoid H.val))
    3 3 2 (sourceRawEmbedding S i) p *sourceMellinWeight W0 W1 X Y Z
      (3 +p.1.1*Complex.I) (3 +p.2*Complex.I) (2 +p.1.2*Complex.I)

lemma rawSourceOnLines_integrable (η : HeckeFamily.Character)
    (S : Finset (Ideal O)) (hS : ∀P∈S,P.IsMaximal) (D : Ideal O) (W0 W1 : SchwartzMap ℝ ℂ)
    (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (X Y Z : ℝ) (hX : 0<X) (hY : 0<Y) (hZ : 0<Z) :
    Integrable (fun p : SourceRawIndex S×HeightSpace=>rawSourceOnLines η S hS D W0 W1 X Y Z p.1 p.2)
      ((Measure.count:Measure (SourceRawIndex S)).prod heightMeasure) := by
  have hm (H : NonzeroFrequency) : ‖star ((calibrationForSet S hS).residueMonoid H.val)‖≤1 := by
    simpa  using (calibrationForSet S hS).residueMonoid_norm_le_one H.val
  unfold rawSourceOnLines
  apply initialHigh_counting_product_integrable (sourceRawEmbedding S) (sourceRawEmbedding_injective S)
    S D η (fun H=>star ((calibrationForSet S hS).residueMonoid H.val)) hm 3 3 2
    (by norm_num) (by norm_num) (by norm_num)
    (fun p=>sourceMellinWeight W0 W1 X Y Z
      (3+p.1.1*Complex.I) (3+p.2*Complex.I) (2+p.1.2*Complex.I))
  · exact sourceMellinWeight_initial_integrable W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
      X Y Z hX hY hZ 3 2 3 (by norm_num)
  · exact sourceMellinWeight_initial_continuous W0 W1 a1 b1 ha1 hW1
      X Y Z hX hY hZ 3 2 3 (by norm_num)

variable (η : HeckeFamily.Character) (S : Finset (Ideal O)) (hS : ∀P∈S,P.IsMaximal)

def rawSourceTripleIntegral (D) (W0 W1) (X Y Z)  :=
  (1/(2*Real.pi):ℝ) ^3*∫p : HeightSpace,
    sourceMellinWeight W0 W1 X Y Z (3 +p.1.1*Complex.I)
      (3 +p.2*Complex.I) (2 +p.1.2*Complex.I)*
    rawArithmeticSeries S D η (calibrationForSet S hS) (3 +p.1.1*Complex.I)
      (3 +p.2*Complex.I) (2 +p.1.2*Complex.I) ∂heightMeasure

lemma rawPhysicalTotalIntegral_eq_triple (hpS : ∀P∈S,Prime P)
    (hbad : fixedBadPrimes⊆S) (D) (W0 W1 : SchwartzMap ℝ ℂ)
    (a0 b0 a1 b1) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (X Y Z) (hX : 0<X) (hY : 0<Y) (hZ : 0<Z) :
    rawPhysicalTotalIntegral η S hS D W0 W1 X Y Z=
      rawSourceTripleIntegral η S hS D W0 W1 X Y Z := by
  rw [show rawPhysicalTotalIntegral η S hS D W0 W1 X Y Z= ((1/(2*Real.pi):ℝ):ℂ)^3* ∫p : SourceRawIndex S×HeightSpace,rawSourceOnLines η S hS D W0 W1 X Y Z p.1 p.2 ∂ (Measure.count:Measure (SourceRawIndex S)).prod heightMeasure by
      unfold rawPhysicalTotalIntegral
      congr 1
      let e : SourceRawIndex S×HeightSpace ≃ᵐ SourceRawIndex S×HeightSpace :=
        (MeasurableEquiv.refl (SourceRawIndex S)).prodCongr sourceHeightShear.symm
      have hp : MeasurePreserving e (Measure.count.prod heightMeasure)
          (Measure.count.prod heightMeasure) :=
        (MeasurePreserving.id _).prod (sourceHeightShear_preserving.symm sourceHeightShear)
      refine Eq.trans ?_ (hp.integral_comp' (fun p=>
            rawSourceOnLines η S hS D W0 W1 X Y Z p.1 p.2))
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro p
      exact show originalRawOnLines η S hS D W0 W1 X Y Z p.1 p.2= rawSourceOnLines η S hS D W0 W1 X Y Z p.1 (sourceHeightShear.symm p.2) by
          rw [originalRawOnLines,rawPhysicalMellinTerm_eq_source η S hS hpS hbad D _ _ _ p.1.property.1
            p.1.property.2 W0 W1 X Y Z hX p.1.val.1]
          simp only [rawSourceOnLines,initialHighOnLines,show 4+p.2.1.1*Complex.I+1-(2+p.2.1.2*Complex.I)= 3+(p.2.1.1-p.2.1.2:ℝ)*Complex.I by
              push_cast
              ring,show sourceHeightShear.symm p.2=((p.2.1.1-p.2.1.2,p.2.1.2),p.2.2) from rfl,sourceRawEmbedding,Complex.ofReal_ofNat]
          ring]
  unfold rawSourceTripleIntegral
  congr 1
  have hi := rawSourceOnLines_integrable η S hS D W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
    X Y Z hX hY hZ
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards [hi.prod_left_ae] with p hp
  rw [integral_count_eq_tsum _ hp,rawArithmeticSeries_eq_sourceRaw]
  simp only [rawSourceOnLines,initialHighOnLines,Complex.ofReal_ofNat,tsum_mul_right]
  ring
