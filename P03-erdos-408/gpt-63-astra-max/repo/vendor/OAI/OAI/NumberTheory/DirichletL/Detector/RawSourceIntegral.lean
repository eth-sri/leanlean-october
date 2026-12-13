module

public import OAI.NumberTheory.DirichletL.Detector.RawNesting
public import OAI.NumberTheory.DirichletL.Detector.RawNestedJoin
public import OAI.NumberTheory.DirichletL.Detector.RawArithmetic

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical
open MeasureTheory ProbeMellinBoundary CanonicalQuadraticSieve

local instance (S : EisIdeals) : MeasurableSpace <| SourceRawIndex S := ⊤

section
variable (η : HeckeFamily.Character) (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal)

def rawPhysicalTotalIntegral (D : EisIdeal) (W0 W1 : 𝒮ℂ) (X Y Z : ℝ) : ℂ :=
  ((1/(2*Real.pi):ℝ):ℂ)^3*
    ∫p : SourceRawIndex S×HeightSpace,originalRawOnLines η S hS D W0 W1 X Y Z p.1 p.2
      ∂((Measure.count:Measure (SourceRawIndex S)).prod heightMeasure)

variable (hpS : ∀P∈S,Prime P) (hbad : fixedBadPrimes⊆S) (hSne : S.Nonempty) (D : EisIdeal)
  (W0 W1 : 𝒮ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
  (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1) (X Y Z : ℝ)
  (hX : 0<X) (hY : 0<Y) (hZ : 0<Z)
include hpS hbad ha0 ha1 hW0 hW1 hX hY hZ

theorem rawNestedPhysicalProbe_eq_integral :
    rawNestedPhysicalProbe η (calibrationForSet S hS) D W0 W1 X Y Z 2 3=
      rawPhysicalTotalIntegral η S hS D W0 W1 X Y Z := by
  unfold rawPhysicalTotalIntegral
  rw [originalRaw_integral_eq_nesting η S hS hpS hbad D W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
    X Y Z hX hY hZ]
  unfold rawNestedPhysicalProbe
  simp only [calibrationForSet_excluded]
  simp only [verticalIntegral,integral_const_mul,tsum_mul_left]
  unfold originalNestedOnLines originalRawOnLines
  simp only [Complex.ofReal_ofNat]
  ring_nf
  congr 1
  let e : SourceOuter S ≃ SourceOuter (calibrationForSet S hS).excluded :=
    Equiv.subtypeEquivRight fun K=>by rw [calibrationForSet_excluded]
  rw [←e.tsum_eq]
  apply tsum_congr
  intro K
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro w
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  apply tsum_congr
  intro IJ
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  apply tsum_congr
  intro H
  congr 1 ; ring

include hSne in
theorem markedPhysicalProbe_eq_raw_integral :
    markedPhysicalProbe η (calibrationForSet S hS) D W0 W1 X Y Z=
      rawPhysicalTotalIntegral η S hS D W0 W1 X Y Z := by
  rw [markedPhysicalProbe_eq_nested_mellin η S hS hSne D W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
    X Y Z 2 3 hX hY hZ <| by norm_num,nestedMellinPhysicalProbe_eq_raw]
  exact rawNestedPhysicalProbe_eq_integral η S hS hpS hbad D W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
    X Y Z hX hY hZ

end

local instance (S : EisIdeals) : MeasurableSpace <| SourceRawIndex S := ⊤
local instance (S : EisIdeals) : MeasurableSingletonClass <| SourceRawIndex S := ⟨fun _=>trivial⟩

variable (η : HeckeFamily.Character) (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal)

section
variable (hpS : ∀P∈S,Prime P) (hbad : fixedBadPrimes⊆S) (D : EisIdeal) (W0 W1 : 𝒮ℂ)
  (X Y Z : ℝ) (hX : 0<X) (i : SourceRawIndex S) (p : HeightSpace)

def rawSourceOnLines : ℂ :=
  initialHighOnLines S D η (fun H=>star <| calibrationForSet S hS |>.residueMonoid H.val)
    3 3 2 (sourceRawEmbedding S i) p *sourceMellinWeight W0 W1 X Y Z
      ((3:ℂ)+p.1.1*Complex.I) ((3:ℂ)+p.2*Complex.I) ((2:ℂ)+p.1.2*Complex.I)

include hpS hbad hX in
lemma originalRawOnLines_eq_source :
    originalRawOnLines η S hS D W0 W1 X Y Z i p=
      rawSourceOnLines η S hS D W0 W1 X Y Z i (sourceHeightShear.symm p) := by
  rw [originalRawOnLines,rawPhysicalMellinTerm_eq_source η S hS hpS hbad D _ _ _ i.property.1
    i.property.2 W0 W1 X Y Z hX i.val.1]
  have he : (4:ℂ)+p.1.1*Complex.I+1-((2:ℂ)+p.1.2*Complex.I)=
      3+((p.1.1-p.1.2:ℝ):ℂ)*Complex.I := by push_cast;ring
  have hs : sourceHeightShear.symm p=((p.1.1-p.1.2,p.1.2),p.2) := rfl
  simp only [rawSourceOnLines,initialHighOnLines,he,hs,sourceRawEmbedding,Complex.ofReal_ofNat]
  ring

end

lemma rawSourceOnLines_integrable (D : EisIdeal) (W0 W1 : 𝒮ℂ)
    (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (X Y Z : ℝ) (hX : 0<X) (hY : 0<Y) (hZ : 0<Z) :
    Integrable (fun p : SourceRawIndex S×HeightSpace=>rawSourceOnLines η S hS D W0 W1 X Y Z p.1 p.2)
      <| (Measure.count:Measure (SourceRawIndex S)).prod heightMeasure := by
  have hm (H : NonzeroFrequency) : ‖star <| calibrationForSet S hS |>.residueMonoid H.val‖≤1 := by
    simpa only [norm_star] using calibrationForSet S hS |>.residueMonoid_norm_le_one H.val
  unfold rawSourceOnLines
  apply initialHigh_counting_product_integrable (sourceRawEmbedding S) (sourceRawEmbedding_injective S)
    S D η (fun H=>star <| calibrationForSet S hS |>.residueMonoid H.val) hm 3 3 2
    (by norm_num) (by norm_num) (by norm_num)
    fun p =>sourceMellinWeight W0 W1 X Y Z
      ((3:ℂ)+p.1.1*Complex.I) ((3:ℂ)+p.2*Complex.I) <| (2:ℂ)+p.1.2*Complex.I
  · exact sourceMellinWeight_initial_integrable W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
      X Y Z hX hY hZ 3 2 3 <| by norm_num
  · exact sourceMellinWeight_initial_continuous W0 W1 a1 b1 ha1 hW1
      X Y Z hX hY hZ 3 2 3 <| by norm_num

section
variable (hpS : ∀P∈S,Prime P) (hbad : fixedBadPrimes⊆S) (D : EisIdeal) (W0 W1 : 𝒮ℂ)
  (X Y Z : ℝ)

include hpS hbad in
lemma rawPhysicalTotalIntegral_eq_source (hX : 0<X) :
    rawPhysicalTotalIntegral η S hS D W0 W1 X Y Z=
      ((1/(2*Real.pi):ℝ):ℂ)^3*
        ∫p : SourceRawIndex S×HeightSpace,rawSourceOnLines η S hS D W0 W1 X Y Z p.1 p.2
          ∂((Measure.count:Measure (SourceRawIndex S)).prod heightMeasure) := by
  unfold rawPhysicalTotalIntegral
  congr 1
  let e :=
    MeasurableEquiv.refl (SourceRawIndex S) |>.prodCongr sourceHeightShear.symm
  have hp : MeasurePreserving e ((Measure.count:Measure (SourceRawIndex S)).prod heightMeasure)
      <| (Measure.count:Measure (SourceRawIndex S)).prod heightMeasure :=
    MeasurePreserving.id _ |>.prod <| sourceHeightShear_preserving.symm sourceHeightShear
  have he := hp.integral_comp' fun p =>
    rawSourceOnLines η S hS D W0 W1 X Y Z p.1 p.2
  refine Eq.trans ?_ he
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro p
  apply originalRawOnLines_eq_source <;> assumption

def rawSourceTripleIntegral : ℂ :=
  ((1/(2*Real.pi):ℝ):ℂ)^3*∫p : HeightSpace,
    sourceMellinWeight W0 W1 X Y Z ((3:ℂ)+p.1.1*Complex.I)
      ((3:ℂ)+p.2*Complex.I) ((2:ℂ)+p.1.2*Complex.I)*
    rawArithmeticSeries S D η (calibrationForSet S hS) ((3:ℂ)+p.1.1*Complex.I)
      ((3:ℂ)+p.2*Complex.I) ((2:ℂ)+p.1.2*Complex.I) ∂heightMeasure

end

variable (hpS : ∀P∈S,Prime P) (hbad : fixedBadPrimes⊆S) (hSne : S.Nonempty) (D : EisIdeal)
  (W0 W1 : 𝒮ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
  (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1) (X Y Z : ℝ)
  (hX : 0<X) (hY : 0<Y) (hZ : 0<Z)
include hpS hbad ha0 ha1 hW0 hW1 hX hY hZ

lemma rawPhysicalTotalIntegral_eq_triple :
    rawPhysicalTotalIntegral η S hS D W0 W1 X Y Z=
      rawSourceTripleIntegral η S hS D W0 W1 X Y Z := by
  rw [rawPhysicalTotalIntegral_eq_source η S hS hpS hbad D W0 W1 X Y Z hX]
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

include hSne in
theorem markedPhysicalProbe_eq_raw_triple :
    markedPhysicalProbe η (calibrationForSet S hS) D W0 W1 X Y Z=
      rawSourceTripleIntegral η S hS D W0 W1 X Y Z := by
  rw [markedPhysicalProbe_eq_raw_integral η S hS hpS hbad hSne D W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
    X Y Z hX hY hZ]
  exact rawPhysicalTotalIntegral_eq_triple η S hS hpS hbad D W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
    X Y Z hX hY hZ

end OAI.SevenEighths.ProbePhysical
