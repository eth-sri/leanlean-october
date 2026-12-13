module

public import OAI.NumberTheory.DirichletL.Detector.CompensatedTriple
public import OAI.NumberTheory.DirichletL.Detector.TupleKernel

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical
open MeasureTheory ProbeMellinBoundary

section
variable (η : HeckeFamily.Character) (S : EisIdeals) (C : CalibrationData) (D : EisIdeal) (σ υ ξ : ℝ)
  (u : NonzeroFrequency) (t : HeightSpace)

def highRowOnLines : ℂ :=
  star (C.residueMonoid u.val)*frequencyWeight ((ξ:ℂ)+t.1.2*Complex.I) u*
    markedIdealHighSeries S D η u.val ((σ:ℂ)+t.1.1*Complex.I)
      ((υ:ℂ)+t.2*Complex.I) ((ξ:ℂ)+t.1.2*Complex.I)

lemma highRowOnLines_eq_tsum :
    highRowOnLines η S C D σ υ ξ u t=
      ∑'q : (EisIdeal×EisIdeal)×EisIdeal×EisIdeal,initialHighOnLines S D η (fun H=>star <| C.residueMonoid H.val)
        σ υ ξ (u,q) t := by
  unfold highRowOnLines markedIdealHighSeries initialHighOnLines fullHighCoefficient
  exact tsum_mul_left (a:=star (C.residueMonoid u.val)*frequencyWeight ((ξ:ℂ)+t.1.2*Complex.I) u)
    (f:=fun q : (EisIdeal×EisIdeal)×EisIdeal×EisIdeal=>markedIdealHighSummand S D η u.val
      ((σ:ℂ)+t.1.1*Complex.I) ((υ:ℂ)+t.2*Complex.I) ((ξ:ℂ)+t.1.2*Complex.I)
      q.1.1 q.1.2 q.2.1 q.2.2) |>.symm

end

lemma initialHighMajorant_row_summable (σ υ ξ : ℝ) (hσ : 3/2<σ) (hυ : 2<υ) (hξ : 1/6<ξ)
    (u : NonzeroFrequency) : Summable fun q : (EisIdeal×EisIdeal)×EisIdeal×EisIdeal=>initialHighMajorant σ υ ξ (u,q) := by
  exact highAbsoluteMajorant_summable (σ:ℂ) (υ:ℂ) (ξ:ℂ) hσ hυ hξ |>.mul_left ‖frequencyWeight (ξ:ℂ) u‖

section
variable (η : HeckeFamily.Character) (S : EisIdeals) (C : CalibrationData) (D : EisIdeal) (σ υ ξ : ℝ)
  (hσ : 3/2<σ) (hυ : 2<υ) (hξ : 1/6<ξ) (u : NonzeroFrequency)
include hσ hυ hξ

lemma highRowOnLines_continuous :
    Continuous <| highRowOnLines η S C D σ υ ξ u := by
  change Continuous (highRowOnLines η S C D σ υ ξ u ·)
  simp_rw [highRowOnLines_eq_tsum]
  apply continuous_tsum _ (initialHighMajorant_row_summable σ υ ξ hσ hυ hξ u)
    fun q t=>initialHighOnLines_norm_le S D η (fun H=>star <| C.residueMonoid H.val)
      (fun H=>by simpa using C.residueMonoid_norm_le_one H.val) σ υ ξ (u,q) t
  intro q
  apply initialHighOnLines_continuous

lemma highRowOnLines_bound (t : HeightSpace) :
    ‖highRowOnLines η S C D σ υ ξ u t‖≤
      ‖frequencyWeight (ξ:ℂ) u‖*(∑'q : (EisIdeal×EisIdeal)×EisIdeal×EisIdeal,highAbsoluteMajorant (σ:ℂ) (υ:ℂ) (ξ:ℂ) q) := by
  rw [highRowOnLines_eq_tsum]
  have hm := initialHighMajorant_row_summable σ υ ξ hσ hυ hξ u
  have hb (q : (EisIdeal×EisIdeal)×EisIdeal×EisIdeal) := initialHighOnLines_norm_le S D η
    (fun H=>star <| C.residueMonoid H.val)
    (fun H=>by simpa using C.residueMonoid_norm_le_one H.val) σ υ ξ (u,q) t
  have hs := Summable.of_nonneg_of_le (fun q=>norm_nonneg _) hb hm
  apply norm_tsum_le_tsum_norm hs |>.trans
  simpa only [initialHighMajorant,tsum_mul_left] using (hs.tsum_le_tsum hb hm)

end

lemma highRows_counting_product_integrable {ρ : Type*} [Countable ρ]
    [MeasurableSpace ρ] [MeasurableSingletonClass ρ]
    (e : ρ→NonzeroFrequency) (he : Function.Injective e)
    (η : HeckeFamily.Character) (S : EisIdeals) (C : CalibrationData) (D : EisIdeal)
    (σ υ ξ : ℝ) (hσ : 3/2<σ) (hυ : 2<υ) (hξ : 1<ξ)
    (T : HeightSpace→ℂ) (hT : Integrable T heightMeasure) (hcT : Continuous T) :
    Integrable (fun p : ρ×HeightSpace=>highRowOnLines η S C D σ υ ξ (e p.1) p.2*T p.2)
      <| (Measure.count:Measure ρ).prod heightMeasure := by
  let A := ∑'q : (EisIdeal×EisIdeal)×EisIdeal×EisIdeal,highAbsoluteMajorant (σ:ℂ) (υ:ℂ) (ξ:ℂ) q
  have hA : 0≤A := tsum_nonneg <| highAbsoluteMajorant_nonneg _ _ _
  have hb : Integrable (fun r : ρ=>‖frequencyWeight (ξ:ℂ) <| e r‖*A) Measure.count := by
    rw [integrable_count_iff]
    simpa only [Function.comp_def,Real.norm_eq_abs,abs_of_nonneg <| mul_nonneg (norm_nonneg _) hA] using
      frequencyWeight_summable_norm (ξ:ℂ) hξ |>.comp_injective he |>.mul_right A
  apply hb.mul_prod hT.norm |>.mono'
  · apply Measurable.aestronglyMeasurable
    apply measurable_from_prod_countable_right
    intro r
    exact highRowOnLines_continuous η S C D σ υ ξ hσ hυ (by linarith) (e r) |>.mul hcT |>.measurable
  · apply Filter.Eventually.of_forall
    intro p
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (highRowOnLines_bound η S C D σ υ ξ hσ hυ (by linarith) (e p.1) p.2) <| norm_nonneg _

open HeckeInverseAmplification

local instance : Countable Eis := ActualEisensteinCubic.latticeCoordEquiv.injective.countable
local instance : MeasurableSpace FreeRow := ⊤
local instance : MeasurableSingletonClass FreeRow := ⟨fun _=>trivial⟩

def compensatedRowOnLines {K : ℕ} (η : HeckeFamily.Character) (S : EisIdeals)
    (C : CalibrationData) (p : Fin K→Eis) (W0 W1 : 𝒮ℂ) (X Y Z : ℝ)
    (u : NonzeroFrequency) (t : HeightSpace) : ℂ :=
  sourceMellinWeight W0 W1 X Y Z ((3:ℂ)+t.1.1*Complex.I)
    ((3:ℂ)+t.2*Complex.I) ((2:ℂ)+t.1.2*Complex.I)*
  (∏i,(elementNorm <| p i:ℂ)^((2:ℂ)+t.1.2*Complex.I-1))*
    (star (C.residueMonoid u.val)*frequencyWeight ((2:ℂ)+t.1.2*Complex.I) u*
      indexedCompensatedHigh η S p u.val ((3:ℂ)+t.1.1*Complex.I)
        ((3:ℂ)+t.2*Complex.I) ((2:ℂ)+t.1.2*Complex.I))

section
variable {ρ : Type*} [Countable ρ] [MeasurableSpace ρ] [MeasurableSingletonClass ρ]

lemma compensatedRows_counting_product_integrable
    (e : ρ→NonzeroFrequency) (he : Function.Injective e)
    {K : ℕ} (η : HeckeFamily.Character) (S : EisIdeals) (C : CalibrationData)
    (p : Fin K→Eis) (hp : ∀i,p i≠0) (W0 W1 : 𝒮ℂ)
    (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (X Y Z : ℝ) (hX : 0<X) (hY : 0<Y) (hZ : 0<Z) :
    Integrable (fun q : ρ×HeightSpace=>compensatedRowOnLines η S C p W0 W1 X Y Z (e q.1) q.2)
      <| (Measure.count:Measure ρ).prod heightMeasure := by
  let F : Finset (Fin K)→ρ×HeightSpace→ℂ := fun J q=>tuplePhysicalScalar η p J*
    (highRowOnLines η S C ⟮∏i∈Finset.univ\J,p i⟯ 3 3 2 (e q.1) q.2*
      sourceMellinWeight W0 W1 (X/elementNorm (∏i∈J,p i)) (Y/elementNorm (∏i∈J,p i))
        (Z*elementNorm (∏i∈Finset.univ\J,p i))
        ((3:ℂ)+q.2.1.1*Complex.I) ((3:ℂ)+q.2.2*Complex.I) ((2:ℂ)+q.2.1.2*Complex.I))
  have hF (J : Finset <| Fin K) : Integrable (F J) <| (Measure.count:Measure ρ).prod heightMeasure := by
    apply Integrable.const_mul
    apply highRows_counting_product_integrable e he η S C _ 3 3 2 (by norm_num) (by norm_num) (by norm_num)
      fun t =>sourceMellinWeight W0 W1 (X/elementNorm (∏i∈J,p i))
        (Y/elementNorm (∏i∈J,p i)) (Z*elementNorm (∏i∈Finset.univ\J,p i))
        ((3:ℂ)+t.1.1*Complex.I) ((3:ℂ)+t.2*Complex.I) <| (2:ℂ)+t.1.2*Complex.I
    · exact sourceMellinWeight_initial_integrable W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
        _ _ _ (div_pos hX <| tuple_norm_pos p hp J) (div_pos hY <| tuple_norm_pos p hp J)
        (mul_pos hZ <| tuple_norm_pos p hp (Finset.univ\J)) 3 2 3 <| by norm_num
    · exact sourceMellinWeight_initial_continuous W0 W1 a1 b1 ha1 hW1
        _ _ _ (div_pos hX <| tuple_norm_pos p hp J) (div_pos hY <| tuple_norm_pos p hp J)
        (mul_pos hZ <| tuple_norm_pos p hp (Finset.univ\J)) 3 2 3 <| by norm_num
  apply integrable_finsetSum (Finset.univ:Finset (Fin K)).powerset (fun J _=>hF J) |>.congr
  apply Filter.Eventually.of_forall
  intro q
  symm
  apply compensatedRow_kernel_subsets <;> assumption

lemma counting_product_integral_tsum (F : ρ×HeightSpace→ℂ)
    (hF : Integrable F <| (Measure.count:Measure ρ).prod heightMeasure) :
    (∫t,∑'r,F (r,t) ∂heightMeasure)=∑'r,∫t,F (r,t) ∂heightMeasure := by
  calc
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hF.prod_left_ae] with t ht
      exact integral_count_eq_tsum _ ht |>.symm
    _ = _ := Eq.trans (integral_prod_symm F hF).symm <| by rw [integral_prod F hF,integral_count_eq_tsum _ hF.integral_prod_left]

end

theorem compensatedRowTripleIntegral_eq_tsum {K : ℕ} (η : HeckeFamily.Character)
    (S : EisIdeals) (C : CalibrationData) (p : Fin K→Eis) (hp : ∀i,p i≠0)
    (W0 W1 : 𝒮ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (X Y Z : ℝ) (hX : 0<X) (hY : 0<Y) (hZ : 0<Z) :
    compensatedRowTripleIntegral η S C W0 W1 p X Y Z=
      ∑'u : FreeRow,((1/(2*Real.pi):ℝ):ℂ)^3*
        ∫t,compensatedRowOnLines η S C p W0 W1 X Y Z ⟨u.val,u.property.1⟩ t ∂heightMeasure := by
  let e : FreeRow→NonzeroFrequency := fun u=>⟨u.val,u.property.1⟩
  have hi := compensatedRows_counting_product_integrable e (fun a b h=>Subtype.ext <| congrArg (fun u : NonzeroFrequency=>u.val) h) η S C p hp W0 W1
    a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y Z hX hY hZ
  unfold compensatedRowTripleIntegral compensatedRowSeries
  rw [tsum_mul_left]
  congr 1
  rw [←counting_product_integral_tsum _ hi]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  simp only [compensatedRowOnLines,e,tsum_mul_left,mul_assoc]

end OAI.SevenEighths.ProbePhysical
