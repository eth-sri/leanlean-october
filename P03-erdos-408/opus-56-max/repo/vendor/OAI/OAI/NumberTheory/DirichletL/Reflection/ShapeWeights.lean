module

public import OAI.NumberTheory.DirichletL.Reflection.Shape
public import OAI.NumberTheory.DirichletL.CubicSieve.Ideal

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open ActualEisensteinCubic CubicEisenstein CompletedGauss CanonicalQuadraticSieve

noncomputable section

@[simp] lemma shapeArgument_one : shapeArgument (1:Eis)=1 := by
  simp [shapeArgument,Ideal.span_singleton_one]

lemma stratumShapeFactor_mul_one {H }
    (s : FixedCuspShape H) (c r) :
    s.stratumShapeFactor (c*r)=s.stratumShapeFactor c*shapeArgument r := by
  simpa  using stratumShapeFactor_mul s c r 1

lemma stratumShapeFactor_frozen_norm {φ } [Fintype φ]
    {H } (s : FixedCuspShape H) (c) (F : PrimeFamily φ) :
    ‖s.stratumShapeFactor (c*primaryGenerator (∏ i,F.ideal i))‖=‖s.stratumShapeFactor c‖ := by
  rw [stratumShapeFactor_mul_one,norm_mul,shapeArgument_norm _ (by
      rw [←F.generator_product]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => F.generator_ne_zero i)),mul_one]

lemma row_shape_weight_norm (r : Ideal Eis→ℂ) (K : Ideal Eis) (hK : Admissible K) :
    ‖r K*shapeArgument (primaryGenerator K)‖=‖r K‖ := by
  rw [norm_mul,shapeArgument_norm _ (PrimaryIdealUnitReindex.primaryGenerator_ne_zero_of_good_factors K hK.1 (fun P hP => (hK.2.2 P hP).1)),mul_one]

lemma slot_shape_weight_norm (aw : Ideal Eis→ℂ) (P) (hP : CubicSieve.Admissible P) :
    ‖aw P*shapeArgument (primaryGenerator P)‖=‖aw P‖ := by
  rw [norm_mul,shapeArgument_norm _ hP.2,mul_one]
