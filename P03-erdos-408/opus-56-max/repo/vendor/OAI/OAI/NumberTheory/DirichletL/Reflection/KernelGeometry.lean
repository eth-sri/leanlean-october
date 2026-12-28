module

public import OAI.NumberTheory.DirichletL.Reflection.Shape
public import OAI.NumberTheory.DirichletL.Reflection.Denominator

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open ActualEisensteinCubic CubicEisenstein CanonicalQuadraticSieve

open scoped Classical

noncomputable section

lemma PrimeFamily.product_span {ι } [Fintype ι] (G : PrimeFamily ι) :
    Ideal.span {∏ i, G.generator i} = ∏ i, G.ideal i := by
  have hf (T : Finset ι) : Ideal.span {∏ i ∈ T, G.generator i} = ∏ i ∈ T, G.ideal i := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      rw [Finset.prod_insert hi,Finset.prod_insert hi,← Ideal.span_singleton_mul_span_singleton,
        G.generator_span,ih]
  exact hf Finset.univ

lemma reflected_conductor_norm {φ σ } [Fintype φ] [Fintype σ]
    (F : PrimeFamily φ) (K : Ideal Eis) (hK : Admissible K) (S : PrimeFamily σ) (c) :
    (Ideal.absNorm (Ideal.span {c*∏ i, (F.reflected K hK S).generator i}):ℝ) =
      (Ideal.absNorm (Ideal.span {c}* ∏ i, F.ideal i):ℝ)*
        (Ideal.absNorm K:ℝ)*(Ideal.absNorm (∏ i, S.ideal i):ℝ) := by
  rw [← Ideal.span_singleton_mul_span_singleton,PrimeFamily.product_span,F.reflected_product]
  simp only [map_mul,Nat.cast_mul]
  ring

def kernelSlope : Fin 4 → ℝ := ![-2,-2,1,3]

def kernelLogCoordinates (QK QP Qn Qb k p n b : ℝ) : Fin 4 → ℝ :=
  ![Real.log (k/QK),Real.log (p/QP),Real.log (n/Qn),Real.log (b/Qb)]

def kernelCenter (C QK QP Qn Qb : ℝ)  := C*Qn*Qb^3/(QK^2*QP^2)

def fixedKernelCoefficient (X tau r) (C D1 D2 : Ideal Eis)  :=
  X/(27*tau^2* Ideal.absNorm C ^2)*r^3*
    Ideal.absNorm D1 *(Ideal.absNorm D2:ℝ)^3
