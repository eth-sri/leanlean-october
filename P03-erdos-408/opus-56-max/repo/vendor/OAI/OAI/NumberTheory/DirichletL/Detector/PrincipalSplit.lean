module

public import OAI.NumberTheory.DirichletL.Detector.CompensatedRows

@[expose] public noncomputable section

namespace OAI

open MeasureTheory

namespace SevenEighths.ProbePhysical

open ProbeMellinBoundary HeckeInverseAmplification

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

local instance : Countable O := ActualEisensteinCubic.latticeCoordEquiv.injective.countable

local instance : MeasurableSpace FreeRow := ⊤

local instance : MeasurableSingletonClass FreeRow := ⟨fun _=>trivial⟩

def principalFreeRow : FreeRow := ⟨1,one_ne_zero,by
  intro P
  simp [Ideal.span_singleton_one,←Ideal.one_eq_top]⟩

variable {K : ℕ} (η : HeckeFamily.Character) (S : Finset Id)

def rowIntegral (C)
    (p : Fin K→O) (W0 W1) (X Y Z) (u : FreeRow)  :=
  (1/(2*Real.pi):ℝ) ^3*
    ∫t,compensatedRowOnLines η S C p W0 W1 X Y Z ⟨u.val,u.property.1⟩ t ∂heightMeasure

def principalRowIntegral
    (p : Fin K→O) (W0 W1) (X Y Z)  :=
  (1/(2*Real.pi):ℝ) ^3*∫t : HeightSpace,
    sourceMellinWeight W0 W1 X Y Z (3 +t.1.1*Complex.I)
      (3 +t.2*Complex.I) (2 +t.1.2*Complex.I)*
    (∏i,(elementNorm (p i):ℂ)^(2 +t.1.2*Complex.I -1))*
      indexedCompensatedHigh η S p 1 (3 +t.1.1*Complex.I)
        (3 +t.2*Complex.I) (2 +t.1.2*Complex.I) ∂heightMeasure

variable (C : CalibrationData) (p : Fin K→O)

lemma rowIntegral_principal (W0 W1) (X Y Z) :
    rowIntegral η S C p W0 W1 X Y Z principalFreeRow=principalRowIntegral η S p W0 W1 X Y Z := by
  simp only [rowIntegral,principalRowIntegral,compensatedRowOnLines,principalFreeRow,
    frequencyWeight,elementNorm_one,map_one,star_one,Complex.ofReal_one,Complex.one_cpow,one_mul]

lemma rowIntegral_summable (hp : ∀i,p i≠0) (W0 W1 : SchwartzMap ℝ ℂ)
    (a0 b0 a1 b1) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (X Y Z) (hX : 0<X) (hY : 0<Y) (hZ : 0<Z) :
    Summable (rowIntegral η S C p W0 W1 X Y Z) := by
  let e : FreeRow→NonzeroFrequency := fun u=>⟨u.val,u.property.1⟩
  have hi := (compensatedRows_counting_product_integrable e (fun a b h=>Subtype.ext (congrArg (fun v=>v.val) h)) η S C p hp W0 W1
    a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y Z hX hY hZ).integral_prod_left
  rw [integrable_count_iff] at hi
  exact hi.of_norm.mul_left _
