module

public import OAI.NumberTheory.DirichletL.Detector.GramIdealDilation
public import OAI.NumberTheory.DirichletL.Moments.MobiusRegroup

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbeGramCommon

open CanonicalQuadraticSieve IdealMobiusDivisorSum UniqueFactorizationMonoid CenteredMomentMobiusRegroup

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

section
variable (G : Finset SupportedIdeal) (D : Id)

lemma divisorPool_supported (hD : D∈divisorPool G Subtype.val) :
    Supported D := by
  obtain ⟨J,hJ,hd⟩ := Finset.mem_biUnion.mp hD
  exact gram_supported_divisor J.val D J.property ((mem_idealDivisors J.property.1).mp hd)

def poolDivisor : SupportedIdeal :=
  if hD : D∈divisorPool G Subtype.val then ⟨D,divisorPool_supported G D hD⟩
  else ⟨1,by
    constructor
    · exact one_ne_zero
    · intro P hP
      change P∈normalizedFactors (1:Id) at hP
      rw [normalizedFactors_one] at hP
      simp at hP⟩

lemma poolDivisor_val (hD : D∈divisorPool G Subtype.val) :
    (poolDivisor G D).val=D := by simp [poolDivisor,hD]

end

lemma finite_pair_eq_tsum (F G) (f : SupportedIdeal→SupportedIdeal→ℂ)
    (hf : ∀I J,I∉F ∨ J∉G→f I J=0) :
    ∑I∈F,∑J∈G,f I J =∑'I : SupportedIdeal,∑'J : SupportedIdeal,f I J := by
  have hinner (I : SupportedIdeal) : ∑J∈G,f I J =∑'J : SupportedIdeal,f I J :=
    (tsum_eq_sum (fun J hJ=>hf I J (Or.inr hJ))).symm
  simp_rw [hinner]
  symm
  apply tsum_eq_sum
  intro I hI
  simp only [hf I _ (Or.inl hI),tsum_zero]
