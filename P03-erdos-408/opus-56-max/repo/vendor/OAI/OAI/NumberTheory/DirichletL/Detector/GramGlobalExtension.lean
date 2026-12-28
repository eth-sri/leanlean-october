module

public import OAI.NumberTheory.DirichletL.Detector.GramLocalExtension
public import OAI.NumberTheory.DirichletL.Detector.GramCommonPhase

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbeGramCommon

open ConcretePrimeRowBridge

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [Fintype ι]

variable (P : ι→Ideal O) [∀i,(P i).IsMaximal] (hg : ∀i,goodLambda∉P i) (c : ι→ℕ) (n₁ n₂ : O)

def globalExtension (k)  :=
  ∏i,localExtension (P i) (hg i) (c i) n₁ n₂ k

theorem globalExtension_periodic (m₁ m₂ k l)
    (h₁ : n₁-m₁∈∏i,P i) (h₂ : n₂-m₂∈∏i,P i) (hk : k-l∈∏i,P i) :
    globalExtension P hg c n₁ n₂ k=globalExtension P hg c m₁ m₂ l := by
  apply Finset.prod_congr rfl
  intro i hi
  have hle : ∏i,P i ≤P i := Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))
  have he₁ := Ideal.Quotient.eq.mpr (hle h₁)
  have he₂ := Ideal.Quotient.eq.mpr (hle h₂)
  simp only [localExtension,show n₁∈ P i ↔m₁∈ P i by rw [←Ideal.Quotient.eq_zero_iff_mem,he₁,Ideal.Quotient.eq_zero_iff_mem],show n₂∈ P i ↔m₂∈ P i by rw [←Ideal.Quotient.eq_zero_iff_mem,he₂,Ideal.Quotient.eq_zero_iff_mem],he₁,he₂,Ideal.Quotient.eq.mpr (hle hk)]
