module

public import OAI.NumberTheory.DirichletL.Reflection.Rows

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open ActualEisensteinCubic CubicEisenstein CompletedGauss CanonicalQuadraticSieve

open scoped Classical

noncomputable section

def reflectedExponent {φ ρ σ : Type*} (jF : φ → ℕ) : φ ⊕ ρ ⊕ σ → ℕ :=
  Sum.elim jF (Sum.elim (fun _ => 1) (fun _ => 0))

section
variable (φ ρ σ : Type*)

def frozenIndices [Fintype φ]  :=
  @Finset.image φ (φ ⊕ ρ ⊕ σ) (Classical.decEq _) Sum.inl Finset.univ

def residualIndices [Fintype ρ]  :=
  @Finset.image ρ (φ ⊕ ρ ⊕ σ) (Classical.decEq _) (Sum.inr ∘ Sum.inl) Finset.univ

def slotIndices [Fintype σ]  :=
  @Finset.image σ (φ ⊕ ρ ⊕ σ) (Classical.decEq _) (Sum.inr ∘ Sum.inr) Finset.univ

end

namespace PrimeFamily

variable {φ σ : Type*} [Fintype φ] [Fintype σ] (F : PrimeFamily φ) (K : Ideal Eis) (hK : Admissible K) (S : PrimeFamily σ)

lemma reflected_residual_product :
    ∏ i ∈ residualIndices φ (PrimeIndex K) σ,
      Ideal.span {(F.reflected K hK S).generator i} = K := by
  classical
  let : DecidableEq (φ ⊕ PrimeIndex K ⊕ σ) := Classical.decEq _
  simp only [generator_span, residualIndices]
  rw [Finset.prod_image (Sum.inr_injective.comp Sum.inl_injective).injOn]
  exact residual_product K hK

lemma reflected_slot_product :
    ∏ i ∈ slotIndices φ (PrimeIndex K) σ,
      Ideal.span {(F.reflected K hK S).generator i} = ∏ i, S.ideal i := by
  classical
  let : DecidableEq (φ ⊕ PrimeIndex K ⊕ σ) := Classical.decEq _
  simp only [generator_span, slotIndices]
  rw [Finset.prod_image (Sum.inr_injective.comp Sum.inr_injective).injOn]
  rfl
