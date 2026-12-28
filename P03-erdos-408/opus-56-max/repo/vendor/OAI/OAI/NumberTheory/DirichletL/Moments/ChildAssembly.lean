module

public import OAI.NumberTheory.DirichletL.Moments.MobiusRegroup
public import OAI.NumberTheory.DirichletL.Moments.FixedRay
public import OAI.NumberTheory.DirichletL.Moments.RowNorm

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentChildAssembly

open CanonicalRowCompletion CanonicalQuadraticSieve CenteredMomentSupportedCorrelation CenteredMomentFixedRay CenteredMomentMobiusRegroup RayFourExpansion

local notation "O" => ActualEisensteinCubic.O

def divisorCoefficient {α : Type*} (L) (a : α → O) (c : α → ℂ)
    (χ) (i)  :=
  if L ∣ Ideal.span {a i} then c i * rayCharacter χ (a i) else 0

theorem rayCharacter_inverse_star (χ) (a : O) :
    star (rayCharacter χ⁻¹ a) = rayCharacter χ a := by
  change star ((χ⁻¹) (Ideal.Quotient.mk _ a)) = χ _
  rw [MulChar.star_apply', inv_inv]

variable {α β : Type*}

theorem divisor_pair_separation (L : Ideal O) (a : α → O) (b : β → O)
    (c : α → ℂ) (d : β → ℂ) (D E h : O)
    (hD : Supported (Ideal.span {D})) (hE : Supported (Ideal.span {E}))
    (ha : ∀ i, Supported (Ideal.span {a i})) (hb : ∀ j, Supported (Ideal.span {b j}))
    (i : α) (j : β) (K) :
    (if L ∣ Ideal.span {a i} ∧ L ∣ Ideal.span {b j} then
      completeSupportExtension D E hD hE h (a i) (b j) * (c i * star (d j)) * K else 0) =
      actualCorrelation D E hD hE h *
        ∑ χ : RayCharacter, ∑ ξ : RayCharacter,
          pairCoeff (phaseTable D E) χ ξ *
            (divisorCoefficient L a c χ i * idealRowHom h (Ideal.span {a i}) *
              star (divisorCoefficient L b d ξ⁻¹ j * idealRowHom (-h) (Ideal.span {b j}))) * K := by
  by_cases hi : L ∣ Ideal.span {a i}
  · by_cases hj : L ∣ Ideal.span {b j}
    · simp only [hi,hj,and_self,ite_true,divisorCoefficient,star_mul,rayCharacter_inverse_star]
      rw [show completeSupportExtension D E hD hE h (a i) (b j) = actualCorrelation D E hD hE h * ∑ χ : RayCharacter, ∑ ξ : RayCharacter, pairCoeff (phaseTable D E) χ ξ * (rayCharacter χ (a i) * idealRowHom h (Ideal.span { a i })) * (rayCharacter ξ (b j) * star (idealRowHom (-h) (Ideal.span { b j }))) by
          rw [completeSupportExtension]
          have he := show sexticReciprocityPhase (a i) E * star (sexticReciprocityPhase (b j) D) * sexticReciprocityPhase (a i) (b j) = ∑ χ : RayCharacter, ∑ ξ : RayCharacter, pairCoeff (phaseTable D E) χ ξ * rayCharacter χ (a i) * rayCharacter ξ (b j) by
              have h := pair_phase_expansion (phaseTable D E) (a i) (b j)
              grind [supported_rayMask, phaseTable_mk]
          calc
            _ = actualCorrelation D E hD hE h *
                (sexticReciprocityPhase (a i) E * star (sexticReciprocityPhase (b j) D) *
                  sexticReciprocityPhase (a i) (b j)) *
                idealRowHom h (Ideal.span { a i }) * star (idealRowHom (-h) (Ideal.span { b j })) := by ring
            _ = _ := by
              rw [he]
              simp only [Finset.mul_sum, Finset.sum_mul]
              apply Finset.sum_congr rfl
              grind]
      simp only [Finset.mul_sum, Finset.sum_mul]
      grind
    · simp only [hi,hj,and_false,ite_false,divisorCoefficient,ite_true,zero_mul,star_zero,
        mul_zero,Finset.sum_const_zero]
  · simp only [hi,false_and,ite_false,divisorCoefficient,zero_mul,Finset.sum_const_zero,mul_zero]

theorem pair_ray_fubini {γ δ } [Fintype γ] [Fintype δ]
    (S) (T) (A : γ → δ → ℂ)
    (L : α → γ → ℂ) (R : β → δ → ℂ) (K : α → β → ℂ) :
    ∑ i ∈ S, ∑ j ∈ T, ∑ χ : γ, ∑ ξ : δ, A χ ξ * (L i χ * R j ξ) * K i j =
      ∑ χ : γ, ∑ ξ : δ, A χ ξ * ∑ i ∈ S, ∑ j ∈ T, L i χ * R j ξ * K i j := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := S)]
  simp_rw [Finset.sum_comm (s := S) (t := Finset.univ)]
  rw [Finset.sum_comm (s := T)]
  apply Finset.sum_congr rfl
  intro χ _
  rw [Finset.sum_comm (s := T)]
  apply Finset.sum_congr rfl
  intro ξ _
  rw [Finset.sum_comm]
  ring

theorem finite_correlation_children (S) (T : Finset β)
    (D E : O) (a : α → O) (b : β → O)
    (hD : Supported (Ideal.span {D})) (hE : Supported (Ideal.span {E}))
    (ha : ∀ i, Supported (Ideal.span {a i})) (hb : ∀ j, Supported (Ideal.span {b j}))
    (hpD : ConcretePrimeRowBridge.goodLambda ^ 2 ∣ D - 1)
    (hpE : ConcretePrimeRowBridge.goodLambda ^ 2 ∣ E - 1)
    (hpa : ∀ i, ConcretePrimeRowBridge.goodLambda ^ 2 ∣ a i - 1)
    (hpb : ∀ j, ConcretePrimeRowBridge.goodLambda ^ 2 ∣ b j - 1)
    (hcopA : ∀ i, IsCoprime (D * E) (a i)) (hcopB : ∀ j, IsCoprime (D * E) (b j))
    (h : O) (c : α → ℂ) (d : β → ℂ) (K : α → β → ℂ) :
    ∑ i ∈ S, ∑ j ∈ T,
      (if IsCoprime (a i) (b j) then
        actualCorrelation (D * a i) (E * b j)
          (supported_mul_elements _ _ hD (ha i)) (supported_mul_elements _ _ hE (hb j)) h
       else 0) * (c i * star (d j)) * K i j =
      ∑ L ∈ divisorPool T (fun j => Ideal.span {b j}),
        (UniqueFactorizationMonoid.moebius L : ℂ) * actualCorrelation D E hD hE h *
          ∑ χ : RayCharacter, ∑ ξ : RayCharacter,
            pairCoeff (phaseTable D E) χ ξ *
              ∑ i ∈ S, ∑ j ∈ T,
                divisorCoefficient L a c χ i * idealRowHom h (Ideal.span {a i}) *
                  star (divisorCoefficient L b d ξ⁻¹ j * idealRowHom (-h) (Ideal.span {b j})) * K i j := by
  rw [show ∑ i ∈ S, ∑ j ∈ T, (if IsCoprime (a i) (b j) then actualCorrelation (D * a i) (E * b j) (supported_mul_elements _ _ hD (ha i)) (supported_mul_elements _ _ hE (hb j)) h else 0) * (c i * star (d j)) * K i j = ∑ L ∈ divisorPool T (fun j => Ideal.span {b j}), (UniqueFactorizationMonoid.moebius L : ℂ) * ∑ i ∈ S, ∑ j ∈ T, if L ∣ Ideal.span {a i} ∧ L ∣ Ideal.span {b j} then completeSupportExtension D E hD hE h (a i) (b j) * (c i * star (d j)) * K i j else 0 by
      have he (i : α) (j : β) :
          (if IsCoprime (a i) (b j) then
            actualCorrelation (D * a i) (E * b j)
              (supported_mul_elements _ _ hD (ha i)) (supported_mul_elements _ _ hE (hb j)) h
           else 0) * (c i * star (d j)) * K i j =
          if IsCoprime (Ideal.span {a i}) (Ideal.span {b j}) then
            completeSupportExtension D E hD hE h (a i) (b j) * (c i * star (d j)) * K i j else 0 := by
        rw [Ideal.isCoprime_span_singleton_iff]
        by_cases hab : IsCoprime (a i) (b j)
        · rw [ite_eq_left hab, ite_eq_left hab, actual_complete_common_support D E (a i) (b j)
            hD hE (ha i) (hb j) hpD hpE (hpa i) (hpb j) (hcopA i) (hcopB j) hab]
        grind
      simp_rw [he]
      exact finite_pair_mobius S T _ _
        (fun j _ => (hb j).1) _]
  apply Finset.sum_congr rfl
  intro L hL
  simp_rw [divisor_pair_separation L a b c d D E h hD hE ha hb]
  simp_rw [← Finset.mul_sum (s := T), ← Finset.mul_sum (s := S)]
  rw [pair_ray_fubini]
  ring
