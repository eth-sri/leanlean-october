module

public import OAI.NumberTheory.DirichletL.Moments.RestrictedEnergy
public import OAI.NumberTheory.DirichletL.Moments.Partition

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondDescent
open scoped Classical
open CenteredMomentFixedRay RayFourExpansion

private theorem weighted_norm_sum {α : Type*} (S : Finset α) (a f : α → ℂ)
    (r : ℝ) (hr : 0 ≤ r) (B : α → ℝ)
    (hB : ∀ i ∈ S, r*‖f i‖ ≤ B i) :
    r*‖∑ i ∈ S, a i*f i‖ ≤ ∑ i ∈ S, ‖a i‖*B i := le_trans
    (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hr)
    <| le_of_eq_of_le
      (by simp only [Finset.mul_sum,norm_mul]; congr 1; funext i; ring)
      <| Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hB i hi) <| norm_nonneg _

theorem finite_ray_divisor_bound (L : EisIdeals) (D E : Eis)
    (F : EisIdeal → RayCharacter → RayCharacter → ℂ)
    (r C : ℝ) (hr : 0 ≤ r) (hC : 0 ≤ C) (B₁ B₂ : EisIdeal → ℝ)
    (hB₁ : ∀ I ∈ L, 0 ≤ B₁ I) (hB₂ : ∀ I ∈ L, 0 ≤ B₂ I)
    (hF : ∀ I ∈ L, ∀ χ ξ, r*‖F I χ ξ‖ ≤ C*(B₁ I*B₂ I)) :
    r*‖∑ I ∈ L, (UniqueFactorizationMonoid.moebius I : ℂ)*
      ∑ χ : RayCharacter, ∑ ξ : RayCharacter, pairCoeff (phaseTable D E) χ ξ * F I χ ξ‖ ≤
      256*C*∑ I ∈ L, ‖(UniqueFactorizationMonoid.moebius I : ℂ)‖*(B₁ I*B₂ I) := by
  have he (I : EisIdeal) (hI : I ∈ L) :
      r*‖∑ χ : RayCharacter, ∑ ξ : RayCharacter,
        pairCoeff (phaseTable D E) χ ξ*F I χ ξ‖ ≤ 256*C*(B₁ I*B₂ I) := by
    calc
      _ ≤ ∑ χ : RayCharacter, ∑ ξ : RayCharacter,
          ‖pairCoeff (phaseTable D E) χ ξ‖*(C*(B₁ I*B₂ I)) := by
        have h := weighted_norm_sum Finset.univ (fun _ : RayCharacter => (1 : ℂ))
          (fun χ => ∑ ξ : RayCharacter, pairCoeff (phaseTable D E) χ ξ*F I χ ξ) r hr
          (fun χ => ∑ ξ : RayCharacter, ‖pairCoeff (phaseTable D E) χ ξ‖*(C*(B₁ I*B₂ I)))
          fun χ _ => weighted_norm_sum Finset.univ _ _ r hr _ fun ξ _ => hF I hI χ ξ
        simpa using h
      _ = (∑ χ : RayCharacter, ∑ ξ : RayCharacter, ‖pairCoeff (phaseTable D E) χ ξ‖)*
          (C*(B₁ I*B₂ I)) := by simp only [Finset.sum_mul]
      _ ≤ _ := by
        convert (mul_le_mul_of_nonneg_right (phaseTable_mass D E)
          <| mul_nonneg hC <| mul_nonneg (hB₁ I hI) <| hB₂ I hI) using 1 ; ring
  convert (weighted_norm_sum L (fun I => (UniqueFactorizationMonoid.moebius I : ℂ))
    (fun I => ∑ χ : RayCharacter, ∑ ξ : RayCharacter, pairCoeff (phaseTable D E) χ ξ*F I χ ξ)
    r hr (fun I => 256*C*(B₁ I*B₂ I)) he) using 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  ring

end OAI.SevenEighths.CenteredMomentSecondDescent

namespace OAI.SevenEighths.CenteredMomentSecondScaled
open scoped Classical
open CanonicalRowCompletion CanonicalQuadraticSieve CenteredMomentSupportedCorrelation
open CenteredMomentChildAssembly CenteredMomentMobiusRegroup CenteredMomentFixedRay
open RayFourExpansion

section
variable {α : Type*} (L : EisIdeal) (A : Eis) (a : α → Eis) (c : α → ℂ) (χ : RayCharacter) (i : α)

def movingCoefficient : ℂ :=
  c i*idealRowHom A ⟮a i⟯

theorem divisorCoefficient_moving :
    divisorCoefficient L a (movingCoefficient A a c) χ i =
      divisorCoefficient L a c χ i*idealRowHom A ⟮a i⟯ := by
  unfold divisorCoefficient movingCoefficient
  split_ifs <;> ring

end

theorem actual_scaled_row_children {α β : Type*} (rows : Finset Eis) (S : Finset α) (T : Finset β)
    (D E A₀ : Eis) (a : α → Eis) (b : β → Eis)
    (hD : Supported ⟮D⟯) (hE : Supported ⟮E⟯)
    (ha : ∀ i, Supported ⟮a i⟯) (hb : ∀ j, Supported ⟮b j⟯)
    (hpD : ConcretePrimeRowBridge.goodLambda^2 ∣ D-1)
    (hpE : ConcretePrimeRowBridge.goodLambda^2 ∣ E-1)
    (hpa : ∀ i, ConcretePrimeRowBridge.goodLambda^2 ∣ a i-1)
    (hpb : ∀ j, ConcretePrimeRowBridge.goodLambda^2 ∣ b j-1)
    (hcopA : ∀ i, IsCoprime (D*E) <| a i) (hcopB : ∀ j, IsCoprime (D*E) <| b j)
    (q : Eis → ℂ) (c : α → ℂ) (d : β → ℂ) (K : Eis → α → β → ℂ) :
    (∑ z ∈ rows, q z * ∑ i ∈ S, ∑ j ∈ T,
      (if IsCoprime (a i) <| b j then
        actualCorrelation (D*a i) (E*b j)
          (supported_mul_elements _ _ hD <| ha i) (supported_mul_elements _ _ hE <| hb j) <| A₀*z
        else 0) * (c i*star (d j))*K z i j) =
      ∑ L ∈ divisorPool T <| spans b,
        (UniqueFactorizationMonoid.moebius L : ℂ) *
          ∑ χ : RayCharacter, ∑ ξ : RayCharacter, pairCoeff (phaseTable D E) χ ξ *
            ∑ z ∈ rows, q z*actualCorrelation D E hD hE (A₀*z) *
              ∑ i ∈ S, ∑ j ∈ T,
                divisorCoefficient L a (movingCoefficient A₀ a c) χ i*idealRowHom z ⟮a i⟯ *
                  star (divisorCoefficient L b (movingCoefficient A₀ b d) (ξ⁻¹) j*idealRowHom (-z) ⟮b j⟯) * K z i j := by
  simp_rw [finite_correlation_children S T D E a b hD hE ha hb hpD hpE hpa hpb hcopA hcopB]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := rows)]
  apply Finset.sum_congr rfl
  intro L hL
  rw [Finset.sum_comm (s := rows)]
  apply Finset.sum_congr rfl
  intro χ hχ
  rw [Finset.sum_comm (s := rows)]
  apply Finset.sum_congr rfl
  intro ξ hξ
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [show -(A₀*z)=A₀*(-z) by ring]
  simp only [idealRowHom_argument_mul,divisorCoefficient_moving,star_mul]
  ring

end OAI.SevenEighths.CenteredMomentSecondScaled

namespace OAI.SevenEighths.CenteredMomentSecondNonexceptional
open scoped Classical SchwartzMap
open CanonicalQuadraticSieve CenteredMomentSupportedCorrelation CenteredMomentChildAssembly
open CenteredMomentMobiusRegroup CenteredMomentSmooth RayFourExpansion CenteredMomentSecondDescent
open CenteredMomentSecondScaled CenteredMomentRestrictedEnergy

theorem whole_kernel_nonexceptional_second_bound (W : 𝒮ℂ) (V : Fin 4 → ℝ → ℂ)
    (M : Fin 4 → ℝ) (hM : ∀ i, 0 ≤ M i)
    (hV : ∀ i y, V i y ≠ 0 → |y| ≤ M i) (A J₁ J₂ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ∀ {α β : Type*} (rows : Finset Eis) (S : Finset α) (T : Finset β)
        (D E A₀ : Eis) (a : α → Eis) (b : β → Eis)
        (hD : Supported ⟮D⟯) (hE : Supported ⟮E⟯)
        (ha : ∀ i, Supported ⟮a i⟯) (hb : ∀ j, Supported ⟮b j⟯),
      ConcretePrimeRowBridge.goodLambda^2 ∣ D-1 →
      ConcretePrimeRowBridge.goodLambda^2 ∣ E-1 →
      (∀ i, ConcretePrimeRowBridge.goodLambda^2 ∣ a i-1) →
      (∀ j, ConcretePrimeRowBridge.goodLambda^2 ∣ b j-1) →
      (∀ i, IsCoprime (D*E) <| a i) → (∀ j, IsCoprime (D*E) <| b j) →
      ∀ (q : Eis → ℂ) (c : α → ℂ) (d : β → ℂ) (u : α → ℝ) (v : β → ℝ)
        (ρ x : Eis → ℝ) (η₀ : HeckeFamily.Character) (χ₀ : RayCharacter)
        (Q : EisIdeal) (m : Eis),
      Q ≤ ⟮(72:Eis)⟯ → ConcretePrimeRowBridge.goodLambda ∣ m → (2:Eis) ∣ m →
      (∀ z ∈ rows, nonexceptional η₀ χ₀ Q m A₀ z) →
      (∀ z ∈ rows, ‖q z*actualCorrelation D E hD hE (A₀*z)‖ ≤ 1) →
      (∀ z ∈ rows, ‖V 0 <| ρ z‖ ≤ 1) → (∀ z ∈ rows, ‖V 1 <| x z‖ ≤ 1) →
      ∀ (U : 𝒮ℂ) (K : ℝ), 0 < K →
      (∀ z : Eis, 0 ≤ (U <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re) →
      (∀ z ∈ rows, 1 ≤ (U <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re) →
      ∀ (B₁ B₂ : EisIdeal → ℝ),
      (∀ L ∈ divisorPool T <| spans b, 0 ≤ B₁ L) →
      (∀ L ∈ divisorPool T <| spans b, 0 ≤ B₂ L) →
      (∀ L ∈ divisorPool T <| spans b, ∀ χ : RayCharacter, ∀ t : ℝ,
        restrictedEnergy (nonexceptional η₀ χ Q m A₀) S a (fun i => divisorCoefficient L a (movingCoefficient A₀ a c) χ i*columnPhase (V 2) (u i) t) U K ≤
          (B₁ L*(1+‖t‖)^J₁)^2) →
      (∀ L ∈ divisorPool T <| spans b, ∀ ξ : RayCharacter, ∀ t : ℝ,
        restrictedEnergy (nonexceptional η₀ ξ Q m A₀) T b (fun j => divisorCoefficient L b (movingCoefficient A₀ b d) ξ j*star (columnPhase (V 3) (v j) t)) U K ≤
          (B₂ L*(1+‖t‖)^J₂)^2) →
      (1+R)^A * ‖∑ z ∈ rows, q z * ∑ i ∈ S, ∑ j ∈ T,
        (if IsCoprime (a i) <| b j then
          actualCorrelation (D*a i) (E*b j)
            (supported_mul_elements _ _ hD <| ha i) (supported_mul_elements _ _ hE <| hb j) <| A₀*z
          else 0) * (c i*star (d j))*wholeKernel W V R (ρ z) (x z) (u i) (v j)‖ ≤
        C*∑ L ∈ divisorPool T <| spans b,
          ‖(UniqueFactorizationMonoid.moebius L : ℂ)‖*(B₁ L*B₂ L) := by
  obtain ⟨C,hC,hbound⟩ := whole_kernel_restricted_child_bound W V M hM hV A J₁ J₂
  refine ⟨256*C,mul_nonneg (by norm_num) hC,?_⟩
  intro R hR α β rows S T D E A₀ a b hD hE ha hb hpD hpE hpa hpb hcopA hcopB
    q c d u v ρ x η₀ χ₀ Q m hQ hmLam hm2 hrows hq hV₀ hV₁ U K hK hU hmajor B₁ B₂ hB₁ hB₂ hleft hright
  rw [actual_scaled_row_children rows S T D E A₀ a b hD hE ha hb hpD hpE hpa hpb hcopA hcopB]
  apply finite_ray_divisor_bound _ D E _ ((1+R)^A) C (by positivity) hC B₁ B₂ hB₁ hB₂
  intro L hL χ ξ
  exact hbound R hR rows S T a b ha hb
    (divisorCoefficient L a (movingCoefficient A₀ a c) χ) (divisorCoefficient L b (movingCoefficient A₀ b d) <| ξ⁻¹) u v ρ x
    (fun z => q z*actualCorrelation D E hD hE (A₀*z))
    (nonexceptional η₀ χ Q m A₀) (nonexceptional η₀ (ξ⁻¹) Q m A₀)
    (fun z hz => nonexceptional_ray_independent η₀ χ₀ χ Q hQ m A₀ z hmLam hm2 |>.mp <| hrows z hz)
    (fun z hz => nonexceptional_reflection η₀ χ₀ (ξ⁻¹) Q hQ m A₀ z hmLam hm2 |>.mp <| hrows z hz) hq hV₀ hV₁ U K hK hU hmajor
    (B₁ L) (B₂ L) (hB₁ L hL) (hB₂ L hL) (hleft L hL χ) <| hright L hL <| ξ⁻¹

end OAI.SevenEighths.CenteredMomentSecondNonexceptional
