module

public import OAI.NumberTheory.DirichletL.Moments.ExceptionalPair
public import OAI.NumberTheory.DirichletL.Moments.MobiusRegroup
public import OAI.NumberTheory.DirichletL.Moments.GaussEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentExceptionalReflection
open scoped Classical
open HeckeFamily HeckeRowClosure CenteredExceptionalProfile CenteredMomentChildRows
open CenteredMomentExceptionalPair RayFourExpansion CanonicalRowCompletion CanonicalQuadraticSieve
open CanonicalUnitEuler

variable (η : Character) (χ ξ : RayCharacter)

theorem child_rows_zero_off_support
    (m A z n : HeckeO) (hmLam : λ₀ ∣ m) (hm2 : (2 : HeckeO) ∣ m)
    (hn : ¬Supported ⟮n⟯) :
    rowTwist (elementHom <| childCharacter η χ) m 1 (A*z) n = 0 ∧
      rowTwist (elementHom <| childCharacter η ξ) m 1 (A*(-z)) n = 0 := ⟨rowTwist_zero_of_not_supported _ _ _ _ _ hmLam hm2 hn,
    rowTwist_zero_of_not_supported _ _ _ _ _ hmLam hm2 hn⟩

theorem child_row_reflection
    (m A z : HeckeO) (hmLam : λ₀ ∣ m) (hm2 : (2 : HeckeO) ∣ m) (n : HeckeO) :
    rowTwist (elementHom <| childCharacter η ξ) m 1 (A*(-z)) n =
      rowTwist (elementHom <| childCharacter η χ) m 1 (A*z) n *
        elementCoeff (reflectionRatio χ ξ) n := by
  by_cases hn : Supported ⟮n⟯
  · rw [rowTwist_extract_sixth_mask _ m 1 (A*(-z)) n hn,
      rowTwist_extract_sixth_mask _ m 1 (A*z) n hn]
    simp only [one_pow, one_mul]
    change elementCoeff (childCharacter η ξ) n * coprimalityMask m n *
        idealRowHom (A*(-z)) ⟮n⟯ =
      elementCoeff (childCharacter η χ) n * coprimalityMask m n *
        idealRowHom (A*z) ⟮n⟯ * elementCoeff (reflectionRatio χ ξ) n
    rw [childCharacter_ratio, reflectionRatio, elementCoeff_product,
      HeckeUnitRows.elementCoeff_character]
    have hu : unitSupplement (-1 : HeckeOˣ) n = idealRowHom (-1) ⟮n⟯ := by
      change (if Supported ⟮n⟯ then
        idealRowHom ((-1 : HeckeOˣ) : HeckeO) ⟮n⟯ else 0) = _
      rw [ite_eq_left hn]
      rfl
    rw [hu, show A*(-z) = (-1)*(A*z) by ring, idealRowHom_argument_mul]
    ring
  · obtain ⟨hleft, hright⟩ := child_rows_zero_off_support η χ ξ m A z n hmLam hm2 hn
    rw [hleft, hright, zero_mul]

variable (Q : HeckeIdeal) (hQ : Q ≤ ⟮(72 : HeckeO)⟯) (m A z : HeckeO) (hmLam : λ₀ ∣ m)
  (hm2 : (2 : HeckeO) ∣ m)
include hQ hmLam hm2

theorem fixedInducingRow_reflected
    (hex : FixedInducingRow (childCharacter η χ) Q m A z) :
    FixedInducingRow (childCharacter η ξ) Q m A <| -z := fixedInducingRow_of_product (childCharacter η χ) (childCharacter η ξ)
    (reflectionRatio χ ξ) Q m A z (-z) (reflectionRatio_modulus χ ξ Q hQ)
    (child_row_reflection η χ ξ m A z hmLam hm2) hex

theorem fixedInducingRow_reflection_iff :
    FixedInducingRow (childCharacter η χ) Q m A z ↔
      FixedInducingRow (childCharacter η ξ) Q m A (-z) := by
  constructor
  · apply fixedInducingRow_reflected <;> assumption
  · intro hex
    simpa using fixedInducingRow_reflected η ξ χ Q hQ m A (-z) hmLam hm2 hex

theorem not_fixedInducingRow_reflection_iff :
    (¬FixedInducingRow (childCharacter η χ) Q m A z) ↔
      ¬FixedInducingRow (childCharacter η ξ) Q m A (-z) :=
  not_congr <| fixedInducingRow_reflection_iff η χ ξ Q hQ m A z hmLam hm2

end OAI.SevenEighths.CenteredMomentExceptionalReflection

namespace OAI.SevenEighths.CenteredMomentChildAssembly
open scoped Classical
open CanonicalRowCompletion CanonicalQuadraticSieve CenteredMomentSupportedCorrelation
open CenteredMomentFixedRay CenteredMomentMobiusRegroup RayFourExpansion

def divisorCoefficient {α : Type*} (L : EisIdeal) (a : α → Eis) (c : α → ℂ)
    (χ : RayCharacter) (i : α) : ℂ :=
  if L ∣ ⟮a i⟯ then c i * rayCharacter χ (a i) else 0

theorem rayCharacter_inverse_star (χ : RayCharacter) (a : Eis) :
    star (rayCharacter (χ⁻¹) a) = rayCharacter χ a := by
  change star ((χ⁻¹) <| Ideal.Quotient.mk _ a) = χ (Ideal.Quotient.mk _ a)
  rw [MulChar.star_apply', inv_inv]

theorem divisor_pair_separation {α β : Type*} (L : EisIdeal) (a : α → Eis) (b : β → Eis)
    (c : α → ℂ) (d : β → ℂ) (D E h : Eis)
    (hD : Supported ⟮D⟯) (hE : Supported ⟮E⟯)
    (ha : ∀ i, Supported ⟮a i⟯) (hb : ∀ j, Supported ⟮b j⟯)
    (i : α) (j : β) (K : ℂ) :
    (if L ∣ ⟮a i⟯ ∧ L ∣ ⟮b j⟯ then
      completeSupportExtension D E hD hE h (a i) (b j) * (c i * star (d j)) * K else 0) =
      actualCorrelation D E hD hE h *
        ∑ χ : RayCharacter, ∑ ξ : RayCharacter,
          pairCoeff (phaseTable D E) χ ξ *
            (divisorCoefficient L a c χ i * idealRowHom h ⟮a i⟯ *
              star (divisorCoefficient L b d (ξ⁻¹) j * idealRowHom (-h) ⟮b j⟯)) * K := by
  by_cases hi : L ∣ ⟮a i⟯
  · by_cases hj : L ∣ ⟮b j⟯
    · simp only [hi,hj,and_self,ite_true,divisorCoefficient,star_mul,rayCharacter_inverse_star]
      rw [completeSupportExtension_separated D E h (a i) (b j) hD hE (ha i) <| hb j]
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro χ _
      apply Finset.sum_congr rfl
      intro ξ _
      ring
    · simp only [hi,hj,and_false,ite_false,divisorCoefficient,ite_true,zero_mul,star_zero,
        mul_zero,Finset.sum_const_zero]
  · simp only [hi,false_and,ite_false,divisorCoefficient,zero_mul,Finset.sum_const_zero,mul_zero]

theorem pair_ray_fubini {α β γ δ : Type*} [Fintype γ] [Fintype δ]
    (S : Finset α) (T : Finset β) (A : γ → δ → ℂ)
    (L : α → γ → ℂ) (R : β → δ → ℂ) (K : α → β → ℂ) :
    (∑ i ∈ S, ∑ j ∈ T, ∑ χ : γ, ∑ ξ : δ, A χ ξ * (L i χ * R j ξ) * K i j) =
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
  simp only [mul_assoc]

theorem finite_correlation_children {α β : Type*} (S : Finset α) (T : Finset β)
    (D E : Eis) (a : α → Eis) (b : β → Eis)
    (hD : Supported ⟮D⟯) (hE : Supported ⟮E⟯)
    (ha : ∀ i, Supported ⟮a i⟯) (hb : ∀ j, Supported ⟮b j⟯)
    (hpD : ConcretePrimeRowBridge.goodLambda ^ 2 ∣ D - 1)
    (hpE : ConcretePrimeRowBridge.goodLambda ^ 2 ∣ E - 1)
    (hpa : ∀ i, ConcretePrimeRowBridge.goodLambda ^ 2 ∣ a i - 1)
    (hpb : ∀ j, ConcretePrimeRowBridge.goodLambda ^ 2 ∣ b j - 1)
    (hcopA : ∀ i, IsCoprime (D * E) <| a i) (hcopB : ∀ j, IsCoprime (D * E) <| b j)
    (h : Eis) (c : α → ℂ) (d : β → ℂ) (K : α → β → ℂ) :
    (∑ i ∈ S, ∑ j ∈ T,
      (if IsCoprime (a i) <| b j then
        actualCorrelation (D * a i) (E * b j)
          (supported_mul_elements _ _ hD <| ha i) (supported_mul_elements _ _ hE <| hb j) h
       else 0) * (c i * star (d j)) * K i j) =
      ∑ L ∈ divisorPool T <| spans b,
        (UniqueFactorizationMonoid.moebius L : ℂ) * actualCorrelation D E hD hE h *
          ∑ χ : RayCharacter, ∑ ξ : RayCharacter,
            pairCoeff (phaseTable D E) χ ξ *
              ∑ i ∈ S, ∑ j ∈ T,
                divisorCoefficient L a c χ i * idealRowHom h ⟮a i⟯ *
                  star (divisorCoefficient L b d (ξ⁻¹) j * idealRowHom (-h) ⟮b j⟯) * K i j := by
  rw [finite_correlation_mobius S T D E a b hD hE ha hb hpD hpE hpa hpb hcopA hcopB h c d K]
  apply Finset.sum_congr rfl
  intro L hL
  simp_rw [divisor_pair_separation L a b c d D E h hD hE ha hb]
  simp_rw [← Finset.mul_sum (s := T), ← Finset.mul_sum (s := S)]
  rw [pair_ray_fubini]
  ring

end OAI.SevenEighths.CenteredMomentChildAssembly

namespace OAI.SevenEighths.CenteredMomentPlainEnergy
open scoped Classical SchwartzMap
open CanonicalQuadraticSieve CenteredMomentRowNorm ConcreteTraceCRT

theorem rowEnergy_summable {α : Type*} (S : Finset α) (a : α → Eis)
    (ha : ∀ i, Supported ⟮a i⟯) (c : α → ℂ)
    (W : 𝒮ℂ) (K : ℝ) (hK : 0 < K) :
    Summable fun z : Eis => ((‖rowPolynomial S a c z‖^2 : ℝ) : ℂ) *
      W (‖eisEmbedding z‖^2/K) := by
  have hs (i j : α) := row_pair_summable (a i) (a j) (ha i) (ha j) W K hK |>.mul_left
    <| c i * star (c j)
  simp only [mul_assoc] at hs
  simp only [rowPolynomial_norm_sq,Finset.sum_mul,mul_assoc]
  exact hasSum_sum (fun i _ => (hasSum_sum fun j _ => hs i j |>.hasSum)) |>.summable

end OAI.SevenEighths.CenteredMomentPlainEnergy

namespace OAI.SevenEighths.CenteredMomentPlainChildEnergy
open scoped Classical
open CanonicalRowCompletion CenteredMomentRowNorm CenteredMomentCauchy CenteredMomentSmooth

variable {α : Type*} (S : Finset α) (a : α → Eis) (c : α → ℂ) (V : ℝ → ℂ) (u : α → ℝ) (z : Eis)
  (t : ℝ)

theorem leftColumn_eq_rowPolynomial :
    leftColumn S (fun i => c i * idealRowHom z ⟮a i⟯) V u t =
      rowPolynomial S a (fun i => c i * columnPhase V (u i) t) z := by
  unfold leftColumn rowPolynomial
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem rightColumn_eq_star_rowPolynomial :
    rightColumn S (fun i => c i * idealRowHom z ⟮a i⟯) V u t =
      star (rowPolynomial S a (fun i => c i * star (columnPhase V (u i) t)) z) := by
  simp only [rightColumn, rowPolynomial, star_sum, star_mul, star_star]
  apply Finset.sum_congr rfl
  intro i hi
  ring

end OAI.SevenEighths.CenteredMomentPlainChildEnergy

namespace OAI.SevenEighths.CenteredMomentRestrictedEnergy
open scoped Classical SchwartzMap
open CanonicalQuadraticSieve CanonicalRowCompletion CenteredMomentRowNorm CenteredMomentPlainEnergy
open CenteredMomentPlainChildEnergy CenteredMomentCauchy CenteredMomentSmooth ConcreteTraceCRT

section
variable {α : Type*} (keep : Eis → Prop) (S : Finset α) (a : α → Eis)

def restrictedEnergy (c : α → ℂ) (W : 𝒮ℂ) (K : ℝ) : ℝ :=
  ∑' z : Eis, if keep z then ‖rowPolynomial S a c z‖^2*(W <| ‖eisEmbedding z‖^2/K).re else 0

variable (ha : ∀ i, Supported ⟮a i⟯) (c : α → ℂ) (W : 𝒮ℂ) (K : ℝ) (hK : 0 < K)
include ha hK

theorem restricted_summable :
    Summable fun z : Eis => if keep z then
      ‖rowPolynomial S a c z‖^2*(W <| ‖eisEmbedding z‖^2/K).re else 0 := by
  have hs := Complex.hasSum_re (rowEnergy_summable S a ha c W K hK).hasSum
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hs
  apply hs.summable.indicator

theorem finite_energy_le_restricted (rows : Finset Eis)
    (hkeep : ∀ z ∈ rows, keep z)
    (hW : ∀ z : Eis, 0 ≤ (W <| ‖eisEmbedding z‖^2/K).re)
    (hmajor : ∀ z ∈ rows, 1 ≤ (W <| ‖eisEmbedding z‖^2/K).re) :
    (∑ z ∈ rows, ‖rowPolynomial S a c z‖^2) ≤ restrictedEnergy keep S a c W K := le_trans (by
      apply Finset.sum_le_sum
      intro z hz
      rw [ite_eq_left <| hkeep z hz]
      bound)
    <| sum_le_hasSum rows
      (by intro z hz; split_ifs; exact mul_nonneg (sq_nonneg _) <| hW z; exact le_rfl)
      (restricted_summable keep S a ha c W K hK).hasSum

theorem finite_negative_energy_le_restricted (rows : Finset Eis)
    (hkeep : ∀ z ∈ rows, keep (-z))
    (hW : ∀ z : Eis, 0 ≤ (W (‖eisEmbedding z‖^2/K)).re)
    (hmajor : ∀ z ∈ rows, 1 ≤ (W (‖eisEmbedding z‖^2/K)).re) :
    (∑ z ∈ rows, ‖rowPolynomial S a c (-z)‖^2) ≤ restrictedEnergy keep S a c W K := by
  have he := finite_energy_le_restricted keep S a ha c W K hK (rows.image Neg.neg)
    (by grind) hW
    (by intro z hz; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
        simp [*])
  rwa [Finset.sum_image fun x hx y hy hxy => neg_injective hxy] at he

end

section
variable (η : HeckeFamily.Character)

def nonexceptional (χ : RayFourExpansion.RayCharacter)
    (Q : EisIdeal) (m A₀ z : Eis) : Prop :=
  z ≠ 0 ∧ ¬CenteredExceptionalProfile.FixedInducingRow
    (CenteredMomentChildRows.childCharacter η χ) Q m A₀ z

variable (χ ξ : RayFourExpansion.RayCharacter) (Q : EisIdeal) (hQ : Q ≤ ⟮(72:Eis)⟯)
  (m A₀ z : Eis) (hmLam : ConcretePrimeRowBridge.goodLambda ∣ m) (hm2 : (2:Eis) ∣ m)
include hQ hmLam hm2

theorem nonexceptional_reflection :
    nonexceptional η χ Q m A₀ z ↔ nonexceptional η ξ Q m A₀ (-z) := by
  unfold nonexceptional
  rw [neg_ne_zero]
  exact and_congr Iff.rfl <| CenteredMomentExceptionalReflection.not_fixedInducingRow_reflection_iff
    η χ ξ Q hQ m A₀ z hmLam hm2

theorem nonexceptional_ray_independent :
    nonexceptional η χ Q m A₀ z ↔ nonexceptional η ξ Q m A₀ z := by
  have h₁ := nonexceptional_reflection η χ ξ Q hQ m A₀ z hmLam hm2
  have h₂ := nonexceptional_reflection η ξ ξ Q hQ m A₀ (-z) hmLam hm2
  simpa using h₁.trans h₂

end

theorem whole_kernel_restricted_child_bound (W : 𝒮ℂ) (V : Fin 4 → ℝ → ℂ)
    (M : Fin 4 → ℝ) (hM : ∀ i, 0 ≤ M i)
    (hV : ∀ i y, V i y ≠ 0 → |y| ≤ M i) (A J₁ J₂ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ∀ {α β : Type*} (rows : Finset Eis) (S : Finset α) (T : Finset β)
        (a : α → Eis) (b : β → Eis)
        (_ha : ∀ i, Supported ⟮a i⟯)
        (_hb : ∀ j, Supported ⟮b j⟯)
        (c : α → ℂ) (d : β → ℂ) (u : α → ℝ) (v : β → ℝ)
        (ρ x : Eis → ℝ) (η : Eis → ℂ) (keep₁ keep₂ : Eis → Prop),
      (∀ z ∈ rows, keep₁ z) → (∀ z ∈ rows, keep₂ (-z)) →
      (∀ z ∈ rows, ‖η z‖ ≤ 1) →
      (∀ z ∈ rows, ‖V 0 <| ρ z‖ ≤ 1) → (∀ z ∈ rows, ‖V 1 <| x z‖ ≤ 1) →
      ∀ (U : 𝒮ℂ) (K : ℝ), 0 < K →
      (∀ z : Eis, 0 ≤ (U <| ‖ConcreteTraceCRT.eisEmbedding z‖ ^ 2 / K).re) →
      (∀ z ∈ rows, 1 ≤ (U <| ‖ConcreteTraceCRT.eisEmbedding z‖ ^ 2 / K).re) →
      ∀ E₁ E₂ : ℝ, 0 ≤ E₁ → 0 ≤ E₂ →
      (∀ t : ℝ, restrictedEnergy keep₁ S a (fun i => c i * columnPhase (V 2) (u i) t) U K ≤
        (E₁ * (1 + ‖t‖) ^ J₁) ^ 2) →
      (∀ t : ℝ, restrictedEnergy keep₂ T b (fun j => d j * star (columnPhase (V 3) (v j) t)) U K ≤
        (E₂ * (1 + ‖t‖) ^ J₂) ^ 2) →
      (1 + R) ^ A * ‖∑ z ∈ rows, η z *
        (∑ i ∈ S, ∑ j ∈ T,
          c i * idealRowHom z ⟮a i⟯ * star (d j * idealRowHom (-z) ⟮b j⟯) *
            wholeKernel W V R (ρ z) (x z) (u i) (v j))‖ ≤ C * (E₁ * E₂) := by
  obtain ⟨C, hC, hbound⟩ := whole_kernel_row_estimate W V M hM hV A <| J₁ + J₂
  refine ⟨C, hC, ?_⟩
  intro R hR α β rows S T a b ha hb c d u v ρ x η keep₁ keep₂ hkeep₁ hkeep₂ hη hV₀ hV₁ U K hK hU hmajor
    E₁ E₂ hE₁ hE₂ hleft hright
  apply hbound R hR rows S T
    (fun z i => c i * idealRowHom z ⟮a i⟯)
    (fun z j => d j * idealRowHom (-z) ⟮b j⟯) u v ρ x η hη hV₀ hV₁
    (E₁ * E₂) <| mul_nonneg hE₁ hE₂
  intro t
  have hL := finite_energy_le_restricted keep₁ S a ha
    (fun i => c i * columnPhase (V 2) (u i) t) U K hK rows hkeep₁ hU hmajor |>.trans <| hleft t
  have hR' := finite_negative_energy_le_restricted keep₂ T b hb
    (fun j => d j * star (columnPhase (V 3) (v j) t)) U K hK rows hkeep₂ hU hmajor |>.trans <| hright t
  have hl := (Real.sqrt_le_iff).mpr ⟨by positivity, hL⟩
  have hr := (Real.sqrt_le_iff).mpr ⟨by positivity, hR'⟩
  simp only [leftColumn_eq_rowPolynomial, rightColumn_eq_star_rowPolynomial, norm_star]
  exact le_of_le_of_eq (mul_le_mul hl hr (Real.sqrt_nonneg _) <| by positivity) <| by ring

end OAI.SevenEighths.CenteredMomentRestrictedEnergy
