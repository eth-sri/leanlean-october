module

public import OAI.NumberTheory.DirichletL.Moments.PlainChildEnergy
public import OAI.NumberTheory.DirichletL.Moments.ExceptionalReflection

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentRestrictedEnergy

open CanonicalQuadraticSieve CanonicalRowCompletion CenteredMomentRowNorm CenteredMomentPlainEnergy CenteredMomentPlainChildEnergy CenteredMomentCauchy CenteredMomentSmooth ConcreteTraceCRT

local notation "O" => ActualEisensteinCubic.O

section
variable {α : Type*} (keep : O → Prop) (S : Finset α) (a : α → O)

def restrictedEnergy
    (c) (W : 𝓢(ℝ, ℂ)) (K)  :=
  ∑' z : O, if keep z then ‖rowPolynomial S a c z‖^2*(W (‖eisEmbedding z‖^2/K)).re else 0

section
variable (ha : ∀ i, Supported (Ideal.span {a i})) (c : α → ℂ) (W : 𝓢(ℝ, ℂ)) (K : ℝ) (hK : 0 < K)
include ha hK

theorem restricted_summable :
    Summable (fun z => if keep z then
      ‖rowPolynomial S a c z‖^2*(W (‖eisEmbedding z‖^2/K)).re else 0) := by
  have hs := Complex.hasSum_re (rowEnergy_summable S a ha c W K hK).hasSum
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hs
  exact hs.summable.indicator {z | keep z}

theorem finite_energy_le_restricted (rows : Finset O)
    (hkeep : ∀ z ∈ rows, keep z)
    (hW : ∀ z : O, 0 ≤ (W (‖eisEmbedding z‖^2/K)).re)
    (hmajor : ∀ z ∈ rows, 1 ≤ (W (‖eisEmbedding z‖^2/K)).re) :
    ∑ z ∈ rows, ‖rowPolynomial S a c z‖^2 ≤ restrictedEnergy keep S a c W K := by
  calc
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro z hz
      rw [ite_eq_left (hkeep z hz)]
      exact le_mul_of_one_le_right (sq_nonneg _) (hmajor z hz)
    _ ≤ _ := sum_le_hasSum rows
      (by intro z hz; split_ifs; exact mul_nonneg (sq_nonneg _) (hW z); exact le_rfl)
      (restricted_summable keep S a ha c W K hK).hasSum

end

end

section
variable (η : HeckeFamily.Character) (χ : RayFourExpansion.RayCharacter)

def nonexceptional
    (Q : Ideal O) (m A₀ z : O)  :=
  z ≠ 0 ∧ ¬CenteredExceptionalProfile.FixedInducingRow
    (CenteredMomentChildRows.childCharacter η χ) Q m A₀ z

theorem nonexceptional_reflection (ξ) (Q)
    (hQ : Q ≤ Ideal.span { 72 }) (m A₀ z : O)
    (hmLam : ConcretePrimeRowBridge.goodLambda ∣ m) (hm2 : (2:O) ∣ m) :
    nonexceptional η χ Q m A₀ z ↔ nonexceptional η ξ Q m A₀ (-z) := by
  unfold nonexceptional
  rw [neg_ne_zero]
  exact and_congr Iff.rfl (not_congr (by
        constructor
        · exact OAI.SevenEighths.CenteredMomentExceptionalReflection.fixedInducingRow_reflected η χ ξ Q hQ m A₀ z hmLam hm2
        · intro hex
          simpa  using
            OAI.SevenEighths.CenteredMomentExceptionalReflection.fixedInducingRow_reflected η ξ χ Q hQ m A₀ _ hmLam hm2 hex))

end

theorem whole_kernel_restricted_child_bound (W) (V)
    (M : Fin 4 → ℝ) (hM : ∀ i, 0 ≤ M i)
    (hV : ∀ i y, V i y ≠ 0 → |y| ≤ M i) (A J₁ J₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ∀ {α β : Type*} (rows : Finset O) (S : Finset α) (T : Finset β)
        (a : α → O) (b : β → O)
        (_ha : ∀ i, Supported (Ideal.span {a i}))
        (_hb : ∀ j, Supported (Ideal.span {b j}))
        (c : α → ℂ) (d : β → ℂ) (u : α → ℝ) (v : β → ℝ)
        (ρ x : O → ℝ) (η : O → ℂ) (keep₁ keep₂ : O → Prop),
      (∀ z ∈ rows, keep₁ z) → (∀ z ∈ rows, keep₂ (-z)) →
      (∀ z ∈ rows, ‖η z‖ ≤ 1) →
      (∀ z ∈ rows, ‖V 0 (ρ z)‖ ≤ 1) → (∀ z ∈ rows, ‖V 1 (x z)‖ ≤ 1) →
      ∀ (U : 𝓢(ℝ, ℂ)) (K : ℝ), 0 < K →
      (∀ z : O, 0 ≤ (U (‖ConcreteTraceCRT.eisEmbedding z‖ ^ 2 / K)).re) →
      (∀ z ∈ rows, 1 ≤ (U (‖ConcreteTraceCRT.eisEmbedding z‖ ^ 2 / K)).re) →
      ∀ E₁ E₂ : ℝ, 0 ≤ E₁ → 0 ≤ E₂ →
      (∀ t : ℝ, restrictedEnergy keep₁ S a (fun i => c i * columnPhase (V 2) (u i) t) U K ≤
        (E₁ * (1 + ‖t‖) ^ J₁) ^ 2) →
      (∀ t : ℝ, restrictedEnergy keep₂ T b (fun j => d j * star (columnPhase (V 3) (v j) t)) U K ≤
        (E₂ * (1 + ‖t‖) ^ J₂) ^ 2) →
      (1 + R) ^ A * ‖∑ z ∈ rows, η z *
        (∑ i ∈ S, ∑ j ∈ T,
          c i * idealRowHom z (Ideal.span {a i}) * star (d j * idealRowHom (-z) (Ideal.span {b j})) *
            wholeKernel W V R (ρ z) (x z) (u i) (v j))‖ ≤ C * (E₁ * E₂) := by
  obtain ⟨C, hC, hbound⟩ := whole_kernel_row_estimate W V M hM hV A (J₁ + J₂)
  refine ⟨C, hC, ?_⟩
  intro R hR α β rows S T a b ha hb c d u v ρ x η keep₁ keep₂ hkeep₁ hkeep₂ hη hV₀ hV₁ U K hK hU hmajor
    E₁ E₂ hE₁ hE₂ hleft hright
  apply hbound R hR rows S T
    (fun z i => c i * idealRowHom z (Ideal.span {a i}))
    (fun z j => d j * idealRowHom (-z) (Ideal.span {b j})) u v ρ x η hη hV₀ hV₁
    (E₁ * E₂) (mul_nonneg hE₁ hE₂)
  intro t
  simp only [leftColumn_eq_rowPolynomial, rightColumn_eq_star_rowPolynomial, norm_star]
  calc
    _ ≤ _ :=
      mul_le_mul ((Real.sqrt_le_iff).mpr ⟨by positivity, (finite_energy_le_restricted keep₁ S a ha
            _ U K hK rows hkeep₁ hU hmajor).trans (hleft t)⟩) ((Real.sqrt_le_iff).mpr ⟨by positivity, (show ∑ z ∈ rows, ‖rowPolynomial T b (fun j => d j * Star.star (OAI.SevenEighths.CenteredMomentSmooth.columnPhase (V 3) (v j) t)) (-z)‖^2 ≤ restrictedEnergy keep₂ T b (fun j => d j * Star.star (OAI.SevenEighths.CenteredMomentSmooth.columnPhase (V 3) (v j) t)) U K by
                have he := finite_energy_le_restricted keep₂ T b hb (fun j => d j * Star.star (OAI.SevenEighths.CenteredMomentSmooth.columnPhase (V 3) (v j) t)) U K hK (rows.image Neg.neg)
                  (by grind) hU
                  (by intro z hz; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
                      simpa only [map_neg,norm_neg] using hmajor w hw)
                rwa [Finset.sum_image (fun x hx y hy hxy => neg_injective hxy)] at he).trans (hright t)⟩) (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring
