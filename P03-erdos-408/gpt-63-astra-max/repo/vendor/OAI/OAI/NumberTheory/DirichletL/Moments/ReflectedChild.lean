module

public import OAI.NumberTheory.DirichletL.Moments.GaussEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentChildEnergy
open scoped Classical
open CanonicalQuadraticSieve CenteredMomentGaussEnergy CenteredMomentCauchy CenteredMomentSmooth

variable {α : Type*} (S : Finset α) (a : α → Eis) (ha : ∀ i, Supported ⟮a i⟯)
  (c : α → ℂ) (V : ℝ → ℂ) (u : α → ℝ) (z : Eis) (t : ℝ)

theorem leftColumn_eq_gaussPolynomial :
    leftColumn S (fun i => c i * gaussRow (a i) (ha i) z) V u t =
      gaussPolynomial S a ha (fun i => c i * columnPhase V (u i) t) z := by
  unfold leftColumn gaussPolynomial
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem rightColumn_eq_star_gaussPolynomial :
    rightColumn S (fun i => c i * gaussRow (a i) (ha i) z) V u t =
      star (gaussPolynomial S a ha (fun i => c i * star (columnPhase V (u i) t)) z) := by
  simp only [rightColumn, gaussPolynomial, star_sum, star_mul, star_star]
  apply Finset.sum_congr rfl
  intro i hi
  ring

end OAI.SevenEighths.CenteredMomentChildEnergy

namespace OAI.SevenEighths.CenteredMomentReflectedChild
open scoped Classical SchwartzMap
open CanonicalQuadraticSieve CenteredMomentGaussEnergy CenteredMomentCauchy CenteredMomentSmooth
open CenteredMomentChildEnergy

theorem finite_reflected_energy_le_gaussEnergy {α : Type*} (S : Finset α) (a : α → Eis)
    (ha : ∀ i, Supported ⟮a i⟯) (c : α → ℂ)
    (W : 𝒮ℂ) (K : ℝ) (hK : 0 < K) (rows : Finset Eis)
    (hW : ∀ z : Eis, 0 ≤ (W (‖ConcreteTraceCRT.eisEmbedding z‖ ^ 2 / K)).re)
    (hmajor : ∀ z ∈ rows, 1 ≤ (W (‖ConcreteTraceCRT.eisEmbedding z‖ ^ 2 / K)).re) :
    (∑ z ∈ rows, ‖gaussPolynomial S a ha c (-z)‖ ^ 2) ≤
      (gaussEnergy S a ha c W K).re := by
  have hh := finite_energy_le_gaussEnergy S a ha c W K hK (rows.image Neg.neg) hW
    (by intro z hz;obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
        simp [*])
  rw [Finset.sum_image] at hh
  · exact hh
  simp

theorem whole_kernel_reflected_gauss_child_bound (W : 𝒮ℂ) (V : Fin 4 → ℝ → ℂ)
    (M : Fin 4 → ℝ) (hM : ∀ i, 0 ≤ M i)
    (hV : ∀ i y, V i y ≠ 0 → |y| ≤ M i) (A J₁ J₂ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ∀ {α β : Type*} (rows : Finset Eis) (S : Finset α) (T : Finset β)
        (a : α → Eis) (b : β → Eis)
        (ha : ∀ i, Supported ⟮a i⟯)
        (hb : ∀ j, Supported ⟮b j⟯)
        (c : α → ℂ) (d : β → ℂ) (u : α → ℝ) (v : β → ℝ)
        (ρ x : Eis → ℝ) (η : Eis → ℂ),
      (∀ z ∈ rows, ‖η z‖ ≤ 1) →
      (∀ z ∈ rows, ‖V 0 <| ρ z‖ ≤ 1) → (∀ z ∈ rows, ‖V 1 <| x z‖ ≤ 1) →
      ∀ (U : 𝒮ℂ) (K : ℝ), 0 < K →
      (∀ z : Eis, 0 ≤ (U <| ‖ConcreteTraceCRT.eisEmbedding z‖ ^ 2 / K).re) →
      (∀ z ∈ rows, 1 ≤ (U <| ‖ConcreteTraceCRT.eisEmbedding z‖ ^ 2 / K).re) →
      ∀ E₁ E₂ : ℝ, 0 ≤ E₁ → 0 ≤ E₂ →
      (∀ t : ℝ, (gaussEnergy S a ha (fun i => c i * columnPhase (V 2) (u i) t) U K).re ≤
        (E₁ * (1 + ‖t‖) ^ J₁) ^ 2) →
      (∀ t : ℝ, (gaussEnergy T b hb (fun j => d j * star (columnPhase (V 3) (v j) t)) U K).re ≤
        (E₂ * (1 + ‖t‖) ^ J₂) ^ 2) →
      (1 + R) ^ A * ‖∑ z ∈ rows, η z *
        (∑ i ∈ S, ∑ j ∈ T,
          c i * gaussRow (a i) (ha i) z * star (d j * gaussRow (b j) (hb j) (-z)) *
            wholeKernel W V R (ρ z) (x z) (u i) (v j))‖ ≤ C * (E₁ * E₂) := by
  obtain ⟨C, hC, hbound⟩ := whole_kernel_row_estimate W V M hM hV A <| J₁ + J₂
  refine ⟨C, hC, ?_⟩
  intro R hR α β rows S T a b ha hb c d u v ρ x η hη hV₀ hV₁ U K hK hU hmajor
    E₁ E₂ hE₁ hE₂ hleft hright
  apply hbound R hR rows S T
    (fun z i => c i * gaussRow (a i) (ha i) z)
    (fun z j => d j * gaussRow (b j) (hb j) (-z)) u v ρ x η hη hV₀ hV₁
    (E₁ * E₂) <| mul_nonneg hE₁ hE₂
  intro t
  have hL := finite_energy_le_gaussEnergy S a ha
    (fun i => c i * columnPhase (V 2) (u i) t) U K hK rows hU hmajor |>.trans <| hleft t
  have hR' := finite_reflected_energy_le_gaussEnergy T b hb
    (fun j => d j * star (columnPhase (V 3) (v j) t)) U K hK rows hU hmajor |>.trans <| hright t
  have hl := (Real.sqrt_le_iff).mpr ⟨by positivity, hL⟩
  have hr := (Real.sqrt_le_iff).mpr ⟨by positivity, hR'⟩
  simp only [leftColumn_eq_gaussPolynomial, rightColumn_eq_star_gaussPolynomial, norm_star]
  exact le_of_le_of_eq (mul_le_mul hl hr (Real.sqrt_nonneg _) <| by positivity) <| by ring

end OAI.SevenEighths.CenteredMomentReflectedChild
