module

public import OAI.NumberTheory.DirichletL.CubicSieve.ChildTransfer

@[expose] public noncomputable section

namespace OAI

open Filter Finset Complex ActualEisensteinCubic EisensteinEmbedding ConcreteTraceCRT Ideal NumberField Set

open scoped SchwartzMap Classical

namespace SecondPassArithmetic

section

open FirstPassCubeLabels (cubeOddSupport coreRayCoefficient coreRayTwist b0Label jLabel)

open RayFourExpansion (RayCharacter)

section
variable (negative : Bool) (χ : RayCharacter)

lemma sideRayMonoid_norm_le_one (a) :
    ‖sideRayMonoid negative χ a‖ ≤ 1 := by
  cases negative <;> simp only [sideRayMonoid, Bool.false_eq_true, ite_false, ite_true,
    conjugateRayMonoid_apply, rayMonoid_apply, norm_star]
  all_goals exact FiniteRayExpansion.norm_char_le_one _ _

lemma firstCoreTwist_norm_le (Ψ)
    (r) (a) :
    ‖firstCoreTwist negative χ Ψ r a‖ ≤ ‖Ψ a‖ := by
  have hc : ‖coreRayTwist negative r.1 r.2.2 a‖ ≤ 1 := by
    change ‖RayFourExpansion.rayCharacter (FirstPassCubeLabels.coreRayCharacter negative r.1 r.2.2) a‖ ≤ 1
    exact FiniteRayExpansion.norm_char_le_one _ _
  simp only [firstCoreTwist, MonoidHom.mul_apply, norm_mul]
  calc
    _ ≤ 1 * (‖Ψ a‖ * 1) := by gcongr; exact sideRayMonoid_norm_le_one _ _ _
    _ = _ := by ring

end

variable {ι : Type*} [DecidableEq ι] (p : ι → O) [∀ i, (Ideal.span {p i}).IsMaximal] (hg : ∀ i, lambda ∉ Ideal.span {p i})

omit [DecidableEq ι] in
theorem firstCoreOuter_mass
    (B) (v) (ε₁ ε₂)
    (negative) (Ψ) (m) (D)
    (hΨ : ‖Ψ (∏ i ∈ D, p i)‖ ≤ 1) :
    ∑ r : FirstCoreIndex, ‖firstCoreOuter p hg B v ε₁ ε₂ negative Ψ m D r‖ ≤ 32 * 512 := by
  calc
    _ ≤ ∑ r : FirstCoreIndex,
        ‖coreRayCoefficient p (cubeOddSupport B v ε₁ ε₂) negative r.1 r.2.1 r.2.2‖ := by
      apply Finset.sum_le_sum
      intro r hr
      exact (show ‖firstCoreOuter p hg B v ε₁ ε₂ negative Ψ m D r‖ ≤ ‖coreRayCoefficient p (cubeOddSupport B v ε₁ ε₂) negative r.1 r.2.1 r.2.2‖ * ‖Ψ (∏ i ∈ D, p i)‖ by
          have hm : ‖rowCoprimeMask (fun i => Ideal.span {p i}) D m‖ ≤ 1 := by
            unfold rowCoprimeMask
            split_ifs <;> norm_num
          have hc : ‖coreRayTwist negative r.1 r.2.2 (∏ i ∈ D, p i)‖ ≤ 1 := by
            change ‖RayFourExpansion.rayCharacter (FirstPassCubeLabels.coreRayCharacter negative r.1 r.2.2) (∏ i ∈ D, p i)‖ ≤ 1
            exact FiniteRayExpansion.norm_char_le_one _ _
          have hs : ‖(if negative then star (finiteSquarefreeRow (fun i => Ideal.span {p i}) hg D (-1))
              else 1)‖ ≤ 1 := by
            cases negative <;> simp only [Bool.false_eq_true, ite_false, ite_true, norm_one, norm_star]
            · exact le_rfl
            · exact finiteSquarefreeRow_norm_le_one _ hg D _
          simp only [firstCoreOuter, norm_mul, MonoidHom.mul_apply]
          calc
            _ ≤ ‖coreRayCoefficient p (cubeOddSupport B v ε₁ ε₂) negative r.1 r.2.1 r.2.2‖ *
                (‖Ψ _‖ * 1) * 1 * 1 := by gcongr
            _ = _ := by ring).trans
        (mul_le_of_le_one_right (norm_nonneg _) hΨ)
    _ ≤ 32 * 512 := by
      simpa only [Fintype.sum_prod_type] using
        by
            calc
              _ ≤ ∑ χ : RayCharacter, ∑ η : RayCharacter, ∑ ξ : RayCharacter,
                  ‖OAI.RayFourExpansion.crossCoeff χ η‖ * ‖OAI.RayFourExpansion.gCoeff ξ‖ := by
                gcongr with χ _ η _ ξ _
                have hmul : ‖OAI.RayFourExpansion.crossCoeff χ η‖ * ‖OAI.FirstCauchyArithmetic.supportRay p η (cubeOddSupport B v ε₁ ε₂)‖ ≤ ‖OAI.RayFourExpansion.crossCoeff χ η‖ :=
                  mul_le_of_le_one_right (norm_nonneg _) (FiniteRayExpansion.norm_char_le_one η _)
                cases negative <;> simp only [coreRayCoefficient, Bool.false_eq_true,
                  ite_false, ite_true, norm_mul, norm_star]
                all_goals gcongr
              _ = (∑ χ : RayCharacter, ∑ η : RayCharacter, ‖OAI.RayFourExpansion.crossCoeff χ η‖) *
                  ∑ ξ : RayCharacter, ‖OAI.RayFourExpansion.gCoeff ξ‖ := by
                simp only [← Finset.mul_sum, ← Finset.sum_mul]
              _ ≤ _ := mul_le_mul OAI.RayFourExpansion.crossCoeff_sum_norm_le OAI.RayFourExpansion.gCoeff_sum_norm_le (by positivity) (by norm_num)
              _ = _ := by ring

def firstCoreInputRow (F D B) (v) (ε₁ ε₂)
    (negative) (χ) (Ψ) (m)
    (H) (V) (y) (c d)
    (r) (t) (z)  :=
  inputConjugateRow p hg (F \ D) (firstCoreTwist negative χ Ψ r)
    (m * b0Label p B v ε₁ ε₂) (c * jLabel p B v ε₁ ε₂) d
    (firstCoreTest H V y negative t D) (if negative then -z else z)

end

open FirstPassCubeLabels (b0Label jLabel)

open RayFourExpansion (RayCharacter)

open ConcreteTraceCRT (eisEmbedding)

variable {ι : Type*} [DecidableEq ι]
  (p : ι → O) [∀ i, (Ideal.span {p i}).IsMaximal]
  (hg : ∀ i, lambda ∉ Ideal.span {p i})

theorem firstCoreInputRow_smoothed_sign
    (F D B) (v) (ε₁ ε₂)
    (negative) (χ) (Ψ) (m)
    (H) (V) (y) (c d)
    (r) (t) (W : 𝓢(ℝ, ℂ)) (Y) :
    ∑' z : O, W (‖eisEmbedding z‖ ^ 2 / Y) *
      (↑(‖firstCoreInputRow p hg F D B v ε₁ ε₂ negative χ Ψ m H V y c d r t z‖ ^ 2) : ℂ) =
    ∑' z : O, W (‖eisEmbedding z‖ ^ 2 / Y) *
      (↑(‖inputConjugateRow p hg (F \ D) (firstCoreTwist negative χ Ψ r)
        (m * b0Label p B v ε₁ ε₂) (c * jLabel p B v ε₁ ε₂) d
        (firstCoreTest H V y negative t D) z‖ ^ 2) : ℂ) := by
  cases negative
  · rfl
  · simpa only [firstCoreInputRow, Bool.true_eq, ite_true, Equiv.neg_apply, map_neg, norm_neg] using
      (Equiv.neg O).tsum_eq (fun z : O => W (‖eisEmbedding z‖ ^ 2 / Y) *
        (↑(‖inputConjugateRow p hg (F \ D) (firstCoreTwist true χ Ψ r)
          (m * b0Label p B v ε₁ ε₂) (c * jLabel p B v ε₁ ε₂) d
          (firstCoreTest H V y true t D) z‖ ^ 2) : ℂ))

theorem firstCoreInputRow_smoothed_second_poisson
    (hp : ∀ i, p i ≠ 0)
    (hinj : Function.Injective (fun i => Ideal.span {p i}))
    (hc : ∀ i, ringChar (O ⧸ Ideal.span {p i}) ≠ 2)
    (F D B) (v) (ε₁ ε₂)
    (negative) (χ) (Ψ) (m)
    (H) (V) (y) (c d)
    (r) (t) (W) (Y) (hY : 0 < Y) :
    ∑' z : O, W (‖eisEmbedding z‖ ^ 2 / Y) *
      (↑(‖firstCoreInputRow p hg F D B v ε₁ ε₂ negative χ Ψ m H V y c d r t z‖ ^ 2) : ℂ) =
    ∑ G ∈ (F \ D).powerset, ∑ U ∈ ((F \ D) \ G).powerset, ∑ V' ∈ ((F \ D) \ G).powerset,
      if Disjoint U V' then
        overlapPairWeight p hg (firstCoreTwist negative χ Ψ r)
          (m * b0Label p B v ε₁ ε₂) (c * jLabel p B v ε₁ ε₂) d
          (firstCoreTest H V y negative t D) G U V' *
          maskedSecondDual p hg hp hinj G U V' W Y
      else 0 := by
  rw [firstCoreInputRow_smoothed_sign]
  exact inputConjugateRow_smoothed_second_poisson p hg hp hinj hc (F \ D)
    (firstCoreTwist negative χ Ψ r) (m * b0Label p B v ε₁ ε₂)
    (c * jLabel p B v ε₁ ε₂) d (firstCoreTest H V y negative t D) W Y hY

end SecondPassArithmetic

namespace JointLogSeparation

abbrev Frequency := ℝ × ℝ × ℝ

def tripleCoefficient (b₁ b₂ b₃ : 𝓢(ℝ, ℂ)) (t : Frequency)  :=
  b₁ t.1 * (b₂ t.2.1 * b₃ t.2.2)

end JointLogSeparation

namespace SecondPassIntegration

abbrev O := ActualEisensteinCubic.O
