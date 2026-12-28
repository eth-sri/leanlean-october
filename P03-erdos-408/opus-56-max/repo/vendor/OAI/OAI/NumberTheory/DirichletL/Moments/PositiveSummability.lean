module

public import OAI.NumberTheory.DirichletL.Moments.AbsoluteEnergy
public import OAI.NumberTheory.DirichletL.Moments.DivisorRetained

public section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentPositiveSummability

open HeckeFamily CenteredMomentAbsoluteEnergy CenteredMomentSourceMass CenteredMomentHeckeExpansion CenteredMomentHeckeHeight CenteredMomentHeckeSlots CenteredMomentRetainedEnergy CenteredMomentRetainedProfile CenteredMomentDivisorRetained CenteredMomentDivisorRectangle CenteredMomentDivisorExtraction CenteredMomentDivisorAllocation ConcreteTraceCRT

lemma plain_finite_norm (η) (m A z:O) (t) (W) (b X)
    (hs:Function.support W⊆Set.Iic b) (hX:0<X) :
    ‖rowTwistedSum η m A z W t X‖≤∑I∈idealBall (b*X),‖W (Ideal.absNorm I /X)‖ := by
  rw [rowTwistedSum_eq_weight,tsum_eq_sum (s:=idealBall (b*X)) ?_]
  · apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro I hI
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (rowWeight_norm_le_one_all η m A z t I)
  · intro I hI
    by_cases h0:I=0
    · grind
    · have hw:W (Ideal.absNorm I /X)=0 := by
        by_contra hn
        exact hI ((mem_idealBall _ _).mpr ⟨h0,(div_le_iff₀ hX).mp (hs hn)⟩)
      grind

lemma bounded_radial_summable (F:O→ℂ) (B) (hF:∀z,‖F z‖≤B)
    (keep:O→Prop) (Φ:𝓢(ℝ,ℂ)) (K) (hK:0<K) :
    Summable (fun z:O=>if keep z then ‖F z‖^2*(Φ (‖eisEmbedding z‖^2/K)).re else 0) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
    (f:=fun z=>B^2*‖Φ _‖)
  · intro z
    split_ifs
    · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hF z) 2)
        (Complex.abs_re_le_norm _) (abs_nonneg _) (sq_nonneg _)
    · simp only [norm_zero]
      positivity
  · exact (radial_norm_summable Φ K hK).mul_left _

variable {ι : Type*} [Fintype ι]

section
variable (η : Character) (m A : O) (t : ℝ)

lemma product_bounded (c) (W₁ W₂) (b₁ b₂ X₁ X₂)
    (hs₁:Function.support W₁⊆Set.Iic b₁) (hs₂:Function.support W₂⊆Set.Iic b₂)
    (hX₁:0<X₁) (hX₂:0<X₂) (S:ι→Finset (Ideal O)) (β:ι→Ideal O→ℂ) :
    ∃B:ℝ,∀z:O,‖c*(rowTwistedSum η m A z W₁ t X₁*
      rowTwistedSum η m A z W₂ t X₂ *∏i,rowSlot η m A z (S i) (β i) t)‖≤B := by
  refine ⟨‖c‖*((∑I∈idealBall (b₁*X₁),‖W₁ (Ideal.absNorm I /X₁)‖)*
    (∑I∈idealBall (b₂*X₂),‖W₂ (Ideal.absNorm I /X₂)‖)*
    ∏i,∑I∈S i,‖β i I‖),?_⟩
  intro z
  rw [norm_mul,norm_mul,norm_mul,norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply mul_le_mul
  · exact mul_le_mul (plain_finite_norm η m A z t W₁ b₁ X₁ hs₁ hX₁)
      (plain_finite_norm η m A z t W₂ b₂ X₂ hs₂ hX₂) (norm_nonneg _) (by positivity)
  · exact Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun i _=>by
      rw [rowSlot_eq_weight]
      exact finite_hecke_polynomial_norm η m A z t (S i) (β i))
  · positivity
  · positivity

theorem retained_positive_summable (W₁ W₂:ℝ→ℂ) (b₁ b₂ X₁ X₂)
    (hs₁:Function.support W₁⊆Set.Iic b₁) (hs₂:Function.support W₂⊆Set.Iic b₂)
    (hX₁:0<X₁) (hX₂:0<X₂) (S:ι→Finset (Ideal O)) (β:ι→Ideal O→ℂ) (P)
    (keep:O→Prop) (Φ:𝓢(ℝ,ℂ)) (K) (hK:0<K) :
    Summable (fun z:O=>if keep z then ‖retainedPositiveRow η m A z W₁ W₂ S β P t X₁ X₂‖^2*
      (Φ (‖eisEmbedding z‖^2/K)).re else 0) := by
  unfold retainedPositiveRow positiveSlotRow
  simp_rw [←clipped_rowTwistedSum η m A _ W₁ t X₁ hX₁,
    ←clipped_rowTwistedSum η m A _ W₂ t X₂ hX₂]
  obtain ⟨B,hB⟩:=product_bounded η m A t
    _
    W₁ W₂ b₁ b₂ X₁ X₂ hs₁ hs₂ hX₁ hX₂ S β
  exact bounded_radial_summable _ B hB keep Φ K hK

end

theorem allocated_positive_summable [DecidableEq ι]
    (η:Character) (m A:O) (t:ℝ) (W₁ W₂) (b₁ b₂ X₁ X₂)
    (hs₁:Function.support W₁⊆Set.Iic b₁) (hs₂:Function.support W₂⊆Set.Iic b₂)
    (hX₁:0<X₁) (hX₂:0<X₂) (S:ι→Finset (Ideal O)) (β:ι→Ideal O→ℂ) (P)
    (D:Ideal O) (a)
    (keep:O→Prop) (Φ:𝓢(ℝ,ℂ)) (K) (hK:0<K) :
    Summable (fun z:O=>if keep z then ‖allocatedPositiveRow η m A z t S β P D a W₁ W₂ X₁ X₂‖^2*
      (Φ (‖eisEmbedding z‖^2/K)).re else 0) := by
  have hN (j:Fin 2):(0:ℝ)<Ideal.absNorm (selectedPlain D a j) := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
      (selectedDivisor_ne_zero D Finset.univ a (Sum.inr j)))
  unfold allocatedPositiveRow
  exact retained_positive_summable η m A t W₁ W₂ b₁ b₂ _ _ hs₁ hs₂
    (div_pos hX₁ (hN 0)) (div_pos hX₂ (hN 1)) _ _ _ keep Φ K hK
