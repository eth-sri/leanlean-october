module

public import OAI.NumberTheory.DirichletL.Moments.CommonRadialData

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentUncenteredTerminal
open scoped Classical ContDiff
open CenteredMomentSourceProfileMass CenteredMomentAddedZeroUniform CenteredMomentRectangle

def uncenteredProfileCoefficient {ι : Type*} [Fintype ι]
    (R : EisIdeal) (ν : ι → EisIdeal → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ)
    (W₁ W₂ : ℝ → ℂ) (X₁ X₂ : ℝ) (B₁ B₂ s : EisIdeal) (v : Tuple ι) : ℂ :=
  (∏ j,ν j (v <| Sum.inl j)*Wslot j (𝒩 (v <| Sum.inl j)/P j))*
    (if IsCoprime (finiteTupleProduct v) R then 1 else 0)*
    (W₁ (𝒩 (B₁*v (Sum.inr 0))/X₁)*
      W₂ (𝒩 (B₂*v (Sum.inr 1))/X₂))*
    (if s∣finiteTupleProduct v then 1 else 0)

def comparisonScale (b : ℝ) : ℝ := 1/(2*max 1 b)

lemma comparisonScale_pos (b : ℝ) : 0<comparisonScale b := by
  unfold comparisonScale
  positivity

theorem comparison_first_zero (W : ℝ→ℂ) (a b : ℝ) (ha : 0<a)
    (hs : Function.support W⊆Set.Icc a b) (B I : EisIdeal) (hB : B≠0) :
    W (𝒩 (B*I)/comparisonScale b)=0 := by
  by_contra h
  have ht := hs h
  by_cases hI : I=0
  · simp only [hI,mul_zero,map_zero,Nat.cast_zero,zero_div,Set.mem_Icc] at ht
    linarith [ht.1]
  have hn :=
    QuadraticMainBoundary.norm_one_le <| mul_ne_zero hB hI
  have hmax : 1≤max 1 b := le_max_left _ _
  have hb : b≤max 1 b := le_max_right _ _
  rw [show 𝒩 (B*I)/comparisonScale b=
      𝒩 (B*I)*(2*max 1 b) by
    simp [comparisonScale,div_eq_mul_inv]] at ht
  have hupper := ht.2
  nlinarith

theorem profileCoefficient_eq_uncentered {ι : Type*} [Fintype ι]
    (R : EisIdeal) (ν : ι → EisIdeal → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ)
    (W₁ W₂ : ℝ → ℂ) (a₁ b₁ : ℝ) (ha₁ : 0<a₁)
    (hs₁ : Function.support W₁⊆Set.Icc a₁ b₁)
    (X₁ X₂ Y₂ : ℝ) (B₁ B₂ s : EisIdeal) (hB₁ : B₁≠0) :
    profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ (comparisonScale b₁) Y₂ B₁ B₂ s=
      uncenteredProfileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ B₁ B₂ s := by
  funext v
  simp only [profileCoefficient,idealRectangle,
    comparison_first_zero W₁ a₁ b₁ ha₁ hs₁ B₁ (v <| Sum.inr 0) hB₁,
    zero_mul,sub_zero,uncenteredProfileCoefficient]

end OAI.SevenEighths.CenteredMomentUncenteredTerminal

namespace OAI.SevenEighths.CenteredMomentDetectorPlainSource
open scoped Classical SchwartzMap
open HeckeFamily ConcretePrimeRowBridge CenteredMomentSourceMass CenteredMomentAddedZeroUniform
open CenteredMomentSourceRectangle CenteredMomentSourceRectangleMask
open CenteredMomentUncenteredTerminal CenteredMomentHeckeExpansion CenteredMomentHeckeHeight
open CenteredMomentHeckeSlots CenteredMomentDivisorRowEnergy CenteredMomentRetainedEnergy
open CenteredMomentSourceRectangleEnergy CenteredMomentHeckeColumnWindow
open CenteredMomentRestrictedSource CenteredMomentRestrictedEnergy CenteredMomentSecondHeightFamily
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def completePool (slots : ι→EisIdeals) (b₁ b₂ X₁ X₂ : ℝ) : Finset <| Tuple ι :=
  tuplePool slots (plainSupportPool b₁ X₁ <| comparisonScale b₁)
    <| plainSupportPool b₂ X₂ <| X₁*X₂/comparisonScale b₁

lemma support_zero (W : ℝ→ℂ) (a b : ℝ) (ha : 0<a)
    (hs : Function.support W⊆Set.Icc a b) : W 0=0 := by
  by_contra hn
  have := hs hn |>.1
  linarith

variable (η : Character)

section
variable (m A z : Eis) (t : ℝ)

lemma comparison_row_zero
    (W : ℝ→ℂ) (a b : ℝ) (ha : 0<a) (hs : Function.support W⊆Set.Icc a b) :
    rowTwistedSum η m A z W t (comparisonScale b)=0 := by
  rw [rowTwistedSum_eq_weight]
  exact Eq.trans (by
      apply tsum_congr
      intro I
      have h := comparison_first_zero W a b ha hs 1 I one_ne_zero
      simpa using congrArg (fun v : ℂ=>rowWeight η m A z t I*v) h)
    tsum_zero

variable (hmLam : goodLambda∣m) (hm2 : (2:Eis)∣m) (slots : ι→EisIdeals) (R : EisIdeal)
  (ν : ι→EisIdeal→ℂ) (Wslot : ι→ℝ→ℂ) (P : ι→ℝ) (W₁ W₂ : ℝ→ℂ) (a₁ b₁ a₂ b₂ X₁ X₂ : ℝ) (ha₁ : 0<a₁)
  (ha₂ : 0<a₂) (hs₁ : Function.support W₁⊆Set.Icc a₁ b₁)
  (hs₂ : Function.support W₂⊆Set.Icc a₂ b₂) (hX₁ : 0<X₁) (hX₂ : 0<X₂)
include hmLam hm2 ha₁ ha₂ hs₁ hs₂ hX₁ hX₂

theorem complete_source_polynomial :
    (∑ I∈finiteColumns <| completePool slots b₁ b₂ X₁ X₂,
      finiteColumnCoefficient (completePool slots b₁ b₂ X₁ X₂)
        (uncenteredProfileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ 1 1 1) I *
          rowWeight η m A z t I)=
      rowTwistedSum η (m*idealGenerator R) A z W₁ t X₁*
        rowTwistedSum η (m*idealGenerator R) A z W₂ t X₂*
        ∏ i,rowSlot η (m*idealGenerator R) A z (slots i)
          (fun I=>ν i I*Wslot i (𝒩 I/P i)) t := by
  have hs₁' : Function.support W₁⊆Set.Iic b₁ := fun x hx=>hs₁ hx |>.2
  have hs₂' : Function.support W₂⊆Set.Iic b₂ := fun x hx=>hs₂ hx |>.2
  have hy₁ := comparisonScale_pos b₁
  have hy₂ := div_pos (mul_pos hX₁ hX₂) hy₁
  have hc₁ := plainSupportPool_coverage W₁ b₁ X₁ (comparisonScale b₁)
    (support_zero W₁ a₁ b₁ ha₁ hs₁) hs₁' hX₁ hy₁
  have he := source_polynomial_eq_maskedRectangle η m A z t hmLam hm2 slots _ _ R 1
    ν Wslot P W₁ W₂ X₁ X₂ (comparisonScale b₁) (X₁*X₂/comparisonScale b₁) 1 1 hc₁ <| plainSupportPool_coverage W₂ b₂ X₂ (X₁*X₂/comparisonScale b₁)
      (support_zero W₂ a₂ b₂ ha₂ hs₂) hs₂' hX₂ hy₂
  rw [profileCoefficient_eq_uncentered R ν Wslot P W₁ W₂ a₁ b₁ ha₁ hs₁
    X₁ X₂ (X₁*X₂/comparisonScale b₁) 1 1 1 one_ne_zero] at he
  simp only [map_one,Nat.cast_one,div_one] at he
  unfold completePool
  rw [he]
  have hr := actual_slot_rectangle_sum η (m*idealGenerator R) A z slots
    (fun i I=>ν i I*Wslot i (𝒩 I/P i)) t W₁ W₂ b₁ b₂
    X₁ X₂ (comparisonScale b₁) (X₁*X₂/comparisonScale b₁) hs₁' hs₂' hX₁ hX₂ hy₁ hy₂
  simp only [maskedRectangle,one_dvd,ite_true,one_mul]
  rw [hr,comparison_row_zero η (m*idealGenerator R) A z t W₁ a₁ b₁ ha₁ hs₁,
    zero_mul,sub_zero]

theorem positiveSlotRow_eq_complete_source :
    positiveSlotRow η (m*idealGenerator R) A z W₁ W₂ slots
      (fun i I=>ν i I*Wslot i (𝒩 I/P i)) P t X₁ X₂=
      (Real.sqrt <| X₁*X₂*∏ i,P i:ℂ)⁻¹*
      ∑ I∈finiteColumns <| completePool slots b₁ b₂ X₁ X₂,
        finiteColumnCoefficient (completePool slots b₁ b₂ X₁ X₂)
          (uncenteredProfileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ 1 1 1) I *
            rowWeight η m A z t I := by
  rw [complete_source_polynomial η m A z t hmLam hm2 slots R ν Wslot P W₁ W₂
    a₁ b₁ a₂ b₂ X₁ X₂ ha₁ ha₂ hs₁ hs₂ hX₁ hX₂]
  rfl

end

theorem positive_energy_eq_complete_source (t : ℝ) (keep : Eis→Prop)
    (slots : ι→EisIdeals) (R : EisIdeal)
    (ν : ι→EisIdeal→ℂ) (Wslot : ι→ℝ→ℂ) (P : ι→ℝ) (hP : ∀ i,0<P i)
    (W₁ W₂ : ℝ→ℂ) (a₁ b₁ a₂ b₂ X₁ X₂ : ℝ)
    (ha₁ : 0<a₁) (ha₂ : 0<a₂)
    (hs₁ : Function.support W₁⊆Set.Icc a₁ b₁)
    (hs₂ : Function.support W₂⊆Set.Icc a₂ b₂) (hX₁ : 0<X₁) (hX₂ : 0<X₂)
    (Φ : 𝒮ℂ) (K : ℝ) :
    (∑' z : Eis,if keep z then
      ‖positiveSlotRow η (fixedBadMask*idealGenerator R) 1 z W₁ W₂ slots
        (fun i I=>ν i I*Wslot i (𝒩 I/P i)) P t X₁ X₂‖^2*
        (Φ <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re else 0)=
      sourceRestrictedEnergy keep (finiteColumns <| completePool slots b₁ b₂ X₁ X₂)
        (finiteColumnCoefficient (completePool slots b₁ b₂ X₁ X₂)
          <| uncenteredProfileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ 1 1 1)
        (heightCoeff η t) Φ K / (X₁*X₂*∏ i,P i) := by
  have htotal : 0<X₁*X₂*∏ i,P i := mul_pos (mul_pos hX₁ hX₂)
    <| Finset.prod_pos fun i _=>hP i
  unfold sourceRestrictedEnergy restrictedEnergy
  rw [← tsum_div_const]
  apply tsum_congr
  intro z
  rw [height_source_row]
  by_cases hk : keep z
  · rw [ite_eq_left hk,ite_eq_left hk,
      positiveSlotRow_eq_complete_source η fixedBadMask 1 z t
        (dvd_mul_right _ _) (dvd_mul_left _ _) slots R ν Wslot P W₁ W₂
        a₁ b₁ a₂ b₂ X₁ X₂ ha₁ ha₂ hs₁ hs₂ hX₁ hX₂,
      CenteredMomentDivisorRawEnergy.normalized_norm_sq _ htotal]
    ring
  · simp only [ite_eq_right hk,zero_div]

end OAI.SevenEighths.CenteredMomentDetectorPlainSource

namespace OAI.SevenEighths.CenteredMomentSourceAbsoluteEnvelope
open scoped Classical SchwartzMap
open HeckeFamily CenteredMomentRestrictedSource CenteredMomentSourceRow CenteredMomentRowNorm
open CenteredMomentSourceRectangleEnergy CenteredMomentHeckeColumnWindow
open CenteredMomentPositiveSummability CenteredMomentAbsoluteEnergy QuadraticInitialBound
open ConcreteTraceCRT

theorem actual_source_absolute (Q:EisIdeals) (c:EisIdeal→ℂ) (η:Character) (t:ℝ)
    (keep:Eis→Prop) (Φ:𝒮ℂ) (K:ℝ) (hK:0<K) :
    sourceRestrictedEnergy keep Q c (heightCoeff η t) Φ K≤
      diagonalControl Φ*max 1 K*(∑I∈Q,‖c I‖)^2 := by
  let F :=rowPolynomial Finset.univ (sourceGenerator Q)
    fun I =>c I*heightCoeff η t I
  let B :=∑I∈Q,‖c I‖
  have hF (z:Eis):‖F z‖≤B:=by
    change ‖rowPolynomial Finset.univ (sourceGenerator Q) (fun I =>c I*heightCoeff η t I) z‖≤∑I∈Q,‖c I‖
    rw [height_source_row η t Q c z]
    apply norm_sum_le _ _ |>.trans
    apply Finset.sum_le_sum
    intro I hI
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg <| c I) <| rowWeight_norm_le_one_all η CenteredMomentSecondHeightFamily.fixedBadMask 1 z t I
  have hh:=bounded_radial_summable F B hF keep Φ K hK |>.tsum_le_tsum (g:=fun z:Eis=>B^2*‖Φ <| ‖eisEmbedding z‖^2/K‖) (fun z=>by
    split_ifs
    · exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (sq_nonneg _) |>.trans
        <| mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hF z) 2) <| norm_nonneg _
    · positivity) <| radial_norm_summable Φ K hK |>.mul_left <| B^2
  rw [tsum_mul_left] at hh
  apply hh.trans
  exact mul_le_mul_of_nonneg_left (radial_weight_lattice_bound_all Φ K hK) (sq_nonneg B) |>.trans_eq <| by ring

end OAI.SevenEighths.CenteredMomentSourceAbsoluteEnvelope
