module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorFinite
public import OAI.NumberTheory.DirichletL.GammaDetectorExpansion

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeDetectorBudget
open HeckeDetectorPartition

variable (U : ℝ) (hU : 2 ≤ U)
include hU

lemma source_length_bound :
    ((length (⌈2*U^21⌉₊ : ℝ)+1 : ℕ) : ℝ) ≤ 25*Real.logb 2 U := by
  have hp : 1 ≤ U^21 := one_le_pow₀ (by linarith) (n := 21)
  have hc : (1 : ℝ) ≤ ⌈2*U^21⌉₊ := le_trans (by linarith) <| Nat.le_ceil <| 2*U^21
  have hcu : (⌈2*U^21⌉₊ : ℝ) ≤ 4*U^21 := by
    have h := Nat.ceil_lt_add_one <| show 0 ≤ 2*U^21 by positivity
    linarith
  have hl : 1 ≤ Real.logb 2 U := by
    simpa using (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ)<2) (by norm_num : (0 : ℝ)<2) hU)
  have hb := length_bound (⌈2*U^21⌉₊ : ℝ) hc
  have hm := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ)<2) (by linarith : (0 : ℝ)<⌈2*U^21⌉₊) hcu
  have he : Real.logb 2 (4*U^21) = 2+21*Real.logb 2 U := by
    rw [Real.logb_mul (by norm_num) <| by positivity,Real.logb_pow]
    rw [show Real.logb 2 4 = 2 by
      rw [show (4 : ℝ) = 2^2 by norm_num,Real.logb_pow]
      norm_num]
    norm_num
  rw [he] at hm
  push_cast
  linarith

lemma source_pair_count_bound :
    ((length (⌈2*U^21⌉₊ : ℝ)+1 : ℕ) : ℝ)^2 ≤ 625*Real.logb 2 U^2 := by
  have h := source_length_bound U hU
  nlinarith [sq_nonneg (((length (⌈2*U^21⌉₊ : ℝ)+1 : ℕ) : ℝ)-25*Real.logb 2 U)]

end OAI.SevenEighths.HeckeDetectorBudget

namespace OAI.SevenEighths.HeckeDetectorLower
open scoped Classical
open HeckeFamily HeckeDetectorTail HeckeDetectorFinite HeckeDetectorPartition GammaZeroDetector

lemma unit_term_lower (U : ℝ) (hU : 2 ≤ U) :
    (3/4 : ℝ) ≤ ‖Complex.exp <| -1/((U^20 : ℝ) : ℂ)‖ := by
  have hp : 4 ≤ U^20 := le_trans (by nlinarith) <| pow_le_pow_right₀ (by linarith : 1 ≤ U) (by norm_num : 2 ≤ 20)
  have hi := one_div_le_one_div_of_le (by norm_num) hp
  rw [Complex.norm_exp]
  rw [show (-1/((U^20 : ℝ) : ℂ)).re = -1/U^20 by
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num,←Complex.ofReal_div,Complex.ofReal_re]]
  have hh := Real.add_one_le_exp <| -1/U^20
  simp only [neg_div] at hh ⊢
  linarith

variable (R θ : ℝ) (hR : 0 ≤ R) (hθ : 0 ≤ θ) (hθ' : θ < 3/4)
include hR hθ hθ'

theorem terminal_uniform_lower :
    ∃ U₀ : ℝ, ∀ U : ℝ, U₀ ≤ U →
      ∀ (χ : Character), χ.residue ≠ 1 → ∀ (V T : ℝ → ℂ),
      (∀ x : ℝ, ‖V x‖ ≤ 1) → (∀ x : ℝ, ‖T x‖ ≤ 1) →
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → V x = 1) →
      (∀ x : ℝ, 2 ≤ x → V x = 0) →
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → T x = 1) →
      ∀ D : ℝ, 2 ≤ D → D ≤ U ^ᵣ (3/2) →
      (χ.modulus.absNorm : ℝ) ≤ R*U → ∀ ρ : ℂ,
      (51/100 : ℝ) ≤ ρ.re → LFunction χ ρ = 0 → |ρ.im| ≤ U^θ →
      (1/2 : ℝ) ≤ ‖∑' I : HeckeIdeal, terminalTerm χ V T D (U^20) (U^21) ρ I‖ := by
  obtain ⟨UG,hUG⟩ := detector_uniform_small R θ (1/8) hR hθ hθ' <| by norm_num
  obtain ⟨UT,hUT⟩ := terminalRemainder_uniform_small 1 1 (1/8) (by norm_num) (by norm_num) <| by norm_num
  refine ⟨max 2 <| max UG UT,?_⟩
  intro U hU χ hχ V T hVb hTb hVone hVzero hTone D hD hDU hQ ρ hρ hzero hheight
  have hU2 := le_max_left _ _ |>.trans hU
  have hU1 : 1 ≤ U := by linarith
  have hg := hUG U (le_max_left UG UT |>.trans <| le_max_right 2 _ |>.trans hU) hU1
    χ hχ V hVb D (by linarith) hDU hQ ρ hρ hzero hheight
  have ht := hUT U (le_max_right UG UT |>.trans <| le_max_right 2 _ |>.trans hU) hU1
    χ V T hVb hTb hTone D ρ <| by linarith
  have hi := terminal_sum_identity χ V T 1 1 D (U^20) (U^21) (by norm_num)
    hVb hTb hD (by positivity) hVone hVzero ρ <| by linarith
  rw [GammaDetectorExpansion.detector_hasSum_convolution χ V
    (by linarith : 0 < D) (by positivity : 0 < U^20) hVzero (by linarith : -1 < ρ.re) |>.tsum_eq] at hi
  have he : Complex.exp (-1/((U^20 : ℝ) : ℂ)) =
      detectorIntegral χ V D (U^20) ρ -
        (∑' I : HeckeIdeal, terminalRemainder χ V T D (U^20) (U^21) ρ I) -
        (∑' I : HeckeIdeal, terminalTerm χ V T D (U^20) (U^21) ρ I) := by
    rw [hi]
    ring
  have hn := norm_sub_le
    (detectorIntegral χ V D (U^20) ρ - ∑' I : HeckeIdeal, terminalRemainder χ V T D (U^20) (U^21) ρ I)
    (∑' I : HeckeIdeal, terminalTerm χ V T D (U^20) (U^21) ρ I)
  rw [←he] at hn
  have hn' := norm_sub_le (detectorIntegral χ V D (U^20) ρ)
    (∑' I : HeckeIdeal, terminalRemainder χ V T D (U^20) (U^21) ρ I)
  have hu := unit_term_lower U hU2
  linarith

theorem exists_dyadic_zero_witness :
    ∃ U₀ : ℝ, ∀ U : ℝ, U₀ ≤ U →
      ∀ (χ : Character), χ.residue ≠ 1 → ∀ (V T : ℝ → ℂ),
      (∀ x : ℝ, ‖V x‖ ≤ 1) → (∀ x : ℝ, ‖T x‖ ≤ 1) →
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → V x = 1) →
      (∀ x : ℝ, 2 ≤ x → V x = 0) →
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → T x = 1) →
      (∀ x : ℝ, 2 ≤ x → T x = 0) →
      ∀ D : ℝ, 2 ≤ D → D ≤ U ^ᵣ (3/2) →
      (χ.modulus.absNorm : ℝ) ≤ R*U → ∀ ρ : ℂ,
      (51/100 : ℝ) ≤ ρ.re → LFunction χ ρ = 0 → |ρ.im| ≤ U^θ →
      ∃ j ∈ Finset.range <| length (⌈2*U^21⌉₊ : ℝ)+1,
        ∃ k ∈ Finset.range <| length (⌈2*U^21⌉₊ : ℝ)+1,
          (1/2 : ℝ) ≤ 625*Real.logb 2 U^2*‖dyadicBlock χ V T D (U^20) (U^21) ρ j k‖ ∧
          (2 : ℝ)^j < 4*D ∧ D/8 < (2 : ℝ)^j*(2 : ℝ)^k ∧
          (2 : ℝ)^j*(2 : ℝ)^k < 8*U^21 := by
  obtain ⟨U₁,hU₁⟩ := terminal_uniform_lower R θ hR hθ hθ'
  refine ⟨max 2 U₁,?_⟩
  intro U hU χ hχ V T hVb hTb hVone hVzero hTone hTzero D hD hDU hQ ρ hρ hzero hheight
  have hU2 := le_max_left _ _ |>.trans hU
  obtain ⟨j,hj,k,hk,hb⟩ := exists_dyadic_block χ V T D (U^20) (U^21)
    (by positivity) hTzero hVone hVzero ρ (1/2) <| hU₁ U (le_max_right _ _ |>.trans hU) χ hχ V T hVb hTb hVone hVzero hTone D hD hDU hQ ρ hρ hzero hheight
  refine ⟨j,hj,k,hk,?_,nonzero_block_scale_bounds χ V T D (U^20) (U^21)
    (by linarith) (by positivity) hTzero hVone hVzero ρ j k <| by
      intro hz
      rw [hz,norm_zero,mul_zero] at hb
      norm_num at hb⟩
  exact hb.trans <| mul_le_mul_of_nonneg_right
    (HeckeDetectorBudget.source_pair_count_bound U hU2) <| norm_nonneg _

end OAI.SevenEighths.HeckeDetectorLower
