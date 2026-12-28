module

public import OAI.NumberTheory.DirichletL.Energy.OriginalSource
public import OAI.NumberTheory.DirichletL.Energy.ReferenceLowWindow
public import OAI.NumberTheory.DirichletL.Energy.ReferenceLowReflectionError

public section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentEnergyLiveClippingDefect

open HeckeFamily CenteredMomentHeckeHeight CenteredMomentRetainedEnergy CenteredMomentEnergyBands CenteredMomentFiniteProfileExceptional

theorem rowTwistedSum_support_scale (η) (m A z : O)
    (W) (t X b) (hX : 0 < X)
    (hs : Function.support W ⊆ Set.Iic b)
    (h : rowTwistedSum η m A z W t X ≠ 0) : 1 ≤ b * X := by
  obtain ⟨I, hI, hW⟩ := show ∃ I : Ideal O, I ≠ 0 ∧ W ((Ideal.absNorm I : ℝ) / X) ≠ 0 by
      by_contra hn
      push Not at hn
      apply h
      unfold rowTwistedSum
      calc
        _ = ∑' _I : Ideal O, (0 : ℂ) := by
          apply tsum_congr
          intro I
          by_cases hI : I = 0
          · grind
          grind
        _ = 0 := tsum_zero
  exact (show (1 : ℝ) ≤ Ideal.absNorm I by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI)).trans ((div_le_iff₀ hX).mp (hs hW))

variable {ι : Type*} [Fintype ι]

section
variable (η : Character) (m A z : O)

theorem positiveSlotRow_support_scales
    (W₁ W₂ : ℝ → ℂ) (S : ι → Finset (Ideal O))
    (β : ι → Ideal O → ℂ) (P) (t X₁ X₂ b)
    (hX₁ : 0 < X₁) (hX₂ : 0 < X₂)
    (hs₁ : Function.support W₁ ⊆ Set.Iic b)
    (hs₂ : Function.support W₂ ⊆ Set.Iic b)
    (h : positiveSlotRow η m A z W₁ W₂ S β P t X₁ X₂ ≠ 0) :
    1 ≤ b * X₁ ∧ 1 ≤ b * X₂ := by
  have hp := left_ne_zero_of_mul (right_ne_zero_of_mul h)
  grind [rowTwistedSum_support_scale]

theorem positiveSlotRow_profiles_scales
    {a b } (p : Profiles a b) (S : ι → Finset (Ideal O))
    (β : ι → Ideal O → ℂ) (P) (t X₁ X₂)
    (hX₁ : 0 < X₁) (hX₂ : 0 < X₂)
    (h : positiveSlotRow η m A z (p.profile 0) (p.profile 1) S β P t X₁ X₂ ≠ 0) :
    1 ≤ b * X₁ ∧ 1 ≤ b * X₂ := positiveSlotRow_support_scales η m A z _ _ S β P t X₁ X₂ b hX₁ hX₂
    (fun _ hx => (p.support 0 hx).2) (fun _ hx => (p.support 1 hx).2) h

end

theorem length_le_raw_add_endpoint (Z X b) (hZ : 1 < Z) (hX : 0 < X)
    (hs : 1 ≤ b * X) : length Z X ≤ Real.logb Z X + Real.logb Z (max 1 b) := by
  have hh := Real.logb_le_logb_of_le hZ
    (zero_lt_one.trans_le (le_max_left 1 X)) (show max 1 X ≤ max 1 b * X by
        apply max_le
        · exact hs.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hX.le)
        · simpa using mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) b) hX.le)
  rw [Real.logb_mul (zero_lt_one.trans_le (le_max_left _ _)).ne' hX.ne'] at hh
  simpa [length, add_comm] using hh

theorem total_clipping_defect (Z X₁ X₂ b) (hZ : 1 < Z)
    (hX₁ : 0 < X₁) (hX₂ : 0 < X₂) (hs₁ : 1 ≤ b * X₁) (hs₂ : 1 ≤ b * X₂) :
    length Z X₁ + length Z X₂ - Real.logb Z (X₁ * X₂) ≤
      2 * Real.logb Z (max 1 b) := by
  rw [Real.logb_mul hX₁.ne' hX₂.ne']
  linarith [length_le_raw_add_endpoint Z X₁ b hZ hX₁ hs₁, length_le_raw_add_endpoint Z X₂ b hZ hX₂ hs₂]

theorem endpoint_threshold (b δ) (hδ : 0 < δ) :
    ∃ Z₀, 1 < Z₀ ∧ ∀ Z, Z₀ ≤ Z →
      2 * Real.logb Z (max 1 b) ≤ δ := by
  let Z₀ := Real.exp (1 + 2 * Real.log (max 1 b) / δ)
  have hb : 0 ≤ Real.log (max 1 b) := Real.log_nonneg (le_max_left _ _)
  have hZ₀ := Real.one_lt_exp_iff.mpr (show 0 < 1 + 2 * Real.log (max 1 b) / δ by positivity)
  refine ⟨Z₀, hZ₀, ?_⟩
  intro Z hZZ
  have hlog := Real.log_le_log (Real.exp_pos _) hZZ
  rw [Real.log_exp] at hlog
  rw [Real.logb, ← mul_div_assoc]
  exact (div_le_iff₀ (Real.log_pos (hZ₀.trans_le hZZ))).mpr (by exact (div_le_iff₀ hδ).mp (by linarith) |>.trans_eq (mul_comm _ _))

theorem total_clipping_defect_nonneg (Z X₁ X₂) (hZ : 1 < Z)
    (hX₁ : 0 < X₁) (hX₂ : 0 < X₂) :
    0 ≤ length Z X₁ + length Z X₂ - Real.logb Z (X₁ * X₂) := by
  rw [Real.logb_mul hX₁.ne' hX₂.ne']
  dsimp only [length]
  linarith [Real.logb_le_logb_of_le hZ hX₁ (le_max_right 1 X₁), Real.logb_le_logb_of_le hZ hX₂ (le_max_right 1 X₂)]

section
variable (η : Character) (m A : O)

theorem positiveSlotRow_zero_or_defect (z : O)
    {a b } (p : Profiles a b) (S : ι → Finset (Ideal O))
    (β : ι → Ideal O → ℂ) (P) (t X₁ X₂ Z)
    (hZ : 1 < Z) (hX₁ : 0 < X₁) (hX₂ : 0 < X₂) :
    positiveSlotRow η m A z (p.profile 0) (p.profile 1) S β P t X₁ X₂ = 0 ∨
    0 ≤ length Z X₁ + length Z X₂ - Real.logb Z (X₁ * X₂) ∧
      length Z X₁ + length Z X₂ - Real.logb Z (X₁ * X₂) ≤
        2 * Real.logb Z (max 1 b) := by
  grind [positiveSlotRow_profiles_scales, total_clipping_defect_nonneg, total_clipping_defect]

section
variable (t : ℝ)

theorem energy_support_witness
    (W₁ W₂ : ℝ → ℂ) (S : ι → Finset (Ideal O))
    (β) (P) (X₁ X₂)
    (keep : O → Prop) (Φ) (K)
    (h : CenteredMomentInductionEnergy.energy η m A t W₁ W₂ S β P X₁ X₂ keep Φ K ≠ 0) :
    ∃ z : O, keep z ∧ positiveSlotRow η m A z W₁ W₂ S β P t X₁ X₂ ≠ 0 := by
  by_contra hn
  push Not at hn
  apply h
  unfold CenteredMomentInductionEnergy.energy
  calc
    _ = ∑' _z : O, (0 : ℝ) := by
      apply tsum_congr
      intro z
      by_cases hk : keep z
      · simp only [ite_eq_left hk, hn z hk, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul]
      grind
    _ = 0 := tsum_zero

theorem energy_zero_or_defect
    {a b } (p : Profiles a b) (S : ι → Finset (Ideal O))
    (β) (P) (X₁ X₂ Z)
    (keep) (Φ) (K)
    (hZ : 1 < Z) (hX₁ : 0 < X₁) (hX₂ : 0 < X₂) :
    CenteredMomentInductionEnergy.energy η m A t (p.profile 0) (p.profile 1)
        S β P X₁ X₂ keep Φ K = 0 ∨
    0 ≤ length Z X₁ + length Z X₂ - Real.logb Z (X₁ * X₂) ∧
      length Z X₁ + length Z X₂ - Real.logb Z (X₁ * X₂) ≤
        2 * Real.logb Z (max 1 b) := by
  grind [energy_support_witness, positiveSlotRow_zero_or_defect]

end

end

theorem raw_gates_of_defect (Z M X₁ X₂ ell κ e) (hZ : 1 < Z)
    (hX₁ : 0 < X₁) (hX₂ : 0 < X₂)
    (hdefect : length Z X₁ + length Z X₂ - Real.logb Z (X₁ * X₂) ≤ e)
    (hlarge : 5*M/6 ≤ length Z X₁ + length Z X₂ + ell)
    (hcap : length Z X₁ + length Z X₂ + 6*κ*ell ≤ M) :
    5*M/6-e ≤ Real.logb Z (X₁ * X₂)+ell ∧
      Real.logb Z (X₁ * X₂)+ell+(6*κ-1)*ell ≤ M := by
  have hnonneg := total_clipping_defect_nonneg Z X₁ X₂ hZ hX₁ hX₂
  grind

theorem robust_slot_budgets (M total ell kappa defect : ℝ)
    (hell : 0 ≤ ell) (hk : 3/4 ≤ kappa)
    (hlarge : 5*M/6-defect ≤ total+ell)
    (hcap : total+ell+(6*kappa-1)*ell ≤ M) :
    ell ≤ M/21+2*defect/7 ∧ (6*kappa-1)*ell ≤ M/6+defect := by
  have hkell : 7/2*ell ≤ (6*kappa-1)*ell :=
    by nlinarith
  grind

theorem robust_balanced_long_nonneg (M total ell kappa xi defect : ℝ)
    (hM : 0 ≤ M) (hell : 0 ≤ ell) (hk : 3/4 ≤ kappa) (hxi : 0 ≤ xi)
    (hlarge : 5*M/6-defect ≤ total+ell)
    (hcap : total+ell+(6*kappa-1)*ell ≤ M)
    (hreserve : xi+11*defect/7 ≤ M/14) :
    15*M/28-9*defect/7 ≤ total-M/4 ∧ 0 ≤ total-M/4 := by
  obtain ⟨he, hb⟩ := robust_slot_budgets M total ell kappa defect hell hk hlarge hcap
  grind

theorem robust_reflected_low (M short along ell z kappa xi defect reflected : ℝ)
    (hM : 0 ≤ M) (_hs : 0 ≤ short) (hsM : short ≤ M/4)
    (_hell : 0 ≤ ell) (_hz : 0 ≤ z) (hze : z ≤ ell) (hk : 3/4 ≤ kappa)
    (he : ell ≤ M/21+2*defect/7)
    (hbudget : (6*kappa-1)*ell ≤ M/6+defect)
    (hxi : 0 ≤ xi) (hdefect : 0 ≤ defect) (hdefectM : defect ≤ M)
    (hhigh : 5*M/6 < short+max 0 along+z)
    (href : reflected ≤ max 0 (M-along+xi)) :
    0 < along ∧ reflected+short+z ≤ 16*M/21+xi+4*defect/7 ∧
      reflected+short+6*kappa*z ≤ 13*M/14+xi+11*defect/7 := by
  rw [max_eq_right (show 0 < along by grind).le] at hhigh
  have hzbudget : (6*kappa-1)*z ≤ M/6+defect :=
    by nlinarith
  grind
