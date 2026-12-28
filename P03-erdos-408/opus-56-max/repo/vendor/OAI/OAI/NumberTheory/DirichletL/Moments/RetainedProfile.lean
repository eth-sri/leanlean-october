module

public import OAI.NumberTheory.DirichletL.Moments.HeckeHeight
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap ContDiff

namespace SevenEighths.CenteredMomentRetainedProfile

open CenteredMomentLattice CenteredMomentTwist CenteredMomentHeckeHeight HeckeFamily

local notation "O" => ActualEisensteinCubic.O

section
variable (W : ℝ → ℂ)

def dilated (c)  := fun x => W (c * x)

theorem dilated_contDiff (hW : ContDiff ℝ ∞ W) (c) :
    ContDiff ℝ ∞ (dilated W c) :=
  hW.comp (contDiff_const.mul contDiff_id)

theorem dilated_support (a b B c) (ha : 0 < a)
    (hB : 1 ≤ B) (hc : 1 ≤ c) (hcB : c ≤ B)
    (hs : Function.support W ⊆ Set.Icc a b) :
    Function.support (dilated W c) ⊆ Set.Icc (a / B) b := by
  intro x hx
  have hv := hs hx
  have hx0 : 0 < x := (mul_pos_iff.mp (lt_of_lt_of_le ha hv.1)).resolve_right
    (by grind) |>.2
  constructor
  · apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hB)).mpr
    exact hv.1.trans (by nlinarith)
  · exact (show x ≤ c * x by nlinarith).trans hv.2

end

theorem seminorm_dilation_le (f g) (ζ : ℂ) (c B)
    (hζ : ‖ζ‖ = 1) (hc : 1 ≤ c) (hcB : c ≤ B)
    (hg : ∀ x, g x = ζ * f (c * x)) (k n) :
    SchwartzMap.seminorm ℝ k n g ≤ B ^ n * SchwartzMap.seminorm ℝ k n f := by
  have hc0 := le_trans zero_le_one hc
  have hB0 : 0 ≤ B := hc0.trans hcB
  apply SchwartzMap.seminorm_le_bound' ℝ k n g (by positivity)
  intro x
  rw [funext hg, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_smul (f.smooth n), norm_mul, hζ,
    one_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hc0 n)]
  calc
    _ = c ^ n * (|x| ^ k * ‖iteratedDeriv n f (c * x)‖) := by ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (show |x| ^ k ≤ |c * x| ^ k by
            apply pow_le_pow_left₀ (abs_nonneg x)
            rw [abs_mul, abs_of_nonneg hc0]
            nlinarith [abs_nonneg x]) (norm_nonneg _)) (pow_nonneg hc0 n)
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm' ℝ k n f (c * x))
        (pow_nonneg hc0 n)
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc0 hcB _) (apply_nonneg _ _)

theorem normPowerProfile_dilated (W : ℝ → ℂ) (a b B c : ℝ) (ha : 0 < a)
    (hB : 1 ≤ B) (hc : 1 ≤ c) (hcB : c ≤ B)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W) (t x : ℝ) :
    normPowerProfile (dilated W c) (a / B) b
      (div_pos ha (lt_of_lt_of_le zero_lt_one hB))
      (dilated_support W a b B c ha hB hc hcB hs) (dilated_contDiff W hW c) t x =
      ((c : ℂ) ^ (Complex.I * t))⁻¹ *
        normPowerProfile W a b ha hs hW t (c * x) := by
  rw [normPowerProfile_apply, normPowerProfile_apply]
  by_cases hz : W (c * x) = 0
  · simp [dilated, hz]
  have hc0 := lt_of_lt_of_le zero_lt_one hc
  have hp := Complex.mul_cpow_ofReal_nonneg hc0.le ((mul_pos_iff.mp (lt_of_lt_of_le ha (hs hz).1)).resolve_right
        (by grind) |>.2).le (Complex.I * t)
  rw [← Complex.ofReal_mul] at hp
  rw [hp]
  have hn : (c : ℂ) ^ (Complex.I * t) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_real_imaginary_power c t hc0]; norm_num)
  dsimp only [dilated]
  grind

theorem normPowerProfile_dilated_finite (W : ℝ → ℂ) (a b B c : ℝ) (ha : 0 < a)
    (hB : 1 ≤ B) (hc : 1 ≤ c) (hcB : c ≤ B)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W)
    (t : ℝ) (F : Finset (ℕ × ℕ)) :
    F.sup (schwartzSeminormFamily ℝ ℝ ℂ)
      (normPowerProfile (dilated W c) (a / B) b
        (div_pos ha (lt_of_lt_of_le zero_lt_one hB))
        (dilated_support W a b B c ha hB hc hcB hs) (dilated_contDiff W hW c) t) ≤
      B ^ F.sup Prod.snd *
        F.sup (schwartzSeminormFamily ℝ ℝ ℂ) (normPowerProfile W a b ha hs hW t) := by
  apply Seminorm.finset_sup_apply_le (by positivity)
  intro z hz
  apply (show SchwartzMap.seminorm ℝ z.1 z.2 (normPowerProfile (dilated W c) (a / B) b (div_pos ha (lt_of_lt_of_le zero_lt_one hB)) (dilated_support W a b B c ha hB hc hcB hs) (dilated_contDiff W hW c) t) ≤ B ^ z.2 * SchwartzMap.seminorm ℝ z.1 z.2 (normPowerProfile W a b ha hs hW t) by
      apply seminorm_dilation_le _ _ _ c B
        (by rw [norm_inv, norm_real_imaginary_power c t (lt_of_lt_of_le zero_lt_one hc), inv_one])
        hc hcB
      grind [normPowerProfile_dilated]).trans
  exact mul_le_mul (pow_le_pow_right₀ hB (Finset.le_sup hz))
    (Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℝ ℝ ℂ) hz) (apply_nonneg _ _) (by positivity)

section
variable (S : ℝ)

def clippedScale  := max 1 S

def clipDilation  := clippedScale S / S

theorem clippedScale_ge_one : 1 ≤ clippedScale S := le_max_left _ _

theorem clipDilation_ge_one (hS : 0 < S) : 1 ≤ clipDilation S := by
  rw [clipDilation, le_div_iff₀ hS, one_mul]
  exact le_max_right _ _

end

theorem clipDilation_le (b S) (hS : 0 < S) (hret : 1 ≤ S * b) :
    clipDilation S ≤ max 1 b := by
  rw [clipDilation, div_le_iff₀ hS]
  apply max_le
  · exact hret.trans (by nlinarith [le_max_right 1 b])
  · nlinarith [le_max_left 1 b]

theorem strict_subunit_ideal_zero (W : ℝ → ℂ) (b S) (hS : 0 < S)
    (hs : Function.support W ⊆ Set.Iic b) (hstrict : S * b < 1)
    (I : Ideal O) (hI : I ≠ 0) : W ((Ideal.absNorm I : ℝ) / S) = 0 := by
  by_contra h
  have hn : 1 ≤ (Ideal.absNorm I : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (fun hz => hI (Ideal.absNorm_eq_zero_iff.mp hz))
  have hu := (div_le_iff₀ hS).mp (hs h)
  nlinarith

theorem strict_subunit_sum_zero (A : Ideal O → ℂ) (hA : A 0 = 0)
    (W) (b S) (hS : 0 < S)
    (hs : Function.support W ⊆ Set.Iic b) (hstrict : S * b < 1) :
    ∑' I : Ideal O, A I * W ((Ideal.absNorm I : ℝ) / S) = 0 := by
  calc
    _ = ∑' _I : Ideal O, (0 : ℂ) := by
      apply tsum_congr
      intro I
      by_cases hI : I = 0
      · grind
      grind [strict_subunit_ideal_zero]
    _ = 0 := tsum_zero

section
variable (η : Character) (m A₀ z : O) (W : ℝ → ℂ)

theorem clipped_rowTwistedSum (t S) (hS : 0 < S) :
    rowTwistedSum η m A₀ z W t S =
      rowTwistedSum η m A₀ z (dilated W (clipDilation S)) t (clippedScale S) :=
  by
      apply tsum_congr
      intro I
      rw [show dilated W (clipDilation S) (↑(Ideal.absNorm I) / clippedScale S) = W (↑(Ideal.absNorm I) / S) by
          have hclip : clippedScale S ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (clippedScale_ge_one S))
          unfold dilated clipDilation
          congr 1
          field_simp]

theorem strict_subunit_rowTwistedSum_zero (b t S) (hS : 0 < S) (hs : Function.support W ⊆ Set.Iic b)
    (hstrict : S * b < 1) : rowTwistedSum η m A₀ z W t S = 0 := by
  apply strict_subunit_sum_zero _ _ W b S hS hs hstrict
  grind

end

variable (W : ℝ → ℂ) (a b : ℝ) (ha : 0 < a) (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W) (S : ℝ) (hS : 0 < S) (hret : 1 ≤ S * b) (t : ℝ)

def retainedProfile  :=
  normPowerProfile (dilated W (clipDilation S)) (a / max 1 b) b
    (div_pos ha (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    (dilated_support W a b (max 1 b) (clipDilation S) ha (le_max_left _ _)
      (clipDilation_ge_one S hS) (clipDilation_le b S hS hret) hs)
    (dilated_contDiff W hW (clipDilation S)) t

theorem retainedProfile_support :
    Function.support (retainedProfile W a b ha hs hW S hS hret t) ⊆
      Set.Icc (a / max 1 b) b := by
  apply (normPowerProfile_support _ _ _ _ _ _ _).trans
  grind [dilated_support, clipDilation_ge_one, clipDilation_le]
