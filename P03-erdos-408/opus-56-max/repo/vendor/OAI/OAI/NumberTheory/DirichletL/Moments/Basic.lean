module

public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Group.Commute.Units

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMoment

def volumeTerm (c I) (t X : ℝ)  :=
  c * (X : ℂ) ^ (1 + Complex.I * t) * I

theorem volume_products_eq (c I₁ I₂) (t X₁ X₂ Y₁ Y₂)
    (hX₁ : 0 ≤ X₁) (hX₂ : 0 ≤ X₂) (hY₁ : 0 ≤ Y₁) (hY₂ : 0 ≤ Y₂)
    (hscale : X₁ * X₂ = Y₁ * Y₂) :
    volumeTerm c I₁ t X₁ * volumeTerm c I₂ t X₂ =
      volumeTerm c I₁ t Y₁ * volumeTerm c I₂ t Y₂ := by
  have hpow : (X₁ : ℂ) ^ (1 + Complex.I * t) *
      X₂ ^ (1 + Complex.I * t) =
      Y₁ ^ (1 + Complex.I * t) * Y₂ ^ (1 + Complex.I * t) := by
    rw [← Complex.mul_cpow_ofReal_nonneg hX₁ hX₂,
      ← Complex.mul_cpow_ofReal_nonneg hY₁ hY₂, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, hscale]
  unfold volumeTerm
  grind

theorem scale_le_product_div {X Y T L : ℝ}
    (hX : 0 ≤ X) (hL : 0 < L) (hY : L ≤ Y) (hprod : X * Y = T) :
    X ≤ T / L := by
  apply (le_div_iff₀ hL).mpr
  nlinarith

theorem centered_saving_of_approx
    (A₁ A₂ B₁ B₂ a₁ a₂ b₁ b₂ : ℂ)
    (X₁ X₂ Y₁ Y₂ T L C E)
    (hmain : a₁ * a₂ = b₁ * b₂)
    (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hA₁ : ‖A₁ - a₁‖ ≤ E) (hA₂ : ‖A₂ - a₂‖ ≤ E)
    (hB₁ : ‖B₁ - b₁‖ ≤ E) (hB₂ : ‖B₂ - b₂‖ ≤ E)
    (hvA₂ : ‖A₂‖ ≤ C * X₂) (hva₁ : ‖a₁‖ ≤ C * X₁)
    (hvB₂ : ‖B₂‖ ≤ C * Y₂) (hvb₁ : ‖b₁‖ ≤ C * Y₁)
    (hL : 0 < L) (hX₁ : L ≤ X₁) (hX₂ : L ≤ X₂)
    (hY₁ : L ≤ Y₁) (hY₂ : L ≤ Y₂)
    (hprodX : X₁ * X₂ = T) (hprodY : Y₁ * Y₂ = T) :
    ‖A₁ * A₂ - B₁ * B₂‖ ≤ 4 * E * C * (T / L) := by
  calc
    _ ≤ _ := show ‖A₁ * A₂ - B₁ * B₂‖ ≤ E * C * (X₁ + X₂ + Y₁ + Y₂) by
        nlinarith [mul_le_mul hA₁ hvA₂ (norm_nonneg A₂) hE, mul_le_mul hA₂ hva₁ (norm_nonneg a₁) hE, mul_le_mul hB₁ hvB₂ (norm_nonneg B₂) hE, mul_le_mul hB₂ hvb₁ (norm_nonneg b₁) hE, show ‖A₁ * A₂ - B₁ * B₂‖ ≤ ‖A₁ - a₁‖ * ‖A₂‖ + ‖a₁‖ * ‖A₂ - a₂‖ + ‖B₁ - b₁‖ * ‖B₂‖ + ‖b₁‖ * ‖B₂ - b₂‖ by
            rw [show A₁ * A₂ - B₁ * B₂ = (A₁ - a₁) * A₂ + a₁ * (A₂ - a₂) - (B₁ - b₁) * B₂ - b₁ * (B₂ - b₂) by linear_combination hmain]
            calc
              _ ≤ _ := norm_sub_le _ _
              _ ≤ _ :=
                add_le_add (norm_sub_le _ _) le_rfl
              _ ≤ _ :=
                add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
              _ = _ := by simp]
    _ ≤ _ := mul_le_mul_of_nonneg_left (show X₁ + X₂ + Y₁ + Y₂ ≤ 4 * (T / L) by linarith [scale_le_product_div (le_trans hL.le hX₁) hL hX₂ hprodX, scale_le_product_div (le_trans hL.le hX₂) hL hX₁ (by simpa only [mul_comm] using hprodX), scale_le_product_div (le_trans hL.le hY₁) hL hY₂ hprodY, scale_le_product_div (le_trans hL.le hY₂) hL hY₁ (by simpa only [mul_comm] using hprodY)]) (mul_nonneg hE hC)
    _ = _ := by ring

theorem normalized_centered_saving (D : ℂ) (T L C E)
    (hT : 0 < T) (hbound : ‖D‖ ≤ 4 * E * C * (T / L)) :
    ‖(Real.sqrt T : ℂ)⁻¹ * D‖ ≤ 4 * E * C * (Real.sqrt T / L) := by
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le]
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hs.le)
    _ = 4 * E * C * (T / Real.sqrt T / L) := by ring
    _ = _ := by
      simp
