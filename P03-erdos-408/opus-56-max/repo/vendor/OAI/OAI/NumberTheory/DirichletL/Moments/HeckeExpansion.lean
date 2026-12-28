module

public import OAI.NumberTheory.DirichletL.Moments.HeckeSlots
public import OAI.NumberTheory.DirichletL.Moments.Extraction

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentHeckeExpansion

open HeckeFamily CenteredMomentHeckeHeight CenteredMomentHeckeSlots CenteredMomentRectangle CenteredMomentMask

local notation "O" => ActualEisensteinCubic.O

section
variable (η : Character) (m A z : O)

section
variable (t : ℝ)

def rowWeight : Ideal O →*₀ ℂ where
  toFun I := (idealCoeff η I*CanonicalRowCompletion.idealRowHom (m^6*(A*z)) I)*
    (Ideal.absNorm I:ℂ)^(Complex.I*t)
  map_one' := by simp only [map_one,Nat.cast_one,Complex.one_cpow,one_mul]
  map_zero' := by grind
  map_mul' I J := by
    have hpow : ((Ideal.absNorm I:ℂ)*(Ideal.absNorm J:ℂ))^(Complex.I*t) =
        (Ideal.absNorm I:ℂ)^(Complex.I*t)*(Ideal.absNorm J:ℂ)^(Complex.I*t) := by
      exact_mod_cast Complex.mul_cpow_ofReal_nonneg
        (Nat.cast_nonneg (Ideal.absNorm I) : (0:ℝ) ≤ Ideal.absNorm I)
        (Nat.cast_nonneg (Ideal.absNorm J) : (0:ℝ) ≤ Ideal.absNorm J) (Complex.I*t)
    simp only [map_mul,Nat.cast_mul,hpow]
    ring

theorem rowTwistedSum_eq_weight (W) (X) :
    rowTwistedSum η m A z W t X =
      ∑' I : Ideal O, rowWeight η m A z t I*W (Ideal.absNorm I /X) := rfl

end

theorem rowSlot_eq_weight (S)
    (β) (t) :
    rowSlot η m A z S β t = ∑ P ∈ S, β P*rowWeight η m A z t P := by
  unfold rowSlot
  apply Finset.sum_congr rfl
  intro P hP
  simp only [rowWeight,MonoidWithZeroHom.coe_mk,ZeroHom.coe_mk]
  ring

end

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (η : Character) (m A z : O) (S : ι → Finset (Ideal O)) (β : ι → Ideal O → ℂ) (t : ℝ)

theorem live_slot_product :
    ∏ i,rowSlot η m A z (S i) (β i) t =
      ∑ v : (i : ι) → S i, (∏ i,β i (v i))*rowWeight η m A z t (∏ i, v i) := by
  have hs (i : ι) : rowSlot η m A z (S i) (β i) t =
      ∑ P : S i, β i P*rowWeight η m A z t P := by
    rw [rowSlot_eq_weight]
    exact (Finset.sum_coe_sort (S i) (fun P => β i P*rowWeight η m A z t P)).symm
  simp_rw [hs]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [map_prod,← Finset.prod_mul_distrib]

variable (W₁ W₂ : ℝ → ℂ)

theorem actual_slot_rectangle_sum (b₁ b₂ X₁ X₂ Y₁ Y₂)
    (hs₁ : Function.support W₁ ⊆ Set.Iic b₁)
    (hs₂ : Function.support W₂ ⊆ Set.Iic b₂)
    (hX₁ : 0 < X₁) (hX₂ : 0 < X₂) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) :
    ∑ v : (i : ι) → S i, (∏ i,β i (v i))*
      ∑' I : Ideal O, ∑' J : Ideal O,
        rowWeight η m A z t ((∏ i, v i)*I*J)*
          idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ I J =
      (rowTwistedSum η m A z W₁ t X₁*rowTwistedSum η m A z W₂ t X₂-
       rowTwistedSum η m A z W₁ t Y₁*rowTwistedSum η m A z W₂ t Y₂)*
       ∏ i,rowSlot η m A z (S i) (β i) t := by
  have ht (v : (i : ι) → S i) (I J : Ideal O) :
      rowWeight η m A z t ((∏ i, v i)*I*J)*
          idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ I J =
        rowWeight η m A z t (∏ i, v i)*
          (rowWeight η m A z t (I*J)*idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ I J) := by
    grind
  simp_rw [ht,tsum_mul_left]
  rw [show ∑' I : Ideal O, ∑' J : Ideal O, rowWeight η m A z t (I * J) * idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ I J = rowTwistedSum η m A z W₁ t X₁ * rowTwistedSum η m A z W₂ t X₂ - rowTwistedSum η m A z W₁ t Y₁ * rowTwistedSum η m A z W₂ t Y₂ by
      let w := rowWeight η m A z t
      let f₁ := fun I : Ideal O => w I * W₁ (Ideal.absNorm I / X₁)
      let f₂ := fun J : Ideal O => w J * W₂ (Ideal.absNorm J / X₂)
      let g₁ := fun I : Ideal O => w I * W₁ (Ideal.absNorm I / Y₁)
      let g₂ := fun J : Ideal O => w J * W₂ (Ideal.absNorm J / Y₂)
      have hterm (I J : Ideal O) :
          rowWeight η m A z t (I * J) * idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ I J =
            f₁ I * f₂ J - g₁ I * g₂ J := by
        rw [map_mul]
        dsimp only [idealRectangle, f₁, f₂, g₁, g₂, w]
        ring
      simp_rw [hterm]
      have hinner (I : Ideal O) : ∑' J : Ideal O, (f₁ I * f₂ J - g₁ I * g₂ J) =
          f₁ I * ∑' J : Ideal O, f₂ J - g₁ I * ∑' J : Ideal O, g₂ J := by
        rw [Summable.tsum_sub ((annular_ideal_sum_summable w W₂ b₂ X₂ hX₂ hs₂).mul_left _) ((annular_ideal_sum_summable w W₂ b₂ Y₂ hY₂ hs₂).mul_left _), tsum_mul_left, tsum_mul_left]
      simp_rw [hinner]
      rw [Summable.tsum_sub ((annular_ideal_sum_summable w W₁ b₁ X₁ hX₁ hs₁).mul_right _) ((annular_ideal_sum_summable w W₁ b₁ Y₁ hY₁ hs₁).mul_right _), tsum_mul_right, tsum_mul_right]
      rfl,
    live_slot_product, Finset.mul_sum]
  grind

theorem common_extracted_slot_rectangle (X₁ X₂ Y₁ Y₂) (B₁ B₂) :
    ∑ v : (i : ι) → S i, (∏ i,β i (v i))*
      ∑' I : Ideal O, ∑' J : Ideal O,
        rowWeight η m A z t ((∏ i, v i)*(B₁*I)*(B₂*J))*
          idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ (B₁*I) (B₂*J) =
      rowWeight η m A z t (B₁*B₂)*
        ∑ v : (i : ι) → S i, (∏ i,β i (v i))*
          ∑' I : Ideal O, ∑' J : Ideal O,
            rowWeight η m A z t ((∏ i, v i)*I*J)*
              idealRectangle W₁ W₂ (X₁/Ideal.absNorm B₁) (X₂/Ideal.absNorm B₂)
                (Y₁/Ideal.absNorm B₁) (Y₂/Ideal.absNorm B₂) I J := by
  have ht (v : (i : ι) → S i) (I J : Ideal O) :
      rowWeight η m A z t ((∏ i, v i)*(B₁*I)*(B₂*J))*
          idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ (B₁*I) (B₂*J) =
      rowWeight η m A z t (B₁*B₂)*
        (rowWeight η m A z t ((∏ i, v i)*I*J)*
          idealRectangle W₁ W₂ (X₁/Ideal.absNorm B₁) (X₂/Ideal.absNorm B₂)
            (Y₁/Ideal.absNorm B₁) (Y₂/Ideal.absNorm B₂) I J) := by
    rw [CenteredMomentExtraction.idealRectangle_extract]
    grind
  simp_rw [ht,tsum_mul_left]
  rw [Finset.mul_sum]
  grind
