module

public import OAI.NumberTheory.DirichletL.Hecke.LogarithmicActual
public import OAI.NumberTheory.DirichletL.Hecke.ReciprocalGrowth
public import OAI.NumberTheory.DirichletL.Hecke.DetectorZeros

public section

namespace OAI

open Metric

open scoped Classical

namespace SevenEighths.HeckeDyadicControl

open HeckeFamily HeckeLogarithmicInput HeckeLogarithmic HeckeFiniteDeletion HeckeDeletionBounds HeckeReciprocalGrowth

theorem buffered_original_control (e ε : ℝ)
    (he : 0<e) (he' : e<1/1000) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ {ι : Type*} [Fintype ι] (χ : ι → Character)
      (hχ : ∀ j, (χ j).residue ≠ 1) (T a : ℝ) (i : ℕ),
      2<T → 51/100≤a → a≤1 →
      HeckeDetectorZeros.zeroMaximum χ hχ (3*(i+1 : ℕ)*T) < a+2*e →
      ∀ (j : ι) (t : ℝ), |t| ≤ (3*i+2 : ℕ)*T →
      ∀ z ∈ closedBall (2 +t*Complex.I) (2-a-6*e),
        ‖LFunction (χ j) z‖+‖HeckeReciprocal.reciprocal (χ j) z‖ ≤
          C* presentationComplexity (χ j) t ^ε := by
  obtain ⟨C,hC,hbound⟩ := show ∃ C : ℝ, 0<C ∧ ∀ (χ : Character), χ.residue ≠ 1 → ∀ a t : ℝ, 1/2≤a → a≤1 → (∀ z ∈ ball ((2 : ℂ)+t*Complex.I) (2-a-2*e), LFunction χ z ≠ 0) → ∀ z ∈ closedBall ((2 : ℂ)+t*Complex.I) (2-a-6*e), ‖LFunction χ z‖ + ‖HeckeReciprocal.reciprocal χ z‖ ≤ C* presentationComplexity χ t ^ε by
      obtain ⟨Dp,B,hDp,_,hprimitive⟩ := HeckeLogarithmicActual.disk_control e ε he he' hε
      obtain ⟨Cd,hCd,hdelete⟩ := factors_radical_subpower_bound (1/2) ε (by norm_num) hε
      refine ⟨Dp*Cd,mul_pos hDp hCd,?_⟩
      intro χ hχ a t ha ha' hzero z hz
      obtain ⟨ψ,_,hp,hn,hmask⟩ := exists_primitive_character χ
      have hψ : ψ.residue ≠ 1 := fun h => hχ ((principal_iff_of_mask χ ψ hmask).mpr h)
      have hregular := regular_eq_nonprincipal ψ hψ
      have hbound := (hprimitive ψ hp a t ha ha' (by
          intro w hw
          rw [hregular]
          intro hh
          apply hzero w hw
          rw [LFunction_eq_of_mask_nonprincipal χ ψ hmask hχ (by
              linarith [LogarithmicControl.disk_re_gt hw]), hh, zero_mul])).1 z hz
      rw [hregular] at hbound
      have hzre : 1/2 ≤ z.re := by
        have hr := LogarithmicControl.disk_re_gt (show z ∈ ball (2+t*Complex.I) (2-a-2*e) from closedBall_subset_ball (by linarith) hz)
        linarith
      have hzpos : 0 < z.re := by linarith
      have hdel := hdelete χ.modulus ψ z hzre
      have hL : LFunction χ z = LFunction ψ z*factors χ.modulus ψ z :=
        LFunction_eq_of_mask_nonprincipal χ ψ hmask hχ hzpos
      have hR : HeckeReciprocal.reciprocal χ z =
          (LFunction ψ z)⁻¹*(factors χ.modulus ψ z)⁻¹ := by
        rw [HeckeDeletionReciprocal.reciprocal_eq_of_mask χ ψ hmask hzpos]
        simp only [HeckeReciprocal.reciprocal, ite_eq_right hψ]
      have hdel1 : ‖factors χ.modulus ψ z‖ ≤ Cd*((radical χ.modulus).absNorm : ℝ)^ε := by
        linarith [norm_nonneg ((factors χ.modulus ψ z)⁻¹)]
      have hdel2 : ‖(factors χ.modulus ψ z)⁻¹‖ ≤ Cd*((radical χ.modulus).absNorm : ℝ)^ε := by
        linarith [norm_nonneg (factors χ.modulus ψ z)]
      have hc0 := (Real.exp_pos 1).le.trans (complexity_ge_exp ψ t)
      have hr0 : 0 ≤ ((radical χ.modulus).absNorm : ℝ) := by positivity
      rw [hL,hR,norm_mul,norm_mul]
      calc
        _ ≤ (‖LFunction ψ z‖+‖(LFunction ψ z)⁻¹‖)*
            (Cd*((radical χ.modulus).absNorm : ℝ)^ε) := by
          nlinarith [mul_le_mul_of_nonneg_left hdel1 (norm_nonneg (LFunction ψ z)), mul_le_mul_of_nonneg_left hdel2 (norm_nonneg ((LFunction ψ z)⁻¹))]
        _ ≤ Dp* complexity ψ t ^ε *(Cd*((radical χ.modulus).absNorm : ℝ)^ε) :=
          mul_le_mul_of_nonneg_right hbound (by positivity)
        _ = Dp*Cd *(((radical χ.modulus).absNorm : ℝ)*complexity ψ t)^ε := by
          rw [Real.mul_rpow hr0 hc0]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (mul_nonneg hr0 hc0) (mul_le_mul_of_nonneg_left (by
              unfold complexity
              gcongr) hr0) hε.le)
          (mul_pos hDp hCd).le
  refine ⟨C,hC,?_⟩
  intro ι _ χ hχ T a i hT ha ha' hmax j t ht z hz
  exact hbound _ (hχ j) a t (by linarith) ha'
    (fun w hw => HeckeDetectorZeros.nonzero_on_buffered_disk χ hχ T a e i hT ha he
      hmax j t ht (ball_subset_closedBall hw)) z hz
