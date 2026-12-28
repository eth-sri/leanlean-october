module

public import Erdos821.S34.TupleBilinear
public import Erdos821.S34.KernelDyadicSupport
public import Erdos821.S34.KernelReindex

public section

namespace Erdos821.S34Core

open Blueprint.Analytic

theorem dyadic_comparison_bilinear (G) (a b)
    (Q) (h ξ U V H θ η ζ : ℝ) (u : ℤ) (r)
    (f) (g)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hH : 0 ≤ H) (hr : 1 ≤ r)
    (hu : Nat.Coprime u.natAbs r) (hθ : θ = u / r + η)
    (hη : |η| ≤ r ^ (-2 : ℤ)) (hh : 0 < h) (hh2 : h ≤ Real.log 2)
    (hg : ∀ X, g X ≠ 0 → U ≤ product G a X ∧ product G a X ≤ 2 * U)
    (hf : ∀ Y, f Y ≠ 0 → V ≤ product G b Y ∧ product G b Y ≤ 2 * V)
    (hρa : ∀ n, 0 < n → rho G a n ≤ H / n)
    (hρb : ∀ n, 0 < n → rho G b n ≤ H / n)
    (hFrameA : ∀ F, tupleNorm G a (cellTransposeApply G a Q h ξ F) ≤ 2 * tupleNorm G a F)
    (hFrameB : ∀ F, tupleNorm G b (cellTransposeApply G b Q h ξ F) ≤ 2 * tupleNorm G b F) :
    ‖comparisonError G a b Q h ξ θ ζ f g‖ ≤
      20 * integerBilinearConstant * H * Real.sqrt (bilinearDecay U V r) * tupleNorm G b f * tupleNorm G a g := by
  let phase := tuplePhase G a b θ ζ
  let R := expect G b (fun Y => expect G a (fun X => star (f Y) * g X * phase X Y))
  let C := expect G b (fun Y => expect G a (fun X => star (f Y) * g X *
    expect G a (fun D => expect G b (fun E =>
      cellKernel G a Q h ξ (product G a D) (product G a X) *
      cellKernel G b Q h ξ (product G b E) (product G b Y) * phase D E))))
  let A := cellTransposeApply G a Q h ξ g
  let B := cellTransposeApply G b Q h ξ (fun Y => star (f Y))
  have hg' (X : Tuple G a) (hX : g X ≠ 0) :
      U / 2 ≤ (product G a X : ℝ) ∧ (product G a X : ℝ) ≤ 4 * U := by
    grind
  have hf' (Y : Tuple G b) (hY : star (f Y) ≠ 0) :
      V / 2 ≤ (product G b Y : ℝ) ∧ (product G b Y : ℝ) ≤ 4 * V := by
    have hy := hf Y (by intro hz; simp [hz] at hY)
    constructor <;> linarith
  have hA (D : Tuple G a) (hD : A D ≠ 0) := transpose_apply_dyadic_support G a Q h ξ U hh hh2 g hg D hD
  have hB (E : Tuple G b) (hE : B E ≠ 0) :
      V / 2 ≤ (product G b E : ℝ) ∧ (product G b E : ℝ) ≤ 4 * V := by
    apply transpose_apply_dyadic_support G b Q h ξ V hh hh2 (fun Y => star (f Y)) _ E hE
    grind
  have hrb := supported_tuple_bilinear G a b g (fun Y => star (f Y)) U V H θ η ζ u r
    hU hV hH hr hu hθ hη hg' hf' hρa hρb
  rw [← show R = expect G a (fun X => expect G b (fun Y => g X * star (f Y) * phase X Y)) by
      simp only [R, expect, Finset.mul_sum]
      rw [Finset.sum_comm]
      grind, tupleNorm_star] at hrb
  have hcb := supported_tuple_bilinear G a b A B U V H θ η ζ u r
    hU hV hH hr hu hθ hη hA hB hρa hρb
  rw [← show C = expect G a (fun D => expect G b (fun E => A D * B E * phase D E)) by
      rw [show C = ∑ X, ∑ Y, tupleWeight G a X * tupleWeight G b Y * star (f Y) * g X * ∑ D, ∑ E, tupleWeight G a D * tupleWeight G b E * cellKernel G a Q h ξ (product G a D) (product G a X) * cellKernel G b Q h ξ (product G b E) (product G b Y) * phase D E by
          simp only [C, expect, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro X _
          apply Finset.sum_congr rfl
          intro Y _
          ring, show ∑ X, ∑ Y, ((tupleWeight G a) X : ℂ) * ((tupleWeight G b) Y : ℂ) * star (f Y) * g X * ∑ D, ∑ E, ((tupleWeight G a) D : ℂ) * ((tupleWeight G b) E : ℂ) * (fun D X => cellKernel G a Q h ξ (product G a D) (product G a X)) D X * (fun E Y => cellKernel G b Q h ξ (product G b E) (product G b Y)) E Y * phase D E = ∑ D, ∑ E, ((tupleWeight G a) D : ℂ) * ((tupleWeight G b) E : ℂ) * (∑ X, ((tupleWeight G a) X : ℂ) * (fun D X => cellKernel G a Q h ξ (product G a D) (product G a X)) D X * g X) * (∑ Y, ((tupleWeight G b) Y : ℂ) * (fun E Y => cellKernel G b Q h ξ (product G b E) (product G b Y)) E Y * star (f Y)) * phase D E by
              simp only [Finset.mul_sum, Finset.sum_mul]
              rw [sum_quad_reorder]
              apply Finset.sum_congr rfl
              intro D _
              apply Finset.sum_congr rfl
              intro E _
              rw [Finset.sum_comm]
              grind]
      simp only [A, B, cellTransposeApply, expect, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro D _
      apply Finset.sum_congr rfl
      intro E _
      apply Finset.sum_congr rfl
      intro Y _
      apply Finset.sum_congr rfl
      grind] at hcb
  have hk : 0 ≤ 4 * integerBilinearConstant * H * Real.sqrt (bilinearDecay U V r) := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) integerBilinearConstant_pos.le) hH) (Real.sqrt_nonneg _)
  rw [show comparisonError G a b Q h ξ θ ζ f g = R - C by
      simp only [comparisonError, R, C, phase, tuplePhase, expect, mul_sub,
        Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]]
  linarith [(norm_sub_le R C).trans (add_le_add hrb (hcb.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (hFrameA g) hk) (by simpa only [B, tupleNorm_star] using hFrameB (fun Y => star (f Y))) (tuple_norm_nonneg G b B)
          (mul_nonneg hk (mul_nonneg (by norm_num) (tuple_norm_nonneg G a g))))))]
