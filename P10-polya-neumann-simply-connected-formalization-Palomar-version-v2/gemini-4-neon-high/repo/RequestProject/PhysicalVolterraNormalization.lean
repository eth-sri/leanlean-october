module

public import RequestProject.LocalConformalVekuaTrace

@[expose] public section

noncomputable section

namespace PolyaNeumann

open Set Metric

theorem volterraPrimitiveIterate_const_mul (a h : ℝ → ℂ) (c : ℂ) (j : ℕ) :
    volterraPrimitiveIterate a (fun θ => c * h θ) j = fun θ => c * volterraPrimitiveIterate a h j θ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext θ
    change (∫ s in (0 : ℝ)..θ, a s * volterraPrimitiveIterate a (fun t => c * h t) j s) =
      c * (∫ s in (0 : ℝ)..θ, a s * volterraPrimitiveIterate a h j s)
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ => by rw [ih]; ring

theorem hardyFourierTrace_const_mul (c : ℂ) (h : ℤ → ℂ) (θ : ℝ) :
    hardyFourierTrace (fun n => c * h n) θ = c * hardyFourierTrace h θ := by
  unfold hardyFourierTrace; simp only [mul_assoc]; exact tsum_mul_left

theorem hardyFourierTrace_normalizedHardyAverage (b : L2Z) (θ : ℝ) :
    hardyFourierTrace (normalizedHardyAverage b) θ =
      (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * hardyFourierTrace (fromL2 (1 / 2 : ℝ) b) θ :=
  hardyFourierTrace_const_mul _ _ _

theorem localConformalVekuaBoundary_average_volterra_hasSum_of_H1 (D : ConformalChart)
    (E : ℂ) (b : L2Z) (hbn : IsNonpositiveFourierSupport b)
    (hb1 : IsSobolevSeq 1 (fromL2 (1 / 2 : ℝ) b)) (θ : ℝ) :
    HasSum (fun j : ℕ => physicalVekuaCoeff E j * (D.F (circleMap 0 1 θ) - D.F 1) ^ j *
      volterraPrimitiveIterate (fun s => star (deriv (physicalCircleTrace D.F) s))
        (hardyFourierTrace (normalizedHardyAverage b)) j θ)
      (hardyFourierTrace (normalizedHardyAverage (localConformalVekuaBoundary D E b)) θ) := by
  let c : ℂ := (Real.sqrt (2 * Real.pi) : ℂ)⁻¹
  have hs := (localConformalVekuaBoundary_volterra_hasSum_of_H1 D E b hbn hb1 θ).mul_left c
  simp only [starRingEnd_apply] at hs
  convert hs using 1
  · funext j
    rw [show hardyFourierTrace (normalizedHardyAverage b) = fun t => c * hardyFourierTrace (fromL2 (1 / 2 : ℝ) b) t
      from funext (hardyFourierTrace_normalizedHardyAverage b), volterraPrimitiveIterate_const_mul]; ring
  · exact hardyFourierTrace_normalizedHardyAverage _ θ

end PolyaNeumann

end
