module
public import TaoTrudgianYang2025.HeathBrownExponentPairs
public import Mathlib
public import TaoTrudgianYang2025.BProcessBaseline
public import LaterPairs.Native.RobertSargosProductFibers

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
open MathCollab.Density.Stronger.Atkinson MathCollab.Density.Stronger.PointMean MathCollab.Density.Stronger.Fourth

                                                                                         

noncomputable section
namespace TaoTrudgianYang2025

theorem exists_robertSargos_primitive_count_large_tolerance (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset RobertSargosPoint) (R H Q δ : ℝ),
      1 ≤ R → 1 ≤ H → 1 ≤ Q → 1 ≤ δ →
      (∀ p ∈ S, RobertSargosPrimitiveSystem R H Q δ p) →
      (S.card:ℝ) ≤ C*(R*H*Q)^(1+ε)*(1+δ*Q) := by
  classical
  obtain ⟨C,hC,hfiber⟩ := exists_robertSargos_product_fiber_bound ε hε
  refine ⟨570*C*(4:ℝ)^ε,by positivity,fun S R H Q δ hR hH hQ hδ hmem => ?_⟩
  have hHp : 0 < H := by linarith
  have hQp : 0 < Q := by linarith
  have hB : 0 < R*H*Q := by positivity
  have hpow : (4*H*Q)^ε ≤ (4:ℝ)^ε*(R*H*Q)^ε := by
    rw [mul_assoc,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_right hR (mul_nonneg hHp.le hQp.le)]) hε.le) (by positivity)
  have hcard := card_le_of_fiber_bound S robertSargosProductKey
    (robertSargos_product_image_card_le S hR hH hQ hδ hmem) (by positivity)
    (fun z => hfiber _ R H Q δ z hHp hQp
      (fun p hp => hmem p (Finset.mem_filter.mp hp).1) (fun p hp => (Finset.mem_filter.mp hp).2))
  calc (S.card:ℝ) ≤ (570*δ*R*H*Q^2)*(C*(4*H*Q)^ε) := hcard
    _ ≤ (570*((R*H*Q)*(1+δ*Q)))*(C*((4:ℝ)^ε*(R*H*Q)^ε)) :=
      mul_le_mul (by nlinarith [hB]) (mul_le_mul_of_nonneg_left hpow hC.le) (by positivity) (by positivity)
    _ = _ := by rw [Real.rpow_add hB,Real.rpow_one]; ring

end TaoTrudgianYang2025
