module
public import TaoTrudgianYang2025.HeathBrownExponentPairs
public import Mathlib
public import TaoTrudgianYang2025.BProcessBaseline
public import LaterPairs.Native.IntegerProductCount
public import LaterPairs.Native.RobertSargosZeroProjection

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
open MathCollab.Density.Stronger.Atkinson MathCollab.Density.Stronger.PointMean MathCollab.Density.Stronger.Fourth

                                                                                           

noncomputable section
namespace TaoTrudgianYang2025

theorem exists_robertSargos_zero_fiber_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset RobertSargosSevenPoint) (R H Q N δ : ℝ)
      (z : (ℤ × ℤ × ℤ) × ℤ), 0 < H → 0 < Q →
      (∀ p ∈ S, RobertSargosSevenSystem R H Q N δ p) →
      (∀ p ∈ S, robertSargosZeroKey p = z) →
      (∀ p ∈ S, p.n₁ = p.n₂) →
      (S.card:ℝ) ≤ C*(4*H*Q)^ε := by
  obtain ⟨C,hC,hbound⟩ := exists_product_fiber_card_bound ε hε
  refine ⟨C,hC,fun S R H Q N δ z hH hQ hmem hfix hzero => hbound S (fun p => (p.h₂,p.q₂)) H Q
    (z.1.2.1*z.1.2.2) hH hQ
    (fun p hp => by
      have hh : p.h₁ = z.1.2.1 := congrArg (fun w => w.1.2.1) (hfix p hp)
      have hq : p.q₁ = z.1.2.2 := congrArg (fun w => w.1.2.2) (hfix p hp)
      rw [← hh,← hq]; exact (hmem p hp).zero_product (hzero p hp))
    (fun p hp => (hmem p hp).h₂_support)
    (fun p hp => (hmem p hp).q₂_support)
    (fun p hp q hq he => robertSargos_zero_key_injective ((hfix p hp).trans (hfix q hq).symm)
      (congrArg Prod.fst he) (congrArg Prod.snd he) (hzero p hp) (hzero q hq))⟩

end TaoTrudgianYang2025
