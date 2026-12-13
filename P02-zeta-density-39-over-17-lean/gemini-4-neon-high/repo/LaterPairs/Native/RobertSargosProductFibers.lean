module
public import TaoTrudgianYang2025.HeathBrownExponentPairs
public import Mathlib
public import TaoTrudgianYang2025.BProcessBaseline
public import LaterPairs.Native.IntegerProductCount
public import LaterPairs.Native.RobertSargosProductProjection

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
open MathCollab.Density.Stronger.Atkinson MathCollab.Density.Stronger.PointMean MathCollab.Density.Stronger.Fourth

                                                                                            

noncomputable section
namespace TaoTrudgianYang2025

theorem exists_robertSargos_product_fiber_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset RobertSargosPoint) (R H Q δ : ℝ)
      (z : (ℤ × ℤ × ℤ) × ℤ), 0 < H → 0 < Q →
      (∀ p ∈ S, RobertSargosPrimitiveSystem R H Q δ p) →
      (∀ p ∈ S, robertSargosProductKey p = z) →
      (S.card:ℝ) ≤ C*(4*H*Q)^ε := by
  obtain ⟨C,hC,hbound⟩ := exists_product_fiber_card_bound ε hε
  refine ⟨C,hC,fun S R H Q δ z hH hQ hmem hfix => hbound S (fun p => (p.h₂,p.q₂)) H Q
    (z.1.2.1*z.1.2.2+z.1.1*z.2) hH hQ
    (fun p hp => by
      have h1 := hfix p hp
      have hr : p.r = z.1.1 := congrArg (fun w => w.1.1) h1
      have hh : p.h₁ = z.1.2.1 := congrArg (fun w => w.1.2.1) h1
      have hq : p.q₁ = z.1.2.2 := congrArg (fun w => w.1.2.2) h1
      have hd : p.d = z.2 := congrArg Prod.snd h1
      rw [← hr,← hh,← hq,← hd]; nlinarith only [(hmem p hp).linear])
    (fun p hp => (hmem p hp).h₂_support)
    (fun p hp => (hmem p hp).q₂_support)
    (fun p hp q hq he => robertSargos_product_key_injective ((hfix p hp).trans (hfix q hq).symm)
      (congrArg Prod.fst he) (congrArg Prod.snd he))⟩

end TaoTrudgianYang2025
