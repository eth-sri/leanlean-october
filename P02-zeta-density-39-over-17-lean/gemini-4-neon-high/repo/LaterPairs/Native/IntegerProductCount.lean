module
public import TaoTrudgianYang2025.HeathBrownExponentPairs
public import GuthMaynard.AffineSource.Foundation
public import Mathlib
public import TaoTrudgianYang2025.BProcessBaseline
public import LaterPairs.Native.PrimitiveDivisorGrowth

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
open MathCollab.Density.Stronger.Atkinson MathCollab.Density.Stronger.PointMean MathCollab.Density.Stronger.Fourth

                                                                                 
                                                

noncomputable section
namespace TaoTrudgianYang2025

theorem positive_integer_product_pairs_card_le
    (S : Finset (ℤ × ℤ)) {m : ℤ} (hm : m ≠ 0)
    (hpos : ∀ p ∈ S, 0 < p.1)
    (hprod : ∀ p ∈ S, p.1*p.2 = m) :
    S.card ≤ m.natAbs.divisors.card := by
  classical
  apply Finset.card_le_card_of_injOn (fun p => p.1.natAbs)
  · intro p hp
    apply Nat.mem_divisors.mpr
    constructor
    · rw [← hprod p hp,Int.natAbs_mul]
      exact dvd_mul_right _ _
    · exact Int.natAbs_ne_zero.mpr hm
  · intro p hp q hq he
    have hfirst : p.1 = q.1 := by
      rcases Int.natAbs_eq_natAbs_iff.mp he with heq | hneg
      · exact heq
      · have hp0 := hpos p hp
        have hq0 := hpos q hq
        omega
    apply Prod.ext hfirst
    apply mul_left_cancel₀ (ne_of_gt (hpos p hp))
    calc
      p.1*p.2 = m := hprod p hp
      _ = q.1*q.2 := (hprod q hq).symm
      _ = p.1*q.2 := by rw [hfirst]

theorem exists_positive_integer_product_pairs_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (ℤ × ℤ)) (m : ℤ) (M : ℝ),
      m ≠ 0 → (m.natAbs:ℝ) ≤ M →
      (∀ p ∈ S, 0 < p.1) → (∀ p ∈ S, p.1*p.2 = m) →
      (S.card:ℝ) ≤ C*M^ε := by
  obtain ⟨C,hC,hdiv⟩ := RiemannZeta.GuthMaynard.divisorCountBound_native ε hε
  refine ⟨C,hC,?_⟩
  intro S m M hm hM hpos hprod
  calc
    _ ≤ (m.natAbs.divisors.card:ℝ) := by
      exact_mod_cast positive_integer_product_pairs_card_le S hm hpos hprod
    _ ≤ C*(m.natAbs:ℝ)^ε := hdiv _ (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hm))
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hM hε.le) hC.le

theorem exists_product_fiber_card_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type*} (S : Finset α) (f : α → ℤ × ℤ) (H Q : ℝ) (m : ℤ),
      0 < H → 0 < Q →
      (∀ p ∈ S, (f p).1*(f p).2 = m) →
      (∀ p ∈ S, H ≤ ((f p).1:ℝ) ∧ ((f p).1:ℝ) ≤ 2*H) →
      (∀ p ∈ S, Q ≤ |((f p).2:ℝ)| ∧ |((f p).2:ℝ)| ≤ 2*Q) →
      Set.InjOn f S →
      (S.card:ℝ) ≤ C*(4*H*Q)^ε := by
  classical
  obtain ⟨C,hC,hbound⟩ := exists_positive_integer_product_pairs_bound ε hε
  refine ⟨C,hC,fun S f H Q m hH hQ hprod hh hq hinj => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀,hp₀⟩
  · simp; positivity
  have hpos : ∀ p ∈ S, 0 < (f p).1 := fun p hp => by
    exact_mod_cast lt_of_lt_of_le hH (hh p hp).1
  have hqne : (f p₀).2 ≠ 0 := by
    exact_mod_cast abs_pos.mp (lt_of_lt_of_le hQ (hq p₀ hp₀).1)
  have hm : m ≠ 0 := by rw [← hprod p₀ hp₀]; exact mul_ne_zero (ne_of_gt (hpos p₀ hp₀)) hqne
  have hM : (m.natAbs:ℝ) ≤ 4*H*Q := by
    have hcast : (m.natAbs:ℝ) = |(m:ℝ)| := by
      simpa only [Int.cast_natCast,Int.cast_abs] using congrArg (fun z : ℤ => (z:ℝ)) (Int.natCast_natAbs m)
    have hp0 : (0:ℝ) < (f p₀).1 := by exact_mod_cast hpos p₀ hp₀
    rw [hcast,← hprod p₀ hp₀,Int.cast_mul,abs_mul,abs_of_pos hp0]
    exact (mul_le_mul (hh p₀ hp₀).2 (hq p₀ hp₀).2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hb := hbound (S.image f) m (4*H*Q) hm hM
    (fun t ht => by obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht; exact hpos p hp)
    (fun t ht => by obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht; exact hprod p hp)
  rwa [Finset.card_image_of_injOn hinj] at hb

theorem card_le_of_fiber_bound {α β : Type*} [DecidableEq β]
    (S : Finset α) (key : α → β) {A B : ℝ}
    (hA : ((S.image key).card:ℝ) ≤ A) (hB0 : 0 ≤ B)
    (hfiber : ∀ z, ((S.filter (fun p => key p = z)).card:ℝ) ≤ B) :
    (S.card:ℝ) ≤ A*B := by
  have hmaps : Set.MapsTo key S (S.image key) := fun p hp => Finset.mem_image.mpr ⟨p,hp,rfl⟩
  have hcardR : (S.card:ℝ) = ∑ z ∈ S.image key, ((S.filter (fun p => key p = z)).card:ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise hmaps
  calc (S.card:ℝ) = _ := hcardR
    _ ≤ ∑ _z ∈ S.image key, B := Finset.sum_le_sum (fun z _ => hfiber z)
    _ = ((S.image key).card:ℝ)*B := by simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ A*B := mul_le_mul_of_nonneg_right hA hB0

end TaoTrudgianYang2025

