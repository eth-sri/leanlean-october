module

public import Erdos821.S2.RankCount
public import Erdos821.Blueprint.Graph
public import Mathlib.Algebra.Order.Field.GeomSum

/-! Finite equality-rank summation: low ranks by a polynomial bound, high ranks by a
geometric tail. Purely finite; no analytic input. -/

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Restore

open Erdos821.Blueprint.Graph

/-- The rank-r absolute Möbius count, in the blueprint names and as a real bound. -/
theorem rank_coefficient_real (a r) :
    ∑ π ∈ (Finset.univ.powerset.powerset.filter
        (fun π : Finset (Finset (Fin a)) => BirthCollection π)).filter
          (fun π => birthRank π = r),
      ((birthMobius π).natAbs : ℝ) ≤ a ^ (2 * r) := by
  rw [Finset.filter_filter]
  exact_mod_cast show ∑ π ∈ Finset.univ.powerset.powerset.filter (fun π : Finset (Finset (Fin a)) => Erdos821.S2.BirthCollection π ∧ Erdos821.S2.birthRank π = r), (Erdos821.S2.birthMobius π).natAbs ≤ a ^ (2 * r) by
      rw [Erdos821.S2.rank_coefficient_eq_card]
      calc
        _ = _ := (Fintype.card_coe _).symm
        _ ≤ _ := Fintype.card_le_of_injective _ (show Function.Injective (@Erdos821.S2.swapPairCode a r) by
            intro σ τ h
            have hl : Erdos821.S2.rankSwapList σ = Erdos821.S2.rankSwapList τ := by
              apply List.ext_getElem
              · grind [Erdos821.S2.rankSwapList_properties]
              · intro i hi hi'
                simpa only [Erdos821.S2.swapPairCode, List.get_eq_getElem] using congrArg (fun f : Fin r → Fin a × Fin a => f ⟨i, by rwa [← (Erdos821.S2.rankSwapList_properties σ).1]⟩) h
            grind [Erdos821.S2.rankSwapList_properties])
        _ = _ := by
          rw [Fintype.card_pi_const, Fintype.card_prod, Fintype.card_fin]
          ring

variable {a : ℕ}

theorem norm_birthMobius (π : Finset (Finset (Fin a))) :
    ‖(birthMobius π : ℂ)‖ = (birthMobius π).natAbs := by
  simp

/-- Split the Möbius-weighted rank expansion at rank `r0`. -/
theorem rank_sum_bound (low : Finset (Finset (Fin a)) → ℂ) (X Y Z q : ℝ) (r0)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hq : 0 ≤ q) (hV : (a : ℝ) ^ 2 * q < 1)
    (hlow : ∀ π : Finset (Finset (Fin a)), BirthCollection π → birthRank π < r0 →
      ‖low π‖ ≤ X * Y ^ birthRank π)
    (hhigh : ∀ π : Finset (Finset (Fin a)), BirthCollection π →
      ‖low π‖ ≤ Z * q ^ birthRank π) :
    ‖∑ π ∈ Finset.univ.powerset.powerset.filter BirthCollection,
        (birthMobius π : ℂ) * low π‖ ≤
      r0 * X * max 1 (a ^ 2 * Y) ^ r0 +
        Z * (a ^ 2 * q) ^ r0 / (1 - a ^ 2 * q) := by
  set 𝒞 := Finset.univ.powerset.powerset.filter
    BirthCollection with h𝒞
  set M := max 1 (a ^ 2 * Y) with hM
  set V := a ^ 2 * q with hVdef
  let f : ℕ → ℝ := fun r => if r < r0 then X * Y ^ r else Z * q ^ r
  set t := 𝒞.image birthRank with ht
  have hM1 : 1 ≤ M := le_max_left _ _
  have hV0 : 0 ≤ V := by nlinarith
  calc _
      ≤ _ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum (show ∀ π ∈ 𝒞, ‖ birthMobius π * low π‖ ≤ ((birthMobius π).natAbs : ℝ) * f (birthRank π) by
        intro π hπ
        have hbc : BirthCollection π := by grind
        rw [norm_mul, norm_birthMobius]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        grind)
    _ = _ := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := 𝒞) (t := t) (g := birthRank)
          (fun π hπ => Finset.mem_image_of_mem _ hπ)]
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        grind
    _ ≤ _ :=
        Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_right ((rank_coefficient_real a) r) ((show ∀ r, 0 ≤ f r by
            intro r
            positivity) r))
    _ = _ :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ _ := add_le_add (by
        calc _
            ≤ _ := Finset.sum_le_card_nsmul _ _ _ (by
                intro r hr
                have hr0 : r < r0 := by grind
                rw [show f r = X * Y ^ r from ite_eq_left hr0]
                calc _ = _ := by
                      ring
                  _ ≤ _ := mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hY)
                        (le_max_right _ _) r) hX
                  _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 hr0.le) hX)
          _ = (t.filter (· < r0)).card * (X * M ^ r0) := nsmul_eq_mul _ _
          _ ≤ r0 * (X * M ^ r0) := mul_le_mul_of_nonneg_right (by exact_mod_cast (by
              calc _ ≤ _ := by
                    apply Finset.card_le_card
                    grind
                _ = r0 := Finset.card_range r0))
              (mul_nonneg hX (pow_nonneg (by linarith) _))
          _ = r0 * X * M ^ r0 := by ring) (by
        rw [Finset.sum_congr rfl (show ∀ r ∈ t.filter (fun r => ¬ r < r0), a ^ (2 * r) * f r = Z * V ^ r by
            intro r hr
            rw [show f r = Z * q ^ r from ite_eq_right (by grind), hVdef, pow_mul, mul_pow]
            ring), ← Finset.mul_sum, mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ hZ
        calc _
            ≤ ∑ r ∈ Finset.Ico r0 (t.sup id + 1), V ^ r := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro r hr
                have hr' := Finset.mem_filter.mp hr
                apply Finset.mem_Ico.mpr
                refine ⟨Nat.le_of_not_lt hr'.2, Nat.lt_succ_of_le ?_⟩
                exact Finset.le_sup (f := id) hr'.1
              · intro r _ _
                exact pow_nonneg hV0 r
          _ ≤ V ^ r0 / (1 - V) := geom_sum_Ico_le_of_lt_one hV0 hV)
