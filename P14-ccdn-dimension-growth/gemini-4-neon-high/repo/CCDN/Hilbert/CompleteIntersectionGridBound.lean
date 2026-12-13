/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
import CCDN.Algebra.BinomialSectionBound
import CCDN.Algebra.GridPointInterpolation
import Mathlib.Data.Nat.Choose.Bounds

/-! A coordinate-grid bound for a proper complete intersection. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem proper_intersection_grid_card_le {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] {n d : ℕ}
    (f g : MvPolynomial (Fin (n + 2)) K) (hf : Prime f) (hfg : ¬ f ∣ g)
    (hfd : f.totalDegree ≤ d) (hgd : g.totalDegree ≤ d)
    (S : Finset K) (z : ι → Fin (n + 2) → K) (hz : Function.Injective z)
    (hzS : ∀ i j, z i j ∈ S) (hzf : ∀ i, eval (z i) f = 0) (hzg : ∀ i, eval (z i) g = 0) :
    Fintype.card ι ≤ (n + 2) ^ n * d ^ 2 * S.card ^ n := by
  classical
  let L := S.card
  have hbox : Fintype.card ι ≤ L ^ (n + 2) := by
    simpa only [Fintype.card_coe, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, L] using Fintype.card_le_of_injective
      (fun i : ι => (⟨z i, Fintype.mem_piFinset.mpr (hzS i)⟩ : Fintype.piFinset fun _ : Fin (n + 2) => S))
      fun _ _ h => hz (congrArg Subtype.val h)
  by_cases hL : L = 0
  · rw [show Fintype.card ι = 0 from Nat.eq_zero_of_le_zero (by simpa only [hL, pow_succ, mul_zero] using hbox)]
    exact Nat.zero_le _
  let N := (n + 2) * (L - 1)
  by_cases hN : f.totalDegree + g.totalDegree ≤ N
  · let I : Ideal (MvPolynomial (Fin (n + 2)) K) := Ideal.span {f, g}
    have hzI (i : ι) (q : MvPolynomial (Fin (n + 2)) K) (hq : q ∈ I) : eval (z i) q = 0 := by
      have hker : I ≤ RingHom.ker (eval (z i)) := Ideal.span_le.mpr fun p hp => by
        rcases Set.mem_insert_iff.mp hp with rfl | hp
        · exact hzf i
        · rw [Set.mem_singleton_iff.mp hp]; exact hzg i
      exact hker hq
    have hlower := grid_points_filtered_lower I S z hz hzS hzI (by simp only [Fintype.card_fin]; rfl)
    have hupper := filteredCoordinateSpace_codim_two_bound hf hfg I
      (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)) hN
    have hchoose : (n + N).choose n ≤ ((n + 2) * L) ^ n :=
      (show (n + N).choose n ≤ (N + 1) ^ n by
        simpa only [Nat.add_comm n N] using Nat.choose_add_le_add_one_pow N n).trans
        (Nat.pow_le_pow_left (by
          have : (n + 2) * (L - 1) + (n + 2) = (n + 2) * L := by rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
          dsimp only [N]; omega) n)
    exact ((hlower.trans hupper).trans (Nat.mul_le_mul (Nat.mul_le_mul hfd hgd) hchoose)).trans_eq
      (by simp only [mul_pow, L]; ring)
  · have : 2 * (L - 1) ≤ N := Nat.mul_le_mul_right (L - 1) (by omega)
    have hLd : L ≤ d := by omega
    calc Fintype.card ι ≤ L ^ (n + 2) := hbox
      _ = L ^ 2 * L ^ n := by rw [pow_add]; ring
      _ ≤ d ^ 2 * L ^ n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hLd 2)
      _ ≤ (n + 2) ^ n * (d ^ 2 * L ^ n) := Nat.le_mul_of_pos_left _ (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega)))
      _ = _ := by rw [Nat.mul_assoc]

end
end CCDN
