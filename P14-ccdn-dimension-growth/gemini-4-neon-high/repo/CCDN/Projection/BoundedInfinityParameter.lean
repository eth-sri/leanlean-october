/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Projection.CurvePrimitivePair
public import CCDN.Projection.InfinityParameterReduction
import CCDN.Projection.BoundedInfinityAvoidance
import CCDN.Projection.InfinityChartCardinality
import CCDN.Projection.InfinityScaling

/-! Finite normalized charts give a bounded moment parameter avoiding every nonzero infinity direction. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem exists_bounded_infinity_parameter {K L : Type*} [Field K] [Field L]
    [Algebra K L] [CharZero L] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K)) (d : ℕ)
    (hdegree : HasFilteredCurveDegree I d) :
    ∃ k : ℕ, k ≤ n ^ 2 * d ∧
      ∀ z ∈ MvPolynomial.zeroLocus L
        (leadingInfinityIdeal I ⊔ Ideal.span {momentCoordinate K n k}), z = 0 := by
  classical
  choose S hcard hS using fun j : Fin n => exists_finite_infinity_chart (L := L) I d hdegree j
  let T := (j : Fin n) × {z : Fin n → L // z ∈ S j}
  let v (t : T) := t.2.1
  have hv (t : T) : v t ≠ 0 := fun he => zero_ne_one <| by
    have hj := ((hS t.1 t.2.1).mp t.2.2).2
    rwa [show t.2.1 t.1 = 0 from congrFun he t.1] at hj
  have hT : Fintype.card T ≤ n * d := by
    rw [Fintype.card_sigma]
    exact (Finset.sum_le_sum (g := fun _ => d) fun j _ => by simpa only [Fintype.card_coe] using hcard j).trans_eq (by simp)
  obtain ⟨k, hk, hnon⟩ := exists_bounded_moment_nonvanishing v hv
  refine ⟨k, hk.trans (by nlinarith), fun z hz => by_contra fun hzne => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin n, z j ≠ 0 := by by_contra! he; exact hzne (funext he)
  have hzI : z ∈ MvPolynomial.zeroLocus L (leadingInfinityIdeal I) :=
    fun f hf => hz f ((le_sup_left : leadingInfinityIdeal I ≤ _) hf)
  let w : Fin n → L := fun i => (z j)⁻¹ * z i
  have hw : w ∈ S j := (hS j w).mpr ⟨infinity_zeroLocus_scale I z hzI (z j)⁻¹, by simp [w, hj]⟩
  have hwzero : aeval w (momentCoordinate K n k) = 0 := by
    rw [homogeneous_aeval_scale _ (momentCoordinate_homogeneous K n k),
      hz _ ((le_sup_right : Ideal.span {momentCoordinate K n k} ≤ _) (Ideal.subset_span (Set.mem_singleton _))), mul_zero]
  exact hnon ⟨j, w, hw⟩ (by
    simp only [momentCoordinate, map_sum, map_mul, map_pow, map_natCast, aeval_X] at hwzero
    simpa only [v, mul_comm] using hwzero)

end
end CCDN
