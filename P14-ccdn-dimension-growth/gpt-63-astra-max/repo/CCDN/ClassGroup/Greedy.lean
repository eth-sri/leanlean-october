/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.ClassGroup.LatticeMinimaFlag
public import CCDN.ForMathlib.ZLattice
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Greedy lattice vectors, their determinant and packing by a grid
adapted to their flag. The grid sizes can be truncated at the radius. -/

@[expose] public section
namespace CCDN
noncomputable section
open Module Submodule MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
  {n : ℕ}

theorem greedy_basis (hd : Module.finrank ℝ E = n) :
    ∃ b : Basis (Fin n) ℝ E, (∀ i, b i ∈ L) ∧
      ∀ i x, x ∈ L → x ∉ span ℝ (b '' Set.Iio i) → ‖b i‖ ≤ ‖x‖ := by
  have aux (k : ℕ) (hk : k ≤ n) : ∃ v : Fin k → E, LinearIndependent ℝ v ∧
      (∀ i, v i ∈ L) ∧ ∀ i x, x ∈ L → x ∉ span ℝ (v '' Set.Iio i) → ‖v i‖ ≤ ‖x‖ := by
    induction k with
    | zero => exact ⟨Fin.elim0, linearIndependent_empty_type, fun i => i.elim0, fun i => i.elim0⟩
    | succ k ih =>
      obtain ⟨v, hv, hm, hs⟩ := ih (by omega)
      have ht : span ℝ (Set.range v) ≠ ⊤ := by
        intro h
        have := finrank_span_eq_card hv
        rw [h, finrank_top, Fintype.card_fin] at this
        omega
      obtain ⟨x, hx, ho, hl⟩ := ZLattice.exists_shortest_vector_notMem L _ ht
      refine ⟨Fin.snoc v x, hv.finSnoc ho, ?_, ?_⟩ <;> intro i <;> cases i using Fin.lastCases
      · simpa using hx
      · simp [hm]
      · simpa only [Fin.snoc_last, Fin.snoc_image_Iio_last] using hl
      · rename_i j
        simpa only [Fin.snoc_castSucc, Fin.snoc_image_Iio_castSucc] using hs j
  obtain ⟨v, hv, h⟩ := aux n le_rfl
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' v hv (by simp [hd]), ?_⟩
  simpa only [coe_basisOfLinearIndependentOfCardEqFinrank'] using h

omit [FiniteDimensional ℝ E] in
private lemma coord_bound (c : OrthonormalBasis (Fin n) ℝ E) (x : E) (i : Fin n) :
    |c.toBasis.repr x i| ≤ ‖x‖ := by
  simpa [OrthonormalBasis.coe_toBasis_repr_apply] using PiLp.norm_apply_le (c.repr x) i

theorem covolume_le_prod [MeasurableSpace E] [BorelSpace E]
    (b : Basis (Fin n) ℝ E) (hb : ∀ i, b i ∈ L) :
    ZLattice.covolume L ≤ ∏ i, ‖b i‖ := by
  let M := span ℤ (Set.range b)
  have h := ZLattice.covolume_div_covolume_eq_relIndex' M L
    (span_le.mpr (Set.range_subset_iff.mpr hb))
  have hp : 0 < M.toAddSubgroup.relIndex L.toAddSubgroup := by
    exact Nat.cast_pos (α := ℝ) |>.mp (h ▸ div_pos (ZLattice.covolume_pos M) (ZLattice.covolume_pos L))
  have hle : 1 ≤ ZLattice.covolume M / ZLattice.covolume L := by
    rw [h]; exact_mod_cast hp
  apply (one_le_div (ZLattice.covolume_pos L volume)).mp hle |>.trans
  obtain ⟨c, hc⟩ := exists_orthonormal_basis_with_same_flag b
  have hu : (c.toBasis.toMatrix b).IsUpperTriangular := by
    intro i j hij
    have hj : b j ∈ span ℝ (c '' Set.Iio i) := by
      rw [hc]; exact subset_span ⟨j, hij, rfl⟩
    exact Finsupp.notMem_support_iff.mp fun hi => lt_irrefl i
      (c.toBasis.repr_support_subset_of_mem_span _ hj hi)
  have he : (Subtype.val ∘ b.restrictScalars ℤ) = ⇑b := funext (b.restrictScalars_apply ℤ)
  rw [ZLattice.covolume_eq_det_mul_measureReal M volume (b.restrictScalars ℤ) c.toBasis,
    he, Basis.det_apply, Matrix.det_of_isUpperTriangular hu, Finset.abs_prod,
    Measure.real, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ _)]
  simp only [OrthonormalBasis.coe_toBasis, c.volume_parallelepiped, ENNReal.toReal_one, mul_one]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => coord_bound c (b i) i

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- Bound the count by partitioning the orthogonal coordinates into
intervals of lengths `a i / n`, where `a` bounds the minima from below. -/
theorem greedy_grid_bound (hn : 0 < n) (b : Basis (Fin n) ℝ E) (a : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (hm : Monotone a)
    (h : ∀ i x, x ∈ L → x ∉ span ℝ (b '' Set.Iio i) → a i ≤ ‖x‖)
    (S : Finset E) {B : ℝ} (hab : ∀ i, a i ≤ B) (hs : ∀ x ∈ S, x ∈ L ∧ ‖x‖ ≤ B) :
    S.card * (∏ i, a i) ≤ ((2 * (n : ℝ) + 1) * B)^n := by
  classical
  obtain ⟨c, hc⟩ := exists_orthonormal_basis_with_same_flag b
  let r i := a i / n
  have hr i : 0 < r i := div_pos (ha i) (by positivity)
  let f x i := ⌊(c.toBasis.repr x i + B) / r i⌋
  let t i := Finset.Icc (0 : ℤ) ⌊2 * B / r i⌋
  have H : S.card ≤ (Fintype.piFinset t).card := by
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      apply Fintype.mem_piFinset.mpr
      intro i
      obtain ⟨hl, hu⟩ := abs_le.mp ((coord_bound c x i).trans (hs x hx).2)
      exact Finset.mem_Icc.mpr ⟨Int.floor_nonneg.mpr
        (div_nonneg (by linarith) (hr i).le), Int.floor_mono
        (div_le_div_of_nonneg_right (by linarith) (hr i).le)⟩
    intro x hx y hy he
    apply sub_eq_zero.mp
    apply lattice_flag_coordinate_box_zero hn L c a ha hm (fun i => hc i |>.symm ▸ h i)
      (L.sub_mem (hs x hx).1 (hs y hy).1)
    intro i
    have hi := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun he i)
    rw [← sub_div, add_sub_add_right_eq_sub, abs_div, abs_of_pos (hr i), div_lt_one (hr i)] at hi
    simpa only [map_sub, Finsupp.sub_apply] using hi
  rw [Fintype.card_piFinset] at H
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr H)
    (Finset.prod_nonneg (fun i _ => (ha i).le))).trans
  rw [Nat.cast_prod, ← Finset.prod_mul_distrib]
  suffices ∀ i, ((t i).card : ℝ) * a i ≤ (2 * (n : ℝ) + 1) * B by
    simpa using Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => mul_nonneg (Nat.cast_nonneg (t i).card) (ha i).le) (fun i _ => this i)
  intro i
  have hB := (ha i).trans_le (hab i)
  have hp : 0 ≤ 2 * B / r i := div_nonneg (by positivity) (hr i).le
  unfold t
  rw [Int.card_Icc, sub_zero, ← Int.natCast_floor_eq_floor hp, ← Int.natCast_succ, Int.toNat_natCast, Nat.cast_succ]
  have := mul_le_mul_of_nonneg_right (Nat.floor_le hp) (ha i).le
  rw [show 2 * B / r i * a i = 2 * B * n by unfold r; field_simp [(ha i).ne']] at this
  linarith [hab i]

end
end CCDN
