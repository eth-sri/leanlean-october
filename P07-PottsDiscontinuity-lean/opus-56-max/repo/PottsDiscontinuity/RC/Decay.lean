module

public import PottsDiscontinuity.RC.TwoPoint

/-! # Exponential decay in the free state -/

@[expose] public section

open Finset Function MeasureTheory Filter Topology
open scoped Classical

namespace PottsDiscontinuity.RC

variable {P : Param} {x y : ℤ × ℤ}

/-- Reflection of the first coordinate. -/
def reflect (a : ℤ) : squareLattice ≃g squareLattice where
  toFun v := (2 * a - v.1, v.2)
  invFun v := (2 * a - v.1, v.2)
  left_inv v := by simp
  right_inv v := by simp
  map_rel_iff' {u v} := by simp [squareLattice, abs_sub_comm]

def swap : squareLattice ≃g squareLattice := ⟨Equiv.prodComm _ _, by simp [squareLattice, add_comm]⟩

theorem pr_sq_le (a b : ℤ) : pr P (0, 0) (a, b) ^ 2 ≤ pr P (0, 0) (2 * a, 0) := by
  have h := pr_iso (P := P) (x := (0, 0)) (y := (a, b)) (reflect a)
  rw [show reflect a (0, 0) = (2 * a, 0) by simp [reflect], show reflect a (a, b) = (a, b) by simp [reflect]; ring, pr_symm] at h
  rw [sq]
  nth_rewrite 2 [← h]
  exact pr_mul_le

theorem pr_axis_sq_le (a : ℤ) : pr P (0, 0) (a, 0) ^ 2 ≤ pr P (0, 0) (a, a) := by
  have h₁ : pr P (0, 0) (0, a) = pr P (0, 0) (a, 0) := pr_iso (x := (0, 0)) (y := (a, 0)) swap
  have h₂ := pr_iso (P := P) (x := (0, 0)) (y := (0, a)) (transl (a, 0))
  rw [show transl (a, 0) (0, 0) = (a, 0) by simp [transl], show transl (a, 0) (0, a) = (a, a) by simp [transl], h₁] at h₂
  rw [sq]
  nth_rewrite 2 [← h₂]
  exact pr_mul_le

theorem pr_pow_le (x y : ℤ × ℤ) : pr P x y ^ 4 ≤ dg P (2 * (y.1 - x.1).natAbs) := by
  have h₁ := pr_iso (P := P) (x := x) (y := y) (transl (-x))
  have h₂ := pr_sq_le (P := P) (y.1 - x.1) (y.2 - x.2)
  have h₃ := pr_axis_sq_le (P := P) (2 * (y.1 - x.1))
  rw [show transl (-x) x = (0, 0) by simp [transl]; rfl, show transl (-x) y = (y.1 - x.1, y.2 - x.2) by simp [transl, Prod.ext_iff, sub_eq_add_neg]] at h₁
  rw [← h₁, show 4 = 2 * 2 from rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h₂ 2).trans (h₃.trans_eq ?_)
  generalize y.1 - x.1 = d
  rcases (by omega : ((2 * d.natAbs : ℕ) : ℤ) = 2 * d ∨ ((2 * d.natAbs : ℕ) : ℤ) = -(2 * d)) with h | h <;> rw [dg, h]
  have h := pr_iso (P := P) (x := (0, 0)) (y := (2 * d, 2 * d)) (transl (-(2 * d), -(2 * d)))
  rw [← h, pr_symm]
  congr 1 <;> simp [transl]

/-- A positive rate gives exponential decay in every direction. -/
theorem exists_decay {ξ : ℝ} (hξ : 0 < ξ) (h : Tendsto (fun n : ℕ => -Real.log (pr P (0, 0) (diagonalSite n)) / n) atTop (𝓝 ξ)) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ x y : ℤ × ℤ, n ≤ (y.1 - x.1).natAbs ∨ n ≤ (y.2 - x.2).natAbs → pr P x y ≤ Real.exp (-c * n) := by
  have h₁ : ∀ᶠ m : ℕ in atTop, dg P m ≤ Real.exp (-ξ * m) := by
    filter_upwards [(h.comp (tendsto_id.const_mul_atTop' two_pos)).eventually (lt_mem_nhds (half_lt_self hξ)), eventually_gt_atTop 0] with m hm hm0
    simp only [comp_apply, id, show diagonalSite (2 * m) = ((m : ℤ), (m : ℤ)) by simp [diagonalSite]] at hm
    have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
    rw [lt_div_iff₀ (by positivity)] at hm
    push_cast at hm
    exact (Real.log_le_iff_le_exp (dg_pos m)).1 (by change Real.log (pr P (0, 0) _) ≤ _; linarith)
  obtain ⟨M, hM⟩ := eventually_atTop.1 h₁
  have key n (hn : M ≤ n) (x y : ℤ × ℤ) (hxy : n ≤ (y.1 - x.1).natAbs) : pr P x y ≤ Real.exp (-(ξ / 2) * n) := by
    refine le_of_pow_le_pow_left₀ four_ne_zero (Real.exp_pos _).le ((pr_pow_le x y).trans ((hM _ ?_).trans ?_))
    · omega
    · rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have : (n : ℝ) ≤ (y.1 - x.1).natAbs := by exact_mod_cast hxy
      rw [Nat.cast_mul]
      push_cast [-Nat.cast_natAbs]
      nlinarith
  refine ⟨ξ / 2, half_pos hξ, (eventually_ge_atTop M).mono fun n hn x y hxy => hxy.elim (key n hn x y) fun h => ?_⟩
  exact (pr_iso swap).symm.trans_le (key n hn (swap x) (swap y) h)

/-- An infinite cluster reaches every distance from each of its sites. -/
theorem exists_far {ω : Bond → Bool} (h : (graph lat ω).Reachable x y) {n : ℕ} (hn : n ≤ (y.1 - x.1).natAbs ∨ n ≤ (y.2 - x.2).natAbs) :
    ∃ z ∈ Icc (x.1 - n) (x.1 + n) ×ˢ Icc (x.2 - n) (x.2 + n), (n ≤ (z.1 - x.1).natAbs ∨ n ≤ (z.2 - x.2).natAbs) ∧ (graph lat ω).Reachable x z := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨x, by simp, hn, .rfl⟩
  | @tail b c hb h ih =>
    by_cases hc : c ∈ Icc (x.1 - n) (x.1 + n) ×ˢ Icc (x.2 - n) (x.2 + n)
    · exact ⟨c, hc, hn, ((SimpleGraph.reachable_iff_reflTransGen _ _).2 hb).trans h.reachable⟩
    · refine ih ?_
      obtain ⟨⟨⟨_, he⟩, -, rfl⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 h
      have h : |b.1 - c.1| + |b.2 - c.2| = 1 := he
      have h₁ := abs_le.1 (show |b.1 - c.1| ≤ 1 by linarith [abs_nonneg (b.2 - c.2)])
      have h₂ := abs_le.1 (show |b.2 - c.2| ≤ 1 by linarith [abs_nonneg (b.1 - c.1)])
      simp only [mem_product, mem_Icc] at hc
      omega

theorem tendsto_sq_mul_exp {c : ℝ} (hc : 0 < c) : Tendsto (fun n : ℕ => (2 * n + 1 : ℝ) ^ 2 * Real.exp (-c * n)) atTop (𝓝 0) := by
  have h k := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul ((c ^ k)⁻¹)
  have := (((h 2).const_mul 4).add ((h 1).const_mul 4)).add (h 0)
  simp only [mul_zero, add_zero] at this
  refine this.congr fun n => ?_
  simp only [comp_apply, neg_mul]
  field_simp
  ring

/-- The free state does not percolate. -/
theorem free_null {c : ℝ} (hc : 0 < c) (h : ∀ᶠ n : ℕ in atTop, ∀ x y : ℤ × ℤ, n ≤ (y.1 - x.1).natAbs ∨ n ≤ (y.2 - x.2).natAbs → pr P x y ≤ Real.exp (-c * n)) :
    (state P lat false).toMeasure {ω | ∃ x, label lat ω x = none} = 0 := by
  simp only [Set.ofPred_exists]
  refine measure_iUnion_null fun x => (measureReal_eq_zero_iff (by finiteness)).1 (le_antisymm (ge_of_tendsto (tendsto_sq_mul_exp hc) (h.mono fun n hn => ?_)) measureReal_nonneg)
  let T := (Icc (x.1 - n) (x.1 + n) ×ˢ Icc (x.2 - n) (x.2 + n)).filter fun z => n ≤ (z.1 - x.1).natAbs ∨ n ≤ (z.2 - x.2).natAbs
  have hT : (T.card : ℝ) ≤ (2 * n + 1) ^ 2 := by
    refine (Nat.cast_le.2 (card_filter_le _ _)).trans_eq ?_
    rw [card_product, Int.card_Icc, Int.card_Icc, show (x.1 + n + 1 - (x.1 - n)).toNat = 2 * n + 1 by omega, show (x.2 + n + 1 - (x.2 - n)).toNat = 2 * n + 1 by omega]
    push_cast
    ring
  refine (measureReal_mono (s₂ := ⋃ z ∈ T, {ω | (graph lat ω).Reachable x z}) (fun ω hω => ?_) (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans
    ((sum_le_card_nsmul _ _ _ fun z hz => hn x z (mem_filter.1 hz).2).trans ((nsmul_eq_mul ..).trans_le (mul_le_mul_of_nonneg_right hT (Real.exp_pos _).le))))
  obtain ⟨y, hy, hy'⟩ := (label_eq_none.1 hω).exists_notMem_finset (Icc (x.1 - n) (x.1 + n) ×ˢ Icc (x.2 - n) (x.2 + n))
  obtain ⟨z, hz, hz', h⟩ := exists_far (n := n) hy (by simp only [mem_product, mem_Icc] at hy'; omega)
  exact Set.mem_biUnion (mem_coe.2 (mem_filter.2 ⟨hz, hz'⟩)) h

end PottsDiscontinuity.RC
