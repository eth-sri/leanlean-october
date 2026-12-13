module
public import RationalDyadicDifference
public import GuthMaynard.Improvement.ReflectionKernelBridge
public import GuthMaynard.Improvement.ReflectionNear

@[expose] public section

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
namespace Montgomery.RationalMoment

/-- The density-library phase uses exactly the same real logarithm. -/
theorem density_phase_eq (x v : ℝ) :
    MathCollab.Density.dirichletPhase x v = phase x v := by
  unfold MathCollab.Density.dirichletPhase phase
  congr 1
  push_cast
  ring

/-- Every pair occurs in at most three of the actual local reflection sets.
This permits the global short-range theorem to be used without imposing a
cardinality threshold on each local subset. -/
theorem reflection_local_pair_le_three {H : ℝ} (hH : 0 < H)
    (M : ℕ) (W : Finset ℝ) :
    (∑' j : ℤ, MathCollab.Density.completePairEnergy M
      (MathCollab.Density.localSet W H j)) ≤
      3*MathCollab.Density.completePairEnergy M W := by
  classical
  open MathCollab.Density in
  rw [tsum_completePairEnergy_localSet hH]
  have he (j : ℤ) : completePairEnergy M (localSet W H j) =
      ∑ t ∈ W, ∑ u ∈ W, if t ∈ localSet W H j ∧ u ∈ localSet W H j then
        ‖dyadicPolynomial M (t-u)‖^2 else 0 :=
    (sum_pairs_indicator (filter_subset _ _) _).symm
  simp_rw [he]
  simp_rw [sum_comm (s := localIndices W H) (t := W)]
  unfold completePairEnergy
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  rw [mul_sum]
  apply sum_le_sum
  intro u _
  calc
    _ ≤ ∑ j ∈ localIndices W H, if t ∈ localSet W H j then
        ‖dyadicPolynomial M (t-u)‖^2 else 0 := by
      apply sum_le_sum
      intro j _
      by_cases htj : t ∈ localSet W H j
      · simp only [htj,true_and,ite_true]
        split_ifs <;> first | exact le_rfl | exact sq_nonneg _
      · simp only [htj,false_and,ite_false,le_refl]
    _ = 3*‖dyadicPolynomial M (t-u)‖^2 := by
      rw [← sum_filter,localIndices_filter_point hH ht]
      simp

lemma dyadic_Ico_bounds {M : ℕ} (hM : 0 < M) :
    ∀ n ∈ Ico M (2*M), 0 < n ∧ (M:ℝ)-1/2 < n ∧ (n:ℝ) ≤ 2*((M:ℝ)-1/2) := by
  intro n hn
  obtain ⟨hn1,hn2⟩ := mem_Ico.mp hn
  have hlo : (M:ℝ) ≤ n := by exact_mod_cast hn1
  have hr : (n:ℝ)+1 ≤ 2*(M:ℝ) := by exact_mod_cast (show n+1 ≤ 2*M from hn2)
  exact ⟨lt_of_lt_of_le hM hn1, by linarith, by linarith⟩

lemma completePairEnergy_eq_sum_phase {M : ℕ} (hM : 0 < M) (W : Finset ℝ) :
    MathCollab.Density.completePairEnergy M W =
      ∑ t ∈ W, ∑ u ∈ W, ‖∑ n ∈ Ico M (2*M), (1 : ℂ) * phase n (t - u)‖^2 := by
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hnorm (v : ℝ) : ‖MathCollab.Density.dyadicPolynomial M v‖ =
      ‖∑ n ∈ Ico M (2*M), (1 : ℂ) * phase n v‖ := by
    have he : MathCollab.Density.dyadicPolynomial M v =
        (∑ n ∈ Ico M (2*M), (1 : ℂ) * phase n v) * star (phase M v) := by
      unfold MathCollab.Density.dyadicPolynomial
      rw [sum_mul]
      refine sum_congr rfl fun n hn => ?_
      rw [one_mul, density_phase_eq, phase_frequency_ratio
        (by exact_mod_cast (dyadic_Ico_bounds hM n hn).1) (by linarith)]
    rw [he, norm_mul, norm_star, show ‖phase M v‖ = 1 by rw [← exponentialPhase_log, exponentialPhase_norm], mul_one]
  unfold MathCollab.Density.completePairEnergy
  simp_rw [hnorm]

lemma reflectionBlock_scale_le_two {L H : ℝ} {M : ℕ} (hL : 0 < L) (hH : 0 < H)
    (hM : M ∈ MathCollab.Density.reflectionBlocks L H) :
    0 < M ∧ (M : ℝ) ≤ 2 * (H / L) := by
  obtain ⟨hM0,_,hMhi⟩ := MathCollab.Density.reflectionBlock_scale_bounds hL hH hM
  refine ⟨hM0, hMhi.trans ?_⟩
  rw [← mul_div_assoc]
  exact (div_le_div_iff₀ (by positivity : 0 < Real.pi*L) hL).mpr
    (by nlinarith [Real.pi_gt_three, mul_pos hH hL])

lemma localReflectionEnergy_le_of_pair {L H B : ℝ} (hL : 0 < L) (hH : 0 < H) (hB : 0 ≤ B)
    (W : Finset ℝ)
    (hb : ∀ M ∈ MathCollab.Density.reflectionBlocks L H,
      MathCollab.Density.completePairEnergy M W ≤ B) :
    MathCollab.Density.localReflectionEnergy L H W ≤ 30 * B := by
  open MathCollab.Density in
  calc
    localReflectionEnergy L H W ≤ ∑ _M ∈ reflectionBlocks L H, (3 * B) :=
      sum_le_sum fun M hM => (reflection_local_pair_le_three hH M W).trans
        (mul_le_mul_of_nonneg_left (hb M hM) (by norm_num))
    _ = ((reflectionBlocks L H).card : ℝ) * (3 * B) := by simp
    _ ≤ 10 * (3 * B) := mul_le_mul_of_nonneg_right (by exact_mod_cast reflectionBlocks_card_le hL hH) (by positivity)
    _ = 30 * B := by ring

end Montgomery.RationalMoment
