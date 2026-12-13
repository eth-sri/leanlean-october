/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Hypergeom.ODE.ParameterSeriesDerivativeTerms
public import DOZZ.Hypergeom.ODE.ParameterSeriesBounds
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

open scoped RightActions
open Nat Polynomial

namespace DOZZ.Proofs

def gaussParameterPoleFreeDomain : Set (ℂ × ℂ × ℂ) :=
  {p | ∀ n : ℕ, p.2.2 ≠ -(n : ℂ)}

theorem gaussParameterPoleFreeDomain_isOpen : IsOpen gaussParameterPoleFreeDomain := by
  have hcl : IsClosed (Set.range (fun n : ℕ => -(n : ℂ))) :=
    (Isometry.of_dist_eq fun m n => by
      calc dist (-(m : ℂ)) (-(n : ℂ)) = dist (m : ℂ) (n : ℂ) := by simp
        _ = dist (m : ℤ) (n : ℤ) := Complex.isometry_intCast.dist_eq m n
        _ = dist m n := by norm_cast).isClosedEmbedding.isClosed_range
  rw [show gaussParameterPoleFreeDomain = (fun p : ℂ × ℂ × ℂ => p.2.2) ⁻¹' (Set.range (fun n : ℕ => -(n : ℂ)))ᶜ from
    Set.ext fun p => by simp [gaussParameterPoleFreeDomain, eq_comm]]
  exact hcl.isOpen_compl.preimage (continuous_snd.comp continuous_snd)

theorem ordinaryHypergeometric_differentiableAt_params
    (p : ℂ × ℂ × ℂ) (z : ℂ)
    (hc : ∀ k : ℕ, p.2.2 ≠ -(k : ℂ)) (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ =>
      ordinaryHypergeometric q.1 q.2.1 q.2.2 z) p := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp gaussParameterPoleFreeDomain_isOpen p hc
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  let K : Set (ℂ × ℂ × ℂ) := Metric.closedBall p r
  have hK : IsCompact K := isCompact_closedBall p r
  have hKpole : ∀ q ∈ K, ∀ k : ℕ, q.2.2 ≠ -(k : ℂ) := fun q hq => hball (Metric.closedBall_subset_ball (half_lt_self hε) hq)
  obtain ⟨B, hB⟩ := bddAbove_def.mp (hK.bddAbove_image (show Continuous fun q : ℂ × ℂ × ℂ => max ‖q.1‖ (max ‖q.2.1‖ ‖q.2.2‖) by fun_prop).continuousOn)
  let R : ℝ := max B 0
  have hR : 0 ≤ R := le_max_right _ _
  have hparams : ∀ q ∈ K, ‖q.1‖ ≤ R ∧ ‖q.2.1‖ ≤ R ∧ ‖q.2.2‖ ≤ R := fun q hq => by
    have hfq : max ‖q.1‖ (max ‖q.2.1‖ ‖q.2.2‖) ≤ R := (hB _ ⟨q, hq, rfl⟩).trans (le_max_left _ _)
    exact ⟨(le_max_left _ _).trans hfq, ((le_max_left _ _).trans (le_max_right _ _)).trans hfq,
      ((le_max_right _ _).trans (le_max_right _ _)).trans hfq⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_uniform_gaussParameterSeries_ratio_bound z hz R hR
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (3 * R)
  let N : ℕ := max N₀ N₁
  let ρ : ℝ := (1 + ‖z‖) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hN : ∀ n : ℕ, N ≤ n → R < (n : ℝ) ∧ 3 * R ≤ (n : ℝ) ∧ ‖z‖ * ((n : ℝ) + R) ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) - R)) ≤ ρ := fun n hn => by
    rcases hN₀ n ((le_max_left _ _).trans hn) with ⟨hRn, hRatio⟩
    exact ⟨hRn, (hN₁.trans_le (by exact_mod_cast (le_max_right _ _).trans hn)).le, hRatio⟩
  obtain ⟨C, hC, hbase⟩ := exists_finite_prefix_uniform_gaussParameterSeriesTerm_bound hK hKpole z N
  have htermDerivBdd (n : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ q ∈ K, ‖fderiv ℂ (fun x => gaussParameterSeriesTerm x z n) q‖ ≤ D := by
    have hpoly : ContDiff ℂ 1 (fun x : ℂ => (ascPochhammer ℂ n).eval x) := by
      simpa using (ascPochhammer ℂ n).contDiff_aeval (𝕜 := ℂ) (R := ℂ) (n := (1 : WithTop ℕ∞))
    have hsm : ContDiffOn ℂ 1 (fun x : ℂ × ℂ × ℂ => gaussParameterSeriesTerm x z n) gaussParameterPoleFreeDomain :=
      (((contDiffOn_const.mul (hpoly.comp contDiff_fst).contDiffOn).mul
        (hpoly.comp (contDiff_fst.comp contDiff_snd)).contDiffOn).mul
        ((hpoly.comp (contDiff_snd.comp contDiff_snd)).contDiffOn.inv fun x hx =>
          ordinaryHypergeometric_pochhammer_denominator_ne_zero n hx)).mul contDiffOn_const
    obtain ⟨M, hM⟩ := bddAbove_def.mp (hK.bddAbove_image
      ((hsm.continuousOn_fderiv_of_isOpen gaussParameterPoleFreeDomain_isOpen (by norm_num)).norm.mono fun q hq => hKpole q hq))
    exact ⟨max M 0, le_max_right _ _, fun q hq => (hM _ ⟨q, hq, rfl⟩).trans (le_max_left _ _)⟩
  choose Db hDb0 hDb using htermDerivBdd
  let D : ℝ := ∑ n ∈ Finset.range (N + 1), Db n
  have hderivBase : ∀ n ≤ N, ∀ q ∈ K, ‖fderiv ℂ (fun x => gaussParameterSeriesTerm x z n) q‖ ≤ D := fun n hn q hq =>
    (hDb n q hq).trans (Finset.single_le_sum (fun k _ => hDb0 k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  let A : ℝ := (8 * ‖z‖ * C) / ρ
  have hAρ : A * ρ = 8 * ‖z‖ * C := by dsimp [A]; field_simp [hρ0.ne']
  let u : ℕ → ℝ := fun n => D * ρ ^ (n - N) + A * ((n - N : ℕ) : ℝ) * ρ ^ (n - N)
  have hterm : ∀ n : ℕ, ∀ q ∈ K, ‖gaussParameterSeriesTerm q z n‖ ≤ C * ρ ^ (n - N) := fun n => by
    induction n with
    | zero => intro q hq; simpa [Nat.sub_eq_zero_of_le (Nat.zero_le N)] using hbase 0 (Nat.zero_le N) q hq
    | succ n ih =>
      intro q hq
      by_cases hn : N ≤ n
      · rcases hN n hn with ⟨hRn, _, hRat⟩
        rcases hparams q hq with ⟨hA, hB, hC'⟩
        have hstep := gaussParameterSeriesTerm_norm_succ_le q z n R ρ hR hRn hA hB hC' hRat (hKpole q hq)
        calc ‖gaussParameterSeriesTerm q z (n + 1)‖ ≤ ρ * (C * ρ ^ (n - N)) :=
              hstep.trans (mul_le_mul_of_nonneg_left (ih q hq) hρ0.le)
          _ = C * ρ ^ ((n + 1) - N) := by rw [show n + 1 - N = (n - N) + 1 by omega, pow_succ]; ring
      · simpa [Nat.sub_eq_zero_of_le (by omega : n + 1 ≤ N)] using hbase (n + 1) (by omega) q hq
  have htailDeriv : ∀ k : ℕ, ∀ q ∈ K, ‖fderiv ℂ (fun x => gaussParameterSeriesTerm x z (N + k)) q‖ ≤ D * ρ ^ k + A * (k : ℝ) * ρ ^ k := fun k => by
    induction k with
    | zero => intro q hq; simpa using hderivBase N le_rfl q hq
    | succ k ih =>
      intro q hq
      rcases hN (N + k) (Nat.le_add_right N k) with ⟨hRn, h3R, hRat⟩
      rcases hparams q hq with ⟨hA, hB, hC'⟩
      have hratio : ‖gaussParameterSeriesRatio q z (N + k)‖ ≤ ρ := by
        have hAn : ‖((N + k : ℕ) : ℂ) + q.1‖ ≤ ((N + k : ℕ) : ℝ) + R :=
          (norm_add_le _ _).trans (by rw [Complex.norm_natCast]; linarith)
        have hBn : ‖((N + k : ℕ) : ℂ) + q.2.1‖ ≤ ((N + k : ℕ) : ℝ) + R :=
          (norm_add_le _ _).trans (by rw [Complex.norm_natCast]; linarith)
        have hCn : ((N + k : ℕ) : ℝ) - R ≤ ‖((N + k : ℕ) : ℂ) + q.2.2‖ := by
          have ht := norm_sub_norm_le ((N + k : ℕ) : ℂ) (((N + k : ℕ) : ℂ) + q.2.2)
          rw [show ((N + k : ℕ) : ℂ) - (((N + k : ℕ) : ℂ) + q.2.2) = -q.2.2 by abel, norm_neg, Complex.norm_natCast] at ht; linarith
        rw [gaussParameterSeriesRatio, norm_div, norm_mul, norm_mul, norm_mul,
          show ‖(((N + k : ℕ) : ℂ) + 1)‖ = ((N + k : ℕ) : ℝ) + 1 by norm_cast]
        refine (div_le_div₀ (by positivity)
          ((mul_le_mul_of_nonneg_right (mul_le_mul hAn hBn (norm_nonneg _) (by linarith)) (norm_nonneg _)).trans_eq (by ring))
          (mul_pos (by positivity) (by linarith)) (mul_le_mul_of_nonneg_left hCn (by positivity))).trans hRat
      have hstep : ‖fderiv ℂ (fun x => gaussParameterSeriesTerm x z ((N + k) + 1)) q‖ ≤
          ρ * ‖fderiv ℂ (fun x => gaussParameterSeriesTerm x z (N + k)) q‖ + (8 * ‖z‖) * ‖gaussParameterSeriesTerm q z (N + k)‖ := by
        rw [gaussParameterSeriesTerm_fderiv_succ q z (N + k) (hKpole q hq)]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, mul_comm ‖gaussParameterSeriesTerm q z (N + k)‖]
        exact add_le_add (mul_le_mul_of_nonneg_right hratio (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (gaussParameterSeriesRatioDeriv_norm_le q z (N + k) R hR hRn h3R hA hB hC') (norm_nonneg _))
      calc ‖fderiv ℂ (fun x => gaussParameterSeriesTerm x z (N + (k + 1))) q‖
          ≤ ρ * (D * ρ ^ k + A * (k : ℝ) * ρ ^ k) + (8 * ‖z‖) * (C * ρ ^ k) :=
            hstep.trans (add_le_add (mul_le_mul_of_nonneg_left (ih q hq) hρ0.le)
              (mul_le_mul_of_nonneg_left (by simpa [Nat.add_sub_cancel_right] using hterm (N + k) q hq) (by positivity)))
        _ = D * ρ ^ (k + 1) + A * ((k + 1 : ℕ) : ℝ) * ρ ^ (k + 1) := by
            rw [pow_succ]; push_cast; linear_combination -(ρ ^ k) * hAρ
  have hu : Summable u := (summable_nat_add_iff N).1 <| by
    have hpoly : Summable (fun k : ℕ => (k : ℝ) * ρ ^ k) := by
      simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 (r := ρ)
        (by simpa [Real.norm_eq_abs, abs_of_nonneg hρ0.le] using hρ1)
    convert ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left D).add (hpoly.mul_left A) using 1
    funext k; simp [u, mul_assoc]
  have hsum0 : Summable (fun n : ℕ => gaussParameterSeriesTerm p z n) := by
    let S := ordinaryHypergeometricSeries ℂ p.1 p.2.1 p.2.2
    have hrad : (1 : ENNReal) ≤ S.radius := by
      by_cases ha : ∃ k : ℕ, p.1 = -(k : ℂ)
      · rcases ha with ⟨k, hk⟩; dsimp [S]; rw [hk, ordinaryHypergeometric_radius_top_of_neg_nat₁]; exact le_top
      · by_cases hb : ∃ k : ℕ, p.2.1 = -(k : ℂ)
        · rcases hb with ⟨k, hk⟩; dsimp [S]; rw [hk, ordinaryHypergeometric_radius_top_of_neg_nat₂]; exact le_top
        · dsimp [S]
          rw [ordinaryHypergeometricSeries_radius_eq_one ℂ p.1 p.2.1 p.2.2 fun k =>
            ⟨fun h => ha ⟨k, by linear_combination h⟩, fun h => hb ⟨k, by linear_combination h⟩,
             fun h => hc k (by linear_combination h)⟩]
    exact (S.summable (mem_eball_zero_iff.2 ((ENNReal.coe_lt_coe.mpr hz).trans_le hrad))).congr fun n => by
      change ordinaryHypergeometricSeries ℂ p.1 p.2.1 p.2.2 n (fun _ => z) = _
      rw [ordinaryHypergeometricSeries_apply_eq]; simp [gaussParameterSeriesTerm, smul_eq_mul, mul_assoc]
  have hderiv := hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball Metric.isPreconnected_ball
    (fun n q hq => (gaussParameterSeriesTerm_differentiableAt q z n (hKpole q (Metric.ball_subset_closedBall hq))).hasFDerivAt)
    (fun n q hq => by
      have hqK : q ∈ K := Metric.ball_subset_closedBall hq
      by_cases hn : N ≤ n
      · rw [show n = N + (n - N) by omega]; simpa [u] using htailDeriv (n - N) q hqK
      · simpa [u, Nat.sub_eq_zero_of_le (by omega : n ≤ N)] using hderivBase n (by omega) q hqK)
    (Metric.mem_ball_self hr) hsum0 (Metric.mem_ball_self hr)
  rw [show (fun q : ℂ × ℂ × ℂ => ordinaryHypergeometric q.1 q.2.1 q.2.2 z) = fun q => ∑' n : ℕ, gaussParameterSeriesTerm q z n from
    funext fun q => gaussParameterSeriesTerm_sum q.1 q.2.1 q.2.2 z]
  exact hderiv.differentiableAt

end DOZZ.Proofs
