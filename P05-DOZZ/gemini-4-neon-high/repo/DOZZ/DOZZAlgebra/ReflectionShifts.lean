/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Statements.Defs.DualMu

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Topology.MetricSpace.Basic

/-! # DOZZ — reflection coefficient shift identities -/

@[expose] public section

open Complex Filter Metric Set Topology

namespace DOZZ.Proofs

private lemma eventually_Gamma_affine_ne_zero {c d : ℂ} (hc : c ≠ 0) :
    ∀ᶠ α : ℂ in codiscrete ℂ, Complex.Gamma (c * α + d) ≠ 0 := by
  let f : ℕ → ℂ := fun n => -(c⁻¹) * (n : ℂ) - d / c
  have hf : IsClosedEmbedding f := by
    apply Metric.isClosedEmbedding_of_pairwise_le_dist (norm_pos_iff.mpr (neg_ne_zero.mpr (inv_ne_zero hc)))
    intro m n hmn
    have h1 : (1 : ℝ) ≤ |(m : ℝ) - n| := by simpa [Nat.dist_eq] using Nat.pairwise_one_le_dist hmn
    have h2 : ‖(m : ℂ) - n‖ = |(m : ℝ) - n| := by
      rw [show (m : ℂ) - n = (((m : ℝ) - n : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
    rw [dist_eq_norm, show f m - f n = -(c⁻¹) * ((m : ℂ) - n) by dsimp [f]; ring, norm_mul, h2]
    nlinarith [norm_nonneg (-(c⁻¹))]
  filter_upwards [compl_mem_codiscrete_iff.mpr ⟨hf.isClosed_range, hf.isEmbedding.isInducing.isDiscrete_range⟩] with α hα
  refine Complex.Gamma_ne_zero fun n hn => hα ⟨n, ?_⟩
  dsimp [f]; field_simp [hc]; linear_combination -hn

private lemma eventually_Gamma_sub_ne_zero {Q c d : ℂ} (hc : c ≠ 0) :
    ∀ᶠ α : ℂ in codiscrete ℂ, Complex.Gamma (c * (Q - α) + d) ≠ 0 := by
  filter_upwards [eventually_Gamma_affine_ne_zero (c := -c) (d := c * Q + d) (neg_ne_zero.mpr hc)] with α hα
  rwa [show c * (Q - α) + d = -c * α + (c * Q + d) by ring]

private lemma gamma_one_add {z : ℂ} (hz : z ≠ 0) : Complex.Gamma (1 + z) = z * Complex.Gamma z := by
  rw [add_comm]; exact Complex.Gamma_add_one z hz

private lemma gamma_one_sub {z : ℂ} (hz : z ≠ 0) : Complex.Gamma (1 - z) = -z * Complex.Gamma (-z) := by
  simpa [sub_eq_add_neg] using gamma_one_add (neg_ne_zero.mpr hz)

private lemma lFun_gammaSq_eq (γ : ℝ) :
    lFun ((γ : ℂ) ^ 2 / 4) = ((Real.Gamma (γ ^ 2 / 4) / Real.Gamma (1 - γ ^ 2 / 4) : ℝ) : ℂ) := by
  rw [lFun, show (γ : ℂ) ^ 2 / 4 = ((γ ^ 2 / 4 : ℝ) : ℂ) by push_cast; ring,
    show 1 - ((γ ^ 2 / 4 : ℝ) : ℂ) = ((1 - γ ^ 2 / 4 : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.ofReal_div]

private lemma dozzBase_pos_of {γ μ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ) :
    0 < dozzBase γ μ := by
  have hq : 0 < γ ^ 2 / 4 := by positivity
  have hq1 : γ ^ 2 / 4 < 1 := by nlinarith
  rw [dozzBase, lFun_gammaSq_eq, Complex.ofReal_re]
  exact mul_pos (mul_pos Real.pi_pos hμ) (div_pos (Real.Gamma_pos_of_pos hq) (Real.Gamma_pos_of_pos (by linarith)))

variable {γ : ℝ}

/-- First reflection shift [KRV, (shift1DOZZ)] (correct as printed). -/
theorem reflectionDOZZ_shift_b (hγ : 0 < γ) (hγ2 : γ < 2) {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ α in codiscrete ℂ,
      reflectionDOZZ γ μ (α - γ / 2) =
        -(μ * Real.pi) * reflectionDOZZ γ μ α /
          (lFun (-(γ ^ 2 / 4)) * lFun (γ * α / 2 - γ ^ 2 / 4) * lFun (2 + γ ^ 2 / 2 - γ * α / 2)) := by
  have hγc : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
  let q : ℂ := (γ : ℂ) ^ 2 / 4
  let b : ℂ := (γ : ℂ) / 2
  let c : ℂ := 2 / (γ : ℂ)
  let B : ℂ := (dozzBase γ μ : ℝ)
  have hqR : 0 < γ ^ 2 / 4 := by positivity
  have hqR1 : γ ^ 2 / 4 < 1 := by nlinarith
  have hqne : q ≠ 0 := div_ne_zero (pow_ne_zero 2 hγc) (by norm_num)
  have hΓq : Complex.Gamma q ≠ 0 := by
    rw [show q = ((γ ^ 2 / 4 : ℝ) : ℂ) by dsimp [q]; push_cast; ring, Complex.Gamma_ofReal]
    exact_mod_cast (Real.Gamma_pos_of_pos hqR).ne'
  have hΓnegq : Complex.Gamma (-q) ≠ 0 := Complex.Gamma_ne_zero fun n hn => by
    have h1 : γ ^ 2 / 4 = (n : ℝ) := by
      have : -(γ ^ 2 / 4 : ℝ) = -(n : ℝ) := by exact_mod_cast (show -((γ ^ 2 / 4 : ℝ) : ℂ) = -(n : ℂ) by
        rwa [show ((γ ^ 2 / 4 : ℝ) : ℂ) = q by dsimp [q]; push_cast; ring])
      linarith
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simp at h1; linarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn'
      linarith
  have hBne : B ≠ 0 := by dsimp [B]; exact_mod_cast (dozzBase_pos_of hγ hγ2 hμ).ne'
  have hbaseEq : B = ((μ * Real.pi : ℝ) : ℂ) * lFun q := by
    dsimp [B, dozzBase, q]; rw [lFun_gammaSq_eq, Complex.ofReal_re]; push_cast; ring
  have hb : b ≠ 0 := div_ne_zero hγc (by norm_num)
  have hc : c ≠ 0 := div_ne_zero (by norm_num) hγc
  filter_upwards
    [eventually_Gamma_sub_ne_zero (Q := (Q γ : ℂ)) (c := b) (d := 0) hb,
     eventually_Gamma_sub_ne_zero (Q := (Q γ : ℂ)) (c := -b) (d := 0) (neg_ne_zero.mpr hb),
     eventually_Gamma_sub_ne_zero (Q := (Q γ : ℂ)) (c := b) (d := q) hb,
     eventually_Gamma_sub_ne_zero (Q := (Q γ : ℂ)) (c := -b) (d := -q) (neg_ne_zero.mpr hb),
     eventually_Gamma_sub_ne_zero (Q := (Q γ : ℂ)) (c := c) (d := 0) hc,
     eventually_Gamma_sub_ne_zero (Q := (Q γ : ℂ)) (c := c) (d := 1) hc,
     eventually_Gamma_sub_ne_zero (Q := (Q γ : ℂ)) (c := -c) (d := -1) (neg_ne_zero.mpr hc)]
    with α hT hNegT hTq hNegTq hP hP1 hNegP1
  set t : ℂ := b * ((Q γ : ℂ) - α)
  set p : ℂ := c * ((Q γ : ℂ) - α)
  have hΓt : Complex.Gamma t ≠ 0 := by simpa [t] using hT
  have hΓnegT : Complex.Gamma (-t) ≠ 0 := by simpa [t] using hNegT
  have hΓtq : Complex.Gamma (t + q) ≠ 0 := by simpa [t] using hTq
  have hΓnegTq : Complex.Gamma (-(t + q)) ≠ 0 := by
    simpa [t, neg_add, sub_eq_add_neg, add_comm] using hNegTq
  have hΓp : Complex.Gamma p ≠ 0 := by simpa [p] using hP
  have hΓp1 : Complex.Gamma (p + 1) ≠ 0 := by simpa [p] using hP1
  have hΓnegP1 : Complex.Gamma (-(p + 1)) ≠ 0 := by
    simpa [p, neg_add, sub_eq_add_neg, add_comm] using hNegP1
  have htne : t ≠ 0 := fun h => by simp [h] at hΓt
  have htqne : t + q ≠ 0 := fun h => by simp [h] at hΓtq
  have hpne : p ≠ 0 := fun h => by simp [h] at hΓp
  have hnegP1ne : -(p + 1) ≠ 0 := fun h => by simp [h] at hΓnegP1
  have htq : t = q * p := by dsimp [t, p, b, c, q]; field_simp [hγc]; ring
  have hQc : (Q γ : ℂ) = 2 / (γ : ℂ) + (γ : ℂ) / 2 := by simp [Q]
  have hExp : 2 * ((Q γ : ℂ) - α) / (γ : ℂ) = p := by dsimp [p, c]; field_simp [hγc]
  have hTarg : (γ : ℂ) * ((Q γ : ℂ) - α) / 2 = t := by dsimp [t, b]; ring
  have hExpS : 2 * ((Q γ : ℂ) - (α - (γ : ℂ) / 2)) / (γ : ℂ) = p + 1 := by
    dsimp [p, c]; field_simp [hγc]; ring
  have hTargS : (γ : ℂ) * ((Q γ : ℂ) - (α - (γ : ℂ) / 2)) / 2 = t + q := by
    dsimp [t, b, q]; ring
  have hL1 : (γ : ℂ) * α / 2 - q = 1 - t := by dsimp [t, b, q]; rw [hQc]; field_simp [hγc]; ring
  have hL2 : 2 + (γ : ℂ) ^ 2 / 2 - (γ : ℂ) * α / 2 = 1 + (t + q) := by
    dsimp [t, b, q]; rw [hQc]; field_simp [hγc]; ring
  have hrecN : Complex.Gamma (-p) = -(p + 1) * Complex.Gamma (-(p + 1)) := by
    rw [show -p = -(p + 1) + 1 by ring]; exact Complex.Gamma_add_one _ hnegP1ne
  simp only [reflectionDOZZ, hExp, hTarg, hExpS, hTargS, show (γ : ℂ) ^ 2 / 4 = q from rfl,
    hL1, hL2, lFun, show 1 - -q = 1 + q by ring, show 1 - (1 - t) = t by ring,
    show 1 - (1 + (t + q)) = -(t + q) by ring,
    gamma_one_add hqne, gamma_one_sub htne, gamma_one_add htqne,
    Complex.Gamma_add_one p hpne, hrecN]
  have hBpow : B ^ (p + 1) = B * B ^ p := by rw [Complex.cpow_add _ _ hBne, Complex.cpow_one]; ring
  rw [show ((dozzBase γ μ : ℝ) : ℂ) = B from rfl, hBpow, hbaseEq, lFun, gamma_one_sub hqne]
  field_simp [hqne, hΓq, hΓnegq, htne, htqne, hpne, hnegP1ne, hΓt, hΓnegT, hΓtq, hΓnegTq, hΓp, hΓp1, hΓnegP1]
  rw [htq]; push_cast; ring

theorem reflectionDOZZ_shift_binv (hγ : 0 < γ) (hγ2 : γ < 2)
    (hγk : ∀ k : ℕ, 4 / γ ^ 2 ≠ (k : ℝ)) {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ α in codiscrete ℂ,
      reflectionDOZZ γ μ α =
        -(((dozzBase γ μ : ℝ) : ℂ) ^ ((4 / γ ^ 2 : ℝ) : ℂ) / lFun ((4 / γ ^ 2 : ℝ) : ℂ)) *
          reflectionDOZZ γ μ (α + 2 / γ) /
          (lFun (-((4 / γ ^ 2 : ℝ) : ℂ)) * lFun (2 * α / γ) * lFun (2 + (4 / γ ^ 2 : ℝ) - 2 * α / γ)) := by
  have hγc : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
  let B : ℂ := (dozzBase γ μ : ℝ)
  let N : ℂ := ((4 / γ ^ 2 : ℝ) : ℂ)
  let b : ℂ := (γ : ℂ) / 2
  let c : ℂ := 2 / (γ : ℂ)
  have hNR : 0 < 4 / γ ^ 2 := by positivity
  have hNne : N ≠ 0 := by dsimp [N]; exact_mod_cast hNR.ne'
  have hNeq : N = 4 / (γ : ℂ) ^ 2 := by dsimp [N]; push_cast; ring
  have hΓN : Complex.Gamma N ≠ 0 := by
    rw [show N = ((4 / γ ^ 2 : ℝ) : ℂ) from rfl, Complex.Gamma_ofReal]
    exact_mod_cast (Real.Gamma_pos_of_pos hNR).ne'
  have hΓnegN : Complex.Gamma (-N) ≠ 0 := Complex.Gamma_ne_zero fun k hk =>
    hγk k (by
      have : -(4 / γ ^ 2 : ℝ) = -(k : ℝ) := by
        exact_mod_cast (show -((4 / γ ^ 2 : ℝ) : ℂ) = -(k : ℂ) from hk)
      linarith)
  have hBne : B ≠ 0 := by dsimp [B]; exact_mod_cast (dozzBase_pos_of hγ hγ2 hμ).ne'
  have hb : b ≠ 0 := div_ne_zero hγc (by norm_num)
  have hc : c ≠ 0 := div_ne_zero (by norm_num) hγc
  filter_upwards
    [eventually_Gamma_sub_ne_zero (Q := (Q γ : ℂ)) (c := b) (d := 0) hb,
     eventually_Gamma_sub_ne_zero (Q := (Q γ : ℂ)) (c := -b) (d := 0) (neg_ne_zero.mpr hb),
     eventually_Gamma_sub_ne_zero (Q := (Q γ : ℂ)) (c := b) (d := -1) hb,
     eventually_Gamma_sub_ne_zero (Q := (Q γ : ℂ)) (c := c) (d := 0) hc,
     eventually_Gamma_sub_ne_zero (Q := (Q γ : ℂ)) (c := -c) (d := 0) (neg_ne_zero.mpr hc),
     eventually_Gamma_sub_ne_zero (Q := (Q γ : ℂ)) (c := c) (d := -N) hc,
     eventually_Gamma_sub_ne_zero (Q := (Q γ : ℂ)) (c := -c) (d := N) (neg_ne_zero.mpr hc)]
    with α hT hNegT hTm1 hP hNegP hPmN hNmp
  set t : ℂ := b * ((Q γ : ℂ) - α)
  set p : ℂ := c * ((Q γ : ℂ) - α)
  have hΓt : Complex.Gamma t ≠ 0 := by simpa [t] using hT
  have hΓnegT : Complex.Gamma (-t) ≠ 0 := by simpa [t] using hNegT
  have hΓtm1 : Complex.Gamma (t - 1) ≠ 0 := by simpa [t, sub_eq_add_neg] using hTm1
  have hΓp : Complex.Gamma p ≠ 0 := by simpa [p] using hP
  have hΓnegP : Complex.Gamma (-p) ≠ 0 := by simpa [p] using hNegP
  have hΓpmN : Complex.Gamma (p - N) ≠ 0 := by simpa [p, sub_eq_add_neg] using hPmN
  have hΓNmp : Complex.Gamma (-(p - N)) ≠ 0 := by
    simpa [p, sub_eq_add_neg, add_comm] using hNmp
  have htne : t ≠ 0 := fun h => by simp [h] at hΓt
  have htm1ne : t - 1 ≠ 0 := fun h => by simp [h] at hΓtm1
  have hpne : p ≠ 0 := fun h => by simp [h] at hΓp
  have hNmpne : N - p ≠ 0 := fun h => by
    rw [show -(p - N) = N - p by ring, h] at hΓNmp; simp at hΓNmp
  have htN : p = t * N := by dsimp [t, p, b, c]; rw [hNeq]; field_simp [hγc]; ring
  have hQc : (Q γ : ℂ) = 2 / (γ : ℂ) + (γ : ℂ) / 2 := by simp [Q]
  have hExp : 2 * ((Q γ : ℂ) - α) / (γ : ℂ) = p := by dsimp [p, c]; field_simp [hγc]
  have hTarg : (γ : ℂ) * ((Q γ : ℂ) - α) / 2 = t := by dsimp [t, b]; ring
  have hExpS : 2 * ((Q γ : ℂ) - (α + 2 / (γ : ℂ))) / (γ : ℂ) = p - N := by
    dsimp [p, c]; rw [hNeq]; field_simp [hγc]; ring
  have hTargS : (γ : ℂ) * ((Q γ : ℂ) - (α + 2 / (γ : ℂ))) / 2 = t - 1 := by
    dsimp [t, b]; field_simp [hγc]; ring
  have hL1 : 2 * α / (γ : ℂ) = 1 + (N - p) := by dsimp [p, c]; rw [hQc, hNeq]; field_simp [hγc]; ring
  have hL2 : 2 + N - 2 * α / (γ : ℂ) = 1 + p := by rw [hL1]; ring
  have hrecT : Complex.Gamma t = (t - 1) * Complex.Gamma (t - 1) := by
    simpa [sub_add_cancel] using Complex.Gamma_add_one (t - 1) htm1ne
  have hBpow : B ^ p = B ^ N * B ^ (p - N) := by
    rw [← Complex.cpow_add _ _ hBne]; congr 1; ring
  rw [hL2]
  simp only [reflectionDOZZ, hExp, hTarg, hExpS, hTargS, show ((4 / γ ^ 2 : ℝ) : ℂ) = N from rfl,
    hL1, lFun, show 1 - -N = 1 + N by ring, show 1 - (1 + (N - p)) = p - N by ring,
    show 1 - (1 + p) = -p by ring, show -(t - 1) = 1 - t by ring, show -(p - N) = N - p by ring,
    gamma_one_add hNne, gamma_one_sub hNne, gamma_one_sub htne, gamma_one_add hNmpne,
    gamma_one_add hpne, hrecT]
  rw [show ((dozzBase γ μ : ℝ) : ℂ) = B from rfl, hBpow]
  have hΓNmp' : Complex.Gamma (N - p) ≠ 0 := by rwa [show -(p - N) = N - p by ring] at hΓNmp
  field_simp [hNne, hΓN, hΓnegN, htne, htm1ne, hpne, hNmpne, hΓnegT, hΓtm1, hΓp, hΓnegP, hΓpmN, hΓNmp']
  rw [htN]; ring

end DOZZ.Proofs
