module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import ThreeSumApsp.Statements.Exponents
public import ImprovedExponents.Pipeline.ExactTriangle
public import ImprovedExponents.Pipeline.PrunedClaim
public import ImprovedExponents.AllEdges.Pairs.TimeBound
public import ImprovedExponents.AllEdges.Host.ClaimAE
public import ImprovedExponents.AllEdges.EtFromAe

@[expose] public section

namespace ImprovedExponents

open ThreeSumApsp ThreeSumApsp.WordRam Light Real

private theorem log_ge_pade {y : ℝ} (hy : 1 ≤ y) : 2 * (y - 1) / (y + 1) ≤ log y := by
  have hd (x : ℝ) (hx : x ∈ Set.Icc 1 y) :
      HasDerivAt (fun t => log t - 2 * (t - 1) / (t + 1)) (1 / x - 4 / (x + 1) ^ 2) x :=
    ((hasDerivAt_log (by linarith [hx.1])).sub
      (((hasDerivAt_id x).sub_const 1 |>.const_mul 2).div ((hasDerivAt_id x).add_const 1)
        (by dsimp; linarith [hx.1]))).congr_deriv (by
          have : x ≠ 0 := by linarith [hx.1]
          have : x + 1 ≠ 0 := by linarith [hx.1]
          simp; field_simp; ring)
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 1 y)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx => by
      have hx1 := (interior_subset hx).1
      rw [(hd x (interior_subset hx)).deriv, sub_nonneg,
        div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith [sq_nonneg (x - 1)]
  have h0 := hm ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
  simp only [log_one, sub_self, mul_zero, zero_div] at h0; linarith

private theorem log_le_pade {y : ℝ} (hy : 1 ≤ y) : log y ≤ (y - y⁻¹) / 2 := by
  have hd (x : ℝ) (hx : x ∈ Set.Icc 1 y) :
      HasDerivAt (fun t => (t - t⁻¹) / 2 - log t) ((x - 1) ^ 2 / (2 * x ^ 2)) x :=
    ((((hasDerivAt_id x).sub (hasDerivAt_inv (by linarith [hx.1]))).div_const 2).sub
      (hasDerivAt_log (by linarith [hx.1]))).congr_deriv (by
        have : x ≠ 0 := by linarith [hx.1]
        simp; field_simp; ring)
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 1 y)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx => by rw [(hd x (interior_subset hx)).deriv]; positivity
  have h0 := hm ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
  simp only [inv_one, sub_self, zero_div, log_one] at h0; linarith

private theorem log_bounds_of_ge {x : ℝ} (hx : 0 < x) {m k : ℕ} (hm : 0 < m)
    (hge : (2 : ℝ) ^ k ≤ x ^ m) :
    (k * log 2 + 2 * (x ^ m / 2 ^ k - 1) / (x ^ m / 2 ^ k + 1)) / m ≤ log x ∧
      log x ≤ (k * log 2 + (x ^ m / 2 ^ k - (x ^ m / 2 ^ k)⁻¹) / 2) / m := by
  have hy : 1 ≤ x ^ m / 2 ^ k := (one_le_div (by positivity)).2 hge
  have hxm : m * log x = k * log 2 + log (x ^ m / 2 ^ k) := by
    rw [log_div (by positivity) (by positivity), log_pow, log_pow]; ring
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  constructor <;> [rw [div_le_iff₀ hmR]; rw [le_div_iff₀ hmR]] <;>
    linarith [log_ge_pade hy, log_le_pade hy]

private theorem log_bounds_of_le {x : ℝ} (hx : 0 < x) {m k : ℕ} (hm : 0 < m)
    (hle : x ^ m ≤ (2 : ℝ) ^ k) :
    (k * log 2 - (2 ^ k / x ^ m - (2 ^ k / x ^ m)⁻¹) / 2) / m ≤ log x ∧
      log x ≤ (k * log 2 - 2 * (2 ^ k / x ^ m - 1) / (2 ^ k / x ^ m + 1)) / m := by
  have hy : 1 ≤ (2 : ℝ) ^ k / x ^ m := (one_le_div (by positivity)).2 hle
  have hxm : m * log x = k * log 2 - log ((2 : ℝ) ^ k / x ^ m) := by
    rw [log_div (by positivity) (by positivity), log_pow, log_pow]; ring
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  constructor <;> [rw [div_le_iff₀ hmR]; rw [le_div_iff₀ hmR]] <;>
    linarith [log_ge_pade hy, log_le_pade hy]

private theorem hexAE_pruned : ExplicitFrom AllEdges.lightModelAE 0.0020901 1 := by
  have h2l := log_two_gt_d9; have h2u := log_two_lt_d9
  have h4 : log 4 = 2 * log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have h9 : log 9 = 2 * log 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow]; norm_num
  have h3 := log_bounds_of_le (x := 3) (m := 5) (k := 8) (by norm_num) (by norm_num) (by norm_num)
  have h22 := log_bounds_of_le (x := 22) (m := 2) (k := 9) (by norm_num) (by norm_num) (by norm_num)
  have h61 := log_bounds_of_le (x := 61) (m := 1) (k := 6) (by norm_num) (by norm_num) (by norm_num)
  have h1457 := log_bounds_of_ge (x := 1457) (m := 2) (k := 21) (by norm_num) (by norm_num) (by norm_num)
  have h22_21 := log_le_pade (y := 22 / 21) (by norm_num)
  have h1457_1449 := log_ge_pade (y := 1457 / 1449) (by norm_num)
  have h24_23 := log_ge_pade (y := 24 / 23) (by norm_num)
  have h69 : log 69 = 3 * log 2 + 2 * log 3 - log (24 / 23) := by
    rw [show (69 : ℝ) = 2 ^ 3 * 3 ^ 2 / (24 / 23) by norm_num, log_div (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num), log_pow, log_pow]; norm_num
  have hbp_eq : basePruned 22 = 1 / 2 * log 22 + 21 / 2 * log (22 / 21) + 21 * log 3 := by
    rw [basePruned, entropy, show (1 : ℝ) - 1 / 22 = 21 / 22 by norm_num,
      log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num),
      log_div (by norm_num) (by norm_num), log_one]; ring
  have hbp : basePruned 22 + (7 / 92 : ℝ) * log 4 < (91 / 5 : ℝ) * log 4 := by
    norm_num at h3 h22 h22_21 ⊢; linarith
  have hbp_pos : 0 < basePruned 22 := by
    have := log_nonneg (show (1 : ℝ) ≤ 22 / 21 by norm_num); norm_num at h3 h22 ⊢; linarith
  have hg2 : g2 22 (8 / 69) = -21 * log (1457 / 1449) - 8 / 69 * (log 1457 - log 69) -
      61 / 69 * (log 61 - log 69) + 16 / 69 * log 3 := by
    have hd : (1457 : ℝ) / 1449 = 1457 / (21 * 69) := by norm_num
    rw [g2, negMulLog, negMulLog, negMulLog, show (22 : ℝ) - 1 + 8 / 69 = 1457 / 69 by norm_num,
      show (22 : ℝ) - 1 = 21 by norm_num, show (1 : ℝ) - 8 / 69 = 61 / 69 by norm_num, h9, hd,
      log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num),
      log_div (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num)]; ring
  have hq_eq : qOf (8 / 69) * log 4 =
      log 69 - 24 / 69 * log 2 - 61 / 69 * log 61 + 16 / 69 * log 3 := by
    rw [qOf, div_mul_cancel₀ _ (by linarith), entropy, show (1 : ℝ) - 8 / 69 = 61 / 69 by norm_num,
      h9, log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num),
      show log 8 = 3 * log 2 by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num]; ring
  have hgx : (7 / 92 : ℝ) < gammaX ((22 : ℕ) / (1 : ℕ) : ℝ) ((8 : ℕ) / (69 : ℕ) : ℝ) := by
    simp only [Nat.cast_ofNat, Nat.cast_one, div_one, gammaX]; rw [lt_div_iff₀ (by linarith)]
    norm_num at h3 h61 h1457 h1457_1449 h24_23 ⊢; linarith
  have hq : qOf ((8 : ℕ) / (69 : ℕ) : ℝ) < 163 / 368 := by
    simp only [Nat.cast_ofNat]; rw [← mul_lt_mul_iff_left₀ (show (0 : ℝ) < log 4 by linarith), hq_eq]
    norm_num at h3 h61 h24_23 ⊢; linarith
  have hthin := thinClaimP_gammaX (a := 22) (b := 1) (p := 8) (q := 69) (r := 91) (s := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num at hbp ⊢; linarith) (γ := 7 / 92) (ε := 5 / 91) (by norm_num) hgx
    (by simp only [Nat.cast_ofNat, Nat.cast_one, div_one, RcP, thinR]; rw [lt_div_iff₀ (by linarith)]; linarith)
    (by norm_num)
  have hq0 : 0 ≤ qOf ((8 : ℕ) / (69 : ℕ) : ℝ) :=
    qOf_nonneg _ (by norm_num) (by norm_num)
  refine explicitFrom_of_thinClaim_mid (σ := 191 / 368) (e := 2747 / 50000) hthin
    (by norm_num) hq0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ AllEdges.lightModelAE rfl AllEdges.midHostRat_ae
  have hm : (7 / 184 : ℝ) ≤ min (2 * ((191 / 368 : ℚ) : ℝ) - 1)
      (min (7 / 92 : ℝ) (((191 / 368 : ℚ) : ℝ) - qOf ((8 : ℕ) / (69 : ℕ) : ℝ)) -
        (2 * ((191 / 368 : ℚ) : ℝ) - 1)) := by
    refine le_min (by norm_num) ?_
    have : (7 / 92 : ℝ) ≤ min (7 / 92 : ℝ)
        (((191 / 368 : ℚ) : ℝ) - qOf ((8 : ℕ) / (69 : ℕ) : ℝ)) :=
      le_min le_rfl (by push_cast; linarith)
    push_cast; linarith
  have := mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ ((2747 / 50000 : ℚ) : ℝ) by norm_num)
  norm_num at this ⊢; linarith

private theorem allSolved_pruned_num : AllSolved 0.0020901 :=
  allSolved_of_explicitFrom (by norm_num) (by norm_num)
    (AllEdges.explicitFrom_et_of_ae (by norm_num) hexAE_pruned)

private theorem minPlusSolved_pruned_num : AllEdges.MinPlusSolved 0.0020901 :=
  AllEdges.minPlusSolved_of_explicitFrom AllEdges.CA_nonneg AllEdges.pairsFromAllEdges
    (by norm_num) hexAE_pruned

theorem threeSum_pruned : EndStatement.ThreeSum.SolvedInTime 1.99896 :=
  SolvedInTime.endStatement (allSolved_pruned_num.threeSum _ (by norm_num)) rfl (by norm_num)

theorem exactTriangle_pruned : EndStatement.ExactTriangle.SolvedInTime 2.99791 :=
  SolvedInTime.endStatement (allSolved_pruned_num.exactTriangle _ (by norm_num)) rfl (by norm_num)

theorem minPlus_allEdges_pruned : EndStatement.MinPlusProduct.SolvedInTime 2.99791 :=
  SolvedInTime.endStatement (minPlusSolved_pruned_num.minPlus _ (by norm_num)) rfl (by norm_num)

theorem apsp_allEdges_pruned : EndStatement.APSP.SolvedInTime 2.99791 :=
  SolvedInTime.endStatement (minPlusSolved_pruned_num.apsp _ (by norm_num)) rfl (by norm_num)

end ImprovedExponents
