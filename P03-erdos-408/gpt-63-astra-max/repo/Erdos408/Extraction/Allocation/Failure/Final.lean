module

public import Erdos408.Extraction.Allocation.CoreMoment
public import Erdos408.Extraction.Allocation.Failure.Scale

/-!
# The free-factor sum in Euler products

With `κ_j = ∏_{p ∈ P} (1 - 1/(j p))`, the damped density is `D_j = Π / κ_j`, so
the weight bound `W = 1/(D_j γ L)` is `κ_j / (Π γ L)`, and each core factor
contributes `∑_a b(a)/a ≤ κ_j H` with `H = (Π γ L)⁻¹ ∑_{a ≤ X rough} 1/a`. The
free-factor sum of a family `F` is then at most

`X (2/(γ L)) κ_j^j ∏_{p ∈ P} (1 - 1/p)⁻¹ ((1 - θ c₁/75)^{|F|} + δ) H^{j-1} + rounding`,

and `κ_j^j ∏_{p ∈ P} (1 - 1/p)⁻¹ ≤ exp(2 ∑_{p ∈ P} 1/p²)`: the normalization of
the proxy cancels the Euler product of the candidate part exactly, up to the
squares.
-/

@[expose] public noncomputable section

namespace Erdos408

section
open Finset Real

section
variable (x : ℝ)

/-- The candidate factor `κ_j = ∏_{p ∈ P} (1 - 1/(j p))` of the damped density. -/
def candKappa (j : ℕ) : ℝ :=
  ∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)

/-- `κ_j > 0` for `j ≥ 1`. -/
lemma candKappa_pos {j : ℕ} (hj : 1 ≤ j) : 0 < candKappa x j := by
  have hj1 : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ <| by exact_mod_cast hj
  refine prod_pos fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast prime_of_mem_candidatePrimes hp |>.two_le
  have : (j : ℝ)⁻¹ / p < 1 := by rw [div_lt_one <| by linarith]; linarith
  linarith

/-- `D_j = Π / κ_j`. -/
lemma dampedDensity_eq (j : ℕ) :
    dampedDensity x j = (∏ p ∈ primesIcc 2 <| proxyCutoff x, (1 - (1 : ℝ) / p)) / candKappa x j := by
  rw [dampedDensity, candKappa, div_eq_mul_inv, prod_inv_distrib]

/-- `κ_j^j ∏_{p ∈ P} (1 - 1/p)⁻¹ ≤ exp(2 ∑_{p ∈ P} 1/p²)`. -/
lemma candKappa_pow_mul_le {j : ℕ} (hj : 1 ≤ j) :
    candKappa x j ^ j * ∏ p ∈ candidatePrimes x, (1 - (1 : ℝ) / p)⁻¹ ≤
      Real.exp (2 * ∑ p ∈ candidatePrimes x, (1 : ℝ) / p ^ 2) := by
  rw [candKappa, ← prod_pow, ← prod_mul_distrib, mul_sum, exp_sum]
  refine prod_le_prod₀ (fun p hp => ?_) fun p hp => ?_
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast prime_of_mem_candidatePrimes hp |>.two_le
    have hj1 : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ <| by exact_mod_cast hj
    have h1 : (j : ℝ)⁻¹ / p < 1 := by rw [div_lt_one <| by linarith]; linarith
    have h2 : (1 : ℝ) / p < 1 := by rw [div_lt_one <| by linarith]; linarith
    positivity
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast prime_of_mem_candidatePrimes hp |>.two_le
    -- `(1 - 1/(j p))^j ≤ exp(-1/p)`
    have h1 : (1 - (j : ℝ)⁻¹ / p) ^ j ≤ Real.exp (-(1 / p)) := by
      have h0 : 0 ≤ 1 - (j : ℝ)⁻¹ / p := by
        have : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ <| by exact_mod_cast hj
        have : (j : ℝ)⁻¹ / p ≤ 1 / 2 := by
          rw [div_le_iff₀ <| by linarith]
          nlinarith
        linarith
      calc _ ≤ Real.exp (-((j : ℝ)⁻¹ / p)) ^ j := by
            gcongr
            linarith [add_one_le_exp (-((j : ℝ)⁻¹ / p))]
        _ = _ := by
            rw [← exp_nat_mul]
            congr 1
            field_simp
    -- `(1 - 1/p)⁻¹ = 1 + 1/(p - 1) ≤ exp(1/p + 2/p²)`
    have h2 : (1 - (1 : ℝ) / p)⁻¹ ≤ Real.exp (1 / p + 2 * (1 / p ^ 2)) := by
      have hp1 : (0 : ℝ) < p - 1 := by linarith
      rw [show (1 - (1 : ℝ) / p)⁻¹ = 1 + 1 / (p - 1) by
        field_simp
        ring]
      refine (add_comm (1 : ℝ) _ ▸ add_one_le_exp (1 / (p - 1))).trans <| exp_le_exp.2 ?_
      rw [div_le_iff₀ hp1]
      field_simp
      nlinarith
    calc _
        ≤ Real.exp (-(1 / p)) * Real.exp (1 / p + 2 * (1 / p ^ 2)) := by
          refine mul_le_mul h1 h2 (inv_nonneg.2 ?_) (exp_pos _).le
          have := one_div_le_one_div_of_le (by norm_num) hp2
          linarith
      _ = _ := by rw [← exp_add]; ring_nf

end

/-- Each core factor contributes `∑_a b(a)/a ≤ κ_j H`. -/
lemma sum_coreFactor_div_le {x γ : ℝ} (hx : 0 < x) (hγL : 0 < γ * Real.log x) {j : ℕ}
    (hj : 1 ≤ j) (X : ℕ) :
    ∑ a ∈ Icc 1 X, coreFactor x γ j a / a ≤ candKappa x j *
      (1 / ((∏ p ∈ primesIcc 2 <| proxyCutoff x, (1 - (1 : ℝ) / p)) * (γ * Real.log x)) *
        ∑ a ∈ Icc 1 X |>.filter <| IsYRough <| proxyCutoff x, (1 : ℝ) / a) := by
  have hD := dampedDensity_pos x hj
  have hκ := candKappa_pos x hj
  have hPi0 : 0 < ∏ p ∈ primesIcc 2 <| proxyCutoff x, (1 - (1 : ℝ) / p) := prod_pos fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast mem_primesIcc.1 hp |>.1.two_le
    have : (1 : ℝ) / p < 1 := by rw [div_lt_one <| by linarith]; linarith
    linarith
  have hW : 1 / (dampedDensity x j * (γ * Real.log x)) = candKappa x j *
      (1 / ((∏ p ∈ primesIcc 2 <| proxyCutoff x, (1 - (1 : ℝ) / p)) * (γ * Real.log x))) := by
    rw [dampedDensity_eq]
    field_simp
  rw [← mul_assoc, ← hW, mul_sum, sum_filter]
  refine sum_le_sum fun a ha => ?_
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast mem_Icc.1 ha |>.1
  unfold coreFactor
  split_ifs with h1 h2
  · have hlog : γ * Real.log x < Real.log a := by
      rw [← Real.log_rpow hx]
      exact Real.log_lt_log (rpow_pos_of_pos hx γ) h1.1
    rw [mul_one_div]
    gcongr
  · exact absurd h1.2 h2
  · rw [zero_div, mul_one_div]
    positivity
  simp

/-- Real arithmetic for combining the factors of the main term. -/
lemma main_combine {Xr WP Sd Sb κ E Q δ H γL : ℝ} (m : ℕ) (hXr : 0 ≤ Xr) (hWP0 : 0 ≤ WP)
    (hWP : WP ≤ 2 * κ / γL) (hSd0 : 0 ≤ Sd) (hSd : Sd ≤ E * (Q + δ)) (hSb0 : 0 ≤ Sb)
    (hSb : Sb ≤ κ * H) (hκ : 0 ≤ κ) (hγL : 0 < γL) :
    Xr * WP * Sd * Sb ^ m ≤ Xr * (2 / γL) * (κ ^ (m + 1) * E) * (Q + δ) * H ^ m := by
  have h2 : Xr * WP * Sd * Sb ^ m ≤ Xr * (2 * κ / γL) * (E * (Q + δ)) * (κ * H) ^ m := by
    have hpow0 : 0 ≤ Sb ^ m := pow_nonneg hSb0 m
    have hWP' : 0 ≤ 2 * κ / γL := hWP0.trans hWP
    have hEQ : 0 ≤ E * (Q + δ) := hSd0.trans hSd
    exact le_trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hWP hXr) hSd0) hpow0)
      <| le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSd <| by positivity) hpow0) <| mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hSb0 hSb m) <| by positivity
  refine h2.trans <| le_of_eq ?_
  ring

/-- The free-factor sum of one family at one scale, in Euler products. -/
theorem freeFactorSum_le_at {x γ c₁ : ℝ} {j' X : ℕ} (R : ℕ) {F : Finset <| Finset ℕ}
    (hx : 0 < x) (hlogx : 1 ≤ Real.log x) (hγL : 0 < γ * Real.log x) (hc₁ : 0 ≤ c₁)
    (hc₁' : c₁ ≤ 1 / 4) (hg : ∀ g ∈ candidateGroups x, SideGroup g)
    (hFC : F ⊆ candidateGroups x) (hFS : ∀ g ∈ F, g ⊆ primesIcc 2 (proxyCutoff x))
    (hPX : ∀ p ∈ candidatePrimes x, p ≤ X) (hγ : 1 ≤ x ^ γ)
    (hb1 : ∀ e, coreFactor x γ (j' + 1) e ≤ 1) {K : ℝ} (hK1 : 1 ≤ K)
    (hwf : WeightFacts x γ (j' + 1) X (1 / (dampedDensity x (j' + 1) * (γ * Real.log x))) K)
    (hδ' : 8 * (∑ u ∈ primesIcc 2 (proxyCutoff x) |>.powersetCard <| R + 1,
      ∏ p ∈ u, (1 : ℝ) / p) * K / (∏ p ∈ primesIcc 2 <| proxyCutoff x, (1 - (1 : ℝ) / p)) *
        (5 / 2) ^ F.card ≤ 1) :
    freeFactorSum x γ c₁ j' X F ≤
      X * (2 / (γ * Real.log x)) * (candKappa x (j' + 1) ^ (j' + 1) *
          ∏ p ∈ candidatePrimes x, (1 - (1 : ℝ) / p)⁻¹) *
        ((1 - chernoffTheta * c₁ / 75) ^ F.card +
          8 * (∑ u ∈ primesIcc 2 (proxyCutoff x) |>.powersetCard <| R + 1, ∏ p ∈ u, (1 : ℝ) / p) *
            K / (∏ p ∈ primesIcc 2 <| proxyCutoff x, (1 - (1 : ℝ) / p)) * (5 / 2) ^ F.card) *
        (1 / ((∏ p ∈ primesIcc 2 <| proxyCutoff x, (1 - (1 : ℝ) / p)) * (γ * Real.log x)) *
          ∑ a ∈ Icc 1 X |>.filter <| IsYRough <| proxyCutoff x, (1 : ℝ) / a) ^ j' +
      1 / (dampedDensity x (j' + 1) * (γ * Real.log x)) *
        ((primesIcc 2 (proxyCutoff x) |>.powerset.filter (·.card ≤ R + 1)).card : ℝ) *
        (2 + 4 * ∏ g ∈ F, (lowSubsets g |>.card : ℝ)) *
        ((X : ℝ) / (⌊x ^ γ⌋₊ + 1) * (1 + Real.log X) ^ (j' + 1)) := by
  set S := primesIcc 2 <| proxyCutoff x
  set Pi := ∏ p ∈ S, (1 - (1 : ℝ) / p)
  set ε := ∑ u ∈ S.powersetCard <| R + 1, ∏ p ∈ u, (1 : ℝ) / p
  set κ := candKappa x <| j' + 1
  have hj : 1 ≤ j' + 1 := by omega
  have hκ0 := candKappa_pos x hj
  have hD0 := dampedDensity_pos x hj
  have hPi0 : 0 < Pi := prod_pos fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast mem_primesIcc.1 hp |>.1.two_le
    have : (1 : ℝ) / p < 1 := by rw [div_lt_one <| by linarith]; linarith
    linarith
  have hε0 : 0 ≤ ε := sum_nonneg fun u _ => prod_nonneg fun p _ => by positivity
  have hpow1 : (1 : ℝ) ≤ (5 / 2) ^ F.card := one_le_pow₀ <| by norm_num
  -- `8 ε / Π ≤ 1`, so `2 ε K / Π ≤ 1/2` and `ε ≤ Π / 2`
  have h8 : 8 * ε / Pi ≤ 1 := by
    refine le_trans ?_ hδ'
    have : 0 ≤ 8 * ε / Pi := by positivity
    calc _ = 8 * ε / Pi * 1 * 1 := by ring
      _ ≤ 8 * ε / Pi * K * (5 / 2) ^ F.card := by gcongr
      _ = 8 * ε * K / Pi * (5 / 2) ^ F.card := by ring
  have hδ : 2 * ε * K / Pi ≤ 1 / 2 := by
    have : 8 * ε * K / Pi ≤ 1 := by
      refine le_trans ?_ hδ'
      exact le_mul_of_one_le_right (by have := hε0; positivity) hpow1
    have : 2 * ε * K / Pi = 8 * ε * K / Pi / 4 := by ring
    linarith
  have hfree := freeFactorSum_le R hc₁ hc₁' (fun g hgF => hg g <| hFC hgF) hFS
    (pairwiseDisjoint_candidateGroups hlogx |>.subset hFC) hγ hb1 (by positivity) (by linarith) hwf hδ hδ'
  refine hfree.trans <| add_le_add ?_ le_rfl
  -- the main term
  have hWP : 1 / (dampedDensity x (j' + 1) * (γ * Real.log x)) * (Pi + 2 * ε) ≤
      2 * κ / (γ * Real.log x) := by
    rw [dampedDensity_eq]
    have hε' : Pi + 2 * ε ≤ 2 * Pi := by
      have : ε ≤ Pi / 8 := by rw [div_le_iff₀ hPi0] at h8; linarith
      linarith
    calc _
        ≤ 1 / (Pi / κ * (γ * Real.log x)) * (2 * Pi) := by gcongr
      _ = _ := by field_simp
  have hSd := sum_loneFactor_div_le hlogx hg hFC hPX hc₁ hc₁'
    (δ := 8 * ε * K / Pi * (5 / 2) ^ F.card) <| by positivity
  have hSd0 : 0 ≤ ∑ d ∈ Icc 1 X |>.filter (· ∈ Nat.factoredNumbers (candidatePrimes x)),
      (loneFactor c₁ F d + 8 * ε * K / Pi * (5 / 2) ^ F.card) / d :=
    sum_nonneg fun d _ => div_nonneg (add_nonneg (loneFactor_mem hc₁ hc₁' F d).1 <| by positivity)
      <| Nat.cast_nonneg _
  have hSb := sum_coreFactor_div_le hx hγL hj X
  have h := main_combine (Xr := (X : ℝ)) j' (Nat.cast_nonneg X) (by positivity) hWP hSd0 hSd (sum_nonneg fun a _ => div_nonneg (coreFactor_nonneg hj hγ a) <| Nat.cast_nonneg _)
    hSb hκ0.le hγL
  refine le_trans (le_of_eq ?_) <| h.trans <| le_of_eq ?_
  · ring
  · ring

end

/-!
# The parameters of E6 at large `x`

Bounds for the quantities of the free-factor bound in terms of `L = log x`,
`T = log L` and `s = log T`:

* `∑_{p ≤ Y} 1/p ≤ log log Y + C` (Mertens), so the omitted Bonferroni
  envelope at depth `R + 1 ≥ 6 T` is `ε ≤ e^{8 (T + C)} / 8^{R+1}`;
* the roundings: `#{u ⊆ 𝒫 : |u| ≤ R + 1} ≤ (Y + 1)^{R+1}` and
  `#{K ⊆ g : |K| ≤ 2} ≤ (|g| + 1)²`;
* `1/γ ≤ C_γ T^{21}` with `C_γ = 4 (8 |C_h| + 11) / c`, and `D_j γ L ≥ 1`.
-/

section
open Finset Real

/-- Mertens: `∑_{p ≤ Y} 1/p ≤ log log Y + C`. -/
lemma exists_sum_one_div_primesIcc_le : ∃ C : ℝ, ∀ Y : ℝ, 2 ≤ Y →
    ∑ p ∈ primesIcc 2 Y, (1 : ℝ) / p ≤ Real.log (Real.log Y) + C := by
  obtain ⟨E, hE, hM⟩ := mertens_second
  have hl2 : 0 < Real.log 2 := Real.log_pos <| by norm_num
  refine ⟨3 / 2 + E / Real.log 2, fun Y hY => ?_⟩
  have hlY := Real.log_pos <| by linarith
  have hsplit : primesIcc 2 Y ⊆ insert 2 (primesIoc 2 Y) := by
    intro p hp
    obtain ⟨hpr, h1, h2⟩ := mem_primesIcc.1 hp
    rcases eq_or_lt_of_le <| show (2 : ℝ) ≤ p from h1 with h | h
    · rw [show p = 2 by exact_mod_cast h.symm]
      exact mem_insert_self _ _
    · exact mem_insert_of_mem <| mem_primesIoc.2 ⟨hpr, h, h2⟩
  have hlog2 : -Real.log (Real.log 2) ≤ 1 := by
    have := Real.add_one_le_exp <| -Real.log (Real.log 2)
    rw [Real.exp_neg, Real.exp_log hl2] at this
    have := Real.log_two_gt_d9
    have : (Real.log 2)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hl2 <| by norm_num]
      linarith
    linarith
  calc _ ≤ 1 / 2 + ∑ p ∈ primesIoc 2 Y, (1 : ℝ) / p :=
      le_of_le_of_eq (sum_le_sum_of_subset_of_nonneg hsplit fun _ _ _ => by positivity) <| by
        rw [sum_insert <| by simp [mem_primesIoc]]
        norm_num
    _ ≤ 1 / 2 + (Real.log (Real.log Y / Real.log 2) + E / Real.log 2) := by
        have := abs_le.1 (hM 2 Y le_rfl hY) |>.2
        linarith
    _ ≤ _ := by
        rw [Real.log_div hlY.ne' hl2.ne']
        linarith

/-- Rankin at `z = 8`: `ε ≤ exp(8 ∑_{p ∈ S} 1/p) / 8^{R+1}`. -/
lemma sum_powersetCard_le_exp (S : Finset ℕ) (R : ℕ) :
    ∑ u ∈ S.powersetCard <| R + 1, ∏ p ∈ u, (1 : ℝ) / p ≤
      Real.exp (8 * ∑ p ∈ S, (1 : ℝ) / p) / 8 ^ (R + 1) := by
  refine sum_powersetCard_prod_le S (R + 1) (fun p _ => by positivity) (by norm_num :
    (0 : ℝ) < 8) |>.trans ?_
  gcongr
  rw [mul_sum, exp_sum]
  exact prod_le_prod₀ (fun p _ => by positivity) fun p _ => by
    rw [add_comm]
    exact add_one_le_exp _

section
variable {Y : ℝ} (hY : 0 ≤ Y)
include hY

/-- At most `Y` primes up to `Y`. -/
lemma card_primesIcc_le : (primesIcc 2 Y |>.card : ℝ) ≤ Y := by
  exact Nat.cast_le.2 (by
    refine card_filter_le _ _ |>.trans ?_
    rw [Nat.card_Icc]
    have : ⌈(2 : ℝ)⌉₊ = 2 := by norm_num
    omega) |>.trans <| Nat.floor_le hY

/-- `#{u ⊆ S : |u| ≤ m} ≤ (Y + 1)^m` for the primes up to `Y`. -/
lemma card_filter_powerset_primesIcc_le (m : ℕ) :
    ((primesIcc 2 Y |>.powerset.filter (·.card ≤ m)).card : ℝ) ≤ (Y + 1) ^ m := by
  calc ((primesIcc 2 Y |>.powerset.filter (·.card ≤ m)).card : ℝ)
      ≤ (((primesIcc 2 Y).card + 1) ^ m : ℕ) := by exact_mod_cast (card_filter_powerset_card_le (primesIcc 2 Y) m)
    _ ≤ (Y + 1) ^ m := by
        push_cast
        gcongr
        exact card_primesIcc_le hY

end

/-- `#{K ⊆ g : |K| ≤ 2} ≤ (|g| + 1)²`. -/
lemma card_lowSubsets_le (g : Finset ℕ) : (lowSubsets g |>.card : ℝ) ≤ ((g.card : ℝ) + 1) ^ 2 := by
  exact_mod_cast (card_filter_powerset_card_le g 2)

/-- `4 h + 3 ≤ (8 |C_h| + 11) T`. -/
lemma sieveDepth_le {Ch x : ℝ} (hT : 1 ≤ logLog x) :
    4 * (sieveDepth Ch x : ℝ) + 3 ≤ (8 * |Ch| + 11) * logLog x := by
  have hs : logLogLog x ≤ logLog x := by
    have := Real.log_le_sub_one_of_pos <| show 0 < logLog x by linarith
    rw [logLogLog]
    linarith
  have hs0 : 0 ≤ logLogLog x := by rw [logLogLog]; exact Real.log_nonneg hT
  have hh : (sieveDepth Ch x : ℝ) ≤ 2 * (|Ch| * logLog x + 1) := by
    rw [sieveDepth]
    push_cast
    have h1 : (⌈Ch * logLogLog x⌉₊ : ℝ) ≤ |Ch| * logLogLog x + 1 := by
      refine Nat.cast_le.2 (Nat.ceil_mono <| show Ch * logLogLog x ≤ |Ch| * logLogLog x from
        mul_le_mul_of_nonneg_right (le_abs_self _) hs0) |>.trans ?_
      exact Nat.ceil_lt_add_one (by positivity) |>.le
    have h2 : |Ch| * logLogLog x ≤ |Ch| * logLog x := mul_le_mul_of_nonneg_left hs <| abs_nonneg _
    linarith
  nlinarith [abs_nonneg Ch]

/-- `γ > 0` and `1/γ ≤ C_γ T^{21}`, with `C_γ = 4 (8 |C_h| + 11) / c`. -/
lemma presieveExponent_facts {c Ch x : ℝ} (hc : 0 < c) (hT : 1 ≤ logLog x) :
    0 < presieveExponent c Ch x ∧
      1 / presieveExponent c Ch x ≤ 4 * (8 * |Ch| + 11) / c * logLog x ^ 21 := by
  have hγ : presieveExponent c Ch x =
      c / (4 * logLog x ^ 20 * (4 * (sieveDepth Ch x : ℝ) + 3)) := by
    rw [presieveExponent]
    field_simp
  refine ⟨by rw [hγ]; positivity, ?_⟩
  rw [hγ, one_div_div, div_le_iff₀ hc]
  have := sieveDepth_le (Ch := Ch) hT
  calc _
      ≤ 4 * logLog x ^ 20 * ((8 * |Ch| + 11) * logLog x) := by gcongr
    _ = _ := by field_simp

end

/-!
# E6 at one scale

The free-factor sum of a family, given the numerical facts at the scale `x`:
`κ_j^j ∏_{p ∈ P} (1 - 1/p)⁻¹ ≤ 2`, `(1 - θ/300)^{|F|} ≤ e^{-aT}`, `δ ≤ e^{-T}`,
`(2/(γ L)) H^{j-1} ≤ e^{aT/4}/L`, and a rounding term at most `X e^{-T}/L`.
-/

open Finset Real

section
variable {x γ : ℝ} (hx : 1 < x)
include hx

/-- The weight facts at one scale. -/
lemma weightFacts_at (hγ0 : 0 < γ) (hγ : 1 ≤ x ^ γ) {j : ℕ}
    (hj : 1 ≤ j) (X : ℕ) :
    WeightFacts x γ j X (1 / (dampedDensity x j * (γ * Real.log x)))
      <| Real.log X / (γ * Real.log x) := by
  have hD := dampedDensity_pos x hj
  have hγL := mul_pos hγ0 <| Real.log_pos hx
  have hA1 : 1 ≤ ⌊x ^ γ⌋₊ := Nat.le_floor <| by simpa using hγ
  have hx0 : 0 < x := by linarith
  -- above `A = ⌊x^γ⌋`, `log e > γ L`
  have hlog : ∀ e : ℕ, ⌊x ^ γ⌋₊ < e → γ * Real.log x < Real.log e := by
    intro e he
    rw [← Real.log_rpow hx0]
    exact Real.log_lt_log (rpow_pos_of_pos hx0 γ) <| Nat.floor_lt (by positivity) |>.1 he
  refine ⟨fun e => ?_, fun e he => ?_, fun e he => ?_, fun e he heX => ?_⟩
  · unfold roughWeight
    positivity
  · unfold roughWeight
    have h1 := hlog e he
    have h2 : Real.log (e : ℝ) ≤ Real.log ((e + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < e by omega))
        <| by push_cast; linarith
    exact one_div_le_one_div_of_le (by nlinarith) <| by nlinarith
  · unfold roughWeight
    exact one_div_le_one_div_of_le (by positivity) <| by nlinarith [hlog e he]
  · unfold roughWeight
    have h1 := hlog (⌊x ^ γ⌋₊ + 1) <| by omega
    have h2 := hlog e he
    have h3 : Real.log (e : ℝ) ≤ Real.log X :=
      Real.log_le_log (by exact_mod_cast (show 0 < e by omega)) <| by exact_mod_cast heX
    have hle := lt_trans hγL h2
    calc _
        ≤ 1 / (dampedDensity x j * (γ * Real.log x)) :=
          one_div_le_one_div_of_le (by positivity) <| by nlinarith
      _ = Real.log (e : ℝ) / (γ * Real.log x) * (1 / (dampedDensity x j * Real.log (e : ℝ))) := by
          field_simp
    gcongr

/-- Every core factor is at most `1/(D_j γ L)`. -/
lemma coreFactor_le_of {j : ℕ} (hj : 1 ≤ j) (e : ℕ) :
    coreFactor x γ j e ≤ 1 / (dampedDensity x j * (γ * Real.log x)) ∨ γ ≤ 0 := by
  by_cases hγ0 : γ ≤ 0
  · exact Or.inr hγ0
  left
  push Not at hγ0
  have hD := dampedDensity_pos x hj
  have hL := Real.log_pos hx
  have hx0 : 0 < x := by linarith
  unfold coreFactor
  split_ifs with h
  · have hlog : γ * Real.log x < Real.log e := by
      rw [← Real.log_rpow hx0]
      exact Real.log_lt_log (rpow_pos_of_pos hx0 γ) h.1
    gcongr
  · positivity

end

/-- Real arithmetic for the last step. -/
lemma final_combine {X L κE Q δ G Err W e1 e2 e3 : ℝ} (hX : 0 ≤ X) (hL : 0 < L)
    (hκE : κE ≤ 2) (hQ0 : 0 ≤ Q) (hQ : Q ≤ e1) (hδ0 : 0 ≤ δ) (hδ : δ ≤ e2) (hG0 : 0 ≤ G)
    (hG : G ≤ e3 / L) (hW : W ≤ 1) (hErr0 : 0 ≤ Err) (hErr : Err ≤ X * e2 / L) :
    X * κE * (Q + δ) * G + W * Err ≤ X / L * (2 * e3 * (e1 + e2) + e2) := by
  have h1 : X * κE * (Q + δ) * G ≤ X * 2 * (e1 + e2) * (e3 / L) := by
    have a1 : X * κE ≤ X * 2 := mul_le_mul_of_nonneg_left hκE hX
    have a2 : Q + δ ≤ e1 + e2 := add_le_add hQ hδ
    exact mul_le_mul (mul_le_mul a1 a2 (by linarith) <| by positivity) hG hG0 <| mul_nonneg (by positivity) <| by linarith
  have h2 := mul_le_of_le_one_left hErr0 hW |>.trans hErr
  grind

/-- The free-factor sum of one family at one scale, given the numerical facts. -/
theorem freeFactorSum_le_of_facts {x γ : ℝ} {j' X : ℕ} (R : ℕ) {F : Finset <| Finset ℕ} (a : ℝ)
    (hx : 1 < x) (hlogx : 1 ≤ Real.log x) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hg : ∀ g ∈ candidateGroups x, SideGroup g) (hFC : F ⊆ candidateGroups x)
    (hFS : ∀ g ∈ F, g ⊆ primesIcc 2 (proxyCutoff x)) (hxX : x ≤ X)
    (hPX : ∀ p ∈ candidatePrimes x, p ≤ X)
    (hDγL : 1 ≤ dampedDensity x (j' + 1) * (γ * Real.log x))
    (hκE : candKappa x (j' + 1) ^ (j' + 1) * ∏ p ∈ candidatePrimes x, (1 - (1 : ℝ) / p)⁻¹ ≤ 2)
    (hdecay : (1 - chernoffTheta * (1 / 4) / 75) ^ F.card ≤ Real.exp (-(a * logLog x)))
    (hδ : 8 * (∑ u ∈ primesIcc 2 (proxyCutoff x) |>.powersetCard <| R + 1,
      ∏ p ∈ u, (1 : ℝ) / p) * (Real.log X / (γ * Real.log x)) /
        (∏ p ∈ primesIcc 2 <| proxyCutoff x, (1 - (1 : ℝ) / p)) * (5 / 2) ^ F.card ≤
      Real.exp (-logLog x))
    (hH : 2 / (γ * Real.log x) *
      (1 / ((∏ p ∈ primesIcc 2 <| proxyCutoff x, (1 - (1 : ℝ) / p)) * (γ * Real.log x)) *
        ∑ a ∈ Icc 1 X |>.filter <| IsYRough <| proxyCutoff x, (1 : ℝ) / a) ^ j' ≤
      Real.exp (a * logLog x / 4) / Real.log x)
    (herr : ((primesIcc 2 (proxyCutoff x) |>.powerset.filter (·.card ≤ R + 1)).card : ℝ) *
        (2 + 4 * ∏ g ∈ F, (lowSubsets g |>.card : ℝ)) *
        ((X : ℝ) / (⌊x ^ γ⌋₊ + 1) * (1 + Real.log X) ^ (j' + 1)) ≤
      X * Real.exp (-logLog x) / Real.log x) :
    freeFactorSum x γ (1 / 4) j' X F ≤
      X / Real.log x * (2 * Real.exp (a * logLog x / 4) *
        (Real.exp (-(a * logLog x)) + Real.exp (-logLog x)) + Real.exp (-logLog x)) := by
  have hj : 1 ≤ j' + 1 := by omega
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := by linarith
  have hγL := mul_pos hγ0 hL
  have hγx := one_le_rpow hx.le hγ0.le
  have hW1 : 1 / (dampedDensity x (j' + 1) * (γ * Real.log x)) ≤ 1 := by
    rw [div_le_one <| by linarith]
    exact hDγL
  have hb1 := fun e =>
    coreFactor_le_of hx hj e |>.resolve_right (not_le.2 hγ0) |>.trans hW1
  have hK1 : 1 ≤ Real.log X / (γ * Real.log x) := by
    rw [le_div_iff₀ hγL, one_mul]
    have h1 : Real.log x ≤ Real.log X := Real.log_le_log hx0 hxX
    nlinarith
  have hwf := weightFacts_at hx hγ0 hγx hj X
  have hδ1 :=
    hδ.trans <| by rw [exp_le_one_iff]; linarith [Real.log_nonneg hlogx, show 0 ≤ logLog x from
      Real.log_nonneg hlogx]
  refine freeFactorSum_le_at (c₁ := 1 / 4) R hx0 hlogx hγL (by norm_num) (by norm_num) hg hFC
    hFS hPX
    hγx hb1 hK1 hwf hδ1 |>.trans ?_
  have hPi0 : 0 < ∏ p ∈ primesIcc 2 <| proxyCutoff x, (1 - (1 : ℝ) / p) := prod_pos fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast mem_primesIcc.1 hp |>.1.two_le
    have : (1 : ℝ) / p < 1 := by rw [div_lt_one <| by linarith]; linarith
    linarith
  have hQ0 : 0 ≤ (1 - chernoffTheta * (1 / 4) / 75) ^ F.card := pow_nonneg (by
    have := chernoffTheta_le_one
    linarith) _
  have hδ0 : 0 ≤ 8 * (∑ u ∈ primesIcc 2 (proxyCutoff x) |>.powersetCard <| R + 1,
      ∏ p ∈ u, (1 : ℝ) / p) * (Real.log X / (γ * Real.log x)) /
        (∏ p ∈ primesIcc 2 <| proxyCutoff x, (1 - (1 : ℝ) / p)) * (5 / 2) ^ F.card := by
    have : 0 ≤ ∑ u ∈ primesIcc 2 (proxyCutoff x) |>.powersetCard <| R + 1, ∏ p ∈ u, (1 : ℝ) / p :=
      sum_nonneg fun u _ => prod_nonneg fun p _ => by positivity
    have : 0 ≤ Real.log X / (γ * Real.log x) := by linarith
    positivity
  have hG0 : 0 ≤ 2 / (γ * Real.log x) *
      (1 / ((∏ p ∈ primesIcc 2 <| proxyCutoff x, (1 - (1 : ℝ) / p)) * (γ * Real.log x)) *
        ∑ a ∈ Icc 1 X |>.filter <| IsYRough <| proxyCutoff x, (1 : ℝ) / a) ^ j' := by
    have : 0 ≤ ∑ a ∈ Icc 1 X |>.filter <| IsYRough <| proxyCutoff x, (1 : ℝ) / a :=
      sum_nonneg fun a _ => by positivity
    positivity
  have h := final_combine (X := (X : ℝ)) (Nat.cast_nonneg X) hL hκE hQ0 hdecay hδ0 hδ hG0 hH
    hW1 (by
      have : 0 ≤ ∏ g ∈ F, (lowSubsets g |>.card : ℝ) := prod_nonneg fun _ _ => by positivity
      have : 0 ≤ 1 + Real.log X := by linarith [Real.log_natCast_nonneg X]
      positivity) herr
  refine le_trans (le_of_eq ?_) h
  ring

end Erdos408
