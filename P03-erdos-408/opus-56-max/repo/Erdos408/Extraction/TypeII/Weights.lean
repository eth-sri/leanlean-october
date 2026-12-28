module

public import Erdos408.Extraction.TypeII.Box
public import Erdos408.Extraction.TypeII.ProxySums
public import Erdos408.Extraction.TypeII.Tuples

/-!
# The companion coefficient and its moments

For a family `v_k` of prime or proxy weights, the companion is
`β(n) = ∑_{m_1 ⋯ m_r = n} ∏ v_k(m_k)`. Since `v_k ≤ g_j` and `g_j` is completely
multiplicative, `β(n) ≤ g_j(n) r^{Ω(n)}`, and for every completely multiplicative `G ≥ 0`

  `∑_n β(n) G(n) ≤ ∏_k ∑_m v_k(m) G(m)`.

With `G(n) = 1/n` and `G(n) = g_j(n) r^{Ω(n)}/n` this gives the log density and, since
`β² ≤ β g_j r^Ω`, the mean square of the companion. The single-factor sums are bounded by
the Euler products of `Erdos408.Extraction.TypeII.ProxySums`, using `∏_{p ≤ Y}(1 - 1/p) γ L ≥ 1`
to absorb the proxy normalization.
-/

@[expose] public section

namespace Erdos408.TypeII

open Finset

section
variable (S : Finset ℕ) {r : ℕ}

/-- The companion `β(n) = ∑_{m_1 ⋯ m_r = n} ∏ v_k(m_k)` over `m ∈ S^r`. -/
noncomputable def tupleWeight (v : Fin r → ℕ → ℝ) (n)  :=
  ∑ m ∈ Fintype.piFinset (fun _ => S) with ∏ k, m k = n, ∏ k, v k (m k)

/-- `∑_{n ∈ T} β(n) G(n) ≤ ∏_k ∑_{m ∈ S} v_k(m) G(m)` for `G = cmul l ≥ 0`. -/
theorem sum_tupleWeight_mul_le {v : Fin r → ℕ → ℝ}
    (hv : ∀ k m, 0 ≤ v k m) {l } (hl : ∀ p, p.Prime → 0 ≤ l p) (T : Finset ℕ) :
    ∑ n ∈ T, tupleWeight S v n * cmul l n ≤ ∏ k, ∑ m ∈ S, v k m * cmul l m := by
  rw [prod_univ_sum]
  unfold tupleWeight
  simp only [sum_mul]
  rw [show ∑ n ∈ T, ∑ m ∈ Fintype.piFinset (fun _ => S) with ∏ k, m k = n, (∏ k, v k _) * cmul l n = ∑ m ∈ (Fintype.piFinset (fun _ => S)).filter (fun m => ∏ k, m k ∈ T), ∏ k, v k _ * cmul l (m k) by
      rw [← sum_fiberwise_of_maps_to (s := (Fintype.piFinset (fun _ => S)).filter
        (fun m => ∏ k, m k ∈ T)) (t := T) (g := fun m => ∏ k, m k)
        (fun m hm => (mem_filter.1 hm).2)]
      refine sum_congr rfl fun n hn => ?_
      rw [filter_filter]
      refine sum_congr ?_ fun m hm => ?_
      · grind
      · rw [(mem_filter.1 hm).2.2.symm, map_prod, prod_mul_distrib]]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ =>
    prod_nonneg fun k _ => mul_nonneg (hv _ _) (cmul_nonneg hl _)

end

/-! ### Single-factor sums -/

/-- The prime weight `[m prime, m > x^γ]`. -/
noncomputable def primeWeight (x γ : ℝ) (m : ℕ) : ℝ :=
  if m.Prime ∧ x ^ γ < m then 1 else 0

section

variable {x γ : ℝ} {j : ℕ}

/-- `∑_{m ≤ N} [m prime, m > x^γ] ρ/m = ρ ∑_{x^γ < p ≤ N} 1/p`. -/
theorem sum_primeWeight_le (hL : 1 ≤ Real.log x)
    (hYP : Real.exp (Real.log x ^ (45 / 100 : ℝ)) < proxyCutoff x)
    (hYγ : proxyCutoff x ≤ x ^ γ) (N) {ρ } (hρ : 0 ≤ ρ) :
    ∑ m ∈ Icc 1 N, primeWeight x γ m * cmul (fun p => proxyLoc x j p * ρ / p) m ≤
      ρ * ∑ p ∈ primesIoc (x ^ γ) N, (1 : ℝ) / p := by
  rw [mul_sum]
  calc _
      = _ := by
        rw [sum_filter]
        refine sum_congr rfl fun m _ => ?_
        unfold primeWeight
        split_ifs with h
        · rw [one_mul, cmul_prime _ h.1,
            proxyLoc_of_gt hL hYP (lt_of_le_of_lt hYγ h.2)]
          ring
        simp
    _ ≤ _ :=
        sum_le_sum_of_subset_of_nonneg (show (Icc 1 N).filter (fun m : ℕ => m.Prime ∧ x ^ γ < m) ⊆ primesIoc (x ^ γ) N by
            intro m hm
            obtain ⟨hmI, hp, hlt⟩ := mem_filter.1 hm
            exact mem_primesIoc.2 ⟨hp, hlt, by exact_mod_cast (mem_Icc.1 hmI).2⟩) fun _ _ _ => by positivity

/-- `∑_{m ≤ N} a_j^0(m) g_j(m) r^{Ω(m)}/m ≤ ∏_{Y < p ≤ N} (1 - r/p)⁻¹` for `r ≤ j`. -/
theorem sum_unstrippedProxy_sq_le (hx : 1 < x) (hL : 1 ≤ Real.log x) (hγ : 0 < γ)
    (hj : 1 ≤ j)
    (hY : 1 ≤ (∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) * (γ * Real.log x))
    (hYP : Real.exp (Real.log x ^ (45 / 100 : ℝ)) < proxyCutoff x) {N : ℕ}
    (hYN : proxyCutoff x ≤ N) {r : ℝ} (hr : 0 ≤ r) (hrj : r ≤ j) (hrY : r < proxyCutoff x) :
    ∑ m ∈ Icc 1 N, unstrippedProxy x γ j m * cmul (fun p => proxyLoc x j p * r / p) m ≤
      ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - r / p)⁻¹ := by
  obtain ⟨hPi, hPiD⟩ := prod_le_dampedDensity hL hj
  have hD := dampedDensity_pos hL hj
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  set ν := (dampedDensity x j * (γ * Real.log x))⁻¹ with hν
  have hsum := sum_dampedWeight_sq_div_le hL hYP hYN hj hr hrj hrY
  have hPP : 0 ≤ ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - r / p)⁻¹ :=
    prod_nonneg fun p hp => by
      have := (mem_primesIoc.1 hp).2.1
      rw [inv_nonneg, sub_nonneg, div_le_one (by linarith)]; linarith
  -- `Π_P(r t²) ≤ Π_P(t)`
  have hPc : ∏ p ∈ candidatePrimes x, (1 - r * (j : ℝ)⁻¹ ^ 2 / p)⁻¹ ≤
      ∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹ := by
    refine prod_le_prod₀ (fun p hp => ?_) fun p hp => ?_
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_candidatePrimes hL hp).1.two_le
      have : r * (j : ℝ)⁻¹ ^ 2 ≤ 1 := by
        rw [sq, ← mul_assoc]
        have : r * (j : ℝ)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by linarith)]; exact hrj
        have := inv_le_one_of_one_le₀ hj'
        nlinarith [inv_nonneg.2 (show (0 : ℝ) ≤ j by linarith)]
      rw [inv_nonneg, sub_nonneg, div_le_one (by linarith)]; linarith
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_candidatePrimes hL hp).1.two_le
      have ht : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hj'
      have ht0 : 0 ≤ (j : ℝ)⁻¹ := by positivity
      have hrt : r * (j : ℝ)⁻¹ ^ 2 ≤ (j : ℝ)⁻¹ := by
        rw [sq, ← mul_assoc]
        have : r * (j : ℝ)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by linarith)]; exact hrj
        nlinarith
      have h1 : 0 < 1 - (j : ℝ)⁻¹ / p := by
        rw [sub_pos, div_lt_one (by linarith)]; linarith
      apply inv_anti₀ h1
      have : r * (j : ℝ)⁻¹ ^ 2 / p ≤ (j : ℝ)⁻¹ / p :=
        by gcongr
      linarith
  have hPcpos : 0 < ∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹ := by
    have := hD; exact pos_of_mul_pos_right this hPi.le
  have hν0 : 0 ≤ ν := by positivity
  calc _
      ≤ _ :=
        sum_le_sum (by
            intro m hm
            have hm0 : m ≠ 0 := by grind
            rw [show cmul (fun p => proxyLoc x j p * r / p) m = dampedWeight x j m * cmul (fun _ => r) m / m by rw [← cmul_div hm0, cmul_mul_loc, dampedWeight_eq_cmul x j hm0]]
            obtain ⟨h0, h1⟩ := unstrippedProxy_le hx hL hγ hj m
            have hnn : 0 ≤ dampedWeight x j m * cmul (fun _ => r) m / m :=
              div_nonneg (mul_nonneg (dampedWeight_nonneg x j m) (cmul_nonneg (fun _ _ => hr) m))
                (Nat.cast_nonneg m)
            calc _
                ≤ dampedWeight x j m / (dampedDensity x j * (γ * Real.log x)) *
                    (dampedWeight x j m * cmul (fun _ => r) m / m) := by
                  gcongr
                  exact h1.trans (div_le_div_of_nonneg_right (by
                      have := dampedWeight_nonneg x j m
                      grind) (by positivity))
              _ = ν * (dampedWeight x j m ^ 2 * cmul (fun _ => r) m / m) := by ring)
    _ = _ :=
        (mul_sum _ _ _).symm
    _ ≤ _ :=
        mul_le_mul_of_nonneg_left hsum hν0
    _ ≤ ν * ((∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹) *
          ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - r / p)⁻¹) := by gcongr
    _ = (∏ p ∈ primesIoc (proxyCutoff x) N, (1 - r / p)⁻¹) /
          ((∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) * (γ * Real.log x)) := by
        have key : ∀ a b c d : ℝ, b ≠ 0 → (a * b * c)⁻¹ * (b * d) = d / (a * c) := by
          grind
        rw [hν, dampedDensity]
        grind
    _ ≤ _ := div_le_self hPP hY
