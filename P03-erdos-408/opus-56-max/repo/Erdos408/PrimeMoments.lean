module

public import Erdos408.SpareSlot

/-!
# The dyadic prime moments

For primes `x < p ≤ 2x`, `F p = F (p - 1)`. Put `n = p - 1 < 2x` and
`ℓ = log 2x`. Since `log n = ∑_{q ∣ n} v_q(n) log q` and `F q ≤ 2 log q`, two
deterministic inequalities hold, with `q` over the primes of `region₁` and
`(q, r)` over the pairs of `region₂` dividing `n`:

* `0 ≤ F n - ∑ F q ≤ 2 (ℓ - ∑ log q)`;
* `0 ≤ F(n)² - ∑ F(q)² - ∑ F q F r ≤ 4 (2 ℓ (ℓ - ∑ log q) + ℓ² - ∑ (log q)² - ∑ log q log r)`.

The spare-slot statistics with coefficients `log q`, `(log q)²` and
`log q log r`, together with Mertens' first theorem on `region₁` and the model
lower bounds of `Erdos408.Grid`, show that the right sides sum over `p` to
`O(Π_x L T⁻⁶)` and `O(Π_x L² T⁻⁶)`. This is the positivity argument of
*The normal order of the number of iterations of Euler's function* (Plasma AI,
2026), §4, which needs no sieve bound for the omitted primes, prime powers and
products. The spare-slot statistics with coefficients `F q`, `F(q)²` and
`F q F r` then give the dyadic moments, and Mertens' first theorem bounds the
harmonic tails outside the regions.
-/

public section

namespace Erdos408

open Filter Real

/-- `F q ≤ 2 log q`, since `F q ≤ log q / log 2` and `log 2 > 1 / 2`. -/
private lemma F_le_two_mul_log {q } (hq : q ≠ 0) : F q ≤ 2 * log q := by
  have h2 : 1 / 2 < log 2 := lt_trans (by norm_num) log_two_gt_d9
  have hlog := log_natCast_nonneg q
  calc _ ≤ _ := F_le_log_div_log_two hq
    _ ≤ _ := by rw [div_le_iff₀ (by linarith)]; nlinarith

/-- If `A` consists of prime divisors of `n ≠ 0` and `log n ≤ ℓ`, then
`0 ≤ F n - ∑_A F q ≤ 2 (ℓ - ∑_A log q)`. -/
private lemma F_sub_sum_le {n : ℕ} (hn : n ≠ 0) {A : Finset ℕ}
    (hA : ∀ q ∈ A, q.Prime ∧ q ∣ n) {ℓ } (hℓ : log n ≤ ℓ) :
    0 ≤ F n - ∑ q ∈ A, (F q : ℝ) ∧
      F n - ∑ q ∈ A, (F q : ℝ) ≤ 2 * (ℓ - ∑ q ∈ A, log q) := by
  set u : ℕ → ℝ := fun q => n.factorization q - if q ∈ A then 1 else 0 with hu
  have hu0 : ∀ q ∈ n.primeFactors, 0 ≤ u q := by
    intro q hq
    by_cases hqA : q ∈ A
    · have : (1 : ℝ) ≤ n.factorization q := by
        exact_mod_cast (hA q hqA).1.factorization_pos_of_dvd hn (hA q hqA).2
      grind
    grind
  have hsum : ∀ g : ℕ → ℝ, ∑ q ∈ n.primeFactors, n.factorization q * g q - ∑ q ∈ A, g q =
      ∑ q ∈ n.primeFactors, u q * g q := by
    intro g
    rw [← Finset.inter_eq_right.2 (show A ⊆ n.primeFactors by grind), ← Finset.sum_ite_mem, ← Finset.sum_sub_distrib]
    grind
  have hF : F n = ∑ q ∈ n.primeFactors, n.factorization q * (F q : ℝ) := by
    rw [F_eq_sum_factorization hn]
    push_cast
    rfl
  have hlog : log n = ∑ q ∈ n.primeFactors, n.factorization q * log q := by
    rw [log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have hl : log (n : ℝ) - ∑ q ∈ A, log (q : ℝ) = ∑ q ∈ n.primeFactors, u q * log (q : ℝ) := by
    grind
  rw [hF, hsum fun q => (F q)]
  refine ⟨Finset.sum_nonneg fun q hq => mul_nonneg (hu0 q hq) (Nat.cast_nonneg _), ?_⟩
  have h2 : ∑ q ∈ n.primeFactors, u q * (2 * log q) =
      2 * (log n - ∑ q ∈ A, log q) := by
    rw [hl, Finset.mul_sum]
    ring
  linarith [Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (F_le_two_mul_log (Nat.prime_of_mem_primeFactors hq).ne_zero) (hu0 q hq)]

/-- `(∑_A g)² = ∑_A g² + ∑_{q ≠ r ∈ A} g q g r`. -/
private lemma sq_sum_eq (A) (g : ℕ → ℝ) :
    (∑ q ∈ A, g q) ^ 2 = ∑ q ∈ A, g q ^ 2 + ∑ Q ∈ A.offDiag, g Q.1 * g Q.2 := by
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.diag_union_offDiag,
    Finset.sum_union (Finset.disjoint_diag_offDiag _), Finset.diag, Finset.sum_map]
  simp [sq]

/-- If `A` consists of prime divisors of `n ≠ 0`, `R` of pairs of distinct elements of `A`,
and `log n ≤ ℓ`, then `F(n)² - ∑_A F(q)² - ∑_R F q F r` lies between `0` and
`4 (2 ℓ (ℓ - ∑_A log q) + ℓ² - ∑_A (log q)² - ∑_R log q log r)`. -/
private lemma sq_sub_sum_le {n : ℕ} (hn : n ≠ 0) {A : Finset ℕ}
    (hA : ∀ q ∈ A, q.Prime ∧ q ∣ n) {R } (hRA : R ⊆ A.offDiag) {ℓ }
    (hℓ : log n ≤ ℓ) :
    0 ≤ F n ^ 2 - ∑ q ∈ A, (F q : ℝ) ^ 2 - ∑ Q ∈ R, (F Q.1 : ℝ) * F Q.2 ∧
      F n ^ 2 - ∑ q ∈ A, (F q : ℝ) ^ 2 - ∑ Q ∈ R, (F Q.1 : ℝ) * F Q.2 ≤
        4 * (2 * ℓ * (ℓ - ∑ q ∈ A, log q) +
          (ℓ ^ 2 - ∑ q ∈ A, log q ^ 2 - ∑ Q ∈ R, log Q.1 * log Q.2)) := by
  obtain ⟨h0, h1⟩ := F_sub_sum_le hn hA hℓ
  obtain ⟨-, h1'⟩ := F_sub_sum_le hn hA le_rfl
  -- the pairs of distinct primes of `A` outside `R`
  have hsplit : ∀ g : ℕ → ℝ, (∑ q ∈ A, g q) ^ 2 - ∑ q ∈ A, g q ^ 2 - ∑ Q ∈ R, g Q.1 * g Q.2 =
      ∑ Q ∈ A.offDiag \ R, g Q.1 * g Q.2 := by
    intro g
    rw [sq_sum_eq, ← Finset.sum_sdiff hRA]
    ring
  have hW0 : 0 ≤ ∑ Q ∈ A.offDiag \ R, (F Q.1 : ℝ) * F Q.2 :=
    by positivity
  have hW : ∑ Q ∈ A.offDiag \ R, (F Q.1 : ℝ) * F Q.2 ≤
      4 * ∑ Q ∈ A.offDiag \ R, log (Q.1 : ℝ) * log Q.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun Q hQ => ?_
    obtain ⟨hQ1, hQ2, -⟩ := Finset.mem_offDiag.1 (Finset.mem_sdiff.1 hQ).1
    nlinarith [F_le_two_mul_log (hA _ hQ1).1.ne_zero, F_le_two_mul_log (hA _ hQ2).1.ne_zero]
  have hsF := hsplit fun q => (F q)
  have hsl := hsplit fun q => log q
  set S := ∑ q ∈ A, (F q : ℝ)
  set Sl := ∑ q ∈ A, log (q : ℝ)
  have hS : 0 ≤ S := by positivity
  have hSl : 0 ≤ Sl := by positivity
  have hFn : (F n : ℝ) ≤ 2 * log n := F_le_two_mul_log hn
  have hSln : Sl ≤ log n := by linarith
  have hSlℓ : Sl ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ hSl (by linarith) 2
  constructor
  · nlinarith
  · nlinarith

/-- Eventually `c T⁶ ≤ L`, where `L = log y` and `T = log L`. -/
private lemma eventually_mul_loglog_pow_le (c) :
    ∀ᶠ y : ℝ in atTop, c * log (log y) ^ 6 ≤ log y := by
  filter_upwards [tendsto_log_atTop.eventually ((isLittleO_pow_log_id_atTop (n := 6)).bound (show 0 < 1 / (|c| + 1) by positivity)),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with y hy hL
  have hT : 0 ≤ log (log y) ^ 6 := by positivity
  rw [norm_of_nonneg hT, id, norm_of_nonneg (by linarith)] at hy
  have h1 : (|c| + 1) * log (log y) ^ 6 ≤ log y := by
    calc _ ≤ (|c| + 1) * (1 / (|c| + 1) * log y) := by gcongr
      _ = log y := by field_simp
  nlinarith [le_abs_self c]

/-- Eventually `T = log log y ≥ 2`. -/
private lemma eventually_two_le_loglog : ∀ᶠ y : ℝ in atTop, 2 ≤ log (log y) :=
  (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop 2)

/-- Eventually `region₁ y` consists of primes `q ≤ y`. -/
private lemma eventually_region₁_le :
    ∀ᶠ y : ℝ in atTop, ∀ q ∈ region₁ y, q.Prime ∧ q ≤ y := by
  filter_upwards [exists_region₁_eq, eventually_ge_atTop 1] with y hex hy q hq
  obtain ⟨U, -, hU, hreg⟩ := hex
  have ha : 0 ≤ margin y := by unfold margin; positivity
  rw [hreg] at hq
  have hq' := Finset.mem_filter.1 hq
  refine ⟨hq'.2, ?_⟩
  calc (q : ℝ) ≤ ⌊y ^ U⌋₊ := by exact_mod_cast (Finset.mem_Ioc.1 hq'.1).2
    _ ≤ y ^ U := Nat.floor_le (by positivity)
    _ ≤ _ := rpow_le_rpow_of_exponent_le hy (by linarith)
    _ = y := rpow_one y

/-- `spare_slot_one` for a coefficient bounded by `M` on `region₁`. -/
private lemma spare_slot_one_le (hR : RectangleInput) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x : ℝ in atTop,
    ∀ G : ℕ → ℝ, ∀ M : ℝ, 0 < M → (∀ q ∈ region₁ x, |G q| ≤ M) →
      |∑ p ∈ dyadicPrimes x, ∑ q ∈ region₁ x with q ∣ p - 1, G q -
          (dyadicPrimes x).card * ∑ q ∈ region₁ x, G q / q| ≤
        K * M * (dyadicPrimes x).card / log (log x) ^ 7 := by
  obtain ⟨K, hK⟩ := show ∃ K : ℝ, ∀ᶠ x : ℝ in Filter.atTop, ∀ B : ℕ → ℝ, (∀ q, |B q| ≤ 1) → |∑ p ∈ dyadicPrimes x, ∑ q ∈ region₁ x with q ∣ p - 1, B q - (dyadicPrimes x).card * ∑ q ∈ region₁ x, B q / q| ≤ K * (dyadicPrimes x).card / Real.log (Real.log x) ^ 7 by
      obtain ⟨c, hc, C, hev⟩ := hR
      obtain ⟨E₁, E₂, hE₁, hE₂, hdef⟩ := Erdos408.SpareSlot.abs_one_sub_spareModel_le
      obtain ⟨E, hE, hmert⟩ := Erdos408.SpareSlot.mertens_second_rpow
      refine ⟨20 * |C| + 98, ?_⟩
      filter_upwards [hev, Erdos408.SpareSlot.eventually_scaleHyp hc hE₁ hE₂, Erdos408.SpareSlot.eventually_le_loglog E] with x hRx
        hxS hxE B hB
      obtain ⟨hx, hS⟩ := hxS
      have hET := hxE.2.1
      set T := Real.log (Real.log x)
      set J₁ := cellCount₁ x
      set s : ℕ → ℝ := fun j => margin x + (j + 1) * mesh x
      have hx0 : 0 < x := by linarith
      have hP : 0 < (dyadicPrimes x).card := dyadicPrimes_card_pos hx.le
      have hm := hS.pos_mesh
      have hT0 := hS.pos_T
      have hδ : 0 < Erdos408.SpareSlot.spareOffset c x := div_pos hc (pow_pos hT0 20)
      have hδa : 2 * Erdos408.SpareSlot.spareOffset c x ≤ margin x := hS.two_mul_offset_le
      have ha : 0 < margin x := by linarith
      have hcδ : c / T ^ 20 ≤ margin x := by change Erdos408.SpareSlot.spareOffset c x ≤ _; linarith
      have hLa : T ≤ Real.log x * margin x := hS.T_le_L_mul_margin
      have ha4 : margin x ≤ 1 / 4 := hS.margin_le
      have hxa : Real.log x ≤ x ^ margin x := Erdos408.SpareSlot.log_le_rpow hx hLa
      have h2a : 2 ≤ x ^ margin x := Erdos408.SpareSlot.two_le_rpow hx (by linarith [hS.one_le])
      have h2δ : 2 ≤ x ^ Erdos408.SpareSlot.spareOffset c x := Erdos408.SpareSlot.two_le_rpow hx hS.le_L_mul_offset
      have hEa : E / (margin x * Real.log x) ≤ 1 := by
        rw [div_le_one (mul_pos ha hS.pos_L), mul_comm]
        exact hET.trans hLa
      have hJ₁ : (J₁ : ℝ) * mesh x ≤ 1 - 2 * margin x :=
        (le_div_iff₀ hm).1 (Nat.floor_le (div_nonneg (by linarith) hm.le))
      have hadm : ∀ j ∈ Finset.range J₁, ∀ q ∈ cell x j, Erdos408.SpareSlot.Admissible x (s j) {q} := by grind [Erdos408.SpareSlot.admissible_cell]
      have hA : ∀ j ∈ Finset.range J₁, ∀ q ∈ cell x j, |1 - Erdos408.SpareSlot.spareModel c x (s j) {q}| ≤ 1 / T ^ 10 :=
        fun j hj q hq => (hdef c x _ _ hx hm hδ h2δ hδa (hadm j hj q hq)).trans (hS.defect_le hxa)
      have hcore := Erdos408.SpareSlot.abs_sum_sigma_sub_le   
           _ _ _
        _ s hx hm hδ hδa (fun p hp => Erdos408.SpareSlot.pred_of_mem_dyadicPrimes hp) hadm hA (fun j _ =>
              (Erdos408.SpareSlot.spareCount_le hm hδ.le (by positivity)).trans hS.inv_mesh_le) (by
            simp only [Finset.prod_singleton]
            exact Erdos408.SpareSlot.sum_cell_inv_le hmert hx hS.one_le hm h2a hEa (by linarith))
        (by positivity) (by positivity) (show ∀ j ∈ Finset.range J₁, ∀ j' < Erdos408.SpareSlot.spareCount c x (s j), ∀ b : ℕ → ℝ, (∀ q, |b q| ≤ 1) → |∑ p ∈ dyadicPrimes x, ∑ q ∈ cell x j, ∑ r ∈ Erdos408.SpareSlot.spareCell c x j' with r ∉ ({q} : Finset ℕ) ∧ (∏ q' ∈ {q}, q') * r ∣ p - 1, b q - (dyadicPrimes x).card * ∑ q ∈ cell x j, ∑ r ∈ Erdos408.SpareSlot.spareCell c x j' with r ∉ ({q} : Finset ℕ), b q / ((∏ q' ∈ {q}, q' : ℕ) * r)| ≤ (dyadicPrimes x).card * (|C| / T ^ 300) by
            intro j _ j' hj' b hb
            simp only [Finset.prod_singleton, Finset.mem_singleton]
            have hjm : (0 : ℝ) ≤ j * mesh x := by positivity
            have hj'm : (0 : ℝ) ≤ j' * mesh x := by positivity
            refine (Erdos408.SpareSlot.stat_one hRx hx0.le hP (u₀ := margin x + j * mesh x)
              (v₀ := margin x + (j + 1) * mesh x) (u₁ := Erdos408.SpareSlot.spareOffset c x + j' * mesh x)
              (v₁ := Erdos408.SpareSlot.spareOffset c x + (j' + 1) * mesh x) (by linarith)
              (le_add_of_nonneg_right hj'm) (Erdos408.SpareSlot.add_le_of_lt_spareCount hm hj') b hb).trans ?_
            gcongr
            exact le_abs_self C) (show ∀ j ∈ Finset.range J₁, |∑ p ∈ dyadicPrimes x, ∑ q ∈ cell x j with ∏ q' ∈ {q}, q' ∣ p - 1, (1 : ℝ) - (dyadicPrimes x).card * ∑ q ∈ cell x j, (1 : ℝ) / (∏ q' ∈ {q}, q' : ℕ)| ≤ (dyadicPrimes x).card * (|C| / T ^ 300) by
            intro j hj
            simp only [Finset.prod_singleton]
            have hj' : ((j : ℝ) + 1) * mesh x ≤ J₁ * mesh x := by
              gcongr
              exact_mod_cast Finset.mem_range.1 hj
            have hjm : (0 : ℝ) ≤ j * mesh x := by positivity
            refine (Erdos408.SpareSlot.stat_zero hRx hx0.le hP (u := margin x + j * mesh x)
              (v := margin x + (j + 1) * mesh x) (by linarith) (by linarith)).trans ?_
            gcongr
            exact le_abs_self C) B hB
      simp only [Finset.prod_singleton] at hcore
      have hdisj : (↑(Finset.range J₁) : Set ℕ).PairwiseDisjoint (cell x) := fun i _ j _ hij =>
        disjoint_cell hx.le hij
      have e₂ : ∑ q ∈ region₁ x, B q / q = ∑ z ∈ (Finset.range J₁).sigma (cell x), B z.2 / z.2 := by
        rw [region₁, Finset.sum_biUnion hdisj, Finset.sum_sigma]
      rw [Finset.sum_congr rfl fun p _ => (show ∀ p, ∑ q ∈ region₁ x with q ∣ p - 1, B q = ∑ z ∈ (Finset.range J₁).sigma (cell x) with z.2 ∣ p - 1, B z.2 from fun p =>
        Erdos408.SpareSlot.sum_biUnion_eq_sum_sigma _ _ hdisj (· ∣ p - 1) B) p, e₂]
      refine hcore.trans ?_
      rw [Finset.card_range]
      calc _ ≤ (dyadicPrimes x).card * ((20 * |C| + 98) / T ^ 7) := by
            gcongr
            exact Erdos408.SpareSlot.total_error_le hS.one_le (by
                have h1 : (J₁ : ℝ) ≤ 1 / mesh x := by
                  rw [le_div_iff₀ hm]; linarith
                have h2 := hS.inv_mesh_le
                nlinarith [pow_le_pow_right₀ hS.one_le (show 20 ≤ 40 by norm_num)]) (by nlinarith [hS.one_le])
        _ = _ := by ring
  refine ⟨max K 0, le_max_right _ _, ?_⟩
  filter_upwards [hK, eventually_two_le_loglog] with x hx hT G M hM hG
  set B : ℕ → ℝ := fun q => if q ∈ region₁ x then G q / M else 0
  have h := hx B (by
      intro q
      by_cases hq : q ∈ region₁ x
      · simp only [B, hq, ite_true, abs_div, abs_of_pos hM]
        exact (div_le_one hM).2 (hG q hq)
      grind)
  rw [show ∑ p ∈ dyadicPrimes x, ∑ q ∈ region₁ x with q ∣ p - 1, B q = (∑ p ∈ dyadicPrimes x, ∑ q ∈ region₁ x with q ∣ p - 1, G q) / M by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun q hq => by grind, show ∑ q ∈ region₁ x, B q / q = (∑ q ∈ region₁ x, G q / q) / M by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun q hq => by grind, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hM, div_le_iff₀ hM] at h
  calc _ ≤ _ := h
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) (show 0 < log (log x) ^ 7 by positivity).le) hM.le
    _ = _ := by ring

/-- `spare_slot_two` for a coefficient bounded by `M` on `region₂`. -/
private lemma spare_slot_two_le (hR : RectangleInput) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x : ℝ in atTop,
    ∀ G : ℕ → ℕ → ℝ, ∀ M : ℝ, 0 < M → (∀ Q ∈ region₂ x, |G Q.1 Q.2| ≤ M) →
      |∑ p ∈ dyadicPrimes x, ∑ Q ∈ region₂ x with Q.1 * Q.2 ∣ p - 1, G Q.1 Q.2 -
          (dyadicPrimes x).card * ∑ Q ∈ region₂ x, G Q.1 Q.2 / (Q.1 * Q.2)| ≤
        K * M * (dyadicPrimes x).card / log (log x) ^ 7 := by
  obtain ⟨K, hK⟩ := show ∃ K : ℝ, ∀ᶠ x : ℝ in Filter.atTop, ∀ B : ℕ → ℕ → ℝ, (∀ q r, |B q r| ≤ 1) → |∑ p ∈ dyadicPrimes x, ∑ Q ∈ region₂ x with Q.1 * Q.2 ∣ p - 1, B Q.1 Q.2 - (dyadicPrimes x).card * ∑ Q ∈ region₂ x, B Q.1 Q.2 / (Q.1 * Q.2)| ≤ K * (dyadicPrimes x).card / Real.log (Real.log x) ^ 7 by
      obtain ⟨c, hc, C, hev⟩ := hR
      obtain ⟨E₁, E₂, hE₁, hE₂, hdef⟩ := Erdos408.SpareSlot.abs_one_sub_spareModel_le
      obtain ⟨E, hE, hmert⟩ := Erdos408.SpareSlot.mertens_second_rpow
      refine ⟨20 * |C| + 98, ?_⟩
      filter_upwards [hev, Erdos408.SpareSlot.eventually_scaleHyp hc hE₁ hE₂, Erdos408.SpareSlot.eventually_le_loglog E] with x hRx
        hxS hxE B hB
      obtain ⟨hx, hS⟩ := hxS
      have hET := hxE.2.1
      set T := Real.log (Real.log x)
      set J₂ := cellCount₂ x
      have hx0 : 0 < x := by linarith
      have hP : 0 < (dyadicPrimes x).card := dyadicPrimes_card_pos hx.le
      have hm := hS.pos_mesh
      have hT0 := hS.pos_T
      have hδ : 0 < Erdos408.SpareSlot.spareOffset c x := div_pos hc (pow_pos hT0 20)
      have hδa : 2 * Erdos408.SpareSlot.spareOffset c x ≤ margin x := hS.two_mul_offset_le
      have ha : 0 < margin x := by linarith
      have hcδ : c / T ^ 20 ≤ margin x := by change Erdos408.SpareSlot.spareOffset c x ≤ _; linarith
      have hLa : T ≤ Real.log x * margin x := hS.T_le_L_mul_margin
      have ha4 : margin x ≤ 1 / 4 := hS.margin_le
      have hxa : Real.log x ≤ x ^ margin x := Erdos408.SpareSlot.log_le_rpow hx hLa
      have h2a : 2 ≤ x ^ margin x := Erdos408.SpareSlot.two_le_rpow hx (by linarith [hS.one_le])
      have h2δ : 2 ≤ x ^ Erdos408.SpareSlot.spareOffset c x := Erdos408.SpareSlot.two_le_rpow hx hS.le_L_mul_offset
      have hEa : E / (margin x * Real.log x) ≤ 1 := by
        rw [div_le_one (mul_pos ha hS.pos_L), mul_comm]
        exact hET.trans hLa
      have hJ₂ : (J₂ : ℝ) * mesh x ≤ 1 - 3 * margin x :=
        (le_div_iff₀ hm).1 (Nat.floor_le (div_nonneg (by linarith) hm.le))
      have hprod : ∀ j ∈ cellPairs₂ x, ∀ Q ∈ Erdos408.SpareSlot.pairBox x j,
          ∏ q ∈ ({Q.1, Q.2} : Finset ℕ), q = Q.1 * Q.2 := fun _ _ Q hQ =>
        Finset.prod_pair (Finset.mem_filter.1 hQ).2
      have hadm : ∀ j ∈ cellPairs₂ x, ∀ Q ∈ Erdos408.SpareSlot.pairBox x j, Erdos408.SpareSlot.Admissible x (Erdos408.SpareSlot.pairTop x j) {Q.1, Q.2} :=
        fun _ hj _ hQ => Erdos408.SpareSlot.admissible_pairBox hx hm ha.le hj hQ
      have hcore := Erdos408.SpareSlot.abs_sum_sigma_sub_le   
           _
        _ _ _ _ hx hm hδ hδa
        (fun p hp => Erdos408.SpareSlot.pred_of_mem_dyadicPrimes hp) hadm (show ∀ j ∈ cellPairs₂ x, ∀ Q ∈ Erdos408.SpareSlot.pairBox x j, |1 - Erdos408.SpareSlot.spareModel c x (Erdos408.SpareSlot.pairTop x j) {Q.1, Q.2}| ≤ 1 / T ^ 10 from fun j hj Q hQ =>
          (hdef c x _ _ hx hm hδ h2δ hδa (hadm j hj Q hQ)).trans (hS.defect_le hxa)) (fun j _ =>
              (Erdos408.SpareSlot.spareCount_le hm hδ.le (by unfold Erdos408.SpareSlot.pairTop; positivity)).trans hS.inv_mesh_le) (by
            have h7 := Erdos408.SpareSlot.sum_cell_inv_le hmert hx hS.one_le hm h2a hEa (J := J₂) (by linarith)
            have h0 : 0 ≤ ∑ j ∈ Finset.range J₂, ∑ q ∈ cell x j, (1 : ℝ) / q :=
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
            calc _ = ∑ j ∈ cellPairs₂ x, ∑ Q ∈ Erdos408.SpareSlot.pairBox x j, (1 : ℝ) / (Q.1 * Q.2) :=
                  Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun Q hQ => by
                    rw [hprod j hj Q hQ, Nat.cast_mul]
              _ ≤ ∑ j ∈ cellPairs₂ x, ∑ Q ∈ cell x j.1 ×ˢ cell x j.2, (1 : ℝ) / (Q.1 * Q.2) :=
                  Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    fun _ _ _ => by positivity
              _ ≤ ∑ j ∈ Finset.range J₂ ×ˢ Finset.range J₂, ∑ Q ∈ cell x j.1 ×ˢ cell x j.2, (1 : ℝ) / (Q.1 * Q.2) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => (Finset.mem_filter.1 hj).1)
                    fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity
              _ = (∑ j ∈ Finset.range J₂, ∑ q ∈ cell x j, (1 : ℝ) / q) ^ 2 := by
                  rw [sq, Finset.sum_mul_sum, Finset.sum_product]
                  refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
                  rw [Finset.sum_mul_sum, Finset.sum_product]
                  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => (one_div_mul_one_div _ _).symm
              _ ≤ 49 * T ^ 2 := by nlinarith) (by positivity)
        (by positivity) (show ∀ j ∈ cellPairs₂ x, ∀ j' < Erdos408.SpareSlot.spareCount c x (Erdos408.SpareSlot.pairTop x j), ∀ b : ℕ × ℕ → ℝ, (∀ Q, |b Q| ≤ 1) → |∑ p ∈ dyadicPrimes x, ∑ Q ∈ Erdos408.SpareSlot.pairBox x j, ∑ r ∈ Erdos408.SpareSlot.spareCell c x j' with r ∉ ({Q.1, Q.2} : Finset ℕ) ∧ (∏ q ∈ ({Q.1, Q.2} : Finset ℕ), q) * r ∣ p - 1, b Q - (dyadicPrimes x).card * ∑ Q ∈ Erdos408.SpareSlot.pairBox x j, ∑ r ∈ Erdos408.SpareSlot.spareCell c x j' with r ∉ ({Q.1, Q.2} : Finset ℕ), b Q / ((∏ q ∈ ({Q.1, Q.2} : Finset ℕ), q : ℕ) * r)| ≤ (dyadicPrimes x).card * (|C| / T ^ 300) by
            intro j hj j' hj' b hb
            have e₁ : ∀ p, ∑ Q ∈ Erdos408.SpareSlot.pairBox x j, ∑ r ∈ Erdos408.SpareSlot.spareCell c x j' with
                r ∉ ({Q.1, Q.2} : Finset ℕ) ∧ (∏ q ∈ ({Q.1, Q.2} : Finset ℕ), q) * r ∣ p - 1, b Q =
                  ∑ Q ∈ Erdos408.SpareSlot.pairBox x j, ∑ r ∈ Erdos408.SpareSlot.spareCell c x j' with
                    r ∉ ({Q.1, Q.2} : Finset ℕ) ∧ Q.1 * Q.2 * r ∣ p - 1, b Q := fun p =>
              Finset.sum_congr rfl fun Q hQ => by rw [hprod j hj Q hQ]
            have e₂ : ∑ Q ∈ Erdos408.SpareSlot.pairBox x j, ∑ r ∈ Erdos408.SpareSlot.spareCell c x j' with r ∉ ({Q.1, Q.2} : Finset ℕ),
                b Q / ((∏ q ∈ ({Q.1, Q.2} : Finset ℕ), q : ℕ) * r) =
                  ∑ Q ∈ Erdos408.SpareSlot.pairBox x j, ∑ r ∈ Erdos408.SpareSlot.spareCell c x j' with r ∉ ({Q.1, Q.2} : Finset ℕ),
                    b Q / (Q.1 * Q.2 * r) :=
              Finset.sum_congr rfl fun Q hQ => by rw [hprod j hj Q hQ, Nat.cast_mul]
            rw [Finset.sum_congr rfl fun p _ => e₁ p, e₂]
            have hj₁ : (0 : ℝ) ≤ j.1 * mesh x := by positivity
            have hj₂ : (0 : ℝ) ≤ j.2 * mesh x := by positivity
            have hj'm : (0 : ℝ) ≤ j' * mesh x := by positivity
            have hsum : margin x + (j.1 + 1) * mesh x + (margin x + (j.2 + 1) * mesh x) +
                (Erdos408.SpareSlot.spareOffset c x + (j' + 1) * mesh x) ≤ 1 - c / T ^ 20 := by
              have := Erdos408.SpareSlot.add_le_of_lt_spareCount hm hj'
              rw [Erdos408.SpareSlot.pairTop] at this
              change _ ≤ 1 - Erdos408.SpareSlot.spareOffset c x
              linarith
            refine (Erdos408.SpareSlot.stat_two hRx hx0.le hP (u₀ := margin x + j.1 * mesh x)
              (v₀ := margin x + (j.1 + 1) * mesh x) (u₁ := margin x + j.2 * mesh x)
              (v₁ := margin x + (j.2 + 1) * mesh x) (u₂ := Erdos408.SpareSlot.spareOffset c x + j' * mesh x)
              (v₂ := Erdos408.SpareSlot.spareOffset c x + (j' + 1) * mesh x) (by linarith) (by linarith)
              (le_add_of_nonneg_right hj'm) hsum b hb).trans ?_
            gcongr
            exact le_abs_self C) (show ∀ j ∈ cellPairs₂ x, |∑ p ∈ dyadicPrimes x, ∑ Q ∈ Erdos408.SpareSlot.pairBox x j with ∏ q ∈ ({Q.1, Q.2} : Finset ℕ), q ∣ p - 1, (1 : ℝ) - (dyadicPrimes x).card * ∑ Q ∈ Erdos408.SpareSlot.pairBox x j, (1 : ℝ) / (∏ q ∈ ({Q.1, Q.2} : Finset ℕ), q : ℕ)| ≤ (dyadicPrimes x).card * (|C| / T ^ 300) by
            intro j hj
            have e₁ : ∀ p, ∑ Q ∈ Erdos408.SpareSlot.pairBox x j with ∏ q ∈ ({Q.1, Q.2} : Finset ℕ), q ∣ p - 1,
                (1 : ℝ) = ∑ q ∈ cell x j.1, ∑ r ∈ cell x j.2 with r ≠ q ∧ q * r ∣ p - 1, (1 : ℝ) :=
              fun p => Eq.trans (Finset.sum_congr (Finset.filter_congr fun Q hQ => by rw [hprod j hj Q hQ])
                fun _ _ => rfl) (show ∑ Q ∈ (Erdos408.cell x j.1 ×ˢ Erdos408.cell x j.2).filter (fun Q => Q.1 ≠ Q.2) with (fun q r => q * r ∣ p - 1) Q.1 Q.2, (fun _ _ => 1) Q.1 Q.2 = ∑ q ∈ Erdos408.cell x j.1, ∑ r ∈ Erdos408.cell x j.2 with r ≠ q ∧ (fun q r => q * r ∣ p - 1) q r, (fun _ _ => 1) q r by
                    rw [Finset.filter_filter, Finset.sum_filter, Finset.sum_product]
                    refine Finset.sum_congr rfl fun q _ => ?_
                    rw [Finset.sum_filter]
                    grind)
            have e₂ : ∑ Q ∈ Erdos408.SpareSlot.pairBox x j, (1 : ℝ) / (∏ q ∈ ({Q.1, Q.2} : Finset ℕ), q : ℕ) =
                ∑ q ∈ cell x j.1, ∑ r ∈ cell x j.2 with r ≠ q, (1 : ℝ) / (q * r) :=
              Eq.trans (Finset.sum_congr rfl fun Q hQ => by rw [hprod j hj Q hQ, Nat.cast_mul])
                (Erdos408.SpareSlot.sum_pairs _ _ fun q r => (1 : ℝ) / (q * r))
            rw [Finset.sum_congr rfl fun p _ => e₁ p, e₂]
            have htop := Erdos408.SpareSlot.pairTop_le hm hj
            rw [Erdos408.SpareSlot.pairTop] at htop
            have hj₁ : (0 : ℝ) ≤ j.1 * mesh x := by positivity
            have hj₂ : (0 : ℝ) ≤ j.2 * mesh x := by positivity
            refine (Erdos408.SpareSlot.stat_one hRx hx0.le hP (u₀ := margin x + j.1 * mesh x)
              (v₀ := margin x + (j.1 + 1) * mesh x) (u₁ := margin x + j.2 * mesh x)
              (v₁ := margin x + (j.2 + 1) * mesh x) (by linarith) (by linarith) (by linarith)
              (fun _ => 1) fun _ => by simp).trans ?_
            gcongr
            exact le_abs_self C) _ fun Q => hB Q.1 Q.2
      have hdisj : (↑(cellPairs₂ x) : Set (ℕ × ℕ)).PairwiseDisjoint (Erdos408.SpareSlot.pairBox x) :=
        fun i _ j _ hij => Finset.disjoint_left.2 fun Q hi hj => by
          obtain ⟨hi₁, hi₂⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hi).1
          obtain ⟨hj₁, hj₂⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hj).1
          exact hij (Prod.ext (eq_of_mem_cell hx.le hi₁ hj₁) (eq_of_mem_cell hx.le hi₂ hj₂))
      have hsig : ∀ z ∈ (cellPairs₂ x).sigma (Erdos408.SpareSlot.pairBox x),
          ∏ q ∈ {z.2.1, z.2.2}, q = z.2.1 * z.2.2 := fun z hz =>
        hprod _ (Finset.mem_sigma.1 hz).1 _ (Finset.mem_sigma.1 hz).2
      rw [Finset.sum_congr rfl fun p _ => (show ∀ p, ∑ Q ∈ region₂ x with Q.1 * Q.2 ∣ p - 1, B Q.1 Q.2 = ∑ z ∈ (cellPairs₂ x).sigma (Erdos408.SpareSlot.pairBox x) with ∏ q ∈ ({z.2.1, z.2.2} : Finset ℕ), q ∣ p - 1, B z.2.1 z.2.2 from fun p =>
        (Erdos408.SpareSlot.sum_biUnion_eq_sum_sigma _ _ hdisj (fun Q => Q.1 * Q.2 ∣ p - 1)
          fun Q => B Q.1 Q.2).trans
          (Finset.sum_congr (Finset.filter_congr fun z hz => by rw [hsig z hz]) fun _ _ => rfl)) p, show ∑ Q ∈ region₂ x, B Q.1 Q.2 / (Q.1 * Q.2) = ∑ z ∈ (cellPairs₂ x).sigma (Erdos408.SpareSlot.pairBox x), B z.2.1 z.2.2 / (∏ q ∈ ({z.2.1, z.2.2} : Finset ℕ), q : ℕ) by
              change ∑ Q ∈ (cellPairs₂ x).biUnion (Erdos408.SpareSlot.pairBox x), B Q.1 Q.2 / (Q.1 * Q.2) = _
              rw [Finset.sum_biUnion hdisj, Finset.sum_sigma]
              exact Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun Q hQ => by
                rw [hprod j hj Q hQ, Nat.cast_mul]]
      refine hcore.trans ?_
      calc _ ≤ (dyadicPrimes x).card * ((20 * |C| + 98) / T ^ 7) := by
            gcongr
            exact Erdos408.SpareSlot.total_error_le hS.one_le (show ((cellPairs₂ x).card : ℝ) ≤ 4 * T ^ 40 by
                have h1 : (J₂ : ℝ) ≤ 1 / mesh x := by
                  rw [le_div_iff₀ hm]; linarith
                have h2 : (J₂ : ℝ) ≤ 2 * T ^ 20 := h1.trans hS.inv_mesh_le
                have h3 : ((cellPairs₂ x).card : ℝ) ≤ J₂ * J₂ := by
                  have : (cellPairs₂ x).card ≤ (Finset.range J₂ ×ˢ Finset.range J₂).card := Finset.card_filter_le _ _
                  rw [Finset.card_product, Finset.card_range] at this
                  exact_mod_cast this
                calc ((cellPairs₂ x).card : ℝ) ≤ J₂ * J₂ := h3
                  _ ≤ 2 * T ^ 20 * (2 * T ^ 20) := by gcongr
                  _ = 4 * T ^ 40 := by ring) le_rfl
        _ = _ := by ring
  refine ⟨max K 0, le_max_right _ _, ?_⟩
  filter_upwards [hK, eventually_two_le_loglog] with x hx hT G M hM hG
  set B : ℕ → ℕ → ℝ := fun q r => if (q, r) ∈ region₂ x then G q r / M else 0
  have h := hx B (by
      intro q r
      by_cases hq : (q, r) ∈ region₂ x
      · simp only [B, hq, ite_true, abs_div, abs_of_pos hM]
        exact (div_le_one hM).2 (hG _ hq)
      grind)
  rw [show ∑ p ∈ dyadicPrimes x, ∑ Q ∈ region₂ x with Q.1 * Q.2 ∣ p - 1, B Q.1 Q.2 = (∑ p ∈ dyadicPrimes x, ∑ Q ∈ region₂ x with Q.1 * Q.2 ∣ p - 1, G Q.1 Q.2) / M by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun Q hQ => by grind, show ∑ Q ∈ region₂ x, B Q.1 Q.2 / (Q.1 * Q.2) = (∑ Q ∈ region₂ x, G Q.1 Q.2 / (Q.1 * Q.2)) / M by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun Q hQ => by grind, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hM, div_le_iff₀ hM] at h
  calc _ ≤ _ := h
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) (show 0 < log (log x) ^ 7 by positivity).le) hM.le
    _ = _ := by ring

/-- The scales used below: eventually `y ≥ 3`, `T⁶ ≥ 1`, `c ≤ L T⁻⁶`, `1 ≤ L T⁻⁶`,
`0 ≤ m ≤ a ≤ 1 / 64` and `T⁻⁷ ≤ T⁻⁶`. -/
private lemma eventually_scales (c) : ∀ᶠ y : ℝ in atTop, 3 ≤ y ∧
    1 ≤ log (log y) ^ 6 ∧ c ≤ log y / log (log y) ^ 6 ∧ 1 ≤ log y / log (log y) ^ 6 ∧
      0 ≤ mesh y ∧ mesh y ≤ margin y ∧ margin y ≤ 1 / 64 ∧
        1 / log (log y) ^ 7 ≤ 1 / log (log y) ^ 6 := by
  filter_upwards [eventually_mul_loglog_pow_le _, eventually_two_le_loglog,
    mesh_le_margin_pow, eventually_ge_atTop 3] with y h1 hT hm hy
  have hT6 : 64 ≤ log (log y) ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num) hT 6
    linarith
  have hT6' : (0 : ℝ) < log (log y) ^ 6 := by linarith
  have hX : max c 1 ≤ log y / log (log y) ^ 6 := (le_div_iff₀ hT6').2 h1
  refine ⟨hy, by linarith, (le_max_left _ _).trans hX, (le_max_right _ _).trans hX,
    by unfold mesh; positivity, hm.1.trans (one_div_le_one_div_of_le hT6' (pow_le_pow_right₀ (by linarith) (by norm_num))), one_div_le_one_div_of_le (by norm_num) hT6, one_div_le_one_div_of_le hT6' (pow_le_pow_right₀ (by linarith) (by norm_num))⟩

/-- Positivity for one prime: `Π log 2y - ∑_p ∑_{q ∈ region₁, q ∣ p - 1} log q ≪ Π L T⁻⁶`,
since `∑_{q ∣ n} log q ≤ log n < log 2y` while the spare-slot statistic and Mertens' first
theorem give `∑_{region₁} log q / q ≥ (1 - 2a - m) L - O(1)`. -/
private lemma first_positivity (hR : RectangleInput) : ∃ K, 0 ≤ K ∧ ∀ᶠ y : ℝ in atTop,
    (dyadicPrimes y).card * log (2 * y) -
        ∑ p ∈ dyadicPrimes y, ∑ q ∈ region₁ y with q ∣ p - 1, log q ≤
      K * (dyadicPrimes y).card * log y / log (log y) ^ 6 := by
  obtain ⟨K₁, hK₁, hS⟩ := spare_slot_one_le hR
  obtain ⟨E, hE0, hE⟩ := mertens_first
  refine ⟨K₁ + 4, by linarith, ?_⟩
  filter_upwards [hS, exists_region₁_eq, eventually_region₁_le, eventually_scales (E + 1)]
    with y hy hex hreg₁ hsc
  obtain ⟨U, hU1, hU2, hreg⟩ := hex
  obtain ⟨hy3, hT6, hEX, hX, hm0, hma, ha, hT7⟩ := hsc
  have hy1 : (1 : ℝ) ≤ y := by linarith
  have hL : 1 ≤ log y := hX.trans (div_le_self (log_nonneg (by linarith)) hT6)
  have ha0 : 0 ≤ margin y := by linarith
  -- the spare-slot statistic with `B q = log q / L`
  have h1 := hy (fun q => log (q : ℝ)) (log y) (by linarith) fun q hq => by
    have hq' := hreg₁ q hq
    rw [abs_of_nonneg (log_natCast_nonneg q)]
    exact log_le_log (by exact_mod_cast hq'.1.pos) hq'.2
  -- Mertens' first theorem on `region₁ = (y^a, y^U]`
  have h2 := hE (y ^ margin y) (y ^ U) (one_le_rpow hy1 ha0)
    (rpow_le_rpow_of_exponent_le hy1 (by linarith))
  rw [← hreg, log_div (by positivity) (by positivity), log_rpow (by linarith),
    log_rpow (by linarith)] at h2
  have h3 := (abs_le.1 h1).1
  have h4 := mul_le_mul_of_nonneg_left (abs_le.1 h2).1
    (Nat.cast_nonneg (α := ℝ) (dyadicPrimes y).card)
  have h5 := mul_le_mul_of_nonneg_left hT7
    (mul_nonneg (mul_nonneg hK₁ (by linarith : (0 : ℝ) ≤ log y))
      (Nat.cast_nonneg (α := ℝ) (dyadicPrimes y).card))
  have haL : margin y * log y = log y / log (log y) ^ 6 := by unfold margin; ring
  have hmL : mesh y * log y ≤ margin y * log y :=
    by gcongr
  have hUL : (1 - U) * log y ≤ (margin y + mesh y) * log y :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hl2 : log (2 * y) = log 2 + log y := log_mul (by norm_num) (by linarith)
  have hl2' : log 2 < 1 := lt_trans log_two_lt_d9 (by norm_num)
  have key : log 2 + log y - (U * log y - margin y * log y - E) ≤
      4 * (log y / log (log y) ^ 6) := by
    linarith
  have h6 := mul_le_mul_of_nonneg_left key (Nat.cast_nonneg (α := ℝ) (dyadicPrimes y).card)
  rw [hl2]
  grind

/-- Positivity for pairs: `Π (log 2y)² - ∑_p ∑_{region₁} (log q)² - ∑_p ∑_{region₂} log q log r
≪ Π L² T⁻⁶`, from the model lower bounds `region₁_square_model` and `region₂_model`. -/
private lemma second_positivity (hR : RectangleInput) : ∃ K, 0 ≤ K ∧ ∀ᶠ y : ℝ in atTop,
    (dyadicPrimes y).card * log (2 * y) ^ 2 -
        ∑ p ∈ dyadicPrimes y, ∑ q ∈ region₁ y with q ∣ p - 1, log q ^ 2 -
        ∑ p ∈ dyadicPrimes y, ∑ Q ∈ region₂ y with Q.1 * Q.2 ∣ p - 1,
          log Q.1 * log Q.2 ≤
      K * (dyadicPrimes y).card * log y ^ 2 / log (log y) ^ 6 := by
  obtain ⟨K₁, hK₁, hS₁⟩ := spare_slot_one_le hR
  obtain ⟨K₂, hK₂, hS₂⟩ := spare_slot_two_le hR
  obtain ⟨C₁, hC₁⟩ := region₁_square_model
  obtain ⟨C₂, hC₂⟩ := region₂_model
  refine ⟨K₁ + K₂ + |C₁| + |C₂| + 7, by positivity, ?_⟩
  filter_upwards [hS₁, hS₂, hC₁, hC₂, eventually_region₁_le, mem_region₂, eventually_scales 0]
    with y h₁ h₂ hm₁ hm₂ hreg₁ hreg₂ hsc
  obtain ⟨hy3, hT6, -, hX, hm0, hma, ha, hT7⟩ := hsc
  have hL : 1 ≤ log y := hX.trans (div_le_self (log_nonneg (by linarith)) hT6)
  have hlog : ∀ q ∈ region₁ y, 0 ≤ log q ∧ log q ≤ log y := fun q hq =>
    ⟨log_natCast_nonneg q, log_le_log (by exact_mod_cast (hreg₁ q hq).1.pos) (hreg₁ q hq).2⟩
  -- the spare-slot statistics with `B q = (log q / L)²` and `B q r = log q log r / L²`
  have hmod' := mul_le_mul_of_nonneg_left (show 1 - 4 * margin y - (|C₁| + |C₂|) * mesh y ≤ ∑ q ∈ region₁ y, (log (q : ℝ) / log y) ^ 2 / q + ∑ Q ∈ region₂ y, log Q.1 / log y * (log Q.2 / log y) / (Q.1 * Q.2) by
      have := add_le_add hm₁ hm₂
      nlinarith [le_abs_self C₁, le_abs_self C₂, sq_nonneg (margin y)]) (sq_nonneg (log y))
  rw [mul_add, ← show ∑ q ∈ region₁ y, log (q : ℝ) ^ 2 / q = log y ^ 2 * ∑ q ∈ region₁ y, (log (q : ℝ) / log y) ^ 2 / q by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by field_simp, ← show ∑ Q ∈ region₂ y, log Q.1 * log Q.2 / (Q.1 * Q.2) = log y ^ 2 * ∑ Q ∈ region₂ y, log Q.1 / log y * (log (Q.2 : ℝ) / log y) / (Q.1 * Q.2) by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun Q _ => by field_simp] at hmod'
  have haL : margin y * log y ^ 2 = log y ^ 2 / log (log y) ^ 6 := by unfold margin; ring
  have hmL : (|C₁| + |C₂|) * (mesh y * log y ^ 2) ≤
      (|C₁| + |C₂|) * (log y ^ 2 / log (log y) ^ 6) :=
    mul_le_mul_of_nonneg_left (haL ▸ mul_le_mul_of_nonneg_right hma (sq_nonneg _))
      (by positivity)
  have hLX : log y ≤ log y ^ 2 / log (log y) ^ 6 := by
    have := mul_le_mul_of_nonneg_left hX (by linarith : 0 ≤ log y)
    rw [mul_one] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  have hl2' : log 2 < 1 := lt_trans log_two_lt_d9 (by norm_num)
  have hl2'' : 0 < log 2 := by positivity
  have hsq : log (2 * y) ^ 2 ≤ log y ^ 2 + 3 * log y := by rw [log_mul (by norm_num) (by linarith)]; nlinarith
  have key : log (2 * y) ^ 2 -
      (∑ q ∈ region₁ y, log q ^ 2 / q +
        ∑ Q ∈ region₂ y, log Q.1 * log Q.2 / (Q.1 * Q.2)) ≤
      (|C₁| + |C₂| + 7) * (log y ^ 2 / log (log y) ^ 6) := by
    nlinarith
  have h6 := mul_le_mul_of_nonneg_left key (Nat.cast_nonneg (α := ℝ) (dyadicPrimes y).card)
  have h7 := mul_le_mul_of_nonneg_left hT7
    (mul_nonneg (mul_nonneg (add_nonneg hK₁ hK₂) (sq_nonneg (log y)))
      (Nat.cast_nonneg (α := ℝ) (dyadicPrimes y).card))
  have e₃ : (K₁ + K₂) * log y ^ 2 * (dyadicPrimes y).card * (1 / log (log y) ^ 7) =
      K₁ * log y ^ 2 * (dyadicPrimes y).card / log (log y) ^ 7 +
        K₂ * log y ^ 2 * (dyadicPrimes y).card / log (log y) ^ 7 := by ring
  rw [show (K₁ + K₂ + |C₁| + |C₂| + 7) * (dyadicPrimes y).card * log y ^ 2 / log (log y) ^ 6 = (dyadicPrimes y).card * ((|C₁| + |C₂| + 7) * (log y ^ 2 / log (log y) ^ 6)) + (K₁ + K₂) * log y ^ 2 * (dyadicPrimes y).card * (1 / log (log y) ^ 6) by ring]
  linarith [(abs_le.1 (h₁ (fun q => log q ^ 2) (log y ^ 2) (by positivity) fun q hq => by
        rw [abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (hlog q hq).1 (hlog q hq).2 2)).1, (abs_le.1 (h₂ (fun q r => log q * log r) (log y ^ 2) (by positivity) fun Q hQ => by
        obtain ⟨hQ1, hQ2, -⟩ := hreg₂ Q hQ
        rw [abs_of_nonneg (mul_nonneg (hlog _ hQ1).1 (hlog _ hQ2).1), sq]
        exact mul_le_mul (hlog _ hQ1).2 (hlog _ hQ2).2 (hlog _ hQ2).1 (by linarith))).1]

/-- The harmonic tail outside `region₁`: if `0 ≤ g q ≤ c log q / q` for primes `q ≤ y`, then
`0 ≤ ∑_{q ≤ y} g q - ∑_{region₁} g q ≪ c L T⁻⁶`, by Mertens' first theorem on `(1, y^a]`
and `(y^U, y]`. -/
private lemma tail_region₁ : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ y : ℝ in atTop, ∀ g : ℕ → ℝ, ∀ c : ℝ,
    0 ≤ c → (∀ q : ℕ, q.Prime → (q : ℝ) ≤ y → 0 ≤ g q ∧ g q ≤ c * (log q / q)) →
      0 ≤ ∑ q ∈ primesIoc 1 y, g q - ∑ q ∈ region₁ y, g q ∧
        ∑ q ∈ primesIoc 1 y, g q - ∑ q ∈ region₁ y, g q ≤
          c * (K * log y / log (log y) ^ 6) := by
  obtain ⟨E, hE0, hE⟩ := mertens_first
  refine ⟨5, by norm_num, ?_⟩
  filter_upwards [exists_region₁_eq, eventually_scales E] with y hex hsc g c hc hg
  obtain ⟨U, hU1, hU2, hreg⟩ := hex
  obtain ⟨hy3, hT6, hEX, hX, hm0, hma, ha, -⟩ := hsc
  have hy1 : (1 : ℝ) ≤ y := by linarith
  have hL : 0 ≤ log y := log_nonneg hy1
  have ha0 : 0 ≤ margin y := by linarith
  have h1 : (1 : ℝ) ≤ y ^ margin y := one_le_rpow hy1 ha0
  have h2 : y ^ margin y ≤ y ^ U := rpow_le_rpow_of_exponent_le hy1 (by linarith)
  have h3 : y ^ U ≤ y := by
    simpa using rpow_le_rpow_of_exponent_le hy1 (show U ≤ 1 by linarith)
  rw [← sum_primesIoc_add _ h1 (h2.trans h3), ← sum_primesIoc_add _ h2 h3, ← hreg]
  -- each piece is a Mertens sum
  have hpiece : ∀ z w : ℝ, 1 ≤ z → z ≤ w → w ≤ y → 0 ≤ ∑ q ∈ primesIoc z w, g q ∧
      ∑ q ∈ primesIoc z w, g q ≤ c * (log (w / z) + E) := by
    intro z w hz hzw hw
    have hmem : ∀ q ∈ primesIoc z w, q.Prime ∧ (q : ℝ) ≤ y := fun q hq => by
      obtain ⟨hp, -, hq⟩ := mem_primesIoc.1 hq
      grind
    refine ⟨Finset.sum_nonneg fun q hq => (hg q (hmem q hq).1 (hmem q hq).2).1, ?_⟩
    calc ∑ q ∈ primesIoc z w, g q ≤ ∑ q ∈ primesIoc z w, c * (log (q : ℝ) / q) :=
          Finset.sum_le_sum fun q hq => (hg q (hmem q hq).1 (hmem q hq).2).2
      _ = c * ∑ q ∈ primesIoc z w, log (q : ℝ) / q := (Finset.mul_sum _ _ _).symm
      _ ≤ c * (log (w / z) + E) :=
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 (hE z w hz hzw)).2]) hc
  obtain ⟨hA0, hA⟩ := hpiece 1 (y ^ margin y) le_rfl h1 (h2.trans h3)
  obtain ⟨hB0, hB⟩ := hpiece (y ^ U) y (h1.trans h2) h3 le_rfl
  rw [div_one, log_rpow (by linarith)] at hA
  rw [log_div (by positivity) (by positivity), log_rpow (by linarith)] at hB
  have haL : margin y * log y = log y / log (log y) ^ 6 := by unfold margin; ring
  have hmL : mesh y * log y ≤ margin y * log y := mul_le_mul_of_nonneg_right hma hL
  have hUL : (1 - U) * log y ≤ (margin y + mesh y) * log y :=
    mul_le_mul_of_nonneg_right (by linarith) hL
  have key : margin y * log y + E + (log y - U * log y + E) ≤
      5 * log y / log (log y) ^ 6 := by
    grind
  refine ⟨by linarith, ?_⟩
  calc _ = ∑ q ∈ primesIoc 1 (y ^ margin y), g q + ∑ q ∈ primesIoc (y ^ U) y, g q := by ring
    _ ≤ c * (margin y * log y + E) + c * (log y - U * log y + E) := add_le_add hA hB
    _ = c * (margin y * log y + E + (log y - U * log y + E)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key hc

/-- `D(y)` as a sum over the ordered pairs of distinct primes `q, r ≤ y` with `q r ≤ y`. -/
private lemma harmonicFPair_eq_sum_pairs (y) : harmonicFPair y =
    ∑ Q ∈ (primesIoc 1 y ×ˢ primesIoc 1 y).filter
        (fun Q => Q.1 ≠ Q.2 ∧ (Q.1 * Q.2 : ℕ) ≤ y),
      (F Q.1 : ℝ) * F Q.2 / (Q.1 * Q.2) := by
  unfold harmonicFPair
  refine (Finset.sum_finset_product' _ _ _ fun Q => ?_).symm
  obtain ⟨q, r⟩ := Q
  simp only [Finset.mem_filter, Finset.mem_product, mem_primesIoc (y := 1) (z := y)]
  constructor
  · rintro ⟨⟨⟨hq, hq1, hqy⟩, hr, hr1, hry⟩, hne, hqr⟩
    refine ⟨⟨hq, hq1, hqy⟩, mem_primesIoc.2 ⟨hr, hr1, ?_⟩, Ne.symm hne⟩
    rw [le_div_iff₀ (by linarith)]
    grind
  · rintro ⟨⟨hq, hq1, hqy⟩, hr', hne⟩
    obtain ⟨hr, hr1, hry⟩ := mem_primesIoc.1 hr'
    rw [le_div_iff₀ (by linarith)] at hry
    refine ⟨⟨⟨hq, hq1, hqy⟩, hr, hr1, by nlinarith⟩, Ne.symm hne, ?_⟩
    push_cast
    linarith

/-- Eventually, for every prime `p` of the dyad, `F p = F n` with `n = p - 1 ≠ 0`,
`log n ≤ log 2y`, the primes of `region₁` dividing `n` are prime divisors of `n`, and the pairs
of `region₂` dividing `n` are pairs of distinct such primes. -/
private lemma eventually_dyadicPrimes : ∀ᶠ y : ℝ in atTop, ∀ p ∈ dyadicPrimes y,
    (F p : ℝ) = F (p - 1) ∧ p - 1 ≠ 0 ∧ log (p - 1 : ℕ) ≤ log (2 * y) ∧
      (∀ q ∈ (region₁ y).filter (· ∣ p - 1), q.Prime ∧ q ∣ p - 1) ∧
        (region₂ y).filter (fun Q => Q.1 * Q.2 ∣ p - 1) ⊆
          ((region₁ y).filter (· ∣ p - 1)).offDiag := by
  filter_upwards [eventually_region₁_le, mem_region₂, eventually_ge_atTop 3]
    with y hreg₁ hreg₂ hy3 p hp
  rw [dyadicPrimes_eq_primesIoc] at hp
  obtain ⟨hpp, hyp, hp2y⟩ := mem_primesIoc.1 hp
  have hp3 : 3 < p := by exact_mod_cast hy3.trans_lt hyp
  refine ⟨by exact_mod_cast F_prime_of_ne_two hpp (by omega), by omega, ?_, fun q hq => ?_,
    fun Q hQ => ?_⟩
  · have : 3 < p := by exact_mod_cast hp3
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    exact log_le_log (by linarith) (by linarith)
  · grind
  · obtain ⟨hQ, hd⟩ := Finset.mem_filter.1 hQ
    obtain ⟨hQ1, hQ2, hne, -⟩ := hreg₂ Q hQ
    exact Finset.mem_offDiag.2 ⟨Finset.mem_filter.2 ⟨hQ1, (dvd_mul_right _ _).trans hd⟩,
      Finset.mem_filter.2 ⟨hQ2, (dvd_mul_left _ _).trans hd⟩, hne⟩

variable (hR : RectangleInput)
include hR

/-- The second dyadic moment: `|∑_p F(p)² - Π (C(y) + D(y))| ≪ Π L² T⁻⁶`. -/
private lemma second_moment : ∃ K, 0 ≤ K ∧ ∀ᶠ y : ℝ in atTop,
    |∑ p ∈ dyadicPrimes y, (F p : ℝ) ^ 2 -
        (dyadicPrimes y).card * (harmonicFSq y + harmonicFPair y)| ≤
      K * (dyadicPrimes y).card * log y ^ 2 / log (log y) ^ 6 := by
  obtain ⟨K₁, hK₁, hS₁⟩ := spare_slot_one_le hR
  obtain ⟨K₂, hK₂, hS₂⟩ := spare_slot_two_le hR
  obtain ⟨KP, hKP, hP₁⟩ := first_positivity hR
  obtain ⟨KQ, hKQ, hP₂⟩ := second_positivity hR
  obtain ⟨KT, hKT, hT₁⟩ := tail_region₁
  obtain ⟨KD, hKD, hT₂⟩ := show ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ y : ℝ in atTop, 0 ≤ harmonicFPair y - ∑ Q ∈ region₂ y, (F Q.1 : ℝ) * F Q.2 / (Q.1 * Q.2) ∧ harmonicFPair y - ∑ Q ∈ region₂ y, (F Q.1 : ℝ) * F Q.2 / (Q.1 * Q.2) ≤ K * log y ^ 2 / log (log y) ^ 6 by
      obtain ⟨E, hE0, hE⟩ := mertens_first
      refine ⟨72, by norm_num, ?_⟩
      filter_upwards [mem_region₂, mem_region₂_of_mul_le, eventually_region₁_le,
        eventually_scales E] with y hreg₂ hmul hreg₁ hsc
      obtain ⟨hy3, hT6, hEX, hX, hm0, hma, ha, -⟩ := hsc
      have hy1 : (1 : ℝ) ≤ y := by linarith
      have hL : 0 ≤ log y := log_nonneg hy1
      have ha0 : 0 ≤ margin y := by linarith
      set a := margin y with ha_def
      set m := mesh y
      set c := 1 - a - 3 * m with hc_def
      have hya : (1 : ℝ) ≤ y ^ a := one_le_rpow hy1 ha0
      have hyay : y ^ a ≤ y := by
        simpa using rpow_le_rpow_of_exponent_le hy1 (show a ≤ 1 by linarith)
      have hyc : y ^ c ≤ y := by
        simpa using rpow_le_rpow_of_exponent_le hy1 (show c ≤ 1 by linarith)
      have hyc0 : 0 < y ^ c := by positivity
      set P := primesIoc 1 y
      have hP : ∀ q, q ∈ P ↔ q.Prime ∧ 1 < (q : ℝ) ∧ (q : ℝ) ≤ y := fun q => mem_primesIoc
      have hPa : ∀ q, q ∈ primesIoc 1 (y ^ a) ↔ q.Prime ∧ 1 < (q : ℝ) ∧ (q : ℝ) ≤ y ^ a :=
        fun q => mem_primesIoc
      set PP := (P ×ˢ P).filter fun Q => Q.1 ≠ Q.2 ∧ ((Q.1 * Q.2 : ℕ) : ℝ) ≤ y
      have hPP : ∀ Q, Q ∈ PP ↔ Q.1 ∈ P ∧ Q.2 ∈ P ∧ Q.1 ≠ Q.2 ∧ ((Q.1 * Q.2 : ℕ) : ℝ) ≤ y :=
        fun Q => by simp only [PP, Finset.mem_filter, Finset.mem_product, and_assoc]
      have hsub : region₂ y ⊆ PP := by
        intro Q hQ
        obtain ⟨hQ1, hQ2, hne, -, -, hQ⟩ := hreg₂ Q hQ
        have hya' : y ^ (1 - a) ≤ y := by
          simpa using rpow_le_rpow_of_exponent_le hy1 (show 1 - a ≤ 1 by linarith)
        grind
      rw [harmonicFPair_eq_sum_pairs, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
      set h : ℕ × ℕ → ℝ := fun Q => 4 * (log (Q.1 : ℝ) / Q.1 * (log (Q.2 : ℝ) / Q.2)) with hh
      have hh0 : ∀ Q, 0 ≤ h Q := fun Q => by
        positivity
      set Sa := primesIoc 1 (y ^ a) ×ˢ P
      set Sb := P ×ˢ primesIoc 1 (y ^ a)
      set Sc := (P ×ˢ P).filter fun Q => y ^ c < ((Q.1 * Q.2 : ℕ) : ℝ) ∧ ((Q.1 * Q.2 : ℕ) : ℝ) ≤ y
      have hSc : ∑ Q ∈ Sc, h Q ≤ 4 * ((∑ q ∈ P, log (q : ℝ) / q) * ((1 - c) * log y + E)) := by
        rw [Finset.sum_finset_product Sc P
          (fun q => P.filter fun r => y ^ c < ((q * r : ℕ) : ℝ) ∧ ((q * r : ℕ) : ℝ) ≤ y)
          (fun Q => by simp only [Sc, Finset.mem_filter, Finset.mem_product]; tauto),
          Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_le_sum fun q hq => ?_
        simp only [h]
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        have := log_natCast_nonneg q
        have := mul_le_mul_of_nonneg_left ((show ∀ q ∈ P, ∑ r ∈ P with y ^ c < ((q * r : ℕ) : ℝ) ∧ ((q * r : ℕ) : ℝ) ≤ y, log r / r ≤ (1 - c) * log y + E by
            intro q hq
            obtain ⟨-, hq1, hqy⟩ := (hP q).1 hq
            have hq0 : (0 : ℝ) < q := by linarith
            have hsub' : P.filter fun r => y ^ c < ((q * r : ℕ) : ℝ) ∧ ((q * r : ℕ) : ℝ) ≤ y ⊆
                primesIoc (max 1 (y ^ c / q)) (y / q) := by
              intro r hr
              obtain ⟨hr, hcr, hry⟩ := Finset.mem_filter.1 hr
              obtain ⟨hrp, hr1, -⟩ := (hP r).1 hr
              push_cast at hcr hry
              refine mem_primesIoc.2 ⟨hrp, max_lt hr1 ?_, ?_⟩
              · rw [div_lt_iff₀ hq0]; linarith
              · rw [le_div_iff₀ hq0]; linarith
            have hM := (abs_le.1 (hE _ _ (le_max_left _ _) (max_le ((le_div_iff₀ hq0).2 (by linarith)) (div_le_div_of_nonneg_right hyc hq0.le)))).2
            have hlog : log (y / q / max 1 (y ^ c / q)) ≤ (1 - c) * log y := by
              calc _ ≤ _ :=
                    log_le_log (div_pos (by positivity) (lt_of_lt_of_le one_pos (le_max_left _ _))) (div_le_div_of_nonneg_left (by positivity) (by positivity) (le_max_right _ _))
                _ = _ := by
                  rw [show y / q / (y ^ c / q) = y / y ^ c by field_simp, log_div (by positivity) hyc0.ne', log_rpow (by linarith)]
                  ring
            calc _ ≤ ∑ r ∈ primesIoc (max 1 (y ^ c / q)) (y / q), log (r : ℝ) / r :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub' fun r _ _ => by
                    positivity
              _ ≤ _ := by linarith) q hq)
          (by positivity : (0 : ℝ) ≤ log (q : ℝ) / q)
        linarith
      have hunion : ∀ s t : Finset (ℕ × ℕ), ∑ Q ∈ s ∪ t, h Q ≤ ∑ Q ∈ s, h Q + ∑ Q ∈ t, h Q :=
        fun s t => by
          rw [← Finset.sum_union_inter]
          linarith [Finset.sum_nonneg fun Q (_ : Q ∈ s ∩ t) => hh0 Q]
      have htot : ∑ Q ∈ PP \ region₂ y, (F Q.1 : ℝ) * F Q.2 / (Q.1 * Q.2) ≤
          ∑ Q ∈ Sa, h Q + ∑ Q ∈ Sb, h Q + ∑ Q ∈ Sc, h Q :=
        calc _ ≤ _ := Finset.sum_le_sum (by
            intro Q hQ
            obtain ⟨hQ1, hQ2, -⟩ := (hPP Q).1 (Finset.mem_sdiff.1 hQ).1
            have h1 := F_le_two_mul_log ((hP _).1 hQ1).1.ne_zero
            have h2 := F_le_two_mul_log ((hP _).1 hQ2).1.ne_zero
            have h1' : (F Q.1 : ℝ) / Q.1 ≤ 2 * log (Q.1 : ℝ) / Q.1 :=
              by gcongr
            have h2' : (F Q.2 : ℝ) / Q.2 ≤ 2 * log (Q.2 : ℝ) / Q.2 :=
              by gcongr
            have := mul_le_mul h1' h2' (by positivity)
              (div_nonneg (by positivity) (Nat.cast_nonneg _))
            calc (F Q.1 : ℝ) * F Q.2 / (Q.1 * Q.2) = (F Q.1 : ℝ) / Q.1 * (F Q.2 / Q.2) := by
                  ring
              _ ≤ 2 * log (Q.1 : ℝ) / Q.1 * (2 * log (Q.2 : ℝ) / Q.2) := this
              _ = h Q := by ring)
          _ ≤ _ :=
            Finset.sum_le_sum_of_subset_of_nonneg (show PP \ region₂ y ⊆ Sa ∪ Sb ∪ Sc by
                intro Q hQ
                obtain ⟨hQP, hQ2⟩ := Finset.mem_sdiff.1 hQ
                obtain ⟨hq, hr, hne, hqr⟩ := (hPP Q).1 hQP
                simp only [Finset.mem_union, Sa, Sb, Sc, Finset.mem_product, Finset.mem_filter]
                by_cases hqa : (Q.1 : ℝ) ≤ y ^ a
                · exact Or.inl (Or.inl ⟨(hPa _).2 ⟨((hP _).1 hq).1, ((hP _).1 hq).2.1, hqa⟩, hr⟩)
                by_cases hra : (Q.2 : ℝ) ≤ y ^ a
                · exact Or.inl (Or.inr ⟨hq, (hPa _).2 ⟨((hP _).1 hr).1, ((hP _).1 hr).2.1, hra⟩⟩)
                by_cases hc : ((Q.1 * Q.2 : ℕ) : ℝ) ≤ y ^ c
                · exact absurd (hmul Q.1 Q.2 ((hP _).1 hq).1 ((hP _).1 hr).1 hne (not_le.1 hqa)
                    (not_le.1 hra) hc) hQ2
                grind) fun Q _ _ => hh0 Q
          _ ≤ _ := by linarith [hunion (Sa ∪ Sb) Sc, hunion Sa Sb]
      refine ⟨Finset.sum_nonneg fun Q _ => by positivity, htot.trans ?_⟩
      set X := log y / log (log y) ^ 6 with hX_def
      have haL : a * log y = X := by rw [ha_def]; unfold margin; ring
      have hE1 : a * log y + E ≤ 2 * X := by linarith
      obtain ⟨hMP0, hMP1⟩ := show 0 ≤ ∑ q ∈ P, log (q : ℝ) / q ∧ ∑ q ∈ P, log (q : ℝ) / q ≤ log y + E by
          refine ⟨Finset.sum_nonneg fun q _ => by positivity, ?_⟩
          have := (abs_le.1 (hE 1 y le_rfl hy1)).2
          grind
      obtain ⟨hMa0, hMa1⟩ := show 0 ≤ ∑ q ∈ primesIoc 1 (y ^ a), log (q : ℝ) / q ∧ ∑ q ∈ primesIoc 1 (y ^ a), log (q : ℝ) / q ≤ a * log y + E by
          refine ⟨Finset.sum_nonneg fun q _ => by positivity, ?_⟩
          have := (abs_le.1 (hE 1 (y ^ a) le_rfl hya)).2
          rw [div_one, log_rpow (by linarith)] at this
          linarith
      rw [show ∑ Q ∈ Sa, h Q = 4 * ((∑ q ∈ primesIoc 1 (y ^ a), log (q : ℝ) / q) * ∑ r ∈ P, log r / r) by
          rw [Finset.sum_product, Finset.sum_mul_sum, Finset.mul_sum]
          simp_rw [Finset.mul_sum, h], show ∑ Q ∈ Sb, h Q = 4 * ((∑ q ∈ P, log (q : ℝ) / q) * ∑ r ∈ primesIoc 1 (y ^ a), log r / r) by
          rw [Finset.sum_product, Finset.sum_mul_sum, Finset.mul_sum]
          simp_rw [Finset.mul_sum, h], show 72 * log y ^ 2 / log (log y) ^ 6 = 72 * (log y * X) by ring]
      nlinarith [haL ▸ mul_le_mul_of_nonneg_right hma hL, div_le_self hL hT6, mul_le_mul hMa1 hMP1 hMP0 (by linarith), mul_le_mul_of_nonneg_left hE1 (by linarith : (0 : ℝ) ≤ log y + E), mul_le_mul_of_nonneg_right hMP1 (by linarith)]
  refine ⟨16 * KP + 4 * KQ + 4 * K₁ + 4 * K₂ + 4 * KT + KD, by positivity, ?_⟩
  filter_upwards [hS₁, hS₂, hP₁, hP₂, hT₁, hT₂, eventually_region₁_le, mem_region₂,
    eventually_dyadicPrimes, eventually_scales 0]
    with y h₁ h₂ hp₁ hp₂ ht₁ ht₂ hreg₁ hreg₂ hp hsc
  obtain ⟨hy3, hT6, -, hX, -, -, -, hT7⟩ := hsc
  have hL : 1 ≤ log y := hX.trans (div_le_self (log_nonneg (by linarith)) hT6)
  have hF2 : ∀ q ∈ region₁ y, 0 ≤ (F q : ℝ) ∧ (F q : ℝ) ≤ 2 * log y := fun q hq =>
    ⟨Nat.cast_nonneg _, (F_le_two_mul_log (hreg₁ q hq).1.ne_zero).trans
      (by linarith [log_le_log (by exact_mod_cast (hreg₁ q hq).1.pos) (hreg₁ q hq).2])⟩
  have hN0 : 0 ≤ ((dyadicPrimes y).card : ℝ) := Nat.cast_nonneg _
  have hZ₁ : 0 ≤ ((dyadicPrimes y).card : ℝ) * log y / log (log y) ^ 6 := by positivity
  have hZ₂ : 0 ≤ ((dyadicPrimes y).card : ℝ) * log y ^ 2 / log (log y) ^ 6 := by positivity
  have hl2 : log (2 * y) = log 2 + log y := log_mul (by norm_num) (by linarith)
  have hl2' : log 2 < 1 := lt_trans log_two_lt_d9 (by norm_num)
  have hℓ : log (2 * y) ≤ 2 * log y := by linarith
  -- the per-prime inequalities
  have hpF2 : ∀ p ∈ dyadicPrimes y,
      0 ≤ F p ^ 2 - ∑ q ∈ region₁ y with q ∣ p - 1, (F q : ℝ) ^ 2 -
          ∑ Q ∈ region₂ y with Q.1 * Q.2 ∣ p - 1, (F Q.1 : ℝ) * F Q.2 ∧
        F p ^ 2 - ∑ q ∈ region₁ y with q ∣ p - 1, (F q : ℝ) ^ 2 -
            ∑ Q ∈ region₂ y with Q.1 * Q.2 ∣ p - 1, (F Q.1 : ℝ) * F Q.2 ≤
          4 * (2 * log (2 * y) * (log (2 * y) - ∑ q ∈ region₁ y with q ∣ p - 1, log (q : ℝ)) +
            (log (2 * y) ^ 2 - ∑ q ∈ region₁ y with q ∣ p - 1, log (q : ℝ) ^ 2 -
              ∑ Q ∈ region₂ y with Q.1 * Q.2 ∣ p - 1, log Q.1 * log Q.2)) := by
    intro p hp'
    obtain ⟨hFp, hn, hℓp, hA, hRA⟩ := hp p hp'
    rw [hFp]
    exact sq_sub_sum_le hn hA hRA hℓp
  have hsW := Finset.sum_nonneg (show ∀ p ∈ dyadicPrimes y, 0 ≤ log (2 * y) - ∑ q ∈ region₁ y with q ∣ p - 1, log (q : ℝ) by
      intro p hp'
      obtain ⟨hFp, hn, hℓp, hA, -⟩ := hp p hp'
      have := F_sub_sum_le hn hA hℓp
      linarith)
  have hsF2 := Finset.sum_le_sum fun p hp' => (hpF2 p hp').2
  have hsF20 := Finset.sum_nonneg fun p hp' => (hpF2 p hp').1
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul] at hsW hsF2 hsF20
  -- `ℓ (Π ℓ - ∑∑ log q) ≤ 2 L · KP Z₁`
  have s₂ := h₁ (fun q => (F q : ℝ) ^ 2) (4 * log y ^ 2) (by positivity) fun q hq => by
    rw [abs_of_nonneg (by positivity)]
    calc (F q : ℝ) ^ 2 ≤ _ := pow_le_pow_left₀ (hF2 q hq).1 (hF2 q hq).2 2
      _ = 4 * log y ^ 2 := by ring
  have s₃ := h₂ (fun q r => (F q : ℝ) * F r) (4 * log y ^ 2) (by positivity) fun Q hQ => by
    obtain ⟨hQ1, hQ2, -⟩ := hreg₂ Q hQ
    rw [abs_of_nonneg (mul_nonneg (hF2 _ hQ1).1 (hF2 _ hQ2).1)]
    calc _ ≤ _ :=
          mul_le_mul (hF2 _ hQ1).2 (hF2 _ hQ2).2 (hF2 _ hQ2).1 (by linarith)
      _ = _ := by ring
  have t₂ := ht₁ (fun q => (F q : ℝ) ^ 2 / q) (4 * log y) (by linarith) fun q hq hqy =>
    ⟨by positivity, by
      have h1 := F_le_two_mul_log hq.ne_zero
      have h2 : log (q : ℝ) ≤ log y := log_le_log (by exact_mod_cast hq.pos) hqy
      have h3 := log_natCast_nonneg q
      rw [mul_div_assoc', div_le_div_iff_of_pos_right (by exact_mod_cast hq.pos)]
      calc _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
        _ = 4 * log q * log q := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h3⟩
  beta_reduce at s₂ s₃ t₂
  have f₁ : K₁ * (4 * log y ^ 2) * (dyadicPrimes y).card / log (log y) ^ 7 ≤
      4 * K₁ * ((dyadicPrimes y).card * log y ^ 2 / log (log y) ^ 6) := by
    have := mul_le_mul_of_nonneg_left hT7
      (by positivity : 0 ≤ 4 * K₁ * ((dyadicPrimes y).card * log y ^ 2))
    calc _ = 4 * K₁ * ((dyadicPrimes y).card * log y ^ 2) * (1 / log (log y) ^ 7) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have f₂ : K₂ * (4 * log y ^ 2) * (dyadicPrimes y).card / log (log y) ^ 7 ≤
      4 * K₂ * ((dyadicPrimes y).card * log y ^ 2 / log (log y) ^ 6) := by
    have := mul_le_mul_of_nonneg_left hT7
      (by positivity : 0 ≤ 4 * K₂ * ((dyadicPrimes y).card * log y ^ 2))
    calc _ = 4 * K₂ * ((dyadicPrimes y).card * log y ^ 2) * (1 / log (log y) ^ 7) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  rw [show KQ * (dyadicPrimes y).card * log y ^ 2 / log (log y) ^ 6 = KQ * ((dyadicPrimes y).card * log y ^ 2 / log (log y) ^ 6) by ring] at hp₂
  unfold harmonicFSq
  rw [show (16 * KP + 4 * KQ + 4 * K₁ + 4 * K₂ + 4 * KT + KD) * (dyadicPrimes y).card * log y ^ 2 / log (log y) ^ 6 = (16 * KP + 4 * KQ + 4 * K₁ + 4 * K₂ + 4 * KT + KD) * ((dyadicPrimes y).card * log y ^ 2 / log (log y) ^ 6) by ring, abs_le]
  constructor
  · linarith only [hsF20, (abs_le.1 s₂).1, (abs_le.1 s₃).1, f₁, f₂, mul_le_mul_of_nonneg_left t₂.2 hN0, show ((dyadicPrimes y).card : ℝ) * (4 * log y * (KT * log y / log (log y) ^ 6)) = 4 * KT * ((dyadicPrimes y).card * log y ^ 2 / log (log y) ^ 6) by ring, mul_le_mul_of_nonneg_left ht₂.2 hN0, show ((dyadicPrimes y).card : ℝ) * (KD * log y ^ 2 / log (log y) ^ 6) = KD * ((dyadicPrimes y).card * log y ^ 2 / log (log y) ^ 6) by ring, mul_nonneg hKP hZ₂, mul_nonneg hKQ hZ₂]
  · linarith only [hsF2, mul_le_mul hℓ hp₁ hsW (by linarith), show 2 * log y * (KP * (dyadicPrimes y).card * log y / log (log y) ^ 6) = 2 * KP * ((dyadicPrimes y).card * log y ^ 2 / log (log y) ^ 6) by ring, hp₂, (abs_le.1 s₂).2, (abs_le.1 s₃).2, f₁, f₂, mul_nonneg hN0 t₂.1, mul_nonneg hN0 ht₂.1, mul_nonneg hKT hZ₂, mul_nonneg hKD hZ₂]

/-- Under `RectangleInput`, the dyadic prime moments of `F` match the harmonic
sums: `∑_{x < p ≤ 2x} F p = Π_x (B(x) + O(L T⁻⁶))` and
`∑_{x < p ≤ 2x} F(p)² = Π_x (C(x) + D(x) + O(L² T⁻⁶))`. -/
theorem dyadic_moments : ∃ K, ∀ᶠ y : ℝ in Filter.atTop,
    |∑ p ∈ dyadicPrimes y, (F p : ℝ) - (dyadicPrimes y).card * harmonicF y| ≤
        K * (dyadicPrimes y).card * Real.log y / Real.log (Real.log y) ^ 6 ∧
      |∑ p ∈ dyadicPrimes y, (F p : ℝ) ^ 2 -
          (dyadicPrimes y).card * (harmonicFSq y + harmonicFPair y)| ≤
        K * (dyadicPrimes y).card * Real.log y ^ 2 / Real.log (Real.log y) ^ 6 := by
  obtain ⟨K₁, hK₁, h₁⟩ := show ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ y : ℝ in atTop, |∑ p ∈ dyadicPrimes y, (F p : ℝ) - (dyadicPrimes y).card * harmonicF y| ≤ K * (dyadicPrimes y).card * log y / log (log y) ^ 6 by
      obtain ⟨K₁, hK₁, hS₁⟩ := spare_slot_one_le hR
      obtain ⟨KP, hKP, hP₁⟩ := first_positivity hR
      obtain ⟨KT, hKT, hT₁⟩ := tail_region₁
      refine ⟨2 * KP + 2 * K₁ + 2 * KT, by positivity, ?_⟩
      filter_upwards [hS₁, hP₁, hT₁, eventually_region₁_le, eventually_dyadicPrimes,
        eventually_scales 0] with y h₁ hp₁ ht₁ hreg₁ hp hsc
      obtain ⟨hy3, hT6, -, hX, -, -, -, hT7⟩ := hsc
      have hL : 1 ≤ log y := hX.trans (div_le_self (log_nonneg (by linarith)) hT6)
      have hF2 : ∀ q ∈ region₁ y, 0 ≤ (F q : ℝ) ∧ (F q : ℝ) ≤ 2 * log y := fun q hq =>
        ⟨Nat.cast_nonneg _, (F_le_two_mul_log (hreg₁ q hq).1.ne_zero).trans
          (by linarith [log_le_log (by exact_mod_cast (hreg₁ q hq).1.pos) (hreg₁ q hq).2])⟩
      have hN0 : 0 ≤ ((dyadicPrimes y).card : ℝ) := Nat.cast_nonneg _
      have hpF : ∀ p ∈ dyadicPrimes y,
          0 ≤ (F p : ℝ) - ∑ q ∈ region₁ y with q ∣ p - 1, (F q : ℝ) ∧
            (F p : ℝ) - ∑ q ∈ region₁ y with q ∣ p - 1, (F q : ℝ) ≤
              2 * (log (2 * y) - ∑ q ∈ region₁ y with q ∣ p - 1, log q) := by
        intro p hp'
        obtain ⟨hFp, hn, hℓp, hA, -⟩ := hp p hp'
        rw [hFp]
        exact F_sub_sum_le hn hA hℓp
      have hsF := Finset.sum_le_sum fun p hp' => (hpF p hp').2
      have hsF0 := Finset.sum_nonneg fun p hp' => (hpF p hp').1
      simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsF hsF0
      have s₁ := h₁ (fun q => (F q : ℝ)) (2 * log y) (by linarith) fun q hq => by
        rw [abs_of_nonneg (hF2 q hq).1]; exact (hF2 q hq).2
      have t₁ := ht₁ (fun q => (F q : ℝ) / q) 2 (by norm_num) fun q hq _ =>
        ⟨by positivity, by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (F_le_two_mul_log hq.ne_zero) (Nat.cast_nonneg _)⟩
      beta_reduce at s₁ t₁
      have e₁ : K₁ * (2 * log y) * (dyadicPrimes y).card / log (log y) ^ 7 ≤
          2 * K₁ * ((dyadicPrimes y).card * log y / log (log y) ^ 6) := by
        have := mul_le_mul_of_nonneg_left hT7
          (by positivity : 0 ≤ 2 * K₁ * ((dyadicPrimes y).card * log y))
        calc _ = 2 * K₁ * ((dyadicPrimes y).card * log y) * (1 / log (log y) ^ 7) := by ring
          _ ≤ _ := this
          _ = _ := by ring
      have e₂ : KP * (dyadicPrimes y).card * log y / log (log y) ^ 6 =
          KP * ((dyadicPrimes y).card * log y / log (log y) ^ 6) := by ring
      have e₃ := mul_le_mul_of_nonneg_left t₁.2 hN0
      have e₅ : (2 * KP + 2 * K₁ + 2 * KT) * (dyadicPrimes y).card * log y / log (log y) ^ 6 =
          (2 * KP + 2 * K₁ + 2 * KT) * ((dyadicPrimes y).card * log y / log (log y) ^ 6) := by
        ring
      rw [e₂] at hp₁
      unfold harmonicF
      rw [e₅, abs_le]
      constructor
      · linarith only [hsF0, (abs_le.1 s₁).1, e₁, e₃, show (dyadicPrimes y).card * (2 * (KT * log y / log (log y) ^ 6)) = 2 * KT * ((dyadicPrimes y).card * log y / log (log y) ^ 6) by ring, mul_nonneg hKP (by positivity : (0 : ℝ) ≤
            (dyadicPrimes y).card * log y / log (log y) ^ 6)]
      · linarith only [hsF, hp₁, (abs_le.1 s₁).2, e₁, mul_nonneg hN0 t₁.1, mul_nonneg hKT (by positivity : (0 : ℝ) ≤
            (dyadicPrimes y).card * log y / log (log y) ^ 6)]
  obtain ⟨K₂, hK₂, h₂⟩ := second_moment hR
  refine ⟨K₁ + K₂, ?_⟩
  filter_upwards [h₁, h₂, eventually_scales 0] with y h₁ h₂ hsc
  obtain ⟨hy3, hT6, -⟩ := hsc
  have hL : 0 ≤ log y := log_nonneg (by linarith)
  constructor
  · calc _ ≤ _ := h₁
      _ ≤ _ := by
        have := mul_nonneg hK₂ (show 0 ≤ (dyadicPrimes y).card * log y / log (log y) ^ 6 by positivity)
        grind
  · calc _ ≤ _ := h₂
      _ ≤ _ := by
        have := mul_nonneg hK₁ (show 0 ≤ (dyadicPrimes y).card * log y ^ 2 / log (log y) ^ 6 by positivity)
        grind
