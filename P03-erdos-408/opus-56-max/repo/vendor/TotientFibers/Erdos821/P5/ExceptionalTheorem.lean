module

public import Erdos821.P5.MomentNumerics

public section

open Filter

namespace Erdos821.Blueprint.Analytic

open Erdos821.P5Core

/-- §4 exceptional unit intervals, proved from the growing prime moment. -/
theorem exceptional_times (a b A : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in atTop, ∀ (Y P Tmax : ℝ)
      (s : Finset ℕ) (coeff : ℕ → ℂ),
      x ^ (1 / 2 : ℝ) ≤ Y → Y ≤ x ^ (2 : ℕ) → 0 ≤ Tmax → Tmax ≤ Y →
      Real.exp (L x ^ a) / 2 ≤ P → P ≤ Real.exp (L x ^ b) →
      (∀ p ∈ s, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P) →
      (∀ p ∈ s, ‖coeff p‖ ≤ 1) →
      (occupied s coeff (L x ^ (-A)) Tmax).Finite ∧
      ((occupied s coeff (L x ^ (-A)) Tmax).ncard : ℝ) ≤
        Real.exp (K * (L x ^ b + L x ^ (1 - a) * Real.log (L x))) := by
  classical
  obtain ⟨C, hC, hcount⟩ := show ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ℕ) (b : ℕ → ℂ) (m : ℕ) (P δ Tmax Y : ℝ), 1 ≤ P → 0 < δ → 0 ≤ Tmax → Tmax ≤ Y → 1 ≤ Y → ((s.sup id ^ m : ℕ) : ℝ) ≤ Y → (∀ p ∈ s, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P) → (∀ p ∈ s, ‖b p‖ ≤ 1) → ((occupied s b δ Tmax).ncard : ℝ) ≤ C * Y * (1 + Real.log (2 * Y)) ^ 3 * Nat.factorial m * (3 / P) ^ m / δ ^ (2 * m) by
      classical
      obtain ⟨K, hK, hcount⟩ := show ∃ K : ℝ, 0 < K ∧ ∀ (s : Finset ℕ) (b : ℕ → ℂ) (m : ℕ) (δ Tmax : ℝ), (∀ p ∈ s, p.Prime) → 0 ≤ δ → 0 ≤ Tmax → ((occupied s b δ Tmax).ncard : ℝ) * δ ^ (2 * m) ≤ 3 * K * (2 * Tmax + 1 + (s.sup id ^ m : ℕ) * Real.log (2 * (s.sup id ^ m : ℕ))) * Real.log (2 * (s.sup id ^ m : ℕ)) ^ 2 * Nat.factorial m * (∑ p ∈ s, ‖b p‖ ^ 2 / (p : ℝ) ^ 2) ^ m by
          classical
          obtain ⟨K, hK, hmean⟩ := show ∃ K : ℝ, 0 < K ∧ ∀ (s : Finset ℕ) (b : ℕ → ℂ) (j : ℕ) (lo hi : ℝ) (E : Finset ℝ), (∀ p ∈ s, p.Prime) → lo ≤ hi → (∀ t ∈ E, lo ≤ t ∧ t ≤ hi) → (∀ t ∈ E, ∀ u ∈ E, t ≠ u → 1 ≤ |t - u|) → ∑ t ∈ E, ‖primePolynomial s b t‖ ^ (2 * j) ≤ K * (hi - lo + 1 + (s.sup id ^ j : ℕ) * Real.log (2 * (s.sup id ^ j : ℕ))) * Real.log (2 * (s.sup id ^ j : ℕ)) ^ 2 * Nat.factorial j * (∑ p ∈ s, ‖b p‖ ^ 2 / (p : ℝ) ^ 2) ^ j by
              obtain ⟨K, hK, hmean⟩ := Erdos821.Classical.blueprint_meanSquares
              refine ⟨K, hK, ?_⟩
              intro s b j lo hi E hprime hI hE hsep
              have hmoment := show ∑ n ∈ Finset.Icc 1 (s.sup id ^ j), ‖primePowerCoefficient s b j n‖ ^ 2 ≤ Nat.factorial j * (∑ p ∈ s, ‖b p‖ ^ 2 / (p : ℝ) ^ 2) ^ j by
                  classical
                  let w := fun z : Fin j → ↥s => ∏ i, b (z i).val / ((z i).val : ℂ)
                  have hlocal (n : ℕ) : ‖primePowerCoefficient s b j n‖ ^ 2 ≤
                      (Nat.factorial j : ℝ) *
                        ∑ z ∈ (Finset.univ : Finset (Fin j → ↥s)).filter
                          (fun z => tupleProduct z = n), ‖w z‖ ^ 2 := by
                    rw [primePowerCoefficient, ← Finset.sum_filter]
                    calc
                      _ ≤ _ := norm_sum_sq_le_card_mul_sum _ w
                      _ ≤ _ := mul_le_mul_of_nonneg_right
                        (by exact_mod_cast (show ((Finset.univ : Finset (Fin j → ↥s)).filter (fun z => tupleProduct z = n)).card ≤ Nat.factorial j by
                            classical
                            let fiber := (Finset.univ : Finset (Fin j → ↥s)).filter (fun z => tupleProduct z = n)
                            by_cases h : fiber.Nonempty
                            · obtain ⟨z₀, hz₀⟩ := h
                              let listOf := fun z : Fin j → ↥s => List.ofFn (fun i => (z i).val)
                              exact (show fiber.card ≤ (listOf z₀).permutations.toFinset.card by
                                  apply Finset.card_le_card_of_injOn listOf
                                  · intro z hz
                                    apply List.mem_toFinset.mpr
                                    apply List.mem_permutations.mpr
                                    apply perm_of_prod_eq_prod
                                    · simpa [listOf, List.prod_ofFn, tupleProduct] using
                                        (Finset.mem_filter.mp hz).2.trans (show tupleProduct z₀ = n by grind).symm
                                    · intro p hp
                                      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
                                      exact (hprime _ (z i).property).prime
                                    · intro p hp
                                      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
                                      exact (hprime _ (z₀ i).property).prime
                                  · intro z _ w _ hzw
                                    funext i
                                    exact Subtype.ext (congrFun (List.ofFn_injective hzw) i)).trans (by simpa only [listOf, List.length_permutations, List.length_ofFn] using
                                (listOf z₀).permutations.toFinset_card_le)
                            · have : fiber = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
                              grind)) (by positivity)
                  calc
                    _ ≤ (Nat.factorial j : ℝ) *
                        ∑ n ∈ Finset.Icc 1 (s.sup id ^ j), ∑ z ∈ (Finset.univ : Finset (Fin j → ↥s)).filter
                          (fun z => tupleProduct z = n), ‖w z‖ ^ 2 := by
                      rw [Finset.mul_sum]
                      exact Finset.sum_le_sum (fun n _ => hlocal n)
                    _ ≤ (Nat.factorial j : ℝ) * ∑ z : Fin j → ↥s, ‖w z‖ ^ 2 := by
                      apply mul_le_mul_of_nonneg_left _ (by positivity)
                      rw [Finset.sum_fiberwise_eq_sum_filter]
                      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                      intro z _ _
                      positivity
                    _ = _ := by
                      congr 1
                      simp only [w, norm_prod, norm_div, Complex.norm_natCast, ← Finset.prod_pow]
                      simp only [div_pow]
                      rw [← Fintype.sum_pow (fun p : ↥s => ‖b p.val‖ ^ 2 / p.val ^ 2) j]
                      congr 1
                      exact (Finset.sum_subtype s (by simp) (fun p => ‖b p‖ ^ 2 / p ^ 2)).symm
              have hfactor : 0 ≤ K * (hi - lo + 1 + (s.sup id ^ j : ℕ) *
                  Real.log (2 * (s.sup id ^ j : ℕ))) *
                  Real.log (2 * (s.sup id ^ j : ℕ)) ^ 2 := by
                apply mul_nonneg
                · apply mul_nonneg hK.le
                  have := Erdos821.P5Marked.nat_mul_log_nonneg' (s.sup id ^ j)
                  linarith
                · positivity
              calc
                _ = ∑ t ∈ E, ‖dp (Finset.Icc 1 (s.sup id ^ j))
                    (primePowerCoefficient s b j) t‖ ^ 2 := by
                  apply Finset.sum_congr rfl
                  intro t _
                  rw [prime_polynomial_power s b j hprime, norm_pow, ← pow_mul, Nat.mul_comm j 2]
                _ ≤ _ := (hmean (s.sup id ^ j) (primePowerCoefficient s b j) lo hi hI).2 E hE hsep
                _ ≤ _ := by
                  simpa only [sqNorm, mul_assoc] using mul_le_mul_of_nonneg_left hmoment hfactor
          refine ⟨K, hK, ?_⟩
          intro s b m δ Tmax hprime hδ hT
          let hfinite := occupied_finite s b δ Tmax
          let E := hfinite.toFinset
          obtain ⟨t, ht⟩ := show ∃ t : ℤ → ℝ, ∀ j ∈ occupied s b δ Tmax, (j : ℝ) ≤ t j ∧ t j ≤ (j : ℝ) + 1 ∧ |t j| ≤ Tmax ∧ δ < ‖primePolynomial s b (t j)‖ by
              classical
              choose t ht using fun j : occupied s b δ Tmax => j.property
              refine ⟨fun j => if h : j ∈ occupied s b δ Tmax then t ⟨j, h⟩ else 0, ?_⟩
              grind
          have htE (k : ℤ) (hk : k ∈ E) := ht k (by simpa [E] using hk)
          let M := K * (2 * Tmax + 1 + (s.sup id ^ m : ℕ) *
              Real.log (2 * (s.sup id ^ m : ℕ))) *
              Real.log (2 * (s.sup id ^ m : ℕ)) ^ 2 *
              Nat.factorial m * (∑ p ∈ s, ‖b p‖ ^ 2 / (p : ℝ) ^ 2) ^ m
          have h := (show E.card * δ ^ (2 * m) ≤ ∑ k ∈ E, ‖primePolynomial s b (t k)‖ ^ (2 * m) by
              calc
                _ = _ := by simp
                _ ≤ _ := Finset.sum_le_sum (fun k hk =>
                  pow_le_pow_left₀ hδ (htE k hk).2.2.2.le _)).trans (by
                      apply three_class_sum_bound E t (fun u => ‖primePolynomial s b u‖ ^ (2 * m)) M
                        (fun k hk => ⟨(htE k hk).1, (htE k hk).2.1⟩)
                      intro J hJE hsep
                      have h := hmean s b m _ Tmax _ hprime (by linarith) (show ∀ u ∈ J.image t, -Tmax ≤ u ∧ u ≤ Tmax by grind) (by grind)
                      rw [Finset.sum_image (by
                          intro k hk l hl hkl
                          grind)] at h
                      linarith)
          rw [Set.ncard_eq_toFinset_card _ hfinite]
          linarith
      refine ⟨9 * K, by positivity, ?_⟩
      intro s b m P δ Tmax Y hP hδ hT hTY hY hNY hs hb
      let N := s.sup id ^ m
      let B := 1 + Real.log (2 * Y)
      have hlogY : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
      have hlogN : 0 ≤ Real.log (2 * N) := by
          by_cases hN : N = 0
          · simp [hN]
          · have hN' : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
            exact Real.log_nonneg (by linarith)
      have hlogNY : Real.log (2 * N) ≤ Real.log (2 * Y) := by
        by_cases hN : N = 0
        · simpa [hN] using hlogY
        gcongr
      have hbase : 2 * Tmax + 1 + N * Real.log (2 * N) ≤ 3 * Y * B := by
        nlinarith
      apply (le_div_iff₀ (pow_pos hδ (2 * m))).mpr
      exact (hcount s b m δ Tmax (fun p hp => (hs p hp).1) hδ.le hT).trans (by
          calc
            _ ≤ 3 * K * (3 * Y * B) * B ^ 2 *
                Nat.factorial m * (3 / P) ^ m := by
              apply mul_le_mul
              · apply mul_le_mul_of_nonneg_right _ (by positivity)
                apply mul_le_mul
                · gcongr
                · nlinarith
                · positivity
                · positivity
              · exact show (∑ p ∈ s, ‖b p‖ ^ 2 / p ^ 2) ^ m ≤ (3 / P) ^ m from pow_le_pow_left₀ (Finset.sum_nonneg (fun p _ => by positivity))
                    (by
                        have hs := (fun p hp => (hs p hp).2)
                        have hPpos : 0 < P := by linarith
                        have hcard : s.card ≤ ⌊2 * P⌋₊ + 1 := by
                          calc
                            s.card ≤ _ := by
                              apply Finset.card_le_card
                              intro p hp
                              exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hs p hp).2))
                            _ = _ := Finset.card_range _
                        have hlocal (p : ℕ) (hp : p ∈ s) : ‖b p‖ ^ 2 / p ^ 2 ≤ 1 / P ^ 2 := by
                          calc
                            _ ≤ _ := div_le_div_of_nonneg_right
                              (by simpa using pow_le_pow_left₀ (norm_nonneg (b p)) (hb p hp) 2) (sq_nonneg _)
                            _ ≤ _ := one_div_le_one_div_of_le (sq_pos_of_pos hPpos)
                              (pow_le_pow_left₀ hPpos.le (hs p hp).1 2)
                        calc
                          _ ≤ _ := Finset.sum_le_sum hlocal
                          _ = s.card * (1 / P ^ 2) := by simp
                          _ ≤ _ := mul_le_mul_of_nonneg_right (show s.card ≤ 3 * P by
                              have hfloor := Nat.floor_le (show 0 ≤ 2 * P by positivity)
                              have hcard' : s.card ≤ (⌊2 * P⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
                              linarith) (by positivity)
                          _ = _ := by field_simp) m
              · positivity
              · positivity
            _ = _ := by ring)
  refine ⟨|Real.log C| + 30 + 4 * A, by positivity, ?_⟩
  filter_upwards [show ∀ᶠ x : ℝ in atTop, 2 ≤ x ∧ Real.exp 1 ≤ L x ∧ Real.log 2 ≤ L x ^ a ∧ L x ^ b + Real.log 2 ≤ L x / 2 by
      have hL := Real.tendsto_log_atTop.eventually_ge_atTop (max 4 (Real.exp 1))
      have hLa := ((tendsto_rpow_atTop ha).comp Real.tendsto_log_atTop).eventually_ge_atTop
        (Real.log 2)
      have hgap := ((tendsto_rpow_atTop (show 0 < 1 - b by linarith)).comp
        Real.tendsto_log_atTop).eventually_ge_atTop 4
      filter_upwards [eventually_ge_atTop 2, hL, hLa, hgap] with x hx hL hLa hgap
      have hL4 : 4 ≤ L x := (le_max_left _ _).trans hL
      have hLexp : Real.exp 1 ≤ L x := (le_max_right _ _).trans hL
      have hLpos : 0 < L x := by linarith
      change 4 ≤ L x ^ (1 - b) at hgap
      change Real.log 2 ≤ L x ^ a at hLa
      rw [show L x ^ (1 - b) = L x / L x ^ b by rw [Real.rpow_sub hLpos, Real.rpow_one]] at hgap
      have hpow : 4 * L x ^ b ≤ L x := (le_div_iff₀ (Real.rpow_pos_of_pos hLpos b)).mp hgap
      have hlog2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 2 by norm_num)]
      grind] with x hx
  intro Y P Tmax s coeff hYlo hYhi hT hTY hPlo hPhi hs hcoeff
  have hxpos : 0 < x := by linarith
  have hYpos := (Real.rpow_pos_of_pos hxpos (1 / 2)).trans_le hYlo
  have hYloglo : L x / 2 ≤ Real.log Y := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hxpos (1 / 2)) hYlo
    rw [Real.log_rpow hxpos] at h
    change Real.log x / 2 ≤ Real.log Y
    linarith
  have hYloghi : Real.log Y ≤ 2 * L x := by
    have h := Real.log_le_log hYpos hYhi
    rwa [Real.log_pow] at h
  have hP1 : 1 ≤ P := by
    linarith [(Real.log_le_iff_le_exp (by norm_num)).mp hx.2.2.1]
  have hPpos : 0 < P := by linarith
  have hL1 : 1 ≤ L x := (show 1 ≤ Real.exp 1 by simp).trans hx.2.1
  let m := ⌊Real.log Y / Real.log (2 * P)⌋₊
  refine ⟨occupied_finite _ _ _ _, ?_⟩
  exact (hcount s coeff m P _ Tmax Y hP1 (by positivity) hT hTY ((Real.one_le_rpow (by linarith) (by norm_num)).trans hYlo) (by
      rw [Nat.cast_pow]
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by
          exact (show ((s.sup id : ℕ) : ℝ) ≤ (⌊2 * P⌋₊ : ℝ) by exact_mod_cast Finset.sup_le (fun p hp => Nat.le_floor (hs p hp).2.2)).trans (Nat.floor_le (by positivity))) m).trans (moment_power_choice (L x) Y P a b hL1 ha hab hb hYpos hYloglo hYloghi
            hPpos hPlo hPhi hx.2.2.2).2.1) hs hcoeff).trans
    (moment_numerical_bound (L x) Y P a b A C hx.2.1 ha hab hb hA hC hYpos
      hYloglo hYloghi hPpos hPlo hPhi hx.2.2.2)
