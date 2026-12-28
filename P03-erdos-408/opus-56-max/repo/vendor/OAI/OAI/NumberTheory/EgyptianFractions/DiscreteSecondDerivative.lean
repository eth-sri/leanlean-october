module

public import OAI.NumberTheory.EgyptianFractions.DiscreteFirstDerivative
public import OAI.NumberTheory.EgyptianFractions.SeparatedIntervalCount
public import OAI.NumberTheory.EgyptianFractions.MonotoneBlocks
public import OAI.NumberTheory.EgyptianFractions.SecondDerivativeBudget

public section

namespace OAI.Problem337.ExponentialSum

/-- The square-root form used in the reciprocal-phase differencing argument. -/
theorem discrete_second_derivative_sqrt_bound (f : ℕ → ℝ) (N)
    (lam A L : ℝ) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hA : 0 ≤ A)
    (hmono : MonotoneOn (fun j => f (j + 1) - f j) (Set.Iio N))
    (hsep : ∀ i < N, ∀ j < N, i ≤ j →
      lam * ((j : ℝ) - i) ≤ f (j + 1) - f j - (f (i + 1) - f i))
    (hrange : ∀ j < N, L ≤ f (j + 1) - f j ∧ f (j + 1) - f j ≤ L + A * lam * N) :
    ‖∑ j ∈ Finset.range N, phase (f j)‖ ≤
      6 * A * N * Real.sqrt lam + 6 / Real.sqrt lam + 9 := by
  have h := show ‖∑ j ∈ Finset.range N, phase (f j)‖ ≤ (L + A * lam * ↑N - L + 2 * Real.sqrt lam + 1) * (2 * Real.sqrt lam / lam + 1) + (L + A * lam * ↑N - L + 2) * (2 / Real.sqrt lam + 1) by
      have hβ := (Real.sqrt_pos.mpr hlam)
      have hLU : L ≤ L + A * lam * ↑N := (le_add_of_nonneg_right (by positivity))
      apply norm_sum_le_near_integer_bound_local (fun j => f _ - f j) N hmono (Real.sqrt lam) L (L + A * lam * ↑N) hβ hLU hrange
        (fun j => phase (f j)) _ (2 / Real.sqrt lam + 1) (by positivity)
      · intro j hj
        exact le_of_eq (phase_norm _)
      · classical
        have h := separated_near_integer_card ((Finset.range N).image Int.ofNat)
          (fun i => (fun j => f (j + 1) - f j) i.toNat) lam (Real.sqrt lam) L (L + A * lam * ↑N) hlam hβ.le hLU
          (by
            intro i hi j hj hij
            rcases Finset.mem_image.mp hi with ⟨ii, hii, rfl⟩
            rcases Finset.mem_image.mp hj with ⟨jj, hjj, rfl⟩
            simpa  using
              hsep ii (Finset.mem_range.mp hii) jj (Finset.mem_range.mp hjj)
                (Int.ofNat_le.mp (by omega)))
          (by
            grind)
        simp only [Finset.filter_image, Int.ofNat_eq_natCast, Int.toNat_natCast] at h
        rw [Finset.card_image_of_injective _ Int.ofNat_injective] at h
        exact (show (nearIntegerIndices (fun j => f (j + 1) - f j) N (Real.sqrt lam)).card ≤
            (((Finset.range N).filter (fun i => ∃ q : ℤ, |(fun j => f (j + 1) - f j) i - q| ≤ Real.sqrt lam)).card : ℝ) by
          exact_mod_cast Finset.card_le_card (by
              intro i hi
              obtain ⟨hiN, q, hq⟩ := Finset.mem_filter.mp hi
              grind)).trans h
      · intro q hq a b hab hbN hstrip
        have hlo := (fun j hj => (hstrip j hj).1)
        have hhi := (fun j hj => (hstrip j hj).2)
        have hmono : MonotoneOn (fun j => f (j + 1) - f j) (Set.Iio b) := (by
            intro i hi j hj hij
            exact hmono (lt_of_lt_of_le hi hbN) (lt_of_lt_of_le hj hbN) hij)
        by_cases heq : a = b
        · subst b
          simp only [Finset.Ico_self, Finset.sum_empty, norm_zero]
          positivity
        have hab' : a < b := lt_of_le_of_ne hab heq
        let n := b - a - 1
        let g : ℕ → ℝ := fun i => f (a + i)
        have hinc (i : ℕ) : g (i + 1) - g i = f (a + i + 1) - f (a + i) := by
          grind
        rw [Finset.sum_Ico_eq_sum_range, ← show n + 1 = b - a by omega, Finset.sum_range_succ]
        exact (norm_add_le _ _).trans (add_le_add (first_derivative_sum_bound_strip g n (Real.sqrt lam) q hβ
              (by
                grind)
              (by
                grind)
              (by
                intro i hi j hj hij
                change g (i + 1) - g i ≤ g _ - g j
                rw [hinc, hinc]
                have hi' : i ≤ n := hi
                have hj' : j ≤ n := hj
                exact hmono (by grind) (by grind) (Nat.add_le_add_left hij a))) (le_of_eq (phase_norm _)))
  have hb := show (A * lam * N + 2 * Real.sqrt lam + 1) * (2 * Real.sqrt lam / lam + 1) + (A * lam * N + 2) * (2 / Real.sqrt lam + 1) ≤ 6 * A * N * Real.sqrt lam + 6 / Real.sqrt lam + 9 by
      have hs : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
      have hsq : Real.sqrt lam ^2 = lam := Real.sq_sqrt hlam.le
      have hsone : Real.sqrt lam ≤ 1 := by
        nlinarith
      have hprod : A * N * lam ≤ A * N * Real.sqrt lam := mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hA (Nat.cast_nonneg _))
      rw [mul_div_assoc, show Real.sqrt lam / lam = 1 / Real.sqrt lam by grind]
      have heq :
          (A * lam * N + 2 * Real.sqrt lam + 1) * (2 * (1 / Real.sqrt lam) + 1) +
            (A * lam * N + 2) * (2 / Real.sqrt lam + 1) =
          4 * A * N * Real.sqrt lam + 2 * A * N * lam +
            2 * Real.sqrt lam + 6 / Real.sqrt lam + 7 := by
        grind
      grind
  grind
