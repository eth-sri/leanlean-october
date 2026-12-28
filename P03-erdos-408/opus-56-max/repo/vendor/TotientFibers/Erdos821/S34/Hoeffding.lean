module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.MeanInequalities

public section

namespace Erdos821.S34.Proofs

/-- The fraction of cardinality-j subsets containing m probes and omitting ell
coordinates. All divisions are real divisions. -/
theorem hoeffding_fraction (M m ell j) (hml : m + ell ≤ M)
    (hmj : m ≤ j) (hje : j + ell ≤ M) :
    Nat.choose (M - m - ell) (j - m) / Nat.choose M j =
      (Nat.descFactorial j m : ℝ) * Nat.descFactorial (M - j) ell /
        Nat.descFactorial M (m + ell) := by
  have hjM : j ≤ M := by omega
  have hdiff : M - m - ell - (j - m) = M - j - ell := by omega
  have hc := Nat.choose_mul_factorial_mul_factorial (show j - m ≤ M - m - ell by omega)
  rw [hdiff] at hc
  have hM := Nat.factorial_mul_descFactorial hml
  rw [show M - (m + ell) = M - m - ell by omega] at hM
  have hj := Nat.factorial_mul_descFactorial hmj
  have hl := Nat.factorial_mul_descFactorial (show ell ≤ M - j by omega)
  have hcM := Nat.choose_mul_factorial_mul_factorial hjM
  have hcross :
      Nat.choose (M - m - ell) (j - m) * Nat.descFactorial M (m + ell) =
        Nat.choose M j * Nat.descFactorial j m * Nat.descFactorial (M - j) ell := by
    apply Nat.mul_right_cancel
      (Nat.mul_pos (Nat.factorial_pos (j - m)) (Nat.factorial_pos (M - j - ell)))
    grind
  apply (div_eq_div_iff (by exact_mod_cast (Nat.choose_pos hjM).ne') (by exact_mod_cast (Nat.descFactorial_pos.mpr hml).ne')).mpr
  have hcross' :
      (Nat.choose (M - m - ell) (j - m) : ℝ) * Nat.descFactorial M (m + ell) =
        Nat.choose M j * Nat.descFactorial j m * Nat.descFactorial (M - j) ell := by
    exact_mod_cast hcross
  grind

private theorem prod_one_sub_lower {ι } [DecidableEq ι]
    (s) (a : ι → ℝ) (h₀ : ∀ i ∈ s, 0 ≤ a i)
    (h₁ : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hs₀ := fun i hi => h₀ i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hx, Finset.prod_insert hx]
    nlinarith [h₀ x (Finset.mem_insert_self x s), h₁ x (Finset.mem_insert_self x s), Finset.sum_nonneg hs₀, ih hs₀ (fun i hi => h₁ i (Finset.mem_insert_of_mem hi))]

/-- Half of M^k is a lower bound for the falling factorial when the total
excluded fraction is at most one half. -/
theorem descFactorial_half (M k) (hk : 2 ≤ k) (hM : k * (k - 1) ≤ M) :
    M ^ k / 2 ≤ (Nat.descFactorial M k : ℝ) := by
  have hkM := calc
    k = k * 1 := by simp
    _ ≤ k * (k - 1) := Nat.mul_le_mul_left k (by omega)
    _ ≤ M := hM
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast show 0 < M by omega
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  have hsum : (∑ i ∈ Finset.range k, (i : ℝ)) * 2 =
      (k : ℝ) * (k - 1 : ℕ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] using congrArg (fun n : ℕ => (n : ℝ)) (Finset.sum_range_id_mul_two k)
  have hM' : (k : ℝ) * (k - 1 : ℕ) ≤ M := by exact_mod_cast hM
  have hsum_div : ∑ i ∈ Finset.range k, (i : ℝ) / M ≤ 1 / 2 := by
    rw [← Finset.sum_div]
    apply (div_le_iff₀ hMpos).mpr
    nlinarith
  have hprod : 1 / 2 ≤ ∏ i ∈ Finset.range k, (1 - (i : ℝ) / M) := by
    linarith [prod_one_sub_lower (Finset.range k) (fun i => (i : ℝ) / M) (fun i _ => by positivity) (fun i hi => (div_le_one hMpos).mpr (by exact_mod_cast Nat.le_trans (Nat.le_of_lt (Finset.mem_range.mp hi)) hkM))]
  have hfall : Nat.descFactorial M k =
      (M : ℝ) ^ k * ∏ i ∈ Finset.range k, (1 - (i : ℝ) / M) := by
    calc
      _ = _ := by
        simp only [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
        apply Finset.prod_congr rfl
        intro i hi
        exact Nat.cast_sub (Nat.le_trans (Nat.le_of_lt (Finset.mem_range.mp hi)) hkM)
      _ = ∏ i ∈ Finset.range k, (M : ℝ) * (1 - (i : ℝ) / M) := by
        grind
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  nlinarith

private theorem rpow_weight_pow (p w : ℝ) (hp : 0 ≤ p) (k j : ℕ)
    (he : w * (k : ℝ) = j) : (p ^ w) ^ k = p ^ j := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp, he, Real.rpow_natCast]

/-- The elementary beta-function maximum needed for probe suppression,
obtained from weighted AM–GM. -/
theorem beta_power_bound (m ell : ℕ) (hm : 1 ≤ m) (he : 1 ≤ ell)
    (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    t ^ m * (1 - t) ^ ell ≤ (ell : ℝ) ^ ell / (m : ℝ) ^ ell := by
  let S : ℝ := (m : ℝ) + ell
  let wm : ℝ := (m : ℝ) / S
  let we : ℝ := (ell : ℝ) / S
  have hmpos : 0 < (m : ℝ) := by positivity
  have hepos : 0 < (ell : ℝ) := by positivity
  have hSpos : 0 < S := by positivity
  have hwmpos : 0 < wm := div_pos hmpos hSpos
  have hwepos : 0 < we := div_pos hepos hSpos
  have hp₁ : 0 ≤ t / wm := div_nonneg ht₀ hwmpos.le
  have hp₂ : 0 ≤ (1 - t) / we := by positivity
  have hexpm : wm * ((m + ell : ℕ) : ℝ) = m := by
    grind
  have hexpe : we * ((m + ell : ℕ) : ℝ) = ell := by
    grind
  have hpow := pow_le_pow_left₀
    (mul_nonneg (Real.rpow_nonneg hp₁ wm) (Real.rpow_nonneg hp₂ we)) (show (t / wm) ^ wm * ((1 - t) / we) ^ we ≤ 1 from (Real.geom_mean_le_arith_mean2_weighted hwmpos.le hwepos.le hp₁ hp₂ (by grind)).trans_eq (by grind)) (m + ell)
  rw [mul_pow, rpow_weight_pow _ _ hp₁ _ _ hexpm,
    rpow_weight_pow _ _ hp₂ _ _ hexpe, one_pow] at hpow
  rw [div_pow t wm m, div_pow (1 - t) we ell, div_mul_div_comm] at hpow
  have hbeta : t ^ m * (1 - t) ^ ell ≤ wm ^ m * we ^ ell :=
    (div_le_one (mul_pos (pow_pos hwmpos m) (pow_pos hwepos ell))).mp hpow
  have hwm : wm ≤ 1 := by grind
  have hwe : we ≤ (ell : ℝ) / m :=
    div_le_div_of_nonneg_left hepos.le hmpos (by grind)
  simpa only [one_mul, div_pow] using hbeta.trans (mul_le_mul (pow_le_one₀ (n := m) hwmpos.le hwm)
        (pow_le_pow_left₀ hwepos.le hwe ell) (pow_nonneg hwepos.le ell) (by norm_num : (0 : ℝ) ≤ 1))

/-- The suppression bound for a symmetric component containing all m probes
and excluding all ell averaged coordinates. -/
theorem hoeffding_fraction_bound (M m ell j) (hm : 1 ≤ m) (he : 1 ≤ ell)
    (hM : (m + ell) * (m + ell - 1) ≤ M) (hj : j ≤ M) :
    Nat.descFactorial j m * Nat.descFactorial (M - j) ell /
      Nat.descFactorial M (m + ell) ≤ 2 * ell ^ ell / (m : ℝ) ^ ell := by
  have hk : 2 ≤ m + ell := by omega
  have hkM : m + ell ≤ M := calc
    _ = (m + ell) * 1 := by simp
    _ ≤ (m + ell) * (m + ell - 1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ M := hM
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast show 0 < M by omega
  have hdpos : 0 < (Nat.descFactorial M (m + ell) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hkM
  let c : ℝ := (ell : ℝ) ^ ell / (m : ℝ) ^ ell
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hb := beta_power_bound m ell hm he (j / M)
    (by positivity) ((div_le_one hMpos).mpr (by exact_mod_cast hj))
  rw [show (j / M) ^ m * (1 - j / M) ^ ell = j ^ m * (M - j : ℕ) ^ ell / (M : ℝ) ^ (m + ell) by
      rw [Nat.cast_sub hj, pow_add, show 1 - j / M = ((M : ℝ) - j) / M by field_simp, div_pow, div_pow, div_mul_div_comm]] at hb
  have hnpow : j ^ m * (M - j : ℕ) ^ ell ≤ c * (M : ℝ) ^ (m + ell) :=
    (div_le_iff₀ (pow_pos hMpos (m + ell))).mp hb
  have hn := (mul_le_mul (show Nat.descFactorial j m ≤ (j : ℝ) ^ m by exact_mod_cast Nat.descFactorial_le_pow j m) (show (Nat.descFactorial (M - j) ell : ℝ) ≤ (M - j : ℕ) ^ ell by exact_mod_cast Nat.descFactorial_le_pow (M - j) ell) (by positivity) (by positivity)).trans hnpow
  have hd := mul_le_mul_of_nonneg_left (descFactorial_half M (m + ell) hk hM) hc
  apply (div_le_iff₀ hdpos).mpr
  grind
