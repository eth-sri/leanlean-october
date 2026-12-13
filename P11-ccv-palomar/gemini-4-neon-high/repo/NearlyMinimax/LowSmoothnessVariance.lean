module

public import NearlyMinimax.LowSmoothness

@[expose] public section

namespace NearlyMinimax
noncomputable section

def finiteProductFirst {ι : Type*} [DecidableEq ι] (s : Finset ι) (q d : ι → ℝ → ℝ) (z : ℝ) : ℝ :=
  ∑ i ∈ s, (∏ j ∈ s.erase i, q j z) * d i z

def finiteProductSecond {ι : Type*} [DecidableEq ι] (s : Finset ι) (q d e : ι → ℝ → ℝ) (z : ℝ) : ℝ :=
  ∑ i ∈ s, ((∑ j ∈ s.erase i, (∏ k ∈ (s.erase i).erase j, q k z) * d j z) * d i z +
    (∏ j ∈ s.erase i, q j z) * e i z)

theorem finite_product_hasDerivAt {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (q d : ι → ℝ → ℝ) (z : ℝ) (hq : ∀ i ∈ s, HasDerivAt (q i) (d i z) z) :
    HasDerivAt (fun u => ∏ i ∈ s, q i u) (finiteProductFirst s q d z) z := by
  simpa [finiteProductFirst, smul_eq_mul] using HasDerivAt.fun_finset_prod hq

theorem finite_product_first_hasDerivAt {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (q d e : ι → ℝ → ℝ) (z : ℝ) (hq : ∀ i ∈ s, HasDerivAt (q i) (d i z) z)
    (hd : ∀ i ∈ s, HasDerivAt (d i) (e i z) z) :
    HasDerivAt (finiteProductFirst s q d) (finiteProductSecond s q d e z) z :=
  HasDerivAt.fun_sum fun i hi => by
    have hrest : HasDerivAt (fun u => ∏ j ∈ s.erase i, q j u)
        (∑ j ∈ s.erase i, (∏ k ∈ (s.erase i).erase j, q k z) * d j z) z := by
      simpa [smul_eq_mul] using HasDerivAt.fun_finsetProd fun j hj => hq j (Finset.mem_of_mem_erase hj)
    exact hrest.mul (hd i hi)

theorem finite_product_second_abs_bound {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (q d e : ι → ℝ → ℝ) (z B1 B2 : ℝ) (hB1 : 0 ≤ B1) (_hB2 : 0 ≤ B2)
    (hq : ∀ i ∈ s, |q i z| ≤ 1) (hd : ∀ i ∈ s, |d i z| ≤ B1) (he : ∀ i ∈ s, |e i z| ≤ B2) :
    |finiteProductSecond s q d e z| ≤ s.card * (s.card * B1 ^ 2 + B2) := by
  have hprod (t : Finset ι) (ht : t ⊆ s) : |∏ j ∈ t, q j z| ≤ 1 := by
    rw [Finset.abs_prod]; exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun j hj => hq j (ht hj)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => (s.card : ℝ) * B1 ^ 2 + B2) fun i hi => ?_).trans_eq (by simp; ring))
  have hfirst : |∑ j ∈ s.erase i, (∏ k ∈ (s.erase i).erase j, q k z) * d j z| ≤ s.card * B1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => B1) fun j hj => ?_).trans ?_)
    · rw [abs_mul]
      exact (mul_le_mul (hprod _ ((Finset.erase_subset ..).trans (Finset.erase_subset ..)))
        (hd j (Finset.mem_of_mem_erase hj)) (abs_nonneg _) zero_le_one).trans_eq (one_mul B1)
    · rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.erase_subset i s)) hB1
  refine (abs_add_le _ _).trans (by
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul hfirst (hd i hi) (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul (hprod _ (Finset.erase_subset i s)) (he i hi) (abs_nonneg _) zero_le_one
    linarith [show s.card * B1 * B1 = s.card * B1 ^ 2 by ring])

theorem patch_score_square_bound (n : ℕ) (a V η z M N B c : ℝ)
    (g w : Fin n → ℝ) (y : Fin n → Fin 3) (hn : 1 ≤ n)
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) (hM : 0 ≤ M) (hN : 0 ≤ N) (hB : 0 ≤ B) (hc : 0 < c)
    (hw : ∀ i, |w i| ≤ 1)
    (hq : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ i, |ternaryMass a (g i + η * w i * u) V (y i)| ≤ 1)
    (hfirst : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ i, |ternaryMeanDerivative a (g i + η * w i * u) (y i)| ≤ M)
    (hsecond : ∀ i, |ternaryMeanSecondDerivative a (y i)| ≤ N)
    (hvariance : ∀ i, |ternaryVarianceDerivative a (y i)| ≤ B)
    (hlower : ∀ i, c ≤ ternaryMass a (g i + η * w i * z) V (y i)) :
    (patchObservableScore n a V η g w y z) ^ 2 ≤ (M ^ 2 + N + B) ^ 2 * (n : ℝ) ^ 4 * η ^ 4 / c ^ (2 * n) := by
  let q (i : Fin n) (u : ℝ) := ternaryMass a (g i + η * w i * u) V (y i)
  let d1 (i : Fin n) (u : ℝ) := (η * w i) * ternaryMeanDerivative a (g i + η * w i * u) (y i)
  let d2 (i : Fin n) (_ : ℝ) := (η * w i) ^ 2 * ternaryMeanSecondDerivative a (y i)
  have hsym : |symmetricDifference (patchResponseProduct n a V η g w y)| ≤ ((n : ℝ) ^ 2 * M ^ 2 + n * N) * η ^ 2 := by
    let D := finiteProductFirst (Finset.univ : Finset (Fin n)) q d1
    let E := finiteProductSecond (Finset.univ : Finset (Fin n)) q d1 d2
    let H := patchResponseProduct n a V η g w y
    have hlin (u : ℝ) (i : Fin n) : HasDerivAt (fun x : ℝ => g i + η * w i * x) (η * w i) u := by
      simpa using ((hasDerivAt_id u).const_mul (η * w i)).const_add (g i)
    have hq' (u : ℝ) (i : Fin n) : HasDerivAt (q i) (d1 i u) u := by
      dsimp only [q]
      refine ((ternary_hasDerivAt_mean a (g i + η * w i * u) V (y i)).comp u (hlin u i)).congr_deriv ?_
      dsimp [d1]; ring
    have hd' (u : ℝ) (i : Fin n) : HasDerivAt (d1 i) (d2 i u) u := by
      dsimp only [d1]
      exact (((ternary_hasDerivAt_mean_derivative a (g i + η * w i * u) (y i)).comp u (hlin u i)).const_mul (η * w i)).congr_deriv (by dsimp [d2]; ring)
    have hE (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) : |E u| ≤ ((n : ℝ) ^ 2 * M ^ 2 + n * N) * η ^ 2 := by
      have h := finite_product_second_abs_bound (Finset.univ : Finset (Fin n)) q d1 d2 u (|η| * M) (η ^ 2 * N)
        (by positivity) (by positivity) (fun i _ => hq u hu i)
        (fun i _ => by dsimp [d1]; rw [abs_mul, abs_mul]; exact (mul_le_mul (mul_le_mul_of_nonneg_left (hw i) (abs_nonneg η)) (hfirst u hu i) (abs_nonneg _) (by positivity)).trans_eq (by ring))
        (fun i _ => by dsimp [d2]; rw [abs_mul, abs_pow, abs_mul, mul_pow, sq_abs]; exact (mul_le_mul (mul_le_mul_of_nonneg_left (show |w i| ^ 2 ≤ 1 by nlinarith [hw i, abs_nonneg (w i)]) (sq_nonneg η)) (hsecond i) (abs_nonneg _) (by positivity)).trans_eq (by ring))
      simp only [Finset.card_univ, Fintype.card_fin] at h
      exact h.trans_eq (by rw [mul_pow, sq_abs]; ring)
    have hzero : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    have hDdiff (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) : |D u - D 0| ≤ ((n : ℝ) ^ 2 * M ^ 2 + n * N) * η ^ 2 := by
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x hx => (finite_product_first_hasDerivAt Finset.univ q d1 d2 x (fun i _ => hq' x i) (fun i _ => hd' x i)).hasDerivWithinAt)
        (fun x hx => by simpa only [Real.norm_eq_abs] using hE x hx) (convex_Icc (-1 : ℝ) 1) hzero hu
      simp only [Real.norm_eq_abs, sub_zero] at h
      exact h.trans (by nlinarith [abs_le.mpr hu, show 0 ≤ ((n : ℝ) ^ 2 * M ^ 2 + n * N) * η ^ 2 by positivity])
    let G : ℝ → ℝ := fun u => H u - H 0 - u * D 0
    have hGb (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) : |G u| ≤ ((n : ℝ) ^ 2 * M ^ 2 + n * N) * η ^ 2 * |u| := by
      have hGd (x : ℝ) : HasDerivAt G (D x - D 0) x :=
        (((finite_product_hasDerivAt Finset.univ q d1 x (fun i _ => hq' x i)).sub_const (H 0)).sub
          ((hasDerivAt_id x).mul_const (D 0))).congr_deriv (by ring)
      simpa [G, Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x _ => (hGd x).hasDerivWithinAt)
        (fun x hx => by simpa only [Real.norm_eq_abs] using hDdiff x hx) (convex_Icc (-1 : ℝ) 1) hzero hu
    rw [show symmetricDifference H = (1 / 2 : ℝ) * G 1 + (1 / 2 : ℝ) * G (-1) by unfold symmetricDifference; dsimp [G]; ring]
    have hp := hGb 1 (by norm_num); have hm := hGb (-1) (by norm_num); simp at hp hm
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  have hvar : |∑ i, (w i) ^ 2 * patchVarianceTerm n a V η g w y z i| ≤ n * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => B) fun i _ => ?_).trans_eq (by simp))
    unfold patchVarianceTerm; rw [abs_mul, abs_pow, abs_mul]
    have hp : |∏ k ∈ (Finset.univ : Finset (Fin n)).erase i, ternaryMass a (g k + η * w k * z) V (y k)| ≤ 1 := by
      rw [Finset.abs_prod]; exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun k _ => hq z hz k
    exact (mul_le_mul (by nlinarith [hw i, abs_nonneg (w i)]) (mul_le_mul (hvariance i) hp (abs_nonneg _) hB)
      (by positivity) zero_le_one).trans_eq (by ring)
  have hnum : |patchScoreNumerator n a V η g w y z| ≤ (M ^ 2 + N + B) * (n : ℝ) ^ 2 * η ^ 2 := by
    have htri : |patchScoreNumerator n a V η g w y z| ≤
        |symmetricDifference (patchResponseProduct n a V η g w y)| +
          η ^ 2 * |∑ i, (w i) ^ 2 * patchVarianceTerm n a V η g w y z i| := by
      unfold patchScoreNumerator
      have h := abs_sub_le (symmetricDifference (patchResponseProduct n a V η g w y)) 0
        (η ^ 2 * ∑ i, (w i) ^ 2 * patchVarianceTerm n a V η g w y z i)
      rwa [sub_zero, zero_sub, abs_neg, abs_mul, abs_pow, sq_abs] at h
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hNB : (n : ℝ) * (N + B) ≤ (n : ℝ) ^ 2 * (N + B) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    nlinarith [htri, hsym, mul_le_mul_of_nonneg_left hvar (sq_nonneg η), mul_le_mul_of_nonneg_right hNB (sq_nonneg η)]
  have hden : c ^ n ≤ patchResponseProduct n a V η g w y z :=
    (by simp : c ^ n = ∏ _i : Fin n, c).trans_le (Finset.prod_le_prod₀ (fun _ _ => hc.le) fun i _ => hlower i)
  have hcp : 0 < c ^ n := pow_pos hc n
  have hscore : |patchObservableScore n a V η g w y z| ≤ (M ^ 2 + N + B) * (n : ℝ) ^ 2 * η ^ 2 / c ^ n := by
    unfold patchObservableScore; rw [abs_div, abs_of_pos (hcp.trans_le hden)]
    exact div_le_div₀ (by positivity) hnum hcp hden
  have hs := mul_self_le_mul_self (abs_nonneg _) hscore
  rw [← sq, sq_abs] at hs
  exact hs.trans_eq (by rw [show 2 * n = n * 2 by omega, pow_mul]; ring)

theorem score_bound_exponential_absorption (n : ℕ) (K c η r : ℝ) (hn : 1 ≤ n) (hc : 0 < c)
    (hr : r ^ 2 ≤ K ^ 2 * (n : ℝ) ^ 4 * η ^ 4 / c ^ (2 * n)) :
    r ^ 2 ≤ (16 * max 1 (K ^ 2) / c ^ 2) ^ n * η ^ 4 := by
  have hK : K ^ 2 ≤ (max 1 (K ^ 2)) ^ n := (le_max_right 1 (K ^ 2)).trans (by simpa using pow_le_pow_right₀ (le_max_left 1 (K ^ 2)) hn)
  have hn4 : (n : ℝ) ^ 4 ≤ (16 : ℝ) ^ n :=
    (pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le : (n : ℝ) ≤ (2 : ℝ) ^ n) 4).trans_eq
      (by rw [← pow_mul, Nat.mul_comm n 4, pow_mul]; norm_num)
  refine hr.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul hK hn4 (by positivity) (by positivity)) (by positivity)) (by positivity)).trans_eq ?_)
  rw [div_pow, mul_pow, ← pow_mul]; ring

def binomialCountMass (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

theorem ternary_mean_derivative_abs_bound (a f ρ : ℝ) (ha : 0 < a) (hρ : 0 ≤ ρ)
    (hf : |f| ≤ ρ) (y : Fin 3) : |ternaryMeanDerivative a f y| ≤ (2 * ρ + a) / a ^ 2 := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hhalf : (2 * ρ + a) / (2 * a ^ 2) ≤ (2 * ρ + a) / a ^ 2 := div_le_div₀ (by positivity) le_rfl ha2 (by nlinarith)
  fin_cases y
  · change |(2 * f - a) / (2 * a ^ 2)| ≤ _
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * a ^ 2)]
    have hm : |2 * f - a| ≤ 2 * ρ + a := by have := abs_sub (2 * f) a; rw [abs_mul, abs_of_pos ha] at this; norm_num at this; linarith
    exact (div_le_div_of_nonneg_right hm (by positivity)).trans hhalf
  · change |-(2 * f) / a ^ 2| ≤ _
    rw [abs_div, abs_neg, abs_mul, abs_of_pos ha2]; norm_num
    exact div_le_div_of_nonneg_right (by linarith) ha2.le
  · change |(2 * f + a) / (2 * a ^ 2)| ≤ _
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * a ^ 2)]
    have hp : |2 * f + a| ≤ 2 * ρ + a := by have := abs_add_le (2 * f) a; rw [abs_mul, abs_of_pos ha] at this; norm_num at this; linarith
    exact (div_le_div_of_nonneg_right hp (by positivity)).trans hhalf

theorem ternary_mean_second_derivative_abs_bound (a : ℝ) (ha : 0 < a) (y : Fin 3) :
    |ternaryMeanSecondDerivative a y| ≤ 2 / a ^ 2 := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  fin_cases y <;> [change |1 / a ^ 2| ≤ _; change |-2 / a ^ 2| ≤ _; change |1 / a ^ 2| ≤ _] <;>
    simp only [abs_div, abs_neg, abs_one, abs_of_pos ha2, show |(2 : ℝ)| = 2 by norm_num] <;>
    exact div_le_div_of_nonneg_right (by norm_num) ha2.le

theorem ternary_variance_derivative_abs_bound (a : ℝ) (ha : 0 < a) (y : Fin 3) :
    |ternaryVarianceDerivative a y| ≤ 1 / a ^ 2 := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  fin_cases y <;> [change |1 / (2 * a ^ 2)| ≤ _; change |-1 / a ^ 2| ≤ _; change |1 / (2 * a ^ 2)| ≤ _] <;>
    simp only [abs_div, abs_neg, abs_one, abs_of_pos ha2, abs_of_pos (by positivity : 0 < 2 * a ^ 2)]
  · exact div_le_div₀ zero_le_one le_rfl ha2 (by nlinarith)
  · exact le_rfl
  · exact div_le_div₀ zero_le_one le_rfl ha2 (by nlinarith)

def patchExpectedScoreEnergy (n : ℕ) (a V η : ℝ) (g w : Fin n → ℝ) (z : ℝ) : ℝ :=
  ∑ y : Fin n → Fin 3, patchResponseProduct n a V η g w y z * (patchObservableScore n a V η g w y z) ^ 2

def ternaryScoreExponentialConstant (a ρ c : ℝ) : ℝ :=
  16 * max 1 ((((2 * ρ + a) / a ^ 2) ^ 2 + 3 / a ^ 2) ^ 2) / c ^ 2

theorem patch_expected_score_energy_bound (n : ℕ) (a V η z ρ c : ℝ)
    (g w : Fin n → ℝ) (hn : 1 ≤ n) (ha : 0 < a) (hρ : 0 ≤ ρ) (hc : 0 < c)
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) (hw : ∀ i, |w i| ≤ 1)
    (hreg : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ i, |g i + η * w i * u| ≤ ρ)
    (hq : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ i y,
      0 ≤ ternaryMass a (g i + η * w i * u) V y ∧ ternaryMass a (g i + η * w i * u) V y ≤ 1)
    (hlower : ∀ i y, c ≤ ternaryMass a (g i + η * w i * z) V y) :
    patchExpectedScoreEnergy n a V η g w z ≤ ternaryScoreExponentialConstant a ρ c ^ n * η ^ 4 := by
  let M := (2 * ρ + a) / a ^ 2
  let K := M ^ 2 + 3 / a ^ 2
  have hy (y : Fin n → Fin 3) : (patchObservableScore n a V η g w y z) ^ 2 ≤
      ternaryScoreExponentialConstant a ρ c ^ n * η ^ 4 := by
    have hs := patch_score_square_bound n a V η z M (2 / a ^ 2) (1 / a ^ 2) c g w y hn hz
      (by dsimp [M]; positivity) (by positivity) (by positivity) hc hw
      (fun u hu i => (abs_of_nonneg (hq u hu i (y i)).1).trans_le (hq u hu i (y i)).2)
      (fun u hu i => ternary_mean_derivative_abs_bound a _ ρ ha hρ (hreg u hu i) (y i))
      (fun i => ternary_mean_second_derivative_abs_bound a ha (y i))
      (fun i => ternary_variance_derivative_abs_bound a ha (y i)) (fun i => hlower i (y i))
    rw [show M ^ 2 + 2 / a ^ 2 + 1 / a ^ 2 = K by dsimp [K]; ring] at hs
    simpa [ternaryScoreExponentialConstant, K, M] using score_bound_exponential_absorption n K c η _ hn hc hs
  unfold patchExpectedScoreEnergy
  refine (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hy y)
    (Finset.prod_nonneg fun i _ => hc.le.trans (hlower i (y i)))).trans_eq ?_
  rw [← Finset.sum_mul]
  change (∑ y, patchResponseProduct n a V η g w y z) * _ = _
  rw [patch_response_normalized n a V η g w z ha.ne', one_mul]

theorem patch_expected_score_energy_zero (a V η z : ℝ) (g w : Fin 0 → ℝ) :
    patchExpectedScoreEnergy 0 a V η g w z = 0 :=
  Finset.sum_eq_zero fun y _ => by simp [patchObservableScore, patch_score_cancel_zero 0 a V η g w y z fun i => Fin.elim0 i]

theorem binomial_collision_energy_bound (n : ℕ) (p C η : ℝ) (e : ℕ → ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hC : 0 ≤ C) (hmean : n * p ≤ 1)
    (he0 : e 0 = 0) (he1 : e 1 = 0) (he : ∀ k, 2 ≤ k → e k ≤ C ^ k * η ^ 4) :
    (∑ k ∈ Finset.range (n + 1), binomialCountMass n p k * e k) ≤ C ^ 2 * Real.exp C * η ^ 4 * (n * p) ^ 2 := by
  have hx : 0 ≤ C * n * p := by positivity
  have hterm (k : ℕ) : binomialCountMass n p k * C ^ k ≤ (C * n * p) ^ k / (k.factorial : ℝ) := by
    have hrem : (1 - p) ^ (n - k) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hch := Nat.choose_le_pow_div (α := ℝ) k n
    unfold binomialCountMass
    calc (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * C ^ k
        ≤ ((n : ℝ) ^ k / (k.factorial : ℝ) * p ^ k * 1) * C ^ k := by gcongr
      _ = (C * n * p) ^ k / (k.factorial : ℝ) := by rw [mul_pow, mul_pow]; ring
  have htail : (∑ k ∈ Finset.range (n + 2), if 2 ≤ k then (C * n * p) ^ k / (k.factorial : ℝ) else 0) ≤
      (C * n * p) ^ 2 * Real.exp (C * n * p) := by
    rw [Nat.add_comm n 2, Finset.sum_range_add]
    have hsm : (∑ k ∈ Finset.range 2, if 2 ≤ k then (C * n * p) ^ k / (k.factorial : ℝ) else 0) = 0 := by norm_num [Finset.sum_range_succ]
    rw [hsm, zero_add]; simp only [show ∀ k : ℕ, 2 ≤ 2 + k by omega, ↓reduceIte]
    calc _ ≤ ∑ k ∈ Finset.range n, (C * n * p) ^ 2 * ((C * n * p) ^ k / (k.factorial : ℝ)) :=
          Finset.sum_le_sum fun k _ => (div_le_div₀ (by positivity) le_rfl (by positivity)
            (by exact_mod_cast Nat.factorial_le (by omega : k ≤ 2 + k) : (k.factorial : ℝ) ≤ ((2 + k).factorial : ℝ))).trans_eq (by rw [pow_add]; ring)
      _ = (C * n * p) ^ 2 * ∑ k ∈ Finset.range n, (C * n * p) ^ k / (k.factorial : ℝ) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx n) (sq_nonneg _)
  have h1 : (∑ k ∈ Finset.range (n + 1), binomialCountMass n p k * e k) ≤
      η ^ 4 * ∑ k ∈ Finset.range (n + 1), if 2 ≤ k then binomialCountMass n p k * C ^ k else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : 2 ≤ k
    · rw [if_pos hk]
      have h1mp : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      have hbm : 0 ≤ binomialCountMass n p k := by unfold binomialCountMass; positivity
      exact (mul_le_mul_of_nonneg_left (he k hk) hbm).trans_eq (by ring)
    · rw [if_neg hk]; rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [he0, he1]
  have h2 : (∑ k ∈ Finset.range (n + 1), if 2 ≤ k then binomialCountMass n p k * C ^ k else 0) ≤
      C ^ 2 * Real.exp C * (n * p) ^ 2 := by
    refine (Finset.sum_le_sum fun k _ => by split_ifs <;> [exact hterm k; exact le_rfl]).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => by positivity).trans
        (htail.trans ?_))
    have hexp : Real.exp (C * n * p) ≤ Real.exp C := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hmean hC])
    nlinarith [mul_le_mul_of_nonneg_left hexp (sq_nonneg (C * n * p))]
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by ring)

end
end NearlyMinimax
