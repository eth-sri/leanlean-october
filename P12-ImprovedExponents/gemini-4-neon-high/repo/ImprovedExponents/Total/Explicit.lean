module

public import ImprovedExponents.Total.Params
public import ImprovedExponents.Total.Terms

@[expose] public section

namespace ImprovedExponents

open ThreeSumApsp ThreeSumApsp.Spec Light Light.Sec4 Filter

theorem explicitFrom_mid (M : DetTimeModel) {d η ε γ q δ : ℝ} {D g : ℕ → ℕ}
    (hd0 : 0 < d) (hη0 : 0 < η) (hη1 : η < 1 / 2) (hγ : 0 ≤ γ) (hq : 0 ≤ q) (hδ0 : 0 ≤ δ)
    (hsmall : 3 / 2 * d + δ ≤ 19 / 100)
    (hD : ∀ n, D n = ⌊(n : ℝ) ^ d⌋₊) (hg : ∀ n, g n = ⌈(D n : ℝ) ^ η⌉₊)
    (hhost : HostBound M strassen D g (fun n => pieceSizeNat (D n) (g n) * Nat.sqrt (D n)))
    (hlop : LopClaim M ε γ q) (hthin : d * (1 - η) < ε)
    (hδ : δ < d * min η (min (γ * (1 - η)) (1 / 2 - q * (1 - η)) - η)) : ExplicitFrom M δ 1 := by
  set a := 1 - η
  set Dc := fun n => pieceSizeNat (D n) (g n) * Nat.sqrt (D n)
  set s := d * min η (min (γ * a) (1 / 2 - q * a) - η)
  have hs1 : s ≤ d * η := mul_le_mul_of_nonneg_left (min_le_left _ _) hd0.le
  have hs2 : s ≤ d * (γ * a - η) :=
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (sub_le_sub_right (min_le_left _ _) _)) hd0.le
  have hs3 : s ≤ d * (1 / 2 - q * a - η) :=
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (sub_le_sub_right (min_le_right _ _) _)) hd0.le
  obtain ⟨C, hC, hhost⟩ := hhost
  obtain ⟨CL, Td, hTd, hlop⟩ := hlop
  obtain ⟨T, hT, hhost⟩ := hhost Td hTd
  have hP := eventually_hostParams hd0 (by linarith) hη0 hη1 hD hg
  have hda : d * a ≤ d * 1 := mul_le_mul_of_nonneg_left (by linarith) hd0.le
  obtain ⟨K₁, K₂, hK₁, hK₂, hQ⟩ := eventually_callParams (ε := ε) (γ := γ) (q := q) (a := a)
    (by linarith) (by linarith) hγ hq hthin (by norm_num : (0 : ℝ) < 1 / 8) hP
    (hP.mono fun _ P => P.pieceSize_bounds)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hP.and hQ)
  have hτ : 0 < s - δ := sub_pos.2 hδ
  set K' := (3 / (s - δ) + 1) ^ 3
  have hK'0 : 0 ≤ K' := by positivity
  refine ⟨max n₀ 3, 4 * |CL| * (2 * K₁ * K') + 4 * |CL| * (4 * K₂ * K') + 4 * C * (4 * K')
    + C * (2 * K') + C + C * 2, T, hT, fun n κ u hn hκ hu => ?_⟩
  obtain ⟨P, Q⟩ := hn₀ n ((le_max_left _ _).trans hn)
  have h17 := hhost n κ u P.sixteen_le P.le_n P.one_le_g P.g_le_sqrt hκ hu
  have hL := hlop n (Dc n) (queryCap n (D n)) P.one_le_n Q.one_le Q.le_rpow
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast P.one_le_n
  have hN0 : (0 : ℝ) < n := by linarith
  have hY1 : (1 : ℝ) ≤ Dc n := by exact_mod_cast Q.one_le
  have hY0 : (0 : ℝ) < Dc n := by linarith
  have hG0 : (0 : ℝ) ≤ g n := Nat.cast_nonneg _
  have hX0 : (0 : ℝ) ≤ D n := Nat.cast_nonneg _
  have hlogn : 1 ≤ Real.log n := Real.one_le_log_natCast_of_three_le ((le_max_right _ _).trans hn)
  have hlogY0 : 0 ≤ Real.log (Dc n) := Real.log_nonneg hY1
  have hlogY : Real.log (Dc n) ≤ Real.log n := Real.log_le_log hY0 Q.le_n
  have hL1 : 1 ≤ Real.log n + 1 := by linarith
  have hL3 : (Real.log n + 1) ^ 3 ≤ K' * (n : ℝ) ^ (s - δ) := log_add_one_pow_three_le hN1 hτ
  have hlam2 : (Real.log (Dc n) + 1) ^ 2 ≤ K' * (n : ℝ) ^ (s - δ) :=
    ((pow_le_pow_left₀ (by linarith) (by linarith) 2).trans
      (pow_le_pow_right₀ hL1 (by norm_num))).trans hL3
  have hlam1 : Real.log (Dc n) + 1 ≤ K' * (n : ℝ) ^ (s - δ) :=
    ((by linarith : _ ≤ Real.log n + 1).trans (le_self_pow₀ hL1 (by norm_num))).trans hL3
  have hlam0 : (1 : ℝ) ≤ K' * (n : ℝ) ^ (s - δ) := (one_le_pow₀ hL1).trans hL3
  have hlamn : Real.log n ≤ K' * (n : ℝ) ^ (s - δ) :=
    ((by linarith : _ ≤ Real.log n + 1).trans (le_self_pow₀ hL1 (by norm_num))).trans hL3
  have fN : (n : ℝ) ≤ 1 * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one, one_mul]
  have fN2 : (n : ℝ) ^ 2 ≤ 1 * (n : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two, one_mul]
  have fN3 : (n : ℝ) ^ 3 ≤ 1 * (n : ℝ) ^ (3 : ℝ) := by rw [one_mul, ← Real.rpow_natCast]; norm_num
  have f1 : (1 : ℝ) ≤ 1 * (n : ℝ) ^ (0 : ℝ) := by rw [Real.rpow_zero, one_mul]
  have fG := P.g_le hη0.le
  have fGi := P.inv_g_le hη0.le (by linarith)
  have hw : (queryCap n (D n) : ℝ) ≤ (n : ℝ) ^ 2 / Real.sqrt (D n) := Nat.floor_le (by positivity)
  have fW : (n : ℝ) ^ 2 / Real.sqrt (D n) ≤ 2 * (n : ℝ) ^ (2 + -(d / 2)) := by
    rw [Real.rpow_add hN0, Real.rpow_two, div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left P.inv_sqrt_le (by positivity)).trans_eq (by ring)
  have fX : (D n : ℝ) ≤ 1 * (n : ℝ) ^ d := by rw [one_mul]; exact P.D_le
  have fX32 : (D n : ℝ) ^ (3 / 2 : ℝ) ≤ 1 * (n : ℝ) ^ (d * (3 / 2)) := by
    rw [one_mul, Real.rpow_mul hN0.le]; exact Real.rpow_le_rpow hX0 P.D_le (by norm_num)
  have fMM : strassen n ≤ 1 * (n : ℝ) ^ (2.81 : ℝ) := by
    rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le hN1 logb_two_seven_le
  have hdη : d * η ≤ d * (1 / 2) := mul_le_mul_of_nonneg_left hη1.le hd0.le
  have hdqa : 0 ≤ d * (q * a) := mul_nonneg hd0.le (mul_nonneg hq (by linarith))
  have t1 : (n : ℝ) * g n * preBound31 γ n (Dc n) ≤ 2 * K₁ * K' * (n : ℝ) ^ (3 - δ) := by
    rw [show (n : ℝ) * g n * preBound31 γ n (Dc n) =
      (n : ℝ) * g n * (n : ℝ) ^ 2 * (Dc n : ℝ) ^ (-γ) * (Real.log (Dc n) + 1) ^ 2 by
      rw [preBound31, Real.rpow_neg hY0.le]; ring]
    exact (prod5_le (E := 3 - δ) hN1 hG0 (by positivity) (by positivity) (by positivity)
      (by norm_num) (by norm_num) (by norm_num) hK₁ hK'0 fN fG fN2 Q.neg_rpow_le hlam2
      (by linarith)).trans_eq (by ring)
  have t2 : (n : ℝ) * g n * ((queryCap n (D n) : ℝ) * queryBound31 q (Dc n))
      ≤ 4 * K₂ * K' * (n : ℝ) ^ (3 - δ) := by
    rw [show (n : ℝ) * g n * ((queryCap n (D n) : ℝ) * queryBound31 q (Dc n)) =
      (n : ℝ) * g n * (queryCap n (D n) : ℝ) * (Dc n : ℝ) ^ q * (Real.log (Dc n) + 1) by
      rw [queryBound31]; ring]
    exact (prod5_le (E := 3 - δ) hN1 hG0 (by positivity) (by positivity) (by linarith)
      (by norm_num) (by norm_num) (by norm_num) hK₂ hK'0 fN fG (hw.trans fW) Q.rpow_le hlam1
      (by linarith)).trans_eq (by ring)
  have t3 : (n : ℝ) * g n * ((n : ℝ) ^ 2 / Real.sqrt (D n)) ≤ 4 * K' * (n : ℝ) ^ (3 - δ) := by
    rw [show (n : ℝ) * g n * ((n : ℝ) ^ 2 / Real.sqrt (D n)) =
      (n : ℝ) * g n * ((n : ℝ) ^ 2 / Real.sqrt (D n)) * 1 * 1 by ring]
    exact (prod5_le (E := 3 - δ) hN1 hG0 (by positivity) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hK'0 fN fG fW f1 hlam0
      (by linarith)).trans_eq (by ring)
  have t4 : termScans n (g n) κ ≤ κ * (2 * K' * (n : ℝ) ^ (3 - δ)) := by
    rw [show termScans n (g n) κ = κ * ((n : ℝ) ^ 3 * (1 / (g n : ℝ)) * 1 * 1 * Real.log n) by
      rw [termScans]; ring]
    exact mul_le_mul_of_nonneg_left ((prod5_le (E := 3 - δ) hN1 (by positivity) (by norm_num)
      (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hK'0
      fN3 fGi f1 f1 hlamn (by linarith)).trans_eq (by ring)) (by linarith)
  have t5 : termPrime strassen n (D n) ≤ (n : ℝ) ^ (3 - δ) := by
    rw [show termPrime strassen n (D n) = strassen n * (D n : ℝ) ^ (3 / 2 : ℝ) * 1 * 1 * 1 by
      rw [termPrime]; ring]
    exact (prod5_le (E := 3 - δ) hN1 (by positivity) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fMM fX32 f1 f1 f1
      (by linarith)).trans_eq (by ring)
  have t6 : termBuild n (D n) (g n) ≤ 2 * (n : ℝ) ^ (3 - δ) := by
    rw [show termBuild n (D n) (g n) = (n : ℝ) ^ 2 * (D n : ℝ) * (g n : ℝ) * 1 * 1 by
      rw [termBuild]; ring]
    exact (prod5_le (E := 3 - δ) hN1 hX0 hG0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fN2 fX fG f1 f1
      (by linarith)).trans_eq (by ring)
  have hS0 : 0 ≤ (n : ℝ) ^ (3 - δ) := by positivity
  have hpre0 : 0 ≤ preBound31 γ n (Dc n) := by rw [preBound31]; positivity
  have hquery0 : 0 ≤ queryBound31 q (Dc n) := mul_nonneg (by positivity) (by linarith)
  have hS : (n : ℝ) ^ (3 - δ) ≤ κ * ((n : ℝ) ^ (3 - δ) * Real.log n ^ 1) := by
    rw [pow_one]
    exact (one_mul _).symm.trans_le (mul_le_mul hκ (le_mul_of_one_le_right hS0 hlogn) hS0 (by linarith))
  have hκS : κ * (n : ℝ) ^ (3 - δ) ≤ κ * ((n : ℝ) ^ (3 - δ) * Real.log n ^ 1) := by
    rw [pow_one]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hS0 hlogn) (by linarith)
  exact total_le h17 hL (add_nonneg hpre0 (mul_nonneg (Nat.cast_nonneg _) hquery0))
    (mul_nonneg hN0.le hG0) hC (by positivity) (by positivity) (by positivity) (by positivity)
    t1 t2 t3 t4 t5 t6 hS hκS

end ImprovedExponents
