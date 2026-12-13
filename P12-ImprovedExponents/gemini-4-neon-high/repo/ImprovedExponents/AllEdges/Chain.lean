module

public import ImprovedExponents.AllEdges.Model
public import ImprovedExponents.Pipeline.HostBound
public import ThreeSumApsp.RunningTimes.Sec3.Theorem22

@[expose] public section

namespace ImprovedExponents.AllEdges

open Light Light.Sec3 ThreeSumApsp ThreeSumApsp.WordRam Filter

def PairsFromAllEdges (CA : ℝ) : Prop :=
  ∀ T : ℕ → ℝ → ℝ, SolvedIn aeTask T →
    SolvedIn pairsTask fun n u => CA * ((1 + logU u) * (T n (9 * u) + (n : ℝ) ^ 2))

theorem solvedIn_mp_of_allEdges {CA : ℝ} (hp : PairsFromAllEdges CA) {T : ℕ → ℝ → ℝ}
    (h : SolvedIn aeTask T) :
    SolvedIn mpTask fun n u => 1100 * (logU u *
      (CA * ((1 + logU (6 * u)) * (T n (9 * (6 * u)) + (n : ℝ) ^ 2)) + (n : ℝ) ^ 2)) := by
  refine isHost_mp.solvedIn (hp T h) fun _ hTn n U u hn hU hu => ?_
  have hR := MinPlusFromNeg.mpRounds_le hU hu
  have hL : 1 / 2 < logU u := Real.one_half_lt_log_two.trans_le (log_two_le_logU u)
  have hT := hTn n (6 * U) (6 * u) hn (by omega) (by push_cast; linarith)
  have hT0 : (0 : ℝ) ≤ _ := (Nat.cast_nonneg _).trans hT
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hn)
  have hstep := mul_le_mul hR (by linarith : (_ : ℝ) + 49 * (n : ℝ) ^ 2 + 70 ≤ _ + 49 * (n : ℝ) ^ 2 + 70)
    (by positivity) (by positivity)
  simp only [mpTime]; push_cast; rw [← sq (n : ℝ)]
  nlinarith [mul_nonneg (by linarith : 0 ≤ logU u) (by linarith : 0 ≤ (n : ℝ) ^ 2 - 1),
    le_mul_of_one_le_left (by positivity : 0 ≤ (n : ℝ) ^ 2) (by linarith : 1 ≤ 2 * logU u),
    mul_nonneg (by linarith : 0 ≤ logU u) hT0]

theorem eventually_le_of_explicit {n₀ : ℕ} {K δ : ℝ} {e : ℕ} {T : ℕ → ℝ → ℝ}
    (hb : ∀ (n : ℕ) (κ u : ℝ), n₀ ≤ n → 1 ≤ κ → u ≤ (n : ℝ) ^ κ →
      T n u ≤ K * (κ * ((n : ℝ) ^ (3 - δ) * Real.log n ^ e))) {c κ : ℝ} (hκ : 0 ≤ κ) :
    ∀ᶠ n : ℕ in atTop,
      T n (c * (n : ℝ) ^ κ) ≤ K * ((κ + 1) * ((n : ℝ) ^ (3 - δ) * Real.log n ^ e)) := by
  filter_upwards [eventually_ge_atTop n₀, eventually_ge_atTop ⌈c⌉₊, eventually_ge_atTop 1] with n hn₀ hnc hn1
  refine hb n (κ + 1) _ hn₀ (by linarith) ?_
  rw [Real.rpow_add_one (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_left ((Nat.le_ceil c).trans (by exact_mod_cast hnc)) (by positivity)

structure MinPlusSolved (δ : ℝ) : Prop where
  minPlus : ∀ a : ℝ, 3 - δ < a → SolvedInTime EndStatement.MinPlusProduct a 0
  apsp : ∀ a : ℝ, 3 - δ < a → SolvedInTime EndStatement.APSP a 0

theorem minPlusSolved_of_explicitFrom {CA : ℝ} (hCA : 0 ≤ CA) (hp : PairsFromAllEdges CA)
    {δ : ℝ} {e : ℕ} (hδ : δ ≤ 1) (h : ExplicitFrom lightModelAE δ e) : MinPlusSolved δ := by
  obtain ⟨n₀, K, T, hT, hb⟩ := h
  have h4 : IsPowPolylog (fun n : ℕ => (n : ℝ) ^ 2) (3 - δ) :=
    (isBigOPow_natCast_pow 2).isPowPolylog.mono (by push_cast; linarith)
  refine ⟨fun _ ha => (FromClaims.solvedInPolylogTime_of_claim (fun _ h => realized_minPlusProduct _ h)
    fun κ hκ => ?_).solvedInTime ha,
    fun _ ha => (FromClaims.solvedInPolylogTime_of_claim (fun _ h => realized_apsp _ h)
    fun κ hκ => ?_).solvedInTime ha⟩
  · refine ⟨_, solvedIn_mp_of_allEdges hp hT, ?_⟩
    have h1 := isPowPolylog_logU_of_le (c := 1) (κ := κ) fun n hn =>
      ⟨Real.one_le_rpow (Nat.one_le_cast.2 hn) hκ, (one_mul _).ge⟩
    have h2 := (isPowPolylog_const 1).add (isPowPolylog_logU_mul_rpow (by norm_num : (1 : ℝ) ≤ 6) hκ)
    have h3 := ((isPowPolylog_rpow_mul_log_pow (3 - δ) e).const_mul (κ + 1)).const_mul K
    refine (((h1.mul ((((h2.mul (h3.add h4)).mono (by simp)).const_mul CA).add h4)).mono
      (by simp)).const_mul 1100).upperPowPolylog.mono_left ?_
    filter_upwards [eventually_le_of_explicit hb (c := 54) hκ] with n hn
    have h54 : (9 : ℝ) * (6 * (n : ℝ) ^ κ) = 54 * (n : ℝ) ^ κ := by ring
    have := logU_pos ((n : ℝ) ^ κ); have := logU_pos (6 * (n : ℝ) ^ κ)
    simp only [h54]; gcongr
  · obtain ⟨c, C₀, hc, hsq⟩ := claim_apspFromMinPlus
    refine ⟨_, hsq _ (solvedIn_mp_of_allEdges hp hT), ?_⟩
    have hc0 : (0 : ℝ) ≤ c := zero_le_one.trans hc
    have hmag (n : ℕ) (hn : 1 ≤ n) : 1 ≤ c * ((n : ℝ) * (n : ℝ) ^ κ) ∧
        c * ((n : ℝ) * (n : ℝ) ^ κ) ≤ c * (n : ℝ) ^ (κ + 1) :=
      ⟨one_le_mul_of_one_le_of_one_le hc (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 hn)
        (Real.one_le_rpow (Nat.one_le_cast.2 hn) hκ)),
      by rw [Real.rpow_add_one (by positivity), mul_comm (n : ℝ)]⟩
    have h0 := isPowPolylog_log.const_mul 6
    have h1 := isPowPolylog_logU_of_le hmag
    have h2 : IsPowPolylog (fun n : ℕ => 1 + logU (6 * (c * ((n : ℝ) * (n : ℝ) ^ κ)))) 0 :=
      (isPowPolylog_const 1).add (isPowPolylog_logU_of_le (c := 6 * c) (κ := κ + 1) fun n hn =>
        ⟨one_le_mul_of_one_le_of_one_le (by norm_num) (hmag n hn).1,
          by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hmag n hn).2 (by norm_num)⟩)
    have h3 := ((isPowPolylog_rpow_mul_log_pow (3 - δ) e).const_mul (κ + 1 + 1)).const_mul K
    have h5 := ((h4.mul ((isPowPolylog_const 1).add h1)).mono (b := 3 - δ) (by simp)).const_mul C₀
    refine ((h0.mul ((((h1.mul ((((h2.mul (h3.add h4)).mono (by simp)).const_mul CA).add h4)).mono
      (by simp)).const_mul 1100).add h5)).mono (by simp)).upperPowPolylog.mono_left ?_
    filter_upwards [eventually_le_of_explicit hb (c := 54 * c) (κ := κ + 1) (by linarith),
      eventually_ge_atTop 2] with n hn hn2
    have hmul : (9 : ℝ) * (6 * (c * ((n : ℝ) * (n : ℝ) ^ κ))) = 54 * c * (n : ℝ) ^ (κ + 1) := by
      rw [Real.rpow_add_one (by positivity)]; ring
    rw [← hmul] at hn
    have hclog : (Nat.clog 2 n : ℝ) + 1 ≤ 6 * Real.log n := by
      have h : (Nat.clog 2 n : ℝ) < Real.log n / Real.log 2 + 1 := by
        simpa [Real.logb] using Real.natCast_clog_lt_logb_add_one 2 n
      have hlog2 := Real.one_half_lt_log_two
      have := Real.log_le_log two_pos (by exact_mod_cast hn2 : (2 : ℝ) ≤ n)
      have : Real.log n / Real.log 2 ≤ 2 * Real.log n := by rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have h1l := logU_pos (c * ((n : ℝ) * (n : ℝ) ^ κ))
    have h2l := logU_pos (6 * (c * ((n : ℝ) * (n : ℝ) ^ κ)))
    have hX0 : 0 ≤ ((Nat.clog 2 n : ℝ) + 1) * (1100 * (logU (c * ((n : ℝ) * (n : ℝ) ^ κ)) *
        (CA * ((1 + logU (6 * (c * ((n : ℝ) * (n : ℝ) ^ κ)))) *
          (T n (9 * (6 * (c * ((n : ℝ) * (n : ℝ) ^ κ)))) + (n : ℝ) ^ 2)) + (n : ℝ) ^ 2)) +
        C₀ * ((n : ℝ) ^ 2 * (1 + logU (c * ((n : ℝ) * (n : ℝ) ^ κ))))) := by
      obtain ⟨_, _, Tn, _, -, -, hTn⟩ := hsq _ (solvedIn_mp_of_allEdges hp hT)
      exact (Nat.cast_nonneg (Tn n 1)).trans (hTn n 1 _ (by omega) le_rfl
        (by exact_mod_cast Real.one_le_rpow (Nat.one_le_cast.2 (by omega)) hκ))
    exact mul_le_mul hclog (by gcongr) (nonneg_of_mul_nonneg_right hX0 (by positivity)) (by positivity)

end ImprovedExponents.AllEdges
