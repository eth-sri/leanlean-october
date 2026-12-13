module
public import ImprovedExponents.Batch.Program
public import ImprovedExponents.Batch.Total
public import ThreeSumApsp.Util.Asymptotics.SoftOSqrtPow
public import ImprovedExponents.Pipeline.HostBound
public import ImprovedExponents.AllEdges.Model

@[expose] public section
noncomputable section
set_option exponentiation.threshold 5000
namespace ImprovedExponents.Batch
open ThreeSumApsp Light Real AllEdges

theorem gain (n : ℕ) : (n:ℝ)^ (0.002091:ℝ) ≤ saving * (saving:ℝ)^stage n := by
  have h : n ≤ 2^(4782*Power.fixed.e*(stage n+1)) := by
    rw [pow_mul,pow_mul];exact (Nat.lt_pow_succ_log_self radix_gt n).le
  generalize stage n = k at *
  calc _ ≤ ((2:ℝ)^(4782*Power.fixed.e*(k+1)))^(0.002091:ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast h) (by norm_num)
       _ ≤ (2:ℝ)^(10*Power.fixed.e*(k+1)) := by
          rw [← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_natCast (2:ℝ) (10*Power.fixed.e*(k+1))]
          apply rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) Power.fixed.e]
       _ = _ := by rw [pow_mul,pow_succ'];simp [saving]

theorem logs_bound {n U : ℕ} {κ : ℝ} (hn : 3 ≤ n) (hk : 1 ≤ κ) (hu : (U:ℝ) ≤ (n:ℝ) ^ κ) :
    (logs n U:ℝ) ≤ 6400*κ*log n^5 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h := Real.self_le_rpow_of_one_le hn' hk
  have hV : (↑(3*(U+n)+1:ℕ):ℝ) ≤ 2^3 * (n:ℝ)^κ := by push_cast; linarith
  have hlog := Real.log_le_log (by positivity) hV
  rw [log_mul (by positivity) (by positivity), log_pow, log_rpow (by linarith)] at hlog
  have h1 := Real.one_le_log_natCast_of_three_le hn
  have h2 : log 2 ≤ κ * log n := le_trans (log_le_log (y := (n:ℝ)) (by norm_num)
      (by exact_mod_cast (by omega : 2 ≤ n))) (by nlinarith)
  have hb : (bits n U:ℝ) ≤ 25*κ*log n := by
    have := natLog_succ_le (n := 3*(U+n)+1) (by omega)
    unfold bits; push_cast at *; nlinarith
  unfold logs;rw [Nat.cast_mul,Nat.cast_pow]
  calc _ ≤ 25*κ*log n * (4*log n)^4 := by
          have := natLog_succ_le (n := n) (by omega)
          gcongr
       _ = _ := by ring

theorem _root_.ImprovedExponents.saved : ExplicitFrom lightModelAE 0.002091 5 := by
  obtain ⟨C,h⟩ := time_bound
  refine ⟨3,C*6400*↑saving,timeUpTo time,pair, fun n κ u hn hk hu => timeUpTo_le fun U hU => ?_⟩
  have hpos : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hv : 0 < saving := by unfold saving;positivity
  have ht : (time n U:ℝ) * (saving:ℝ)^stage n ≤ C * (logs n U:ℝ) * n^3 := by
    exact_mod_cast h n U (by omega)
  have hl := logs_bound hn hk (hU.trans (max_le hu (by positivity)))
  have ht' := ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg C)) (by positivity))
  refine le_of_mul_le_mul_right ?_ (show 0 < (saving:ℝ)^stage n by positivity)
  calc _ ≤ _ := ht'
       _ = (C:ℝ)*6400*(κ*((n:ℝ)^(3-(0.002091:ℝ))*log n^5))* (n:ℝ)^(0.002091:ℝ) := by
           rw [Real.rpow_sub hpos, Real.rpow_ofNat]
           field_simp
       _ ≤ (C:ℝ)*6400*(κ*((n:ℝ)^(3-(0.002091:ℝ))*log n^5))* (saving*(saving:ℝ)^stage n) := by
           gcongr; exact gain _
       _ = _ := by ring
end ImprovedExponents.Batch
