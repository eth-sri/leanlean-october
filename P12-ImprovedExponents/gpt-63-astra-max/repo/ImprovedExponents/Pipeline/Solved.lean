module

public import ThreeSumApsp.Programs.Sec3.Theorem21b.Apsp.TimeBound
public import ThreeSumApsp.Programs.Sec3.Theorem21b.MinPlus.TimeBound
public import ThreeSumApsp.Programs.Sec3.Theorem21b.NegativeTriangle.Passes
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Tactic.Common
public import Mathlib.Data.List.MinMax
public import ThreeSumApsp.Programs.Sec3.Theorem17.Witnesses.Scan
public import ThreeSumApsp.RunningTimes.FromClaims.Bounds
public import ThreeSumApsp.RunningTimes.Sec3.Theorem19.Layout
public import ThreeSumApsp.RunningTimes.Sec3.Theorem22.ApspLayout
public import ThreeSumApsp.RunningTimes.Sec3.Theorem22.MinPlusLayout
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.Program
public import ThreeSumApsp.Programs.Sec3.Theorem21a.Convolution.TimeBound
public import ThreeSumApsp.RunningTimes.Sec3.Theorem22.ThreeSumLayout
public import ImprovedExponents.Pipeline.HostBound

@[expose] public section

namespace ImprovedExponents

open ThreeSumApsp ThreeSumApsp.WordRam Light Light.Sec3

/-- Exact Triangle in `O(n^a)` steps of the word RAM for every `a > 3 - δ`, from the explicit
bound `K κ n^{3-δ} (log n)^e` from some size on. -/
theorem exactTriangle_of_explicitFrom {δ} {e} (h : ExplicitFrom lightModel δ e) {a}
    (ha : 3 - δ < a) : SolvedInTime EndStatement.ExactTriangle a 0 := by
  obtain ⟨n₀, K, T, hT, hb⟩ := h
  refine FromClaims.solvedInTime_of_claim realized_exactTriangle fun κ _ =>
    ⟨T, hT, UpperPowPolylog.upperBigOPow ⟨K * max κ 1, e, ?_⟩ ha⟩
  filter_upwards [Filter.eventually_ge_atTop (max n₀ 1)] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast by omega
  have h := hb n (max κ 1) (n ^ κ) (by omega) (by simp)
    (Real.rpow_le_rpow_of_exponent_le hn1 (by simp))
  linarith

open ThreeSumApsp ThreeSumApsp.WordRam Light Light.Sec3 Light.Sec3.ChanHe ThreeSumApsp.ChanHe Filter

/-- The reduction uses only one triangle size. It is both `Õ(√n)` and at least `√n`,
so its calls eventually all fall under the asymptotic estimate. -/
theorem threeSumDirect {δ} {e} (h : ExplicitFrom lightModel δ e)
    (hδ : δ ≤ 1) {a} (ha : 2 - δ / 2 < a) : SolvedInTime EndStatement.ThreeSum a 0 := by
  obtain ⟨n₀, K, T, ⟨P, p, t, r, hr, hs, hT⟩, hb⟩ := h
  obtain ⟨_, _, hc⟩ := isHost_c3.1 P p t r hs
  obtain ⟨_, _, h3⟩ := isHost_s3.1 _ _ _ _ hc
  have ht : Realized EndStatement.ThreeSum (fun n u => coreTime (c3Time t) n ⌊u⌋₊) :=
    wrap3Sum.realizedOf (isHost_s3.2 _ (isHost_c3.2 _ hr)) h3 (by simp)
  intro k
  let s := fun n => Nat.sqrt (len3 k n) + 1
  have hsq : SoftOSqrtPow (fun n => Nat.sqrt (len3 k n)) 1 := by
    refine (by growth_sqrt [softO_mPar k] : SoftOSqrtPow
      (fun n => 3 * mPar n (n ^ k)) 1).of_le fun n _ => ?_
    rw [← Nat.sqrt_eq' (3 * _)]
    apply Nat.sqrt_le_sqrt
    rw [len3, mul_pow]
    omega
  have hsize : SoftOSqrtPow s 1 := by growth_sqrt [hsq]
  have hown : SoftOSqrtPow (fun n => c3Own (len3 k n)) 3 := by
    unfold c3Own c3Time c3RoundTime convFillTime
    growth_sqrt [hsq]
  have hs' := (hsize.isPowPolylog (a := 1/2) (by norm_num)).isPowLittleO
  let m := 2 * k + 1
  have hi := ((isPowPolylog_rpow_mul_log_pow (3 - δ) e).isPowLittleO.comp hs'
    (by linarith) (by norm_num)).const_mul m |>.const_mul K
  have hf := ((ClaimF.softO_ownAt k).isPowPolylog rfl).isPowLittleO.mono (b := 2 - δ/2)
    (by linarith)
  have hall := hf.add ((((ClaimF.softO_callsAt).isPowPolylog rfl).isPowLittleO.mul
    (((hown.isPowPolylog rfl).isPowLittleO.mono (by linarith)).add
      ((hs'.const_mul 2).mul hi))).mono (by linarith))
  have bound : UpperBigOPow (fun n : ℕ => coreTime (c3Time t) n (boundAt k n)) a := by
    refine (hall.upperPowLittleO.mono_left ?_).upperBigOPow ha
    filter_upwards [eventually_ge_atTop ((n₀ + 321)^2)] with n hn
    have hlen : n ≤ s n ^ 2 := by
      refine le_trans ?_ (Nat.lt_succ_sqrt' (len3 k n)).le
      have h1 : Nat.sqrt n + 1 ≤ mPar n (n ^ k) := by
        unfold mPar wPar Lam
        grind
      unfold len3
      nlinarith [Nat.lt_succ_sqrt' n, Nat.pow_le_pow_left h1 2]
    have hs : n₀ + 321 ≤ s n := by nlinarith
    have hmag : 2 * magAt k n + 1 ≤ s n ^ m := by
      rw [pow_succ, pow_mul]
      have hn' : 1 ≤ n := (by positivity : 0 < (n₀+321)^2).trans_le hn
      have hpow := Nat.one_le_pow k n hn'
      unfold magAt boundAt
      apply le_trans _ (Nat.mul_le_mul (Nat.pow_le_pow_left hlen k) (show 321 ≤ s n by omega))
      omega
    have ht := (hT (s n) (2 * magAt k n + 1) _ (by omega) (by omega) (Nat.cast_le.mpr hmag)).trans
      (hb _ m _ (by omega) (by unfold m; simp) (by simp))
    rw [coreTime_eq, c3Time_eq]
    unfold s at *
    push_cast at *
    gcongr
  obtain ⟨C, hC⟩ := bound
  refine FromClaims.solvedAt_of_realized _ k ht (C := C) ?_
  filter_upwards [hC] with n hn
  rw [Real.rpow_natCast, ← Nat.cast_pow, Nat.floor_natCast, pow_zero, mul_one]
  exact hn
end ImprovedExponents
