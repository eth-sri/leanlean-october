module

public import NearlyMinimax.LowerSaddle
public import NearlyMinimax.CardinalGlobalBandL2

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace NearlyMinimax
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem log_profile_div_scale_tends_zero {f M : ℝ → ℝ} {c : ℝ}
    (hM : Tendsto M atTop atTop) (p : ℕ) (hc : 0 < c) (hf : ∀ᶠ x in atTop, 0 < f x)
    (hr : Tendsto (fun x => f x / (M x) ^ p) atTop (𝓝 c)) :
    Tendsto (fun x => Real.log (f x) / M x) atTop (𝓝 0) := by
  have hh := (((Real.continuousAt_log hc.ne').tendsto.comp hr).mul hM.inv_tendsto_atTop).add
    ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hM).const_mul (p : ℝ))
  simp only [mul_zero, add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [hf, hM.eventually (eventually_gt_atTop (0 : ℝ))] with x hx hMx
  simp only [Function.comp_apply, id_eq, Pi.inv_apply]
  rw [Real.log_div hx.ne' (pow_pos hMx p).ne', Real.log_pow]; field_simp [hMx.ne']; ring

theorem positive_profile_tends_zero_of_log_div_negative {f M : ℝ → ℝ} {c : ℝ}
    (hM : Tendsto M atTop atTop) (hc : c < 0) (hf : ∀ᶠ x in atTop, 0 < f x)
    (hr : Tendsto (fun x => Real.log (f x) / M x) atTop (𝓝 c)) :
    Tendsto f atTop (𝓝 0) :=
  (Real.tendsto_exp_atBot.comp (tendsto_atBot_of_div_negative hM hr hc)).congr' (hf.mono fun _ hx => Real.exp_log hx)

def lowerAliasH (s d m θ C : ℝ) (τM : ℕ → ℝ) (x : ℝ) : ℝ := 1 + Real.log (lowerSaddleN s d m θ C τM x)
def lowerAliasQ (s d m θ C Cact a : ℝ) (τM : ℕ → ℝ) (x : ℝ) : ℝ :=
  Cact * (lowerSaddleD d m x : ℝ) * lowerAliasH s d m θ C τM x *
    (lowerSaddleMu d m θ C x * lowerAliasH s d m θ C τM x) ^ (a / d)
def lowerAliasCutoff (s d m θ C c0 : ℝ) (τM : ℕ → ℝ) (x : ℝ) : ℝ :=
  lowerSaddleN s d m θ C τM x * Real.exp (-c0 * lowerSaddleD d m x)
def lowerAliasTargetScale (s d m θ C : ℝ) (τM : ℕ → ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  lowerSaddleN s d m θ C τM x * (lowerSaddleMu d m θ C x * lowerAliasH s d m θ C τM x) ^ (((r : ℝ) - 2) / d)
def lowerAliasFineTargetBound (d θ c0 : ℝ) : ℕ := Nat.ceil (3 + d * c0 * (((d + 8) / 4) / θ + 1))

def LowerAliasHierarchy (s d m θ C Cact Cs c0 : ℝ) (τM : ℕ → ℝ) (x : ℝ) : Prop :=
  1 < lowerAliasCutoff s d m θ C c0 τM x ∧
  τM (lowerSaddleM m x) ≤ c0 ∧
  lowerSaddleMu d m θ C x * lowerAliasH s d m θ C τM x ≤ 1 ∧
  Real.log (lowerAliasH s d m θ C τM x) ≤ lowerSaddleM m x ∧
  2 * Real.log (lowerAliasH s d m θ C τM x) < lowerSaddleOmega d m θ C x ∧
  lowerAliasQ s d m θ C Cact 2 τM x ≤ lowerAliasQ s d m θ C Cact 1 τM x ∧
  lowerAliasQ s d m θ C Cact 1 τM x ≤ 1 / 2 ∧
  (lowerSaddleD d m x : ℝ) ^ 2 * lowerAliasQ s d m θ C Cact 1 τM x ≤ 1 ∧
  Real.exp (τM (lowerSaddleM m x) * lowerSaddleD d m x) * lowerAliasCutoff s d m θ C c0 τM x / lowerSaddleN s d m θ C τM x ≤ 1 ∧
  Cs * (lowerSaddleD d m x : ℝ) * Real.exp (c0 * ((lowerSaddleD d m x : ℝ) + 1)) ≤ lowerSaddleN s d m θ C τM x ∧
  lowerAliasFineTargetBound d θ c0 ≤ lowerSaddleM m x ∧
  ∀ r : ℕ, lowerAliasCutoff s d m θ C c0 τM x < lowerAliasTargetScale s d m θ C τM r x → r ≤ lowerAliasFineTargetBound d θ c0

theorem lowerSaddleD_div_M_sq_tends_zero {d m : ℝ} (hd : 0 < d) (hm : 0 < m) :
    Tendsto (fun x => (lowerSaddleD d m x : ℝ) / (lowerSaddleM m x : ℝ) ^ 2) atTop (𝓝 0) := by
  have hh := (lowerSaddleD_div_M_limit hd hm).mul (lowerSaddleM_tendsto_atTop hm).inv_tendsto_atTop
  simp only [mul_zero] at hh
  exact hh.congr fun x => by simp only [Pi.inv_apply, div_eq_mul_inv, pow_two, mul_inv, mul_assoc]

theorem actual_lowerAlias_hierarchy {s d a b Cact Cs : ℝ}
    (hs : 1 < s) (hd : 4 * s < d) (ha : 0 < a) (hab : a < b) (hCact : 0 < Cact) (hCs : 0 < Cs) (C : ℝ) :
    ∀ᶠ x in atTop,
      LowerAliasHierarchy s d
        (lowerSaddleCoefficient s d (densityIntervalExponent a b))
        (lowerSaddleTheta s d (densityIntervalExponent a b)) C Cact Cs
        (densityIntervalExponent a b + 1) (shrunkDensityExponent a b) x := by
  let τ := densityIntervalExponent a b; let m := lowerSaddleCoefficient s d τ
  let θ := lowerSaddleTheta s d τ; let τM := shrunkDensityExponent a b; let c0 := τ + 1
  have hτ : 0 < τ := densityIntervalExponent_pos ha hab
  have hm : 0 < m := lowerSaddleCoefficient_pos hs hd hτ
  have hθ : 0 < θ := lowerSaddleTheta_pos hs hd hτ
  have hc0 : 0 < c0 := by positivity
  have hd0 : 0 < d := by linarith
  obtain ⟨Cτ, _, hcontrol⟩ := exists_actual_lowerExponentControl ha hab
  have hM := lowerSaddleM_tendsto_atTop hm
  have hM2 : Tendsto (fun x => (lowerSaddleM m x : ℝ) ^ 2) atTop atTop := by simpa only [pow_two] using hM.atTop_mul_atTop₀ hM
  have hHpos : ∀ᶠ x in atTop, 0 < lowerAliasH s d m θ C τM x :=
    ((lowerSaddleN_tendsto_atTop hs hd hm hθ hcontrol C).eventually (eventually_gt_atTop (1 : ℝ))).mono fun _ hx => by
      unfold lowerAliasH; linarith [Real.log_pos hx]
  have hDpos : ∀ᶠ x in atTop, 0 < (lowerSaddleD d m x : ℝ) :=
    (hM.eventually (eventually_gt_atTop (0 : ℝ))).mono fun _ hx => lt_of_lt_of_le (by positivity : 0 < (d + 8) / 4 * _) (Nat.le_ceil _)
  have hMuHpos : ∀ᶠ x in atTop, 0 < lowerSaddleMu d m θ C x * lowerAliasH s d m θ C τM x :=
    (eventually_gt_atTop (0 : ℝ)).and hHpos |>.mono fun _ ⟨hx, hH⟩ => by rw [lowerSaddleMu_eq_exp hx]; positivity
  have hlogH : Tendsto (fun x => Real.log (lowerAliasH s d m θ C τM x) / lowerSaddleM m x) atTop (𝓝 0) :=
    log_profile_div_scale_tends_zero hM 2 (by positivity : 0 < ((d - 4 * s) / (d * (d + 4))) / m ^ 2) hHpos <| by
      have hh := (hM.inv_tendsto_atTop.pow 2).add (lowerSaddleLogN_div_M_sq_limit hd0 hm hθ hcontrol s C)
      simp only [zero_pow (by decide : 2 ≠ 0), zero_add] at hh
      exact hh.congr fun x => by unfold lowerAliasH; simp only [Pi.inv_apply]; ring
  have hlogD : Tendsto (fun x => Real.log (lowerSaddleD d m x) / lowerSaddleM m x) atTop (𝓝 0) :=
    log_profile_div_scale_tends_zero hM 1 (by linarith : 0 < (d + 8) / 4) hDpos (by simpa only [pow_one] using lowerSaddleD_div_M_limit hd0 hm)
  have hMuHlog : Tendsto (fun x => Real.log (lowerSaddleMu d m θ C x * lowerAliasH s d m θ C τM x) / lowerSaddleM m x) atTop (𝓝 (-θ)) := by
    have hh := (lowerSaddleOmega_div_M_limit hd0 hm hθ C).neg.add hlogH
    simp only [add_zero] at hh
    exact hh.congr' ((eventually_gt_atTop (0 : ℝ)).and hHpos |>.mono fun x ⟨hx, hH⟩ => by
      dsimp only; rw [lowerSaddleMu_eq_exp hx, Real.log_mul (Real.exp_pos _).ne' hH.ne', Real.log_exp]; ring)
  have hMuH0 : Tendsto (fun x => lowerSaddleMu d m θ C x * lowerAliasH s d m θ C τM x) atTop (𝓝 0) :=
    positive_profile_tends_zero_of_log_div_negative hM (neg_neg_of_pos hθ) hMuHpos hMuHlog
  have hQlog : Tendsto (fun x => Real.log (lowerAliasQ s d m θ C Cact 1 τM x) / lowerSaddleM m x) atTop (𝓝 (-θ * (1 / d))) := by
    have hh := (((hM.inv_tendsto_atTop.const_mul (Real.log Cact)).add hlogD).add hlogH).add (hMuHlog.const_mul (1 / d))
    simp only [mul_zero, zero_add, mul_comm (1 / d)] at hh
    refine hh.congr' ?_
    filter_upwards [hDpos, hHpos, hMuHpos] with x hD hH hbase
    simp only [Pi.inv_apply]; unfold lowerAliasQ
    rw [Real.log_mul (mul_pos (mul_pos hCact hD) hH).ne' (Real.rpow_pos_of_pos hbase _).ne',
      Real.log_mul (mul_pos hCact hD).ne' hH.ne', Real.log_mul hCact.ne' hD.ne', Real.log_rpow hbase]; ring
  have hQpos : ∀ᶠ x in atTop, 0 < lowerAliasQ s d m θ C Cact 1 τM x := by
    filter_upwards [hDpos, hHpos, hMuHpos] with x hD hH hbase
    unfold lowerAliasQ; exact mul_pos (mul_pos (mul_pos hCact hD) hH) (Real.rpow_pos_of_pos hbase _)
  have hQ0 : Tendsto (lowerAliasQ s d m θ C Cact 1 τM) atTop (𝓝 0) :=
    positive_profile_tends_zero_of_log_div_negative hM (mul_neg_of_neg_of_pos (neg_neg_of_pos hθ) (div_pos one_pos hd0)) hQpos hQlog
  have hD2Q0 : Tendsto (fun x => (lowerSaddleD d m x : ℝ) ^ 2 * lowerAliasQ s d m θ C Cact 1 τM x) atTop (𝓝 0) := by
    have hh := (hlogD.const_mul 2).add hQlog; simp only [mul_zero, zero_add] at hh
    exact positive_profile_tends_zero_of_log_div_negative hM (mul_neg_of_neg_of_pos (neg_neg_of_pos hθ) (div_pos one_pos hd0))
      (hDpos.and hQpos |>.mono fun _ ⟨_, _⟩ => by positivity)
      (hh.congr' (hDpos.and hQpos |>.mono fun x ⟨hD, hQ⟩ => by dsimp only; rw [Real.log_mul (sq_pos_of_pos hD).ne' hQ.ne', Real.log_pow]; ring))
  have hA : 0 < ((d - 4 * s) / (d * (d + 4))) / m ^ 2 := by positivity
  have hcut : Tendsto (lowerAliasCutoff s d m θ C c0 τM) atTop atTop := by
    have hh := (lowerSaddleLogN_div_M_sq_limit hd0 hm hθ hcontrol s C).sub ((lowerSaddleD_div_M_sq_tends_zero hd0 hm).const_mul c0)
    simp only [mul_zero, sub_zero] at hh
    have hlog : Tendsto (fun x => Real.log (lowerAliasCutoff s d m θ C c0 τM x) / (lowerSaddleM m x : ℝ) ^ 2) atTop (𝓝 _) :=
      hh.congr fun x => by rw [lowerAliasCutoff, Real.log_mul (lowerSaddleN_positive ..).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    exact (Real.tendsto_exp_atTop.comp ((hM2.atTop_mul_pos hA hlog).congr'
      (hM.eventually (eventually_gt_atTop 0) |>.mono fun _ hx => mul_div_cancel₀ _ (sq_pos_of_pos hx).ne'))).congr
      fun _ => Real.exp_log (mul_pos (lowerSaddleN_positive ..) (Real.exp_pos _))
  have hsing : Tendsto (fun x => Cs * (lowerSaddleD d m x : ℝ) * Real.exp (c0 * ((lowerSaddleD d m x : ℝ) + 1)) /
      lowerSaddleN s d m θ C τM x) atTop (𝓝 0) := by
    have hlogD2 : Tendsto (fun x => Real.log (lowerSaddleD d m x) / (lowerSaddleM m x : ℝ) ^ 2) atTop (𝓝 0) := by
      have h := hlogD.mul hM.inv_tendsto_atTop; simp only [mul_zero] at h
      exact h.congr fun _ => by simp only [Pi.inv_apply, div_eq_mul_inv, pow_two, mul_inv, mul_assoc]
    have hh := ((((by simpa [Pi.inv_apply, div_eq_mul_inv] using hM2.inv_tendsto_atTop.const_mul (Real.log Cs) :
        Tendsto (fun x => Real.log Cs / (lowerSaddleM m x : ℝ) ^ 2) atTop (𝓝 0)).add hlogD2).add
      ((lowerSaddleD_div_M_sq_tends_zero hd0 hm).const_mul c0)).add
      (by simpa [Pi.inv_apply, div_eq_mul_inv] using hM2.inv_tendsto_atTop.const_mul c0 :
        Tendsto (fun x => c0 / (lowerSaddleM m x : ℝ) ^ 2) atTop (𝓝 0))).sub (lowerSaddleLogN_div_M_sq_limit hd0 hm hθ hcontrol s C)
    simp only [mul_zero, zero_add, zero_sub] at hh
    exact positive_profile_tends_zero_of_log_div_negative hM2 (neg_neg_of_pos hA)
      (hDpos.mono fun _ hD => div_pos (mul_pos (mul_pos hCs hD) (Real.exp_pos _)) (lowerSaddleN_positive ..))
      (hh.congr' (hDpos.mono fun x hD => by
        dsimp only; rw [Real.log_div (mul_pos (mul_pos hCs hD) (Real.exp_pos _)).ne' (lowerSaddleN_positive ..).ne',
          Real.log_mul (mul_pos hCs hD).ne' (Real.exp_pos _).ne', Real.log_mul hCs.ne' hD.ne', Real.log_exp]; ring))
  have hgap2 := (lowerSaddleOmega_div_M_limit hd0 hm hθ C).sub (hlogH.const_mul 2); simp only [mul_zero, sub_zero] at hgap2
  have hgap1 := (lowerSaddleOmega_div_M_limit hd0 hm hθ C).sub hlogH; simp only [sub_zero] at hgap1
  have hthr : Tendsto (fun x => 2 + d * c0 * ((lowerSaddleD d m x : ℝ) / (lowerSaddleOmega d m θ C x - Real.log (lowerAliasH s d m θ C τM x))))
      atTop (𝓝 (2 + d * c0 * (((d + 8) / 4) / θ))) :=
    (((lowerSaddleD_div_M_limit hd0 hm).div hgap1 hθ.ne').congr'
      (hM.eventually (eventually_gt_atTop 0) |>.mono fun _ hx => by simp only [Pi.div_apply, ← sub_div, div_div_div_cancel_right₀ hx.ne'])
      |>.const_mul (d * c0)).const_add 2
  filter_upwards [eventually_gt_atTop (0 : ℝ), hcut.eventually (eventually_gt_atTop (1 : ℝ)),
    (lowerSaddleTau_limit hm hcontrol).eventually (gt_mem_nhds (by linarith : τ < c0)),
    hMuH0.eventually (gt_mem_nhds zero_lt_one), hlogH.eventually (gt_mem_nhds zero_lt_one),
    hgap2.eventually (lt_mem_nhds hθ), hgap1.eventually (lt_mem_nhds hθ),
    hQ0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), hD2Q0.eventually (gt_mem_nhds zero_lt_one),
    hsing.eventually (gt_mem_nhds zero_lt_one),
    (lowerSaddleM_nat_tendsto_atTop hm).eventually (eventually_ge_atTop (lowerAliasFineTargetBound d θ c0)),
    hthr.eventually (gt_mem_nhds (by nlinarith : 2 + d * c0 * (((d + 8) / 4) / θ) < 3 + d * c0 * (((d + 8) / 4) / θ + 1))),
    hM.eventually (eventually_gt_atTop (0 : ℝ)), hMuHpos, hDpos, hHpos]
    with x hx hcut1 hτle hbase1 hlogH1 hg2 hg1 hQle hD2Qle hsingle hMbound hthr' hMpos hbase0 hD hH
  refine ⟨hcut1, hτle.le, hbase1.le, by simpa only [one_mul] using ((div_lt_iff₀ hMpos).1 hlogH1).le,
    (div_lt_div_iff_of_pos_right hMpos).mp (by simpa only [mul_div_assoc] using sub_pos.mp hg2),
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hbase0 hbase1.le (div_le_div_of_nonneg_right (by norm_num) hd0.le)) (by positivity),
    hQle.le, hD2Qle.le, ?_, by simpa only [one_mul] using ((div_lt_iff₀ (lowerSaddleN_positive ..)).1 hsingle).le, hMbound, ?_⟩
  · have he : Real.exp (τM (lowerSaddleM m x) * lowerSaddleD d m x) * lowerAliasCutoff s d m θ C c0 τM x / lowerSaddleN s d m θ C τM x =
        Real.exp ((τM (lowerSaddleM m x) - c0) * lowerSaddleD d m x) := by
      unfold lowerAliasCutoff
      calc _ = Real.exp (τM (lowerSaddleM m x) * lowerSaddleD d m x) * Real.exp (-c0 * lowerSaddleD d m x) := by
              field_simp [(lowerSaddleN_positive ..).ne']
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    rw [he]; exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hτle.le) (Nat.cast_nonneg _))
  · intro r hr
    have hgap : 0 < lowerSaddleOmega d m θ C x - Real.log (lowerAliasH s d m θ C τM x) :=
      (div_pos_iff_of_pos_right hMpos).1 (by rwa [← sub_div] at hg1)
    have hln := Real.log_lt_log (Real.exp_pos _) ((mul_lt_mul_iff_right₀ (lowerSaddleN_positive ..)).mp hr)
    rw [Real.log_exp, Real.log_rpow hbase0, lowerSaddleMu_eq_exp hx, Real.log_mul (Real.exp_pos _).ne' hH.ne', Real.log_exp] at hln
    have hm' := mul_lt_mul_of_pos_right hln hd0
    rw [show (((r : ℝ) - 2) / d * (-lowerSaddleOmega d m θ C x + Real.log (lowerAliasH s d m θ C τM x))) * d =
      -((r : ℝ) - 2) * (lowerSaddleOmega d m θ C x - Real.log (lowerAliasH s d m θ C τM x)) by field_simp [hd0.ne']; ring] at hm'
    have hrlt : (r : ℝ) < 2 + d * c0 * (lowerSaddleD d m x : ℝ) / (lowerSaddleOmega d m θ C x - Real.log (lowerAliasH s d m θ C τM x)) := by
      linarith [(lt_div_iff₀ hgap).2 (by nlinarith : ((r : ℝ) - 2) * (lowerSaddleOmega d m θ C x - Real.log (lowerAliasH s d m θ C τM x)) < d * c0 * (lowerSaddleD d m x : ℝ))]
    have hbound : (r : ℝ) < (lowerAliasFineTargetBound d θ c0 : ℝ) :=
      hrlt.trans ((by simpa only [mul_div_assoc] using hthr' : _ < 3 + d * c0 * (((d + 8) / 4) / θ + 1)).trans_le (Nat.le_ceil _))
    exact Nat.le_of_lt (by exact_mod_cast hbound)

def cardinalBandDimensionConstant (d : ℕ) : ℝ := (100 * (d : ℝ)) ^ 2 * 16 * spatialScaleIntegralConstant d
theorem cardinalBandDimensionConstant_nonneg (d : ℕ) : 0 ≤ cardinalBandDimensionConstant d := by
  unfold cardinalBandDimensionConstant spatialScaleIntegralConstant; positivity

def lowerAliasSpatialA (d R : ℕ) : ℝ := (R : ℝ) ^ 2 * (2 : ℝ) ^ d * (1 + cardinalBandDimensionConstant d) ^ R
def lowerAliasSpatialL (d R : ℕ) (c0 K : ℝ) : ℝ := c0 * K * ((d : ℝ) - 4) + R
theorem lowerAliasSpatialA_nonneg (d R : ℕ) : 0 ≤ lowerAliasSpatialA d R := by
  unfold lowerAliasSpatialA; have := cardinalBandDimensionConstant_nonneg d; positivity

theorem cardinalBandSquareBudget_cutoff_le {d r R : ℕ} {M D K c0 N : ℝ}
    (hd : 4 ≤ d) (hr : r ≤ R) (hM : 0 ≤ M) (hD : 0 ≤ D) (hK : 0 ≤ K) (hc0 : 0 ≤ c0)
    (hDK : D ≤ K * M) (hN : 0 < N) (hell : 1 ≤ N * Real.exp (-c0 * D)) (hH : Real.log (1 + Real.log N) ≤ M) :
    (r : ℝ) ^ 2 * (2 : ℝ) ^ d * cardinalBandSquareBudget d r (N * Real.exp (-c0 * D)) ≤
      lowerAliasSpatialA d R * N ^ (4 - (d : ℝ)) * Real.exp (lowerAliasSpatialL d R c0 K * M) := by
  have hC := cardinalBandDimensionConstant_nonneg d
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hellN : N * Real.exp (-c0 * D) ≤ N := by nlinarith [Real.exp_le_one_iff.mpr (by nlinarith : -c0 * D ≤ 0)]
  have hN1 : 1 ≤ N := hell.trans hellN
  have hlog : 1 + Real.log (N * Real.exp (-c0 * D)) ≤ Real.exp M :=
    (add_le_add_right (Real.log_le_log (by positivity) hellN) 1).trans
      (by simpa only [Real.exp_log (by linarith [Real.log_nonneg hN1] : 0 < 1 + Real.log N)] using Real.exp_le_exp.mpr hH)
  have hlogpower : (1 + Real.log (N * Real.exp (-c0 * D))) ^ (r - 2) ≤ Real.exp ((R : ℝ) * M) :=
    (pow_le_pow_left₀ (by linarith [Real.log_nonneg hell]) hlog _).trans
      ((pow_le_pow_right₀ (Real.one_le_exp_iff.mpr hM) (by omega)).trans_eq (Real.exp_nat_mul M R).symm)
  have hCpower : (cardinalBandDimensionConstant d) ^ (r - 1) ≤ (1 + cardinalBandDimensionConstant d) ^ R :=
    (pow_le_pow_left₀ hC (by linarith) (r - 1)).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have hr2 : (r : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hr 2
  have hscale : (N * Real.exp (-c0 * D)) ^ (4 - (d : ℝ)) ≤ N ^ (4 - (d : ℝ)) * Real.exp ((c0 * K * ((d : ℝ) - 4)) * M) := by
    rw [Real.mul_rpow hN.le (Real.exp_pos _).le, ← Real.exp_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hDK (show 0 ≤ c0 * ((d : ℝ) - 4) by positivity)])) (Real.rpow_nonneg hN.le _)
  have hl0 : 0 ≤ 1 + Real.log (N * Real.exp (-c0 * D)) := by linarith [Real.log_nonneg hell]
  have hbound := mul_le_mul (mul_le_mul (mul_le_mul hr2 (le_refl ((2 : ℝ) ^ d)) (by positivity) (sq_nonneg _)) hCpower (by positivity) (by positivity))
    (mul_le_mul hscale hlogpower (by positivity) (by positivity)) (by positivity) (by positivity)
  unfold cardinalBandSquareBudget at hbound ⊢
  unfold cardinalBandDimensionConstant at hbound
  calc _ = ((r : ℝ) ^ 2 * (2 : ℝ) ^ d * ((100 * (d : ℝ)) ^ 2 * 16 * spatialScaleIntegralConstant d) ^ (r - 1)) *
        ((N * Real.exp (-c0 * D)) ^ (4 - (d : ℝ)) * (1 + Real.log (N * Real.exp (-c0 * D))) ^ (r - 2)) := by ring
    _ ≤ _ := hbound
    _ = _ := by
      unfold lowerAliasSpatialA lowerAliasSpatialL cardinalBandDimensionConstant
      rw [show Real.exp ((c0 * K * ((d : ℝ) - 4) + (R : ℝ)) * M) = Real.exp ((c0 * K * ((d : ℝ) - 4)) * M) * Real.exp ((R : ℝ) * M) by rw [← Real.exp_add]; congr 1; ring]
      ring

def lowerAliasSpatialFixedL (d : ℕ) (θ c0 : ℝ) : ℝ :=
  lowerAliasSpatialL d (lowerAliasFineTargetBound d θ c0) c0 (((d : ℝ) + 8) / 4 + 1)

theorem lowerSaddleD_le_fixed_linear {d m x : ℝ} (hd : 0 < d) (hM : 1 ≤ (lowerSaddleM m x : ℝ)) :
    (lowerSaddleD d m x : ℝ) ≤ ((d + 8) / 4 + 1) * lowerSaddleM m x := lowerSaddleD_le_fixed_multiple hd.le hM

theorem lowerAliasSpatialFixedL_nonneg {d : ℕ} (hd : 4 ≤ d) (θ : ℝ) {c0 : ℝ} (hc0 : 0 ≤ c0) :
    0 ≤ lowerAliasSpatialFixedL d θ c0 := by
  unfold lowerAliasSpatialFixedL lowerAliasSpatialL
  have : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have : (0 : ℝ) ≤ (d : ℝ) - 4 := by linarith
  positivity

end NearlyMinimax
