module

public import NearlyMinimax.LowerSaddle
public import NearlyMinimax.Ternary

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open Filter MeasureTheory Set
open scoped Topology

namespace NearlyMinimax

section
/-! Actual source activity hierarchy for the rounded lower saddle. These
numeric theorems derive small row ratios and legal fine targets from fixed
parameters, rather than assuming an activity estimate. -/

set_option backward.isDefEq.respectTransparency false

section
variable {f M : ℝ → ℝ} {c : ℝ} (hM : Tendsto M atTop atTop)
include hM

/-- A positive polynomial-scale profile has logarithm negligible against the scale. -/
theorem log_profile_div_scale_tends_zero
    (p : ℕ) (hc : 0 < c)
    (hf : ∀ᶠ x in atTop, 0 < f x)
    (hr : Tendsto (fun x => f x / (M x)^p) atTop (𝓝 c)) :
    Tendsto (fun x => Real.log (f x) / M x) atTop (𝓝 0) := by
  have hfirst := ((Real.continuousAt_log hc.ne').tendsto.comp hr).mul hM.inv_tendsto_atTop
  have hh := hfirst.add ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hM).const_mul (p : ℝ))
  simp only [mul_zero, add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [hf, hM.eventually (eventually_gt_atTop (0 : ℝ))] with x hx hMx
  simp only [Function.comp_apply, id_eq, Pi.inv_apply]
  rw [Real.log_div hx.ne' (pow_pos hMx p).ne', Real.log_pow]
  ring

theorem positive_profile_tends_zero_of_log_div_negative
    (hc : c < 0) (hf : ∀ᶠ x in atTop, 0 < f x)
    (hr : Tendsto (fun x => Real.log (f x) / M x) atTop (𝓝 c)) :
    Tendsto f atTop (𝓝 0) := by
  refine (Real.tendsto_exp_atBot.comp (tendsto_atBot_of_div_negative hM hr hc)).congr' (hf.mono fun x hx => Real.exp_log hx)

end

section
variable (s d m θ C c0 Cact a : ℝ) (τM : ℕ → ℝ) (r : ℕ) (x : ℝ)

def lowerAliasH : ℝ :=
  1 + Real.log (lowerSaddleN s d m θ C τM x)

def lowerAliasQ : ℝ :=
  Cact * (lowerSaddleD d m x : ℝ) * lowerAliasH s d m θ C τM x *
    (lowerSaddleMu d m θ C x * lowerAliasH s d m θ C τM x)^(a/d)

def lowerAliasCutoff : ℝ :=
  lowerSaddleN s d m θ C τM x * Real.exp (-c0 * lowerSaddleD d m x)

def lowerAliasTargetScale : ℝ :=
  lowerSaddleN s d m θ C τM x *
    (lowerSaddleMu d m θ C x * lowerAliasH s d m θ C τM x)^(((r : ℝ)-2)/d)

end

variable {s d m θ τ Cτ : ℝ} {τM : ℕ → ℝ}

section
variable (hs : 1 < s) (hd : 4*s < d) (hm : 0 < m) (hθ : 0 < θ)
  (hcontrol : LowerExponentControl τM τ Cτ) {Cact : ℝ} (hCact : 0 < Cact) (C : ℝ)
include hs hd hm hθ hcontrol in
theorem lowerAliasH_eventually_positive :
    ∀ᶠ x in atTop, 0 < lowerAliasH s d m θ C τM x := by
  filter_upwards [(lowerSaddleN_tendsto_atTop hs hd hm hθ hcontrol C).eventually
    (eventually_gt_atTop (1 : ℝ))] with x hx
  unfold lowerAliasH
  linarith [Real.log_pos hx]

include hs hd hm hθ hcontrol in
theorem log_lowerAliasH_div_M_tends_zero :
    Tendsto (fun x => Real.log (lowerAliasH s d m θ C τM x) / lowerSaddleM m x)
      atTop (𝓝 0) := by
  have hd0 : 0 < d := by linarith
  apply log_profile_div_scale_tends_zero (lowerSaddleM_tendsto_atTop hm) 2
    (by positivity : 0 < ((d-4*s)/(d*(d+4)))/m^2)
    (lowerAliasH_eventually_positive hs hd hm hθ hcontrol C)
  have hh := ((lowerSaddleM_tendsto_atTop hm).inv_tendsto_atTop.pow 2).add (lowerSaddleLogN_div_M_sq_limit hd0 hm hθ hcontrol s C)
  simp only [zero_pow (by decide : 2 ≠ 0), zero_add] at hh
  convert hh using 1
  funext x
  simp only [lowerAliasH, add_div, one_div, Pi.inv_apply, inv_pow]

theorem log_lowerSaddleD_div_M_tends_zero (hd : 0 < d) (hm : 0 < m) :
    Tendsto (fun x => Real.log (lowerSaddleD d m x) / lowerSaddleM m x)
      atTop (𝓝 0) := by
  refine log_profile_div_scale_tends_zero (lowerSaddleM_tendsto_atTop hm) 1
    (by linarith : 0 < (d+8)/4) ?_ (by simpa only [pow_one] using lowerSaddleD_div_M_limit hd hm)
  filter_upwards [(lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop (0 : ℝ))] with x hx
  exact lt_of_lt_of_le (by positivity : 0 < (d+8)/4 * (lowerSaddleM m x : ℝ)) (Nat.le_ceil _)

include hs hd hm hθ hcontrol

/-- The exact source product mu*H has strictly negative logarithmic slope. -/
theorem lowerAliasMuH_log_div_M_limit :
    Tendsto (fun x => Real.log (lowerSaddleMu d m θ C x * lowerAliasH s d m θ C τM x) /
      lowerSaddleM m x) atTop (𝓝 (-θ)) := by
  have hh := (lowerSaddleOmega_div_M_limit (d := d) (by linarith) hm hθ C).neg.add
    (log_lowerAliasH_div_M_tends_zero hs hd hm hθ hcontrol C)
  simp only [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), lowerAliasH_eventually_positive hs hd hm hθ hcontrol C]
    with x hx hH
  rw [lowerSaddleMu_eq_exp hx, Real.log_mul (Real.exp_pos _).ne' hH.ne', Real.log_exp]
  ring

theorem lowerAliasMuH_tends_zero :
    Tendsto (fun x => lowerSaddleMu d m θ C x * lowerAliasH s d m θ C τM x) atTop (𝓝 0) := by
  apply positive_profile_tends_zero_of_log_div_negative (lowerSaddleM_tendsto_atTop hm)
    (neg_neg_of_pos hθ)
  · filter_upwards [eventually_gt_atTop (0 : ℝ), lowerAliasH_eventually_positive hs hd hm hθ hcontrol C] with x hx hH
    rw [lowerSaddleMu_eq_exp hx]
    positivity
  · exact lowerAliasMuH_log_div_M_limit hs hd hm hθ hcontrol C

omit hs hd hm hθ hcontrol in
theorem lowerSaddleD_eventually_positive (hd : 0 < d) (hm : 0 < m) :
    ∀ᶠ x in atTop, 0 < (lowerSaddleD d m x : ℝ) := by
  filter_upwards [(lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop (0 : ℝ))] with x hx
  exact lt_of_lt_of_le (by positivity : 0 < (d+8)/4 * (lowerSaddleM m x : ℝ)) (Nat.le_ceil _)

theorem lowerAliasMuH_eventually_positive :
    ∀ᶠ x in atTop, 0 < lowerSaddleMu d m θ C x * lowerAliasH s d m θ C τM x := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), lowerAliasH_eventually_positive hs hd hm hθ hcontrol C] with x hx hH
  rw [lowerSaddleMu_eq_exp hx]
  positivity

include hCact in
/-- Every fixed target exponent a has the exact negative exponential slope -a*theta/d. -/
theorem lowerAliasQ_log_div_M_limit (a : ℝ) :
    Tendsto (fun x => Real.log (lowerAliasQ s d m θ C Cact a τM x) / lowerSaddleM m x)
      atTop (𝓝 (-θ * (a/d))) := by
  have hd0 : 0 < d := by linarith
  have hh := ((((lowerSaddleM_tendsto_atTop hm).inv_tendsto_atTop.const_mul (Real.log Cact)).add (log_lowerSaddleD_div_M_tends_zero hd0 hm)).add
    (log_lowerAliasH_div_M_tends_zero hs hd hm hθ hcontrol C)).add
      ((lowerAliasMuH_log_div_M_limit hs hd hm hθ hcontrol C).const_mul (a/d))
  simp only [mul_zero, zero_add, mul_comm (a/d)] at hh
  refine hh.congr' ?_
  filter_upwards [lowerSaddleD_eventually_positive hd0 hm,
    lowerAliasH_eventually_positive hs hd hm hθ hcontrol C,
    lowerAliasMuH_eventually_positive hs hd hm hθ hcontrol C] with x hD hH hbase
  simp only [Pi.inv_apply]
  unfold lowerAliasQ
  rw [Real.log_mul (mul_pos (mul_pos hCact hD) hH).ne' (Real.rpow_pos_of_pos hbase _).ne',
    Real.log_mul (mul_pos hCact hD).ne' hH.ne', Real.log_mul hCact.ne' hD.ne', Real.log_rpow hbase]
  ring

include hCact

/-- All source row-ratio smallness conditions follow eventually for fixed Cact. -/
theorem eventually_lowerAlias_row_smallness :
    ∀ᶠ x in atTop,
      lowerSaddleMu d m θ C x * lowerAliasH s d m θ C τM x ≤ 1 ∧
      Real.log (lowerAliasH s d m θ C τM x) ≤ lowerSaddleM m x ∧
      2 * Real.log (lowerAliasH s d m θ C τM x) < lowerSaddleOmega d m θ C x ∧
      lowerAliasQ s d m θ C Cact 2 τM x ≤ lowerAliasQ s d m θ C Cact 1 τM x ∧
      lowerAliasQ s d m θ C Cact 1 τM x ≤ 1/2 ∧
      (lowerSaddleD d m x : ℝ)^2 * lowerAliasQ s d m θ C Cact 1 τM x ≤ 1 := by
  have hd0 : 0 < d := by linarith
  have hgap := (lowerSaddleOmega_div_M_limit hd0 hm hθ C).sub
    ((log_lowerAliasH_div_M_tends_zero hs hd hm hθ hcontrol C).const_mul 2)
  simp only [mul_zero, sub_zero] at hgap
  have lowerAliasD_sq_Q_tends_zero :
      Tendsto (fun x => (lowerSaddleD d m x : ℝ)^2 * lowerAliasQ s d m θ C Cact 1 τM x)
        atTop (𝓝 0) := by
    have hd0 : 0 < d := by linarith
    have hh := ((log_lowerSaddleD_div_M_tends_zero hd0 hm).const_mul 2).add
      (lowerAliasQ_log_div_M_limit hs hd hm hθ hcontrol hCact C 1)
    simp only [mul_zero, zero_add] at hh
    have hqpos : ∀ᶠ x in atTop, 0 < lowerAliasQ s d m θ C Cact 1 τM x := by
      filter_upwards [lowerSaddleD_eventually_positive hd0 hm,
        lowerAliasH_eventually_positive hs hd hm hθ hcontrol C,
        lowerAliasMuH_eventually_positive hs hd hm hθ hcontrol C] with x hD hH hbase
      unfold lowerAliasQ
      positivity
    apply positive_profile_tends_zero_of_log_div_negative (lowerSaddleM_tendsto_atTop hm)
      (mul_neg_of_neg_of_pos (neg_neg_of_pos hθ) (div_pos (by norm_num : (0 : ℝ)<1) hd0))
    · filter_upwards [lowerSaddleD_eventually_positive hd0 hm, hqpos] with x hD hQ
      positivity
    · refine hh.congr' ?_
      filter_upwards [lowerSaddleD_eventually_positive hd0 hm, hqpos] with x hD hQ
      rw [Real.log_mul (sq_pos_of_pos hD).ne' hQ.ne', Real.log_pow]
      ring
  have lowerAliasQ_tends_zero : Tendsto (lowerAliasQ s d m θ C Cact 1 τM) atTop (𝓝 0) := by
    have hd0 : 0 < d := by linarith
    apply positive_profile_tends_zero_of_log_div_negative (lowerSaddleM_tendsto_atTop hm)
      (mul_neg_of_neg_of_pos (neg_neg_of_pos hθ) (div_pos (by norm_num : (0 : ℝ)<1) hd0))
    · filter_upwards [lowerSaddleD_eventually_positive hd0 hm,
        lowerAliasH_eventually_positive hs hd hm hθ hcontrol C,
        lowerAliasMuH_eventually_positive hs hd hm hθ hcontrol C] with x hD hH hbase
      unfold lowerAliasQ
      positivity
    · exact lowerAliasQ_log_div_M_limit hs hd hm hθ hcontrol hCact C 1
  filter_upwards [
    (lowerAliasMuH_tends_zero hs hd hm hθ hcontrol C).eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1)),
    (log_lowerAliasH_div_M_tends_zero hs hd hm hθ hcontrol C).eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1)),
    hgap.eventually (lt_mem_nhds hθ),
    lowerAliasQ_tends_zero.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ)<1/2)),
    lowerAliasD_sq_Q_tends_zero.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ)<1)),
    (lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop (0 : ℝ)),
    lowerAliasMuH_eventually_positive hs hd hm hθ hcontrol C,
    lowerSaddleD_eventually_positive hd0 hm, lowerAliasH_eventually_positive hs hd hm hθ hcontrol C]
    with x hbase hlog hgap hq hsmall hM hbase0 hD hH
  refine ⟨hbase.le, by simpa only [one_mul] using ((div_lt_iff₀ hM).1 hlog).le, ?_, ?_, hq.le, hsmall.le⟩
  · apply (div_lt_div_iff_of_pos_right hM).mp
    grind
  · unfold lowerAliasQ
    bound

end

section
variable (hd : 0 < d) (hm : 0 < m)
include hm

theorem lowerSaddleM_sq_tendsto_atTop :
    Tendsto (fun x => (lowerSaddleM m x : ℝ)^2) atTop atTop := by
  simpa only [pow_two] using (lowerSaddleM_tendsto_atTop hm).atTop_mul_atTop₀ (lowerSaddleM_tendsto_atTop hm)

include hd

theorem lowerSaddleD_div_M_sq_tends_zero :
    Tendsto (fun x => (lowerSaddleD d m x : ℝ) / (lowerSaddleM m x : ℝ)^2) atTop (𝓝 0) := by
  have hh := (lowerSaddleD_div_M_limit hd hm).mul (lowerSaddleM_tendsto_atTop hm).inv_tendsto_atTop
  simp only [mul_zero] at hh
  convert hh using 1
  funext x
  simp only [Pi.inv_apply, div_eq_mul_inv, pow_two, mul_inv, mul_assoc]

theorem log_lowerSaddleD_div_M_sq_tends_zero :
    Tendsto (fun x => Real.log (lowerSaddleD d m x) / (lowerSaddleM m x : ℝ)^2) atTop (𝓝 0) := by
  have hh := (log_lowerSaddleD_div_M_tends_zero hd hm).mul (lowerSaddleM_tendsto_atTop hm).inv_tendsto_atTop
  simp only [mul_zero] at hh
  convert hh using 1
  funext x
  simp only [Pi.inv_apply, div_eq_mul_inv, pow_two, mul_inv, mul_assoc]

end

section
variable (hs : 1 < s) (hd : 4*s < d) (hm : 0 < m) (hθ : 0 < θ)
  (hcontrol : LowerExponentControl τM τ Cτ) {Cact Cs : ℝ} (hCs : 0 < Cs) (C c0 : ℝ)
include hs hd hm hθ hcontrol

include hCs

theorem eventually_lowerAlias_singleton_le :
    ∀ᶠ x in atTop, Cs * (lowerSaddleD d m x : ℝ) *
      Real.exp (c0*((lowerSaddleD d m x : ℝ)+1)) ≤ lowerSaddleN s d m θ C τM x := by
  have lowerAliasSingleton_ratio_tends_zero :
      Tendsto (fun x => Cs * (lowerSaddleD d m x : ℝ) *
        Real.exp (c0*((lowerSaddleD d m x : ℝ)+1)) / lowerSaddleN s d m θ C τM x)
        atTop (𝓝 0) := by
    have hd0 : 0 < d := by linarith
    have hA : 0 < ((d-4*s)/(d*(d+4)))/m^2 := by positivity
    have hconst : Tendsto (fun x => Real.log Cs / (lowerSaddleM m x : ℝ)^2) atTop (𝓝 0) := by
      simpa only [Pi.inv_apply, div_eq_mul_inv, mul_zero] using (lowerSaddleM_sq_tendsto_atTop
        hm).inv_tendsto_atTop.const_mul (Real.log Cs)
    have hh := (((hconst.add (log_lowerSaddleD_div_M_sq_tends_zero hd0 hm)).add
      ((lowerSaddleD_div_M_sq_tends_zero hd0 hm).const_mul c0)).add (by
          simpa only [Pi.inv_apply, div_eq_mul_inv, mul_zero] using (lowerSaddleM_sq_tendsto_atTop
            hm).inv_tendsto_atTop.const_mul c0)).sub
        (lowerSaddleLogN_div_M_sq_limit hd0 hm hθ hcontrol s C)
    simp only [mul_zero, zero_add, zero_sub] at hh
    apply positive_profile_tends_zero_of_log_div_negative (lowerSaddleM_sq_tendsto_atTop hm) (neg_neg_of_pos hA)
    · filter_upwards [lowerSaddleD_eventually_positive hd0 hm] with x hD
      exact div_pos (mul_pos (mul_pos hCs hD) (Real.exp_pos _)) (lowerSaddleN_positive _ _ _ _ _ _ _)
    · refine hh.congr' ?_
      filter_upwards [lowerSaddleD_eventually_positive hd0 hm] with x hD
      rw [Real.log_div (mul_pos (mul_pos hCs hD) (Real.exp_pos _)).ne' (lowerSaddleN_positive _ _ _ _ _ _ _).ne',
        Real.log_mul (mul_pos hCs hD).ne' (Real.exp_pos _).ne', Real.log_mul hCs.ne' hD.ne', Real.log_exp]
      ring
  filter_upwards [lowerAliasSingleton_ratio_tends_zero.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ)<1))] with x hx
  simpa only [one_mul] using ((div_lt_iff₀ (lowerSaddleN_positive _ _ _ _ _ _ _)).1 hx).le

omit hs hd hm hθ hcontrol hCs

include hs hd hm hθ hcontrol in
theorem eventually_lowerAlias_cutoff_guards
    {c0 : ℝ} (hc0 : τ < c0) (C : ℝ) :
    ∀ᶠ x in atTop, 1 < lowerAliasCutoff s d m θ C c0 τM x ∧
      τM (lowerSaddleM m x) ≤ c0 ∧
      Real.exp (τM (lowerSaddleM m x) * lowerSaddleD d m x) *
        lowerAliasCutoff s d m θ C c0 τM x / lowerSaddleN s d m θ C τM x ≤ 1 := by
  have lowerAliasCutoff_tendsto_atTop :
      Tendsto (lowerAliasCutoff s d m θ C c0 τM) atTop atTop := by
    have hd0 : 0 < d := by linarith
    have hh := (lowerSaddleLogN_div_M_sq_limit hd0 hm hθ hcontrol s C).sub
      ((lowerSaddleD_div_M_sq_tends_zero hd0 hm).const_mul c0)
    simp only [mul_zero, sub_zero] at hh
    have hlog : Tendsto (fun x => Real.log (lowerAliasCutoff s d m θ C c0 τM x) /
        (lowerSaddleM m x : ℝ)^2) atTop (𝓝 (((d-4*s)/(d*(d+4)))/m^2)) := by
      convert hh using 1
      funext x
      rw [lowerAliasCutoff, Real.log_mul (lowerSaddleN_positive _ _ _ _ _ _ _).ne' (Real.exp_pos _).ne',
        Real.log_exp]
      ring
    have hdiv := (lowerSaddleM_sq_tendsto_atTop hm).atTop_mul_pos (by positivity) hlog
    have ht : Tendsto (fun x => Real.log (lowerAliasCutoff s d m θ C c0 τM x)) atTop atTop := by
      refine hdiv.congr' ?_
      filter_upwards [(lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop (0 : ℝ))] with x hx
      field_simp
    convert Real.tendsto_exp_atTop.comp ht using 1
    funext x
    exact (Real.exp_log (mul_pos (lowerSaddleN_positive _ _ _ _ _ _ _) (Real.exp_pos _))).symm
  filter_upwards [lowerAliasCutoff_tendsto_atTop.eventually
    (eventually_gt_atTop (1 : ℝ)), (lowerSaddleTau_limit hm hcontrol).eventually (gt_mem_nhds hc0)] with x hell hτ
  exact ⟨hell, hτ.le, by
    have he : Real.exp (τM (lowerSaddleM m x) * lowerSaddleD d m x) *
        lowerAliasCutoff s d m θ C c0 τM x / lowerSaddleN s d m θ C τM x =
        Real.exp ((τM (lowerSaddleM m x)-c0)*lowerSaddleD d m x) := by
      unfold lowerAliasCutoff
      trans Real.exp (τM (lowerSaddleM m x) * lowerSaddleD d m x) * Real.exp (-c0 * lowerSaddleD d m x)
      · field_simp [(lowerSaddleN_positive s d m θ C τM x).ne']
      rw [← Real.exp_add]; ring

    rw [he]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hτ.le) (Nat.cast_nonneg _))⟩

/-- One fixed rounded integer bounds every nonzero fine-band target. -/
def lowerAliasFineTargetBound (d θ c0 : ℝ) : ℕ :=
  Nat.ceil (3 + d*c0*(((d+8)/4)/θ + 1))

include hs hd hm hθ hcontrol in
theorem eventually_lowerAlias_fine_targets
    {c0 : ℝ} (hc0 : 0 < c0) (C : ℝ) :
    ∀ᶠ x in atTop,
      lowerAliasFineTargetBound d θ c0 ≤ lowerSaddleM m x ∧
      ∀ r : ℕ, lowerAliasCutoff s d m θ C c0 τM x < lowerAliasTargetScale s d m θ C τM r x →
        r ≤ lowerAliasFineTargetBound d θ c0 := by
  have hd0 : 0 < d := by linarith
  have hglim := (lowerSaddleOmega_div_M_limit hd0 hm hθ C).sub
    (log_lowerAliasH_div_M_tends_zero hs hd hm hθ hcontrol C)
  simp only [sub_zero] at hglim
  have lowerAliasD_div_gap_limit :
      Tendsto (fun x => (lowerSaddleD d m x : ℝ) /
        (lowerSaddleOmega d m θ C x - Real.log (lowerAliasH s d m θ C τM x)))
        atTop (𝓝 (((d+8)/4)/θ)) := by
    have hd0 : 0 < d := by linarith
    have hgap := (lowerSaddleOmega_div_M_limit hd0 hm hθ C).sub
      (log_lowerAliasH_div_M_tends_zero hs hd hm hθ hcontrol C)
    simp only [sub_zero] at hgap
    refine ((lowerSaddleD_div_M_limit hd0 hm).div hgap hθ.ne').congr' ?_
    filter_upwards [(lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop (0 : ℝ))] with x hx
    simp only [Pi.div_apply, ← sub_div, div_div_div_cancel_right₀ hx.ne']
  have hmargin : 2 + d*c0*(((d+8)/4)/θ) < 3 + d*c0*(((d+8)/4)/θ+1) := by nlinarith
  filter_upwards [((lowerAliasD_div_gap_limit.const_mul (d*c0)).const_add 2).eventually (gt_mem_nhds hmargin),
    (lowerSaddleM_nat_tendsto_atTop hm).eventually (eventually_ge_atTop (lowerAliasFineTargetBound d θ c0)),
    hglim.eventually (lt_mem_nhds hθ),
    (lowerSaddleM_tendsto_atTop hm).eventually (eventually_gt_atTop (0 : ℝ)),
    lowerAliasMuH_eventually_positive hs hd hm hθ hcontrol C,
    lowerAliasH_eventually_positive hs hd hm hθ hcontrol C, eventually_gt_atTop (0 : ℝ)]
    with x hthreshold hM hgapnorm hMpos hbase hH hx
  refine ⟨hM, fun r hr => ?_⟩
  let H := lowerAliasH s d m θ C τM x
  let ω := lowerSaddleOmega d m θ C x
  let D := ↑(lowerSaddleD d m x)
  let r' := ↑r
  have hrlt : r' < 2 + d*c0*D/(ω-Real.log H) := by
    have hln := Real.log_lt_log (Real.exp_pos _)
      ((mul_lt_mul_iff_right₀ (lowerSaddleN_positive s d m θ C τM x)).mp hr)
    rw [Real.log_exp, Real.log_rpow hbase, lowerSaddleMu_eq_exp hx, Real.log_mul (Real.exp_pos _).ne' hH.ne', Real.log_exp] at hln
    have hm := mul_lt_mul_of_pos_right hln hd0
    have he : ((r'-2)/d * (-ω + Real.log H))*d = -(r'-2)*(ω-Real.log H) := by
      field_simp [hd0.ne']
      ring
    rw [he] at hm
    have hp : (r'-2)*(ω-Real.log H) < d*c0*D := by nlinarith
    have hv := (lt_div_iff₀ (by
        have hg : 0 < (lowerSaddleOmega d m θ C x - Real.log (lowerAliasH s d m θ C τM x)) / lowerSaddleM m
          x := by
          grind
        simpa only [zero_mul] using (lt_div_iff₀ hMpos).1 hg)).2 hp
    linarith
  have hbound : (r : ℝ) < (lowerAliasFineTargetBound d θ c0 : ℝ) := by
    apply hrlt.trans
    have hthr : 2 + d*c0*(lowerSaddleD d m x : ℝ) /
        (lowerSaddleOmega d m θ C x - Real.log (lowerAliasH s d m θ C τM x)) <
        3 + d*c0*(((d+8)/4)/θ+1) := by grind
    exact hthr.trans_le (Nat.le_ceil _)
  exact Nat.le_of_lt (by exact_mod_cast hbound)

/-- The complete source activity hierarchy, with a fixed target-count bound. -/
def LowerAliasHierarchy (s d m θ C Cact Cs c0 : ℝ) (τM : ℕ → ℝ) (x : ℝ) : Prop :=
  1 < lowerAliasCutoff s d m θ C c0 τM x ∧
  τM (lowerSaddleM m x) ≤ c0 ∧
  lowerSaddleMu d m θ C x * lowerAliasH s d m θ C τM x ≤ 1 ∧
  Real.log (lowerAliasH s d m θ C τM x) ≤ lowerSaddleM m x ∧
  2 * Real.log (lowerAliasH s d m θ C τM x) < lowerSaddleOmega d m θ C x ∧
  lowerAliasQ s d m θ C Cact 2 τM x ≤ lowerAliasQ s d m θ C Cact 1 τM x ∧
  lowerAliasQ s d m θ C Cact 1 τM x ≤ 1/2 ∧
  (lowerSaddleD d m x : ℝ)^2 * lowerAliasQ s d m θ C Cact 1 τM x ≤ 1 ∧
  Real.exp (τM (lowerSaddleM m x) * lowerSaddleD d m x) *
    lowerAliasCutoff s d m θ C c0 τM x / lowerSaddleN s d m θ C τM x ≤ 1 ∧
  Cs * (lowerSaddleD d m x : ℝ) * Real.exp (c0*((lowerSaddleD d m x : ℝ)+1)) ≤
    lowerSaddleN s d m θ C τM x ∧
  lowerAliasFineTargetBound d θ c0 ≤ lowerSaddleM m x ∧
  ∀ r : ℕ, lowerAliasCutoff s d m θ C c0 τM x < lowerAliasTargetScale s d m θ C τM r x →
    r ≤ lowerAliasFineTargetBound d θ c0

include hs hd hm hθ hcontrol

end

/-- The entire hierarchy holds for the paper's actual canonical M, grid,
mu, N and shrunk density endpoints, with c0=tau+1 and fixed representation
constants. The displayed activity bounds are consequences, not premises. -/
theorem actual_lowerAlias_hierarchy {s d a b Cact Cs : ℝ}
    (hs : 1 < s) (hd : 4*s < d) (ha : 0 < a) (hab : a < b)
    (hCact : 0 < Cact) (hCs : 0 < Cs) (C : ℝ) :
    ∀ᶠ x in atTop,
      LowerAliasHierarchy s d
        (lowerSaddleCoefficient s d (densityIntervalExponent a b))
        (lowerSaddleTheta s d (densityIntervalExponent a b)) C Cact Cs
        (densityIntervalExponent a b + 1) (shrunkDensityExponent a b) x := by
  have hτ := densityIntervalExponent_pos ha hab
  obtain ⟨Cτ,_,hcontrol⟩ := exists_actual_lowerExponentControl ha hab
  have hm : 0 < (lowerSaddleCoefficient s d (densityIntervalExponent a b)) := lowerSaddleCoefficient_pos hs hd hτ
  have hθ : 0 < (lowerSaddleTheta s d (densityIntervalExponent a b)) := lowerSaddleTheta_pos hs hd hτ
  let c0 := (densityIntervalExponent a b) + 1
  have hc0 : 0 < c0 := by linarith
  have hτc0 : (densityIntervalExponent a b) < c0 := by linarith
  filter_upwards [eventually_lowerAlias_row_smallness hs hd hm hθ hcontrol hCact C,
    eventually_lowerAlias_cutoff_guards hs hd hm hθ hcontrol hτc0 C,
    eventually_lowerAlias_singleton_le hs hd hm hθ hcontrol hCs C c0,
    eventually_lowerAlias_fine_targets hs hd hm hθ hcontrol hc0 C]
    with x hrow hcut hsingle hfine
  rcases hrow with ⟨hbase,hlog,hgap,hq21,hq1,hDq⟩
  exact ⟨hcut.1,hcut.2.1,hbase,hlog,hgap,hq21,hq1,hDq,hcut.2.2,hsingle,hfine⟩
end

/-! The scalar passage from the full score energy and update cost to the
manuscript's quantitative lower bound. -/

def localScorePathLength (c B I : ℝ) : ℝ := c / (1 + B + I)

section
variable (x : ℝ) {c B I η score : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (hI : 0 ≤ I)
include hc hB hI in
theorem localScorePathLength_pos : 0 < localScorePathLength c B I := div_pos hc (by positivity)

theorem localScorePathLength_energy_le (hc : 0 ≤ c)
    (hB : 0 ≤ B) (hI : 0 ≤ I) : localScorePathLength c B I * I ≤ c := by
  rw [localScorePathLength, div_mul_eq_mul_div]
  apply (div_le_iff₀ (by linarith only [hB, hI])).mpr
  nlinarith

theorem three_term_square_le {B I : ℝ} :
    (1 + B + I) ^ 2 ≤ 3 * (1 + B ^ 2 + I ^ 2) := by
  nlinarith only [sq_nonneg (1 - B), sq_nonneg (1 - I), sq_nonneg (B - I)]

/-! Actual exponential-series tails used to sum the local score energies. -/

def poissonCountWeight (k : ℕ) : ℝ := x ^ k / (k.factorial : ℝ)

theorem poissonCountWeight_nonneg {x : ℝ} (hx : 0 ≤ x) {k : ℕ} :
    0 ≤ poissonCountWeight x k := by unfold poissonCountWeight; positivity

theorem poissonCountWeight_summable : Summable (poissonCountWeight x) :=
  Real.summable_pow_div_factorial x

theorem poissonCountWeight_tsum :
    (∑' k, poissonCountWeight x k) = Real.exp x := by
  simpa only [poissonCountWeight, Real.exp_eq_exp_ℝ] using
    (NormedSpace.expSeries_div_hasSum_exp x).tsum_eq

end

section
variable {x : ℝ} (hx : 0 ≤ x) {a : ℕ}
include hx

theorem poissonCountWeight_add_le (j : ℕ) :
    poissonCountWeight x (a + j) ≤ poissonCountWeight x a * poissonCountWeight x j := by
  have hf : (a.factorial : ℝ) * (j.factorial : ℝ) ≤ ((a + j).factorial : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add a j)
  simpa only [poissonCountWeight, pow_add, div_mul_div_comm] using div_le_div_of_nonneg_left (pow_nonneg hx (a + j))
      (mul_pos (by positivity) (by positivity)) hf

end

/-! Binomial count energies are bounded by the actual factorial-weighted
series. Geometric full-response bounds prove that the series is finite. -/

theorem polynomial_count_factor_le {k : ℕ} (r : ℕ) :
    (k : ℝ) ^ r ≤ ((2 : ℝ) ^ r) ^ k := by
  have hk : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  simpa only [← pow_mul, Nat.mul_comm] using pow_le_pow_left₀ (Nat.cast_nonneg k) hk r

section
/-! The explicit fixed constant and factorial bookkeeping in the paper's
raw-energy lemma. All constants are chosen before the sample size. -/

set_option backward.isDefEq.respectTransparency false

section
variable (CB C5 C6 C7 cf ch : ℝ)

def rawCostConstants : Fin 7 → ℝ :=
  ![1, C6, ch, 1 + CB ^ 2, 3 * (C5 + C7) * cf ^ 4,
    3 * C6 ^ 2 * cf ^ 4, Real.exp ch * ch * cf ^ 4 * (CB + 1) ^ 2]

def rawCostConstant : ℝ :=
  Finset.univ.sup' (by simp) (rawCostConstants CB C5 C6 C7 cf ch)

theorem rawCostConstant_ge (i : Fin 7) :
    rawCostConstants CB C5 C6 C7 cf ch i ≤ rawCostConstant CB C5 C6 C7 cf ch :=
  Finset.le_sup' _ (Finset.mem_univ i)

theorem rawCostConstant_ge_one :
    1 ≤ rawCostConstant CB C5 C6 C7 cf ch := rawCostConstant_ge _ _ _ _ _ _ 0

end

variable {n v mu eta4 h4s cf c C F : ℝ} (hv : 0 < v) (hmu : mu = n * v) (hn : 0 ≤ n)
  (hcf : 0 ≤ cf) (hp4s : 0 ≤ h4s) (heta : eta4 = cf ^ 4 * h4s)
include hv hmu hn hcf hp4s heta

theorem factorial_succ_energy_reduction
    (hc : 0 ≤ c) (hcC : c ≤ C) (hF : 0 ≤ F) (m : ℕ) :
    v⁻¹ * (eta4 * F * (c * mu) ^ (m + 1) / (m + 1).factorial) ≤
      c * cf ^ 4 * n * h4s * F * (C * mu) ^ m / (m + 1).factorial := by
  have hmu0 : 0 ≤ mu := by bound
  have hp : (c * mu) ^ (m + 1) ≤ c * mu * (C * mu) ^ m := by
    rw [pow_succ]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hc hmu0) (mul_le_mul_of_nonneg_right hcC hmu0) _) (mul_nonneg hc hmu0)
  calc
    _ ≤ v⁻¹ * (eta4 * F * (c * mu * (C * mu) ^ m) / (m + 1).factorial) := by
      bound
    _ = _ := by grind

omit hn hcf hp4s

theorem inverse_volume_pair_energy :
    v⁻¹ * (eta4 * mu ^ 2 * F) = cf ^ 4 * (n ^ 2 * v * h4s * F) := by
  grind

omit hv hmu heta

theorem raw_energy_cost_bound {B Bl E Fdef Fal CB C5 C6 C7 cf ch : ℝ}
    (hv : 0 < v) (hmu : mu = n * v) (hn : 0 ≤ n) (hp4s : 0 ≤ h4s)
    (heta : eta4 = cf ^ 4 * h4s) (hB : 1 ≤ B) (hBl : 0 ≤ Bl)
    (hCB : 0 ≤ CB) (hC5 : 0 ≤ C5) (hC6 : 0 ≤ C6) (hC7 : 0 ≤ C7)
    (hcf : 0 ≤ cf) (hch : 0 ≤ ch) (hFdef : 0 ≤ Fdef) (hFal : 0 ≤ Fal)
    (hcost : Bl ≤ CB * B) {M D : ℕ}
    (hE : E ≤ 3 * (C5 + C7) * eta4 * mu ^ 2 * Fdef +
      3 * C6 * eta4 * Fal * (C6 * mu) ^ (M + 1) / (M + 1).factorial +
      Real.exp ch * eta4 * (Bl + 1) ^ 2 * (ch * mu) ^ (D + 1) / (D + 1).factorial) :
    let CG := rawCostConstant CB C5 C6 C7 cf ch
    1 + Bl ^ 2 + v⁻¹ * E ≤ CG * (B ^ 2 + n ^ 2 * v * h4s * Fdef +
      n * h4s * Fal * (CG * mu) ^ M / (M + 1).factorial +
      n * h4s * B ^ 2 * (CG * mu) ^ D / (D + 1).factorial) := by
  let CG := rawCostConstant CB C5 C6 C7 cf ch
  change _ ≤ CG * _
  have hCG : 1 ≤ CG := rawCostConstant_ge_one _ _ _ _ _ _
  have hC6G : C6 ≤ CG := rawCostConstant_ge _ _ _ _ _ _ 1
  have hchG : ch ≤ CG := rawCostConstant_ge _ _ _ _ _ _ 2
  have hBG : 1 + CB ^ 2 ≤ CG := rawCostConstant_ge _ _ _ _ _ _ 3
  have hpG : 3 * (C5 + C7) * cf ^ 4 ≤ CG := rawCostConstant_ge _ _ _ _ _ _ 4
  have haG : 3 * C6 ^ 2 * cf ^ 4 ≤ CG := rawCostConstant_ge _ _ _ _ _ _ 5
  have htG : Real.exp ch * ch * cf ^ 4 * (CB + 1) ^ 2 ≤ CG :=
    rawCostConstant_ge _ _ _ _ _ _ 6
  have hB0 : 0 ≤ B := by linarith only [hB]
  have hmu0 : 0 ≤ mu := by rw [hmu]; positivity
  have hCG0 : 0 ≤ CG := by linarith only [hCG]
  have hb1 : 1 ≤ B ^ 2 := by nlinarith only [hB]
  have hbase : 1 + Bl ^ 2 ≤ CG * B ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right hBG (sq_nonneg B)
    nlinarith only [hh, hb1, by
        calc
          _ ≤ (CB * B) ^ 2 := (sq_le_sq₀ hBl (mul_nonneg hCB hB0)).mpr hcost
          _ = _ := mul_pow _ _ _]
  have hp : v⁻¹ * (3 * (C5 + C7) * eta4 * mu ^ 2 * Fdef) ≤
      CG * (n ^ 2 * v * h4s * Fdef) := by
    rw [show 3 * (C5 + C7) * eta4 * mu ^ 2 * Fdef =
      3 * (C5 + C7) * (eta4 * mu ^ 2 * Fdef) by ring, mul_left_comm,
      inverse_volume_pair_energy hv hmu heta]
    convert mul_le_mul_of_nonneg_right hpG
      (by positivity : 0 ≤ n ^ 2 * v * h4s * Fdef) using 1 <;> ring
  have ha : v⁻¹ * (3 * C6 * eta4 * Fal * (C6 * mu) ^ (M + 1) / (M + 1).factorial) ≤
      CG * (n * h4s * Fal * (CG * mu) ^ M / (M + 1).factorial) := by
    have hr := factorial_succ_energy_reduction hv hmu hn hcf hp4s heta hC6 hC6G hFal M
    have hh := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 3 * C6)
    apply le_trans (by convert hh using 1 <;> ring)
    convert mul_le_mul_of_nonneg_right haG
      (by positivity : 0 ≤ n * h4s * Fal * (CG * mu) ^ M / (M + 1).factorial) using 1 <;> ring
  have ht : v⁻¹ * (Real.exp ch * eta4 * (Bl + 1) ^ 2 * (ch * mu) ^ (D + 1) /
      (D + 1).factorial) ≤
      CG * (n * h4s * B ^ 2 * (CG * mu) ^ D / (D + 1).factorial) := by
    have hr := factorial_succ_energy_reduction hv hmu hn hcf hp4s heta hch hchG
      (show 0 ≤ (1 : ℝ) by norm_num) D
    have hh := mul_le_mul_of_nonneg_left hr
      (by positivity : 0 ≤ Real.exp ch * (Bl + 1) ^ 2)
    have hab : (Bl + 1) ^ 2 ≤ (CB + 1) ^ 2 * B ^ 2 := by nlinarith
    have hk := mul_le_mul_of_nonneg_right hab
      (by positivity : 0 ≤ Real.exp ch * ch * cf ^ 4 * n * h4s *
        (CG * mu) ^ D / (D + 1).factorial)
    apply le_trans (by convert hh using 1 <;> ring)
    apply le_trans (by convert hk using 1 <;> ring)
    convert mul_le_mul_of_nonneg_right htG
      (by positivity : 0 ≤ n * h4s * B ^ 2 * (CG * mu) ^ D / (D + 1).factorial) using 1 <;> ring
  have hscaled := mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr hv.le)
  linarith
end

section
/-! The exact raw-energy expression at the actual lower saddle gives the
squared target risk scale. This module is purely numerical: no minimax or
desired-rate premise occurs in its raw-energy input. -/

set_option backward.isDefEq.respectTransparency false

/-- The three actual primitive local-score energy contributions. -/
def lowerSaddleRawEnergyBound (s d m θ C cf C5 C6 C7 ch Bl : ℝ)
    (τM : ℕ → ℝ) (x : ℝ) : ℝ :=
  let η := lowerSaddleEta s d m θ C cf x
  let μ := lowerSaddleMu d m θ C x
  let N := lowerSaddleN s d m θ C τM x
  let M := lowerSaddleM m x
  let D := lowerSaddleD d m x
  3*(C5+C7)*η^4*μ^2*N^(-d) +
    3*C6*η^4*(Real.exp (2*τM M*M)*N^(4-d))*(C6*μ)^(M+1)/(M+1).factorial +
    Real.exp ch*η^4*(Bl+1)^2*(ch*μ)^(D+1)/(D+1).factorial

variable {s d a b m θ C cf CB C5 C6 C7 ch x : ℝ}

/-- The actual shrunk-endpoint saddle supplies the cost bound eventually;
the only remaining variables are the genuine raw activity and energy. -/
theorem eventually_actual_lowerSaddle_raw_cost {C : ℝ}
    (hs : 1 < s) (hd : 4*s < d) (ha : 0 < a) (hab : a < b)
    (hcf : 0 ≤ cf) (hCB : 0 ≤ CB) (hC5 : 0 ≤ C5) (hC6 : 0 ≤ C6)
    (hC7 : 0 ≤ C7) (hch : 0 ≤ ch)
    (hC : 1+Real.log (rawCostConstant CB C5 C6 C7 cf ch)+
      (d^2-16*s)/(d*(d+4))*lowerSaddleTheta s d (densityIntervalExponent a b)+
      2*d*densityIntervalExponent a b/(d+4) < C) :
    ∀ᶠ x : ℝ in atTop,
      let m := lowerSaddleCoefficient s d (densityIntervalExponent a b)
      let θ := lowerSaddleTheta s d (densityIntervalExponent a b)
      let τM := shrunkDensityExponent a b
      let B := lowerSaddleActivity s d m θ C τM x
      ∀ Bl E : ℝ, 1 ≤ B → 0 ≤ Bl → Bl ≤ CB*B →
        E ≤ lowerSaddleRawEnergyBound s d m θ C cf C5 C6 C7 ch Bl τM x →
      1+Bl^2+(lowerSaddleH d m θ C x)^(-d)*E ≤
        3*rawCostConstant CB C5 C6 C7 cf ch*B^2 := by
  filter_upwards [(show ∀ᶠ x : ℝ in atTop,
      let m := lowerSaddleCoefficient s d (densityIntervalExponent a b)
      let θ := lowerSaddleTheta s d (densityIntervalExponent a b)
      let τM := shrunkDensityExponent a b
      (rawCostConstant CB C5 C6 C7 cf ch) * ((lowerSaddleActivity s d m θ C τM x) ^ 2 + lowerSaddleEnergyOne s d m θ
        C τM x +
        lowerSaddleEnergyTwo s d m θ C (rawCostConstant CB C5 C6 C7 cf ch) τM x + lowerSaddleEnergyThree s d m θ C
          (rawCostConstant CB C5 C6 C7 cf ch) τM x) ≤
          3 * (rawCostConstant CB C5 C6 C7 cf ch) * (lowerSaddleActivity s d m θ C τM x) ^ 2 by
      have hτ := densityIntervalExponent_pos ha hab
      obtain ⟨Cτ, _, hcontrol⟩ := exists_actual_lowerExponentControl ha hab
      exact eventually_lowerSaddle_numeric_cost hs hd (lowerSaddleCoefficient_pos hs hd hτ)
        (lowerSaddleTheta_pos hs hd hτ) (lt_of_lt_of_le zero_lt_one (rawCostConstant_ge_one _ _ _ _ _ _)) hcontrol (lowerSaddle_canonical_balance hs hd hτ) hC),
    eventually_ge_atTop (0:ℝ)] with x hx hx0
  dsimp only at hx ⊢
  intro Bl E hB hBl hcost hE
  let m' := lowerSaddleCoefficient s d (densityIntervalExponent a b)
  let θ' := lowerSaddleTheta s d (densityIntervalExponent a b)
  let τM' := shrunkDensityExponent a b
  have lowerSaddle_raw_energy_cost :
      let CG := rawCostConstant CB C5 C6 C7 cf ch
      1+Bl^2+(lowerSaddleH d m' θ' C x)^(-d)*E ≤
        CG*((lowerSaddleActivity s d m' θ' C τM' x)^2+
          lowerSaddleEnergyOne s d m' θ' C τM' x+
          lowerSaddleEnergyTwo s d m' θ' C CG τM' x+
          lowerSaddleEnergyThree s d m' θ' C CG τM' x) := by
    let h := lowerSaddleH d m' θ' C x
    have hh : 0 < h := lowerSaddleH_positive _ _ _ _ _
    have hp : h^d*h^(4*s) = h^(d+4*s) := (Real.rpow_add hh _ _).symm
    have hr := raw_energy_cost_bound (n := x) (v := h^d)
      (mu := lowerSaddleMu d m' θ' C x) (eta4 := (lowerSaddleEta s d m' θ' C cf x)^4)
      (h4s := h^(4*s)) (B := lowerSaddleActivity s d m' θ' C τM' x) (Bl := Bl) (E := E)
      (Fdef := (lowerSaddleN s d m' θ' C τM' x)^(-d))
      (Fal := Real.exp (2*τM' (lowerSaddleM m' x)*lowerSaddleM m' x)*
        (lowerSaddleN s d m' θ' C τM' x)^(4-d))
      (CB := CB) (C5 := C5) (C6 := C6) (C7 := C7) (cf := cf) (ch := ch)
      (Real.rpow_pos_of_pos hh _)
      (rfl) hx0 (Real.rpow_nonneg hh.le _) (by
          unfold lowerSaddleEta
          rw [mul_pow, ← Real.rpow_mul_natCast hh.le]
          ring) hB hBl hCB hC5 hC6 hC7 hcf hch
      (Real.rpow_nonneg (lowerSaddleN_positive _ _ _ _ _ _ _).le _)
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (lowerSaddleN_positive _ _ _ _ _ _ _).le _))
      hcost hE
    dsimp only at hr ⊢
    rw [Real.rpow_neg hh.le] at ⊢
    have he1 : x^2*h^d*h^(4*s)*(lowerSaddleN s d m' θ' C τM' x)^(-d) =
        lowerSaddleEnergyOne s d m' θ' C τM' x := by
      unfold lowerSaddleEnergyOne
      grind
    rw [he1] at hr
    simpa only [lowerSaddleEnergyTwo, lowerSaddleEnergyThree, ← mul_assoc] using hr
  exact lowerSaddle_raw_energy_cost.trans hx

/-- A true cost denominator bound yields the square of the actual saddle
risk. This is algebra, without a statistical lower-bound premise. -/
theorem lowerSaddle_cost_risk_reduction {den CG ctr : ℝ}
    {τM : ℕ → ℝ} (hden : 0 < den) (hCG : 0 < CG) (hctr : 0 ≤ ctr)
    (hcost : den ≤ 3*CG*(lowerSaddleActivity s d m θ C τM x)^2) :
    ctr/(3*CG)*(lowerSaddleRisk s d m θ C cf τM x)^2 ≤
      ctr*(lowerSaddleEta s d m θ C cf x)^4/den := by
  apply le_trans _
    (div_le_div_of_nonneg_left
      (by positivity : 0 ≤ ctr*(lowerSaddleEta s d m θ C cf x)^4) hden hcost)
  apply le_of_eq
  unfold lowerSaddleRisk
  field_simp
end

section
/-! The genuine mass-exception penalty is negligible compared with the
squared lower saddle scale. Constants are fixed before any model domain. -/

set_option backward.isDefEq.respectTransparency false

/-- The exact numeric lower envelope, after the true tilted exceptional
penalty, dominates a fixed positive multiple of the manuscript's squared
scale. No statistical risk or desired-rate premise is used. -/
theorem eventually_actual_lowerSaddle_penalized_rate_square
    {s d a b cf CG ctr cm Cmgf DV : ℝ}
    (hs : 1 < s) (hd : 4*s < d) (ha : 0 < a) (hab : a < b)
    (hcf : 0 < cf) (hCG : 0 < CG) (hctr : 0 < ctr)
    (hcm : 0 < cm) (hCmgf : 0 < Cmgf) (C : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
      let m := lowerSaddleCoefficient s d (densityIntervalExponent a b)
      let θ := lowerSaddleTheta s d (densityIntervalExponent a b)
      let τM := shrunkDensityExponent a b
      (c*rateScale (rateExponent s d) (stretchConstant s d (densityIntervalExponent a b))
        (lowerLogPower s d) x)^2 ≤
      ctr/(3*CG)*(lowerSaddleRisk s d m θ C cf τM x)^2-
        DV^2*lowerSaddleExceptionalTail d m θ C (cm^2/(8*Cmgf)) x := by
  obtain ⟨c₀,A,hc₀,hA,hbracket⟩ :
      ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ x : ℝ in atTop,
        c * rateScale (rateExponent s d) (stretchConstant s d (densityIntervalExponent a b))
          (lowerLogPower s d) x ≤
        lowerSaddleRisk s d (lowerSaddleCoefficient s d (densityIntervalExponent a b))
          (lowerSaddleTheta s d (densityIntervalExponent a b)) C cf (shrunkDensityExponent a b) x ∧
        lowerSaddleRisk s d (lowerSaddleCoefficient s d (densityIntervalExponent a b))
          (lowerSaddleTheta s d (densityIntervalExponent a b)) C cf (shrunkDensityExponent a b) x ≤
        A * rateScale (rateExponent s d) (stretchConstant s d (densityIntervalExponent a b))
          (lowerLogPower s d) x := by
    have hτ := densityIntervalExponent_pos ha hab
    obtain ⟨Cτ, _, hcontrol⟩ := exists_actual_lowerExponentControl ha hab
    have hh := eventually_lowerSaddleRisk_rate_bracket (C := C)
      hs hd (lowerSaddleCoefficient_pos hs hd hτ) (lowerSaddleTheta_pos hs hd hτ) hcf hcontrol
      (lowerSaddleTheta_relation hs)
    rw [lower_saddle_stretchConstant hs hd hτ] at hh
    exact hh
  let α := ctr/(3*CG)
  have hα : 0 < α := by dsimp [α]; positivity
  let q := α*c₀^2/2
  have hq : 0 < q := by dsimp [q]; positivity
  let c := Real.sqrt q
  have htol : 0 < q/(DV^2+1) := by positivity
  have actual_lowerSaddle_exceptionalTail_over_Psi_tends_zero :
      Tendsto (fun x : ℝ =>
        lowerSaddleExceptionalTail d (lowerSaddleCoefficient s d (densityIntervalExponent a b))
          (lowerSaddleTheta s d (densityIntervalExponent a b)) C (cm ^ 2 / (8 * Cmgf)) x /
          (rateScale (rateExponent s d) (stretchConstant s d (densityIntervalExponent a b))
            (lowerLogPower s d) x) ^ 2) atTop (𝓝 0) := by
    have hτ := densityIntervalExponent_pos ha hab
    exact lowerSaddleExceptionalTail_over_rate_tends_zero (by linarith)
      (lowerSaddleCoefficient_pos hs hd hτ) (lowerSaddleTheta_pos hs hd hτ)
      (by positivity) C
  refine ⟨c,Real.sqrt_pos.mpr hq,?_⟩
  filter_upwards [hbracket,actual_lowerSaddle_exceptionalTail_over_Psi_tends_zero.eventually (eventually_lt_nhds htol)] with x hb hx
  dsimp only at hb hx ⊢
  let S := rateScale (rateExponent s d) (stretchConstant s d (densityIntervalExponent a b))
    (lowerLogPower s d) x
  let R := lowerSaddleRisk s d (lowerSaddleCoefficient s d (densityIntervalExponent a b))
    (lowerSaddleTheta s d (densityIntervalExponent a b)) C cf (shrunkDensityExponent a b) x
  let ε := lowerSaddleExceptionalTail d (lowerSaddleCoefficient s d (densityIntervalExponent a b))
    (lowerSaddleTheta s d (densityIntervalExponent a b)) C (cm^2/(8*Cmgf)) x
  have hS : 0 < S := rateScale_pos _ _ _ _
  have hsq := (sq_le_sq₀ (by positivity) (lowerSaddleRisk_positive hcf _).le).mpr hb.1
  have hfrac : DV^2*(q/(DV^2+1)) ≤ q := by
    have he : DV^2*(q/(DV^2+1)) = (DV^2*q)/(DV^2+1) := by ring
    rw [he]
    apply (div_le_iff₀ (by positivity : 0 < DV^2+1)).mpr
    nlinarith only [hq.le]
  have hp1 := mul_le_mul_of_nonneg_left (by
      apply (div_le_iff₀ (by positivity : 0 < S^2)).mp
      exact hx.le) (sq_nonneg DV)
  have hp2 := mul_le_mul_of_nonneg_right hfrac (sq_nonneg S)
  have hmain := mul_le_mul_of_nonneg_left hsq hα.le
  change (c*S)^2 ≤ α*R^2-DV^2*ε
  rw [mul_pow,Real.sq_sqrt hq.le]
  grind
end

/-! Finite alias factorial tails, including absorption of exp(C*M) into the
fixed factorial-tail constant. This does not enlarge the activity exponent. -/

section
variable {x y : ℝ} (hx : 0 ≤ x)
include hx

theorem poissonCountWeight_mono (hxy : x ≤ y) (k : ℕ) :
    poissonCountWeight x k ≤ poissonCountWeight y k := div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxy k) (Nat.cast_nonneg _)

theorem finite_poissonCountWeight_tail_le {a J : ℕ} :
    (∑ j ∈ Finset.range J, poissonCountWeight x (a + j)) ≤
      Real.exp x * poissonCountWeight x a := by
  have hs : Summable (fun j => poissonCountWeight x (a + j)) :=
    (poissonCountWeight_summable x).comp_injective (fun _ _ h => Nat.add_left_cancel h)
  exact (hs.sum_le_tsum _ (fun j _ => poissonCountWeight_nonneg hx)).trans
    (by
      have hs : Summable (fun j => poissonCountWeight x (a + j)) :=
        (poissonCountWeight_summable x).comp_injective (fun _ _ h => Nat.add_left_cancel h)
      have hg : Summable (fun j => poissonCountWeight x a * poissonCountWeight x j) :=
        (poissonCountWeight_summable x).mul_left _
      apply LE.le.trans_eq (hs.tsum_le_tsum (poissonCountWeight_add_le hx) hg)
      rw [tsum_mul_left, poissonCountWeight_tsum, mul_comm])

end

def aliasTailConstant (A Csharp C L : ℝ) : ℝ :=
  1 + A * Real.exp (Csharp * C) + Csharp * C * Real.exp L

section
variable {A Csharp C L : ℝ} (hA : 0 ≤ A) (hCs : 0 ≤ Csharp) (hC : 0 ≤ C)
include hA hCs hC

theorem aliasTailConstant_ge_one :
    1 ≤ aliasTailConstant A Csharp C L := by
  unfold aliasTailConstant
  have h1 : 0 ≤ A * Real.exp (Csharp * C) := by positivity
  have h2 : 0 ≤ Csharp * C * Real.exp L := by positivity
  linarith

omit hA

omit hCs hC
include hA

end

section
variable {A P Csharp C x L mu : ℝ} (hA : 0 ≤ A) (hP : 0 ≤ P) (hCs : 0 ≤ Csharp)
  (hC : 0 ≤ C) (hx : 0 ≤ x) (hL : 0 ≤ L) (hmu : 0 ≤ mu) (hmu1 : mu ≤ 1) (a M J : ℕ)
  (R : ℕ → ℝ)
include hx hL

theorem poissonCountWeight_exp_absorption :
    Real.exp (L * M) * poissonCountWeight x (M + 1) ≤
      poissonCountWeight (x * Real.exp L) (M + 1) := by
  have he : Real.exp (L * M) ≤ Real.exp (L * (M + 1)) := by
    bound
  have h := mul_le_mul_of_nonneg_right he (poissonCountWeight_nonneg hx (k := M + 1))
  have heq : Real.exp (L * ((M : ℝ) + 1)) = Real.exp L ^ (M + 1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [heq] at h
  simpa only [poissonCountWeight, mul_pow, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h

omit hx
include hA hP hCs hC hmu hmu1

/-- Actual count energies may be supplied only on the finite selected tail.
The fixed constant is chosen before M and the number of counted terms. -/
theorem finite_alias_energy_tail_le
    (hR : ∀ j ∈ Finset.range J, R (M + 1 + j) ≤
      A * P * Real.exp (L * M) * C ^ (M + 1 + j)) :
    (∑ j ∈ Finset.range J, poissonCountWeight (Csharp * mu) (M + 1 + j) * R (M + 1 + j)) ≤
      aliasTailConstant A Csharp C L * P *
        poissonCountWeight (aliasTailConstant A Csharp C L * mu) (M + 1) := by
  let K := aliasTailConstant A Csharp C L
  have hK1 : 1 ≤ K := aliasTailConstant_ge_one hA hCs hC
  have hb (j : ℕ) (hj : j ∈ Finset.range J) :
      poissonCountWeight (Csharp * mu) (M + 1 + j) * R (M + 1 + j) ≤
      (A * P * Real.exp (L * M)) * poissonCountWeight (Csharp * C * mu) (M + 1 + j) := by
    convert mul_le_mul_of_nonneg_left (hR j hj)
        (poissonCountWeight_nonneg (mul_nonneg hCs hmu)) using 1 <;> unfold poissonCountWeight <;> rw [mul_pow, mul_pow] <;> ring
  have hs := Finset.sum_le_sum hb
  rw [← Finset.mul_sum] at hs
  have hm := mul_le_mul_of_nonneg_left
    (@finite_poissonCountWeight_tail_le _ (by positivity : 0 ≤ Csharp * C * mu) (M + 1) J) (by positivity : 0 ≤ A * P * Real.exp (L * M))
  have hexp : Real.exp (Csharp * C * mu) ≤ Real.exp (Csharp * C) :=
    Real.exp_le_exp.mpr (by bound)
  have hbase : Csharp * C * Real.exp L * mu ≤ K * mu :=
    mul_le_mul_of_nonneg_right (show Csharp * C * Real.exp L ≤ aliasTailConstant A Csharp C L by
        unfold aliasTailConstant
        bound) hmu
  calc
    _ ≤ _ := hs.trans hm
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hexp (poissonCountWeight_nonneg (by positivity))) (by positivity)
    _ = (A * Real.exp (Csharp * C) * P) *
        (Real.exp (L * M) * poissonCountWeight (Csharp * C * mu) (M + 1)) := by ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (poissonCountWeight_exp_absorption (by positivity) hL M) (by positivity)
    _ ≤ (K * P) * poissonCountWeight (K * mu) (M + 1) := by
      apply mul_le_mul
        (mul_le_mul_of_nonneg_right (show A * Real.exp (Csharp * C) ≤ aliasTailConstant A Csharp C L by
            unfold aliasTailConstant
            have h : 0 ≤ Csharp * C * Real.exp L := by positivity
            linarith) hP)
        (poissonCountWeight_mono (by positivity) (by linarith) _)
        (poissonCountWeight_nonneg (by positivity))
        (mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans hK1) hP)
    _ = _ := rfl

/-! Finite factorial summation of interpolation and Taylor count defects,
with constants independent of the sample size and the selected count cutoff. -/

def defectTailConstant (Csharp C : ℝ) : ℝ :=
  Real.exp (Csharp * C) * poissonCountWeight (Csharp * C) 2

omit hA hP hCs hC hL hmu hmu1

include hP hCs hC

/-- The inverse occupancy factor in the genuine interpolation deficit is
cancelled before the finite factorial series is summed. -/
theorem finite_interpolation_defect_tail_le
    (hmu : 0 < mu)
    (J : ℕ) (R : ℕ → ℝ)
    (hR : ∀ j ∈ Finset.range J, R (2 + j) ≤ P * C ^ (2 + j) / mu ^ j) :
    (∑ j ∈ Finset.range J, poissonCountWeight (Csharp * mu) (2 + j) * R (2 + j)) ≤
      defectTailConstant Csharp C * P * mu ^ 2 := by
  have hb (j : ℕ) (hj : j ∈ Finset.range J) :
      poissonCountWeight (Csharp * mu) (2 + j) * R (2 + j) ≤
      P * mu ^ 2 * poissonCountWeight (Csharp * C) (2 + j) := by
    apply
      (mul_le_mul_of_nonneg_left (hR j hj)
        (poissonCountWeight_nonneg (mul_nonneg hCs hmu.le))).trans_eq
    trans P * (poissonCountWeight (Csharp * mu) (2 + j) * C ^ (2 + j) / mu ^ j)
    · ring
    have poisson_scaled_defect_identity :
        poissonCountWeight (Csharp * mu) (2 + j) * C ^ (2 + j) / mu ^ j =
          mu ^ 2 * poissonCountWeight (Csharp * C) (2 + j) := by
      unfold poissonCountWeight
      rw [mul_pow, mul_pow, pow_add mu]
      field_simp
    rw [poisson_scaled_defect_identity]; ring
  have hs := Finset.sum_le_sum hb
  rw [← Finset.mul_sum] at hs
  apply (hs.trans
    (mul_le_mul_of_nonneg_left
      (finite_poissonCountWeight_tail_le (mul_nonneg hCs hC))
      (mul_nonneg hP (sq_nonneg mu)))).trans_eq
  unfold defectTailConstant
  ring

include hmu hmu1

theorem finite_geometric_count_energy_tail_le
    (hR : ∀ j ∈ Finset.range J, R (2 + j) ≤ P * C ^ (2 + j)) :
    (∑ j ∈ Finset.range J, poissonCountWeight (Csharp * mu) (2 + j) * R (2 + j)) ≤
      defectTailConstant Csharp C * P * mu ^ 2 := by
  have hb (j : ℕ) (hj : j ∈ Finset.range J) :
      poissonCountWeight (Csharp * mu) (2 + j) * R (2 + j) ≤
      P * mu ^ 2 * poissonCountWeight (Csharp * C) (2 + j) := by
    apply
      (mul_le_mul_of_nonneg_left (hR j hj)
        (poissonCountWeight_nonneg (mul_nonneg hCs hmu))).trans
    have hp : mu ^ (2 + j) ≤ mu ^ 2 := by
      bound
    convert mul_le_mul_of_nonneg_left hp
        (mul_nonneg hP (poissonCountWeight_nonneg (mul_nonneg hCs hC) (k := 2 + j))) using 1 <;> unfold poissonCountWeight <;> simp only [mul_pow] <;> ring
  have hs := Finset.sum_le_sum hb
  rw [← Finset.mul_sum] at hs
  apply (hs.trans
    (mul_le_mul_of_nonneg_left
      (finite_poissonCountWeight_tail_le (mul_nonneg hCs hC))
      (mul_nonneg hP (sq_nonneg mu)))).trans_eq
  unfold defectTailConstant
  ring

/-- The actual fixed-order Taylor derivative factor k^a is absorbed into a
fixed geometric count factor before applying the same genuine series bound. -/
theorem finite_taylor_count_energy_tail_le
    (hR : ∀ j ∈ Finset.range J, R (2 + j) ≤ P * C ^ (2 + j) * (2 + j : ℕ) ^ a) :
    (∑ j ∈ Finset.range J, poissonCountWeight (Csharp * mu) (2 + j) * R (2 + j)) ≤
      defectTailConstant Csharp (C * 2 ^ a) * P * mu ^ 2 := by
  apply finite_geometric_count_energy_tail_le hP hCs (by positivity) hmu hmu1 J R
  intro j hj
  apply (hR j hj).trans
  simpa only [mul_pow, ← mul_assoc] using mul_le_mul_of_nonneg_left (polynomial_count_factor_le a)
      (by positivity : 0 ≤ P * C ^ (2 + j))

/-! True finite factorial summation of the higher-field term, whose first
possible selected count is four. -/

def fieldTailConstant (Csharp C : ℝ) : ℝ :=
  Real.exp (Csharp * C) * poissonCountWeight (Csharp * C) 4

theorem finite_geometric_field_count_tail_le
    (hR : ∀ j ∈ Finset.range J, R (4 + j) ≤ P * C ^ (4 + j)) :
    (∑ j ∈ Finset.range J, poissonCountWeight (Csharp * mu) (4 + j) * R (4 + j)) ≤
      fieldTailConstant Csharp C * P * mu ^ 4 := by
  have hb (j : ℕ) (hj : j ∈ Finset.range J) :
      poissonCountWeight (Csharp * mu) (4 + j) * R (4 + j) ≤
      P * mu ^ 4 * poissonCountWeight (Csharp * C) (4 + j) := by
    apply
      (mul_le_mul_of_nonneg_left (hR j hj)
        (poissonCountWeight_nonneg (mul_nonneg hCs hmu))).trans
    have hp : mu ^ (4 + j) ≤ mu ^ 4 := by
      bound
    convert mul_le_mul_of_nonneg_left hp
        (mul_nonneg hP (poissonCountWeight_nonneg (mul_nonneg hCs hC) (k := 4 + j))) using 1 <;> unfold poissonCountWeight <;> simp only [mul_pow] <;> ring
  have hs := Finset.sum_le_sum hb
  rw [← Finset.mul_sum] at hs
  apply (hs.trans
    (mul_le_mul_of_nonneg_left
      (finite_poissonCountWeight_tail_le (mul_nonneg hCs hC))
      (mul_nonneg hP (pow_nonneg hmu 4)))).trans_eq
  unfold fieldTailConstant
  ring

theorem finite_polynomial_field_count_tail_le
    (hR : ∀ j ∈ Finset.range J, R (4 + j) ≤ P * C ^ (4 + j) * (4 + j : ℕ) ^ a) :
    (∑ j ∈ Finset.range J, poissonCountWeight (Csharp * mu) (4 + j) * R (4 + j)) ≤
      fieldTailConstant Csharp (C * 2 ^ a) * P * mu ^ 4 := by
  apply finite_geometric_field_count_tail_le hP hCs (by positivity) hmu hmu1 J R
  intro j hj
  apply (hR j hj).trans
  simpa only [mul_pow, ← mul_assoc] using mul_le_mul_of_nonneg_left (polynomial_count_factor_le a)
      (by positivity : 0 ≤ P * C ^ (4 + j))

end

section
/-! The actual rounded saddle absorbs the higher-field scale energy into
mu² N^-d. The negative quadratic logarithmic scale is proved explicitly. -/

set_option backward.isDefEq.respectTransparency false

section
variable (s d m theta C c0 : ℝ) (tauM : ℕ → ℝ) (x : ℝ)

def lowerSaddleFineFieldScale : ℝ :=
  Real.exp (2 * tauM (lowerSaddleM m x) * lowerSaddleM m x) *
    lowerSaddleN s d m theta C tauM x ^ (4 - d) *
    Real.exp (c0 * (2 * d - 4) * lowerSaddleD d m x)

theorem lowerSaddleFineFieldScale_positive :
    0 < lowerSaddleFineFieldScale s d m theta C c0 tauM x := by
  unfold lowerSaddleFineFieldScale
  positivity [lowerSaddleN_positive s d m theta C tauM x]

end

variable {s d N mu ell m theta tau Ctau : ℝ} {tauM : ℕ → ℝ} (hs : 1 < s) (hd : 4 * s < d)
  (hm : 0 < m) (htheta : 0 < theta) (hcontrol : LowerExponentControl tauM tau Ctau)
  (C c0 : ℝ)

theorem fine_field_scale_absorption {M D c0 : ℝ}
    (hN : 0 < N) (hmu : 0 ≤ mu) (hmu1 : mu ≤ 1)
    (hell : ell = N * Real.exp (-c0 * D))
    (hscale : Real.exp (2 * tau * M) * N ^ (4 - d) *
      Real.exp (c0 * (2 * d - 4) * D) ≤ 1) :
    Real.exp (2 * tau * M) * mu ^ 4 * ell ^ (4 - 2 * d) ≤
      mu ^ 2 * N ^ (-d) := by
  have hNpow : N ^ (-d) * N ^ (4 - d) = N ^ (4 - 2 * d) := by
    rw [← Real.rpow_add hN]
    ring
  have he : Real.exp (-c0 * D) ^ (4 - 2 * d) = Real.exp (c0 * (2 * d - 4) * D) := by
    rw [← Real.exp_mul]
    ring
  rw [hell, Real.mul_rpow hN.le (Real.exp_pos _).le, he]
  have hprod : mu ^ 2 * (Real.exp (2 * tau * M) * N ^ (4 - d) *
      Real.exp (c0 * (2 * d - 4) * D)) ≤ 1 := by
    bound
  refine Eq.trans_le ?_ <| LE.le.trans_eq (mul_le_mul_of_nonneg_left hprod (by positivity)) (mul_one _)
  grind

include hs hd hm htheta hcontrol

theorem eventually_lowerSaddle_fine_field_energy_scale :
    ∀ᶠ x : ℝ in atTop,
      Real.exp (2 * tauM (lowerSaddleM m x) * lowerSaddleM m x) *
        lowerSaddleMu d m theta C x ^ 4 *
        lowerAliasCutoff s d m theta C c0 tauM x ^ (4 - 2 * d) ≤
          lowerSaddleMu d m theta C x ^ 2 * lowerSaddleN s d m theta C tauM x ^ (-d) := by
  have hd0 : 0 < d := by bound
  have lowerSaddleFineFieldScale_tends_zero :
      Tendsto (lowerSaddleFineFieldScale s d m theta C c0 tauM) atTop (𝓝 0) := by
    have hd0 : 0 < d := by bound
    have hd4 : 4 < d := by bound
    have hM := lowerSaddleM_tendsto_atTop hm
    have hM2 : Tendsto (fun x : ℝ => (lowerSaddleM m x : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hM
    have hh := ((((lowerSaddleTau_limit hm hcontrol).mul hM.inv_tendsto_atTop).const_mul 2).add ((lowerSaddleLogN_div_M_sq_limit hd0 hm htheta hcontrol s C).const_mul (4 - d))).add ((lowerSaddleD_div_M_sq_tends_zero hd0 hm).const_mul (c0 * (2 * d - 4)))
    simp only [mul_zero, zero_add, add_zero] at hh
    apply positive_profile_tends_zero_of_log_div_negative
      (c := (4 - d) * (((d - 4 * s) / (d * (d + 4))) / m ^ 2)) hM2
      (by have hp : 0 < ((d - 4 * s) / (d * (d + 4))) / m ^ 2 := by positivity
          nlinarith)
      (Filter.Eventually.of_forall (lowerSaddleFineFieldScale_positive s d m theta C c0 tauM))
    refine hh.congr' ?_
    filter_upwards [hM.eventually (eventually_gt_atTop (0 : ℝ))] with x hMx
    unfold lowerSaddleFineFieldScale
    have hNp := lowerSaddleN_positive s d m theta C tauM x
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hNp _).ne',
      Real.log_exp, Real.log_exp, Real.log_rpow hNp]
    simp only [Pi.inv_apply]
    field_simp [hMx.ne']
  filter_upwards [lowerSaddleFineFieldScale_tends_zero.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    (lowerSaddleMu_tends_zero hd0 hm htheta C).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop (0 : ℝ)] with x hscale hmu hx
  apply fine_field_scale_absorption (lowerSaddleN_positive s d m theta C tauM x)
    (mul_nonneg hx.le (Real.rpow_pos_of_pos (lowerSaddleH_positive d m theta C x) _).le) hmu.le rfl
  exact hscale.le
end

/-! Exact numerical cancellation for the source's target-dependent spatial
cutoffs, and absorption of the genuine Taylor energy into interpolation scale. -/

variable {eta : ℝ} {d : ℕ} (hd : d ≠ 0) {N mu : ℝ} (hN1 : 1 ≤ N) {H : ℝ} (hN : 0 < N)
  (hmu : 0 < mu) (hH : 0 < H) {j : ℕ}
include hd hN hmu hH

theorem target_cutoff_inverse_budget :
    (N * (mu * H) ^ ((j : ℝ) / d)) ^ (-(d : ℝ)) * H ^ j =
      N ^ (-(d : ℝ)) / mu ^ j := by
  have hprod := mul_pos hmu hH
  rw [Real.mul_rpow hN.le (Real.rpow_pos_of_pos hprod _).le, ← Real.rpow_mul hprod.le]
  have he : ((j : ℝ) / d) * (-(d : ℝ)) = -(j : ℝ) := by field_simp
  rw [he, Real.rpow_neg hprod.le, Real.rpow_natCast, mul_pow]
  field_simp

omit hd hmu hH

/-! Genuine cutoff comparisons for selected and omitted target rows. -/

omit hN

theorem target_cutoff_le_base (hd : 0 < d)
    {N mu H : ℝ} (hN : 0 ≤ N) (hmuH : 0 ≤ mu * H) (hsmall : mu * H ≤ 1) {j : ℕ} :
    N * (mu * H) ^ ((j : ℝ) / d) ≤ N := by
  have h := Real.rpow_le_one hmuH hsmall (by positivity : 0 ≤ (j : ℝ) / d)
  nlinarith

include hd hN hmu

omit hN
include hN1

theorem omitted_target_inverse_budget_ge_one
    (hT : N * (mu * (1 + Real.log N)) ^ ((j : ℝ) / d) < 1) :
    1 ≤ N ^ (-(d : ℝ)) / mu ^ j := by
  have hH : 0 < 1 + Real.log N := by linarith [Real.log_nonneg hN1]
  rw [← target_cutoff_inverse_budget hd (lt_of_lt_of_le (by norm_num) hN1) hmu hH]
  have hp := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity) hT.le
    (neg_nonpos.mpr (Nat.cast_nonneg d))
  have hH1 : 1 ≤ (1 + Real.log N) ^ j :=
    one_le_pow₀ (by linarith [Real.log_nonneg hN1])
  nlinarith

end NearlyMinimax
