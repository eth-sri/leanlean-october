/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.WardStar

/-! # The rooted moment of the cutoff Ward data -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]
variable {γ q r δ : ℝ} {ρ kt k₂ φ : ℂ → ℝ} {D : Set ℂ}
variable {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ} {Xc : Ω → ℂ → ℝ → ℝ}

/-- The cutoff part of the data is almost surely integrable against the cutoff chaos. -/
theorem bpzWard_cut_integrable (hd : BPZWardData γ q r δ ρ kt k₂ φ D)
    (hp : BPZWardProb P X γ M Xc ρ k₂ D) :
    ∀ᵐ ω ∂P, Integrable (fun y => ρ y * bpzWardCutWeight γ q r kt y *
      Real.exp (γ ^ 2 * bpzPin r y)) (regularizedGMC P Xc γ r ω) := by
  obtain ⟨B, hB0, hB⟩ := bpzWardCutWeight_bdd hd
  filter_upwards [regularizedGMC_finite_ae P X hp.hX Xc hp.hXc γ r] with ω _
  refine Integrable.of_bound ((hd.ρ_meas.mul (measurable_bpzWardCutWeight hd)).mul
    (Real.measurable_exp.comp ((continuous_bpzPin r).measurable.const_mul _))).aestronglyMeasurable B
    (Eventually.of_forall fun y => ?_)
  have hk := bpzWardCutWeight_nonneg hd y; have hρ0 := hd.ρ_nonneg y
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  by_cases hy : ρ y = 0
  · simp [hy, hB0]
  · calc ρ y * bpzWardCutWeight γ q r kt y * Real.exp (γ ^ 2 * bpzPin r y)
        = ρ y * (bpzWardCutWeight γ q r kt y * Real.exp (γ ^ 2 * bpzPin r y)) := by ring
      _ ≤ 1 * B := mul_le_mul (hd.ρ_le_one y) (hB y hy) (by positivity) zero_le_one
      _ = B := one_mul B

/-- The rooted moment has a line derivative on the support of the test function. -/
theorem bpzWard_hasLineDerivAt_Psi (hd : BPZWardData γ q r δ ρ kt k₂ φ D)
    (hp : BPZWardProb P X γ M Xc ρ k₂ D) {x₀ : ℂ} (hx₀ : x₀ ∈ tsupport φ) (v : ℂ) :
    HasLineDerivAt ℝ (fun x => ∫ ω, bpzRootedMixedReal γ r ρ (bpzWardCutWeight γ q r kt) k₂ x
        (regularizedGMC P Xc γ r ω) (M ω) ^ (-q) ∂P)
      (∫ ω, -q * bpzRootedMixedReal γ r ρ (bpzWardCutWeight γ q r kt) k₂ x₀
          (regularizedGMC P Xc γ r ω) (M ω) ^ (-q - 1) *
        bpzRootedMixedDerivApply γ r ρ (bpzWardCutWeight γ q r kt) k₂ x₀ v
          (regularizedGMC P Xc γ r ω) (M ω) ∂P) x₀ v := by
  set k₁ := bpzWardCutWeight γ q r kt
  have hk₁m := measurable_bpzWardCutWeight hd; have hk₁0 := bpzWardCutWeight_nonneg hd
  have hsep := hd.sep x₀ hx₀; have hq0 : 0 ≤ q := zero_le_one.trans hd.q_ge
  have hI₁ := bpzWard_cut_integrable hd hp; have hI₂ := hp.k₂_int
  have hJm := measurable_bpzWard_J (γ := γ) (r := r) P X hp.hX M hp.hMm hp.hM.1 Xc hp.hXc hd.ρ_meas hk₁m hd.k₂_meas
  have hSm := measurable_bpzWard_S (γ := γ) (r := r) P X hp.hX M hp.hMm hp.hM.1 Xc hp.hXc hd.ρ_meas hk₁m hd.k₂_meas v
  obtain ⟨c, hc, hlow⟩ := bpzWard_J_lower (r := r) hd k₁ hk₁0 ‖x₀‖
  have hlowω : ∀ᵐ ω ∂P, c * (M ω D).toReal ≤ bpzRootedMixedReal γ r ρ k₁ k₂ x₀ (regularizedGMC P Xc γ r ω) (M ω) :=
    hI₂.mono fun ω hω => hlow _ _ x₀ le_rfl (integrable_bpz_lim_part hd.ρ_meas hd.k₂_meas hd.ρ_le_one
      hd.k₂_nonneg hω hd.δ_pos hd.δ_r hsep (Metric.mem_ball_self hd.δ_pos))
  have hpos : ∀ᵐ ω ∂P, 0 < bpzRootedMixedReal γ r ρ k₁ k₂ x₀ (regularizedGMC P Xc γ r ω) (M ω) := by
    filter_upwards [hlowω, bpzWard_far_mass_pos hp hd.D_meas] with ω h1 h2
    exact lt_of_lt_of_le (mul_pos hc h2) h1
  have hmeas : ∀ t : ℝ, AEStronglyMeasurable (fun ω => bpzRootedMixedReal γ r ρ k₁ k₂
      (x₀ + t • v) (regularizedGMC P Xc γ r ω) (M ω)) P :=
    fun _ => (hJm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hDeq : (fun ω => bpzRootedMixedDeriv γ r ρ k₁ k₂ x₀ (regularizedGMC P Xc γ r ω) (M ω) v)
      =ᵐ[P] fun ω => bpzRootedMixedDerivApply γ r ρ k₁ k₂ x₀ v (regularizedGMC P Xc γ r ω) (M ω) := by
    filter_upwards [hI₁, hI₂] with ω h1 h2
    exact bpzRootedMixedDeriv_apply hd.ρ_meas hk₁m hd.k₂_meas hd.ρ_nonneg hd.ρ_le_one hk₁0
      hd.k₂_nonneg h1 h2 hd.δ_pos hd.δ_r hsep v
  have hderiv := hasDerivAt_bpz_rooted_moment (P := P) (γ := γ) (r := r) (δ := δ) (q := q)
    (m₁ := fun ω => regularizedGMC P Xc γ r ω) (m₂ := M) (x₀ := x₀) (v := v)
    hd.ρ_meas hk₁m hd.k₂_meas hd.ρ_nonneg hd.ρ_le_one hk₁0 hd.k₂_nonneg hq0 hd.δ_pos hd.δ_r
    hsep hI₁ hI₂ (Eventually.of_forall fun _ => withDensity_absolutelyContinuous _ _ (measure_singleton x₀))
    hpos hmeas (((hSm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).congr hDeq.symm)
    (bpzWard_integrable_rpow_neg hp hd.D_meas (hmeas 0 |>.congr (by simp)) hc hlowω hq0)
  exact hderiv.congr_deriv (integral_congr_ae (hDeq.mono fun ω hω => by dsimp only [k₁] at hω ⊢; rw [hω]))

theorem bpzRootedMixedReal_nonneg {γ r : ℝ} {ρ k₁ k₂ : ℂ → ℝ} (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∀ y, ρ y ≤ 1) (hk₁0 : ∀ y, 0 ≤ k₁ y) (hk₂0 : ∀ y, 0 ≤ k₂ y) (x : ℂ)
    (m₁ m₂ : Measure ℂ) : 0 ≤ bpzRootedMixedReal γ r ρ k₁ k₂ x m₁ m₂ :=
  add_nonneg (integral_nonneg fun y => mul_nonneg (mul_nonneg (hρ0 y) (hk₁0 y)) (bpzCutRootKernel_pos γ r x y).le)
    (integral_nonneg fun y => mul_nonneg (mul_nonneg (by linarith [hρ1 y]) (hk₂0 y)) (bpzLimRootKernel_pos γ r x y).le)

private lemma bpzWard_weight_bound_of (hd : BPZWardData γ q r δ ρ kt k₂ φ D) {g : ℂ → ℝ} {B : ℝ}
    (hgB : ∀ x, |g x| ≤ B) (hg0 : ∀ x, x ∉ tsupport φ → g x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |g x * normPlus x ^ (4 : ℝ) * Real.exp (γ ^ 2 * q * bpzPin r x)| ≤
      C * (ρ x * bpzWardCutWeight γ q r kt x) := by
  obtain ⟨c, hc, hck⟩ := hd.kt_pos
  refine ⟨max B 0 / c, by positivity, fun x => ?_⟩
  have hn : 0 ≤ normPlus x ^ (4 : ℝ) * Real.exp (γ ^ 2 * q * bpzPin r x) :=
    mul_nonneg (Real.rpow_nonneg (bpz_normPlus_pos x).le _) (Real.exp_pos _).le
  by_cases hx : x ∈ tsupport φ
  · have hρx : ρ x = 1 := by
      by_contra hne
      have h := hd.sep x hx x (lt_of_le_of_ne (hd.ρ_le_one x) hne)
      rw [sub_self, norm_zero] at h; linarith [hd.δ_pos]
    unfold bpzWardCutWeight; rw [hρx, one_mul, mul_assoc, abs_mul, abs_of_nonneg hn]
    calc |g x| * (normPlus x ^ (4 : ℝ) * Real.exp (γ ^ 2 * q * bpzPin r x))
        ≤ max B 0 * (normPlus x ^ (4 : ℝ) * Real.exp (γ ^ 2 * q * bpzPin r x)) :=
          mul_le_mul_of_nonneg_right ((hgB x).trans (le_max_left _ _)) hn
      _ ≤ max B 0 / c * kt x * (normPlus x ^ (4 : ℝ) * Real.exp (γ ^ 2 * q * bpzPin r x)) := by
          refine mul_le_mul_of_nonneg_right ?_ hn
          rw [div_mul_eq_mul_div, le_div_iff₀ hc]
          exact mul_le_mul_of_nonneg_left (hck x hx) (le_max_right _ _)
      _ = _ := by ring
  · rw [hg0 x hx, zero_mul, zero_mul, abs_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (hd.ρ_nonneg x) (bpzWardCutWeight_nonneg hd x))

private lemma bpzWard_cut_integrable' (hd : BPZWardData γ q r δ ρ kt k₂ φ D)
    (hp : BPZWardProb P X γ M Xc ρ k₂ D) :
    ∀ᵐ ω ∂P, Integrable (fun y => ρ y * bpzWardCutWeight γ q r kt y) (regularizedGMC P Xc γ r ω) :=
  (bpzWard_cut_integrable hd hp).mono fun ω hω =>
    hω.mono' (hd.ρ_meas.mul (measurable_bpzWardCutWeight hd)).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        have h0 := mul_nonneg (hd.ρ_nonneg y) (bpzWardCutWeight_nonneg hd y)
        have hpin : 0 ≤ bpzPin r y := integral_nonneg fun a => Real.log_nonneg (bpz_one_le_normPlus a)
        rw [Real.norm_eq_abs, abs_of_nonneg h0]
        exact le_mul_of_one_le_right h0 (Real.one_le_exp (mul_nonneg (sq_nonneg γ) hpin)))

private lemma bpz_lintegral_ofReal_abs_le {m : Measure ℂ} {F w : ℂ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hw : Integrable w m) (hw0 : ∀ y, 0 ≤ w y) (hF : ∀ y, |F y| ≤ C * w y) :
    ∫⁻ y, ENNReal.ofReal |F y| ∂m ≤ ENNReal.ofReal (C * ∫ y, w y ∂m) :=
  (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hF y)).trans_eq <| by
    rw [← ofReal_integral_eq_lintegral_ofReal (hw.const_mul C) (Eventually.of_forall fun y => mul_nonneg hC (hw0 y)),
      integral_const_mul]

private lemma bpzMixedReal_nonneg {ρ k₁ k₂ : ℂ → ℝ} (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∀ y, ρ y ≤ 1)
    (hk₁0 : ∀ y, 0 ≤ k₁ y) (hk₂0 : ∀ y, 0 ≤ k₂ y) (m₁ m₂ : Measure ℂ) :
    0 ≤ bpzMixedReal ρ k₁ k₂ m₁ m₂ :=
  add_nonneg (integral_nonneg fun y => mul_nonneg (hρ0 y) (hk₁0 y))
    (integral_nonneg fun y => mul_nonneg (by linarith [hρ1 y]) (hk₂0 y))

private lemma bpz_exp_mul_rpow_neg {a J q : ℝ} (hJ : 0 ≤ J) :
    (Real.exp a * J) ^ (-q) = Real.exp (-(q * a)) * J ^ (-q) := by
  rw [Real.mul_rpow (Real.exp_pos _).le hJ, ← Real.exp_mul]; congr 2; ring

private lemma bpz_pin_cancel (γ q r : ℝ) (x : ℂ) :
    normPlus x ^ (-4 : ℝ) * normPlus x ^ (4 : ℝ) = 1 ∧
      Real.exp (γ ^ 2 * q * bpzPin r x) * Real.exp (-(q * (γ ^ 2 * bpzPin r x))) = 1 :=
  ⟨by rw [← Real.rpow_add (bpz_normPlus_pos x)]; norm_num,
   by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero⟩

/-- The left side of the cutoff Ward identity, rooted at the integration point. -/
theorem bpzWard_left_deroot (hd : BPZWardData γ q r δ ρ kt k₂ φ D)
    (hp : BPZWardProb P X γ M Xc ρ k₂ D) (v : ℂ) :
    ∫ ω, bpzMixedReal ρ (bpzWardCutWeight γ q r kt) k₂ (regularizedGMC P Xc γ r ω) (M ω) ^ (-q) *
        ∫ x, bpzWardLeftWeight γ q r kt φ v x ∂regularizedGMC P Xc γ r ω ∂P =
      ∫ x, fderiv ℝ (fun x => φ x * kt x) x v *
        ∫ ω, bpzRootedMixedReal γ r ρ (bpzWardCutWeight γ q r kt) k₂ x
          (regularizedGMC P Xc γ r ω) (M ω) ^ (-q) ∂P := by
  set k₁ := bpzWardCutWeight γ q r kt
  have hk₁m := measurable_bpzWardCutWeight hd; have hk₁0 := bpzWardCutWeight_nonneg hd
  set wL := bpzWardLeftWeight γ q r kt φ v
  have hfc : Continuous fun x => fderiv ℝ (fun x => φ x * kt x) x v :=
    (hd.f_C1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hwLc : Continuous wL :=
    (hfc.mul (bpz_continuous_normPlus.rpow_const fun x => Or.inl (bpz_normPlus_pos x).ne')).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_bpzPin r)))
  have hImeas : Measurable fun ω => bpzMixedReal ρ k₁ k₂ (regularizedGMC P Xc γ r ω) (M ω) :=
    (measurable_bpzMixedReal hd.ρ_meas hk₁m hd.k₂_meas).comp
      ((regularizedGMC_measurable P X hp.hX Xc hp.hXc γ r).prodMk hp.hMm)
  let F : ℂ → Measure ℂ → Measure ℂ → ℝ := fun x m₁ m₂ => wL x * bpzMixedReal ρ k₁ k₂ m₁ m₂ ^ (-q)
  simp_rw [show ∀ ω, bpzMixedReal ρ k₁ k₂ (regularizedGMC P Xc γ r ω) (M ω) ^ (-q) *
      ∫ x, wL x ∂regularizedGMC P Xc γ r ω = ∫ x, F x (regularizedGMC P Xc γ r ω) (M ω) ∂regularizedGMC P Xc γ r ω
    from fun ω => by dsimp [F]; rw [integral_mul_const, mul_comm]]
  have hsupp : HasCompactSupport fun x => fderiv ℝ (fun x => φ x * kt x) x v :=
    (hd.φ_compact.mul_right.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] ℝ => L v) (by simp)
  obtain ⟨Cf, hCf⟩ := hfc.bounded_above_of_compact_support hsupp
  obtain ⟨C, hC0, hC⟩ := bpzWard_weight_bound_of hd (g := fun x => fderiv ℝ (fun x => φ x * kt x) x v)
    (fun x => by rw [← Real.norm_eq_abs]; exact hCf x)
    (fun x hx => by
      have h0 : fderiv ℝ (fun x => φ x * kt x) x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hx ((tsupport_fderiv_subset ℝ).trans (tsupport_mul_subset_left (f := φ) (g := kt)) h)
      simp [h0])
  obtain ⟨cI, hcI, hlowI⟩ := bpzWard_mixed_lower hd hp k₁ hk₁0 (P := P) (Xc := Xc) (r := r)
  have hInt1 := bpzWard_integrable_rpow_neg hp hd.D_meas hImeas.aestronglyMeasurable hcI hlowI
    (p := q - 1) (by linarith [hd.q_ge])
  have hint : ∫⁻ ω, ∫⁻ x, ENNReal.ofReal |F x (regularizedGMC P Xc γ r ω) (M ω)|
      ∂regularizedGMC P Xc γ r ω ∂P < ⊤ := by
    have hle : (∫⁻ ω, ∫⁻ x, ENNReal.ofReal |F x (regularizedGMC P Xc γ r ω) (M ω)|
        ∂regularizedGMC P Xc γ r ω ∂P) ≤
        ∫⁻ ω, ENNReal.ofReal (C * bpzMixedReal ρ k₁ k₂ (regularizedGMC P Xc γ r ω) (M ω) ^ (-(q - 1))) ∂P := by
      refine lintegral_mono_ae ?_
      filter_upwards [bpzWard_cut_integrable' hd hp, hlowI, bpzWard_far_mass_pos hp hd.D_meas] with ω hρk hlow hpos
      set I := bpzMixedReal ρ k₁ k₂ (regularizedGMC P Xc γ r ω) (M ω)
      have hIpos : 0 < I := lt_of_lt_of_le (mul_pos hcI hpos) hlow
      have hIq : 0 ≤ I ^ (-q) := Real.rpow_nonneg hIpos.le _
      refine (bpz_lintegral_ofReal_abs_le (mul_nonneg hC0 hIq) hρk
        (fun y => mul_nonneg (hd.ρ_nonneg y) (hk₁0 y)) fun x => by
          dsimp [F]; rw [abs_mul, abs_of_nonneg hIq]
          exact (mul_le_mul_of_nonneg_right (hC x) hIq).trans_eq (by ring)).trans (ENNReal.ofReal_le_ofReal ?_)
      have hsub : ∫ y, ρ y * k₁ y ∂regularizedGMC P Xc γ r ω ≤ I :=
        le_add_of_nonneg_right (integral_nonneg fun y => mul_nonneg (by linarith [hd.ρ_le_one y]) (hd.k₂_nonneg y))
      exact (mul_le_mul_of_nonneg_left hsub (mul_nonneg hC0 hIq)).trans_eq <| by
        rw [mul_assoc, ← Real.rpow_add_one hIpos.ne']; congr 2; ring
    refine lt_of_le_of_lt hle ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt1.const_mul C)
        (Eventually.of_forall fun ω => mul_nonneg hC0 (Real.rpow_nonneg
          (bpzMixedReal_nonneg hd.ρ_nonneg hd.ρ_le_one hk₁0 hd.k₂_nonneg _ _) _))]
    exact ENNReal.ofReal_lt_top
  rw [bpz_cutoff_deroot_real P X hp.hX hd.γ_pos hp.γ2 M hp.hM hp.hMm Xc hp.hXc r F
    ((hwLc.measurable.comp measurable_snd).mul ((hImeas.comp measurable_fst).pow_const _))
    (fun _ => measurable_const.mul ((measurable_bpzMixedReal hd.ρ_meas hk₁m hd.k₂_meas).pow_const _)) hint]
  congr 1; funext x
  rw [show (fun ω => F x ((regularizedGMC P Xc γ r ω).withDensity (bpzCutRootDensity γ r x))
      ((M ω).withDensity (bpzLimRootDensity γ r x))) = fun ω =>
      wL x * Real.exp (-(q * (γ ^ 2 * bpzPin r x))) *
        bpzRootedMixedReal γ r ρ k₁ k₂ x (regularizedGMC P Xc γ r ω) (M ω) ^ (-q) from funext fun ω => by
      dsimp [F]; rw [bpzMixedReal_tilt, bpz_exp_mul_rpow_neg
        (bpzRootedMixedReal_nonneg hd.ρ_nonneg hd.ρ_le_one hk₁0 hd.k₂_nonneg x _ _)]; ring,
    integral_const_mul]
  obtain ⟨hn, he⟩ := bpz_pin_cancel γ q r x
  dsimp [wL, bpzWardLeftWeight]
  calc _ = fderiv ℝ (fun x => φ x * kt x) x v * (normPlus x ^ (-4 : ℝ) * normPlus x ^ (4 : ℝ)) *
        (Real.exp (γ ^ 2 * q * bpzPin r x) * Real.exp (-(q * (γ ^ 2 * bpzPin r x)))) *
        ∫ ω, bpzRootedMixedReal γ r ρ k₁ k₂ x (regularizedGMC P Xc γ r ω) (M ω) ^ (-q) ∂P := by ring
    _ = _ := by rw [hn, he, mul_one, mul_one]

private lemma abs_integral_mul_clm_le {m : Measure ℂ} {w : ℂ → ℝ} {L : ℂ → ℂ →L[ℝ] ℝ} {γ r : ℝ}
    (hw : Integrable w m) (hw0 : ∀ y, 0 ≤ w y) (hL : ∀ y, ‖L y‖ ≤ Real.exp r) (v : ℂ) :
    |∫ y, w y * (γ ^ 2 * L y v) ∂m| ≤ γ ^ 2 * Real.exp r * ‖v‖ * ∫ y, w y ∂m := by
  rw [← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    (hw.const_mul _) (Eventually.of_forall fun y => ?_))
  dsimp only
  rw [abs_mul, abs_of_nonneg (hw0 y), abs_mul, abs_of_nonneg (sq_nonneg γ), ← Real.norm_eq_abs]
  have hLy : ‖L y v‖ ≤ Real.exp r * ‖v‖ := ((L y).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hL y) (norm_nonneg v))
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLy (sq_nonneg γ)) (hw0 y)
  linarith

/-- The rooted root-derivative functional is bounded by the rooted mixed mass. -/
theorem abs_bpzRootedMixedDerivApply_le {γ r : ℝ} {ρ k₁ k₂ : ℂ → ℝ} (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∀ y, ρ y ≤ 1) (hk₁0 : ∀ y, 0 ≤ k₁ y) (hk₂0 : ∀ y, 0 ≤ k₂ y) {m₁ m₂ : Measure ℂ}
    {x : ℂ} (h₁ : Integrable (fun y => ρ y * k₁ y * bpzCutRootKernel γ r x y) m₁)
    (h₂ : Integrable (fun y => (1 - ρ y) * k₂ y * bpzLimRootKernel γ r x y) m₂) (v : ℂ) :
    |bpzRootedMixedDerivApply γ r ρ k₁ k₂ x v m₁ m₂| ≤
      γ ^ 2 * Real.exp r * ‖v‖ * bpzRootedMixedReal γ r ρ k₁ k₂ x m₁ m₂ := by
  unfold bpzRootedMixedDerivApply bpzRootedMixedReal
  rw [mul_add]
  have hA : (fun y => ρ y * k₁ y * (bpzCutRootKernel γ r x y * γ ^ 2) * bpzLamDeriv r (x - y) v) =
      fun y => (ρ y * k₁ y * bpzCutRootKernel γ r x y) * (γ ^ 2 * bpzLamDeriv r (x - y) v) := funext fun _ => by ring
  have hB : (fun y => (1 - ρ y) * k₂ y * (bpzLimRootKernel γ r x y * γ ^ 2) * bpzTruncLogDeriv r (x - y) v) =
      fun y => ((1 - ρ y) * k₂ y * bpzLimRootKernel γ r x y) * (γ ^ 2 * bpzTruncLogDeriv r (x - y) v) := funext fun _ => by ring
  rw [hA, hB]
  exact (abs_add_le _ _).trans <| add_le_add
    (abs_integral_mul_clm_le h₁ (fun y => mul_nonneg (mul_nonneg (hρ0 y) (hk₁0 y)) (bpzCutRootKernel_pos γ r x y).le)
      (fun y => norm_bpzLamDeriv_le_exp r _) v)
    (abs_integral_mul_clm_le h₂ (fun y => mul_nonneg (mul_nonneg (by linarith [hρ1 y]) (hk₂0 y)) (bpzLimRootKernel_pos γ r x y).le)
      (fun y => (norm_bpzTruncLogDeriv_le r _).1) v)

/-- The right side of the cutoff Ward identity, rooted at the integration point. -/
theorem bpzWard_right_deroot (hd : BPZWardData γ q r δ ρ kt k₂ φ D)
    (hp : BPZWardProb P X γ M Xc ρ k₂ D) (v : ℂ) :
    ∫ ω, bpzMixedReal ρ (bpzWardCutWeight γ q r kt) k₂ (regularizedGMC P Xc γ r ω) (M ω) ^
        (-q - 1) * ∫ x, φ x * bpzWardCutWeight γ q r kt x * bpzMixedDerivReal γ r ρ
          (bpzWardCutWeight γ q r kt) k₂ x v (regularizedGMC P Xc γ r ω) (M ω)
          ∂regularizedGMC P Xc γ r ω ∂P =
      ∫ x, φ x * kt x *
        ∫ ω, bpzRootedMixedReal γ r ρ (bpzWardCutWeight γ q r kt) k₂ x
            (regularizedGMC P Xc γ r ω) (M ω) ^ (-q - 1) *
          bpzRootedMixedDerivApply γ r ρ (bpzWardCutWeight γ q r kt) k₂ x v
            (regularizedGMC P Xc γ r ω) (M ω) ∂P := by
  set k₁ := bpzWardCutWeight γ q r kt
  have hk₁m := measurable_bpzWardCutWeight hd; have hk₁0 := bpzWardCutWeight_nonneg hd
  have hφk : ∀ x, φ x * k₁ x = φ x * kt x * normPlus x ^ (4 : ℝ) * Real.exp (γ ^ 2 * q * bpzPin r x) :=
    fun _ => by unfold k₁ bpzWardCutWeight; ring
  have hφkc : Continuous fun x => φ x * k₁ x := by
    simp_rw [hφk]
    exact (hd.f_C1.continuous.mul (bpz_continuous_normPlus.rpow_const fun x => Or.inl (bpz_normPlus_pos x).ne')).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_bpzPin r)))
  have hImeas : Measurable fun ω => bpzMixedReal ρ k₁ k₂ (regularizedGMC P Xc γ r ω) (M ω) :=
    (measurable_bpzMixedReal hd.ρ_meas hk₁m hd.k₂_meas).comp
      ((regularizedGMC_measurable P X hp.hX Xc hp.hXc γ r).prodMk hp.hMm)
  have hYm := measurable_bpzWard_Yhat (γ := γ) (r := r) P X hp.hX M hp.hMm hp.hM.1 Xc hp.hXc hd.ρ_meas hk₁m hd.k₂_meas v
  let F : ℂ → Measure ℂ → Measure ℂ → ℝ := fun x m₁ m₂ =>
    φ x * k₁ x * (bpzMixedReal ρ k₁ k₂ m₁ m₂ ^ (-q - 1) * bpzMixedDerivReal γ r ρ k₁ k₂ x v m₁ m₂)
  simp_rw [show ∀ ω, bpzMixedReal ρ k₁ k₂ (regularizedGMC P Xc γ r ω) (M ω) ^ (-q - 1) *
      ∫ x, φ x * k₁ x * bpzMixedDerivReal γ r ρ k₁ k₂ x v (regularizedGMC P Xc γ r ω) (M ω)
        ∂regularizedGMC P Xc γ r ω = ∫ x, F x (regularizedGMC P Xc γ r ω) (M ω) ∂regularizedGMC P Xc γ r ω
    from fun ω => by rw [← integral_const_mul]; congr 1; funext x; dsimp [F]; ring]
  obtain ⟨B, hB⟩ := hd.f_C1.continuous.bounded_above_of_compact_support hd.φ_compact.mul_right
  obtain ⟨C, hC0, hC⟩ := bpzWard_weight_bound_of hd (g := fun x => φ x * kt x)
    (fun x => by rw [← Real.norm_eq_abs]; exact hB x)
    (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul])
  set K : ℝ := γ ^ 2 * Real.exp r * ‖v‖; have hK0 : 0 ≤ K := by positivity
  obtain ⟨cI, hcI, hlowI⟩ := bpzWard_mixed_lower hd hp k₁ hk₁0 (P := P) (Xc := Xc) (r := r)
  have hInt1 := bpzWard_integrable_rpow_neg hp hd.D_meas hImeas.aestronglyMeasurable hcI hlowI
    (p := q - 1) (by linarith [hd.q_ge])
  have hint : ∫⁻ ω, ∫⁻ x, ENNReal.ofReal |F x (regularizedGMC P Xc γ r ω) (M ω)|
      ∂regularizedGMC P Xc γ r ω ∂P < ⊤ := by
    have hle : (∫⁻ ω, ∫⁻ x, ENNReal.ofReal |F x (regularizedGMC P Xc γ r ω) (M ω)|
        ∂regularizedGMC P Xc γ r ω ∂P) ≤
        ∫⁻ ω, ENNReal.ofReal (C * K * bpzMixedReal ρ k₁ k₂ (regularizedGMC P Xc γ r ω) (M ω) ^ (-(q - 1))) ∂P := by
      refine lintegral_mono_ae ?_
      filter_upwards [bpzWard_cut_integrable' hd hp, hlowI, bpzWard_far_mass_pos hp hd.D_meas, hp.k₂_int]
        with ω hρk hlow hpos hk₂i
      set I := bpzMixedReal ρ k₁ k₂ (regularizedGMC P Xc γ r ω) (M ω)
      have hIpos : 0 < I := lt_of_lt_of_le (mul_pos hcI hpos) hlow
      have hIq : 0 ≤ I ^ (-q) := Real.rpow_nonneg hIpos.le _
      have hY : ∀ x, |bpzMixedDerivReal γ r ρ k₁ k₂ x v (regularizedGMC P Xc γ r ω) (M ω)| ≤ K * I := fun x => by
        unfold bpzMixedDerivReal; rw [show K * I = K * ∫ y, ρ y * k₁ y ∂regularizedGMC P Xc γ r ω +
          K * ∫ y, (1 - ρ y) * k₂ y ∂M ω by unfold I bpzMixedReal; ring]
        exact (abs_add_le _ _).trans <| add_le_add
          (abs_integral_mul_clm_le hρk (fun y => mul_nonneg (hd.ρ_nonneg y) (hk₁0 y))
            (fun y => norm_bpzLamDeriv_le_exp r _) v)
          (abs_integral_mul_clm_le hk₂i (fun y => mul_nonneg (by linarith [hd.ρ_le_one y]) (hd.k₂_nonneg y))
            (fun y => (norm_bpzTruncLogDeriv_le r _).1) v)
      refine (bpz_lintegral_ofReal_abs_le (mul_nonneg (mul_nonneg hC0 hK0) hIq) hρk
        (fun y => mul_nonneg (hd.ρ_nonneg y) (hk₁0 y)) fun x => by
          dsimp [F]
          have hIY : |I ^ (-q - 1) * bpzMixedDerivReal γ r ρ k₁ k₂ x v (regularizedGMC P Xc γ r ω) (M ω)| ≤ K * I ^ (-q) := by
            rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hIpos.le _)]
            exact (mul_le_mul_of_nonneg_left (hY x) (Real.rpow_nonneg hIpos.le _)).trans_eq <| by
              rw [show I ^ (-q - 1) * (K * I) = K * (I ^ (-q - 1) * I) by ring,
                ← Real.rpow_add_one hIpos.ne', show -q - 1 + 1 = -q by ring]
          rw [abs_mul]
          exact (mul_le_mul (by rw [hφk]; exact hC x) hIY (abs_nonneg _)
            (mul_nonneg hC0 (mul_nonneg (hd.ρ_nonneg x) (hk₁0 x)))).trans_eq (by ring)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hsub : ∫ y, ρ y * k₁ y ∂regularizedGMC P Xc γ r ω ≤ I :=
        le_add_of_nonneg_right (integral_nonneg fun y => mul_nonneg (by linarith [hd.ρ_le_one y]) (hd.k₂_nonneg y))
      exact (mul_le_mul_of_nonneg_left hsub (mul_nonneg (mul_nonneg hC0 hK0) hIq)).trans_eq <| by
        rw [mul_assoc, ← Real.rpow_add_one hIpos.ne']; congr 2; ring
    refine lt_of_le_of_lt hle ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt1.const_mul (C * K))
        (Eventually.of_forall fun ω => mul_nonneg (mul_nonneg hC0 hK0) (Real.rpow_nonneg
          (bpzMixedReal_nonneg hd.ρ_nonneg hd.ρ_le_one hk₁0 hd.k₂_nonneg _ _) _))]
    exact ENNReal.ofReal_lt_top
  rw [bpz_cutoff_deroot_real P X hp.hX hd.γ_pos hp.γ2 M hp.hM hp.hMm Xc hp.hXc r F
    ((hφkc.measurable.comp measurable_snd).mul (((hImeas.comp measurable_fst).pow_const _).mul hYm))
    (fun x => measurable_const.mul (((measurable_bpzMixedReal hd.ρ_meas hk₁m hd.k₂_meas).pow_const _).mul
      (measurable_bpzMixedDerivReal hd.ρ_meas hk₁m hd.k₂_meas x v))) hint]
  congr 1; funext x
  rw [show (fun ω => F x ((regularizedGMC P Xc γ r ω).withDensity (bpzCutRootDensity γ r x))
      ((M ω).withDensity (bpzLimRootDensity γ r x))) = fun ω =>
      φ x * k₁ x * Real.exp (-(q * (γ ^ 2 * bpzPin r x))) *
        (bpzRootedMixedReal γ r ρ k₁ k₂ x (regularizedGMC P Xc γ r ω) (M ω) ^ (-q - 1) *
          bpzRootedMixedDerivApply γ r ρ k₁ k₂ x v (regularizedGMC P Xc γ r ω) (M ω)) from funext fun ω => by
      dsimp [F]
      rw [bpzMixedReal_tilt, bpzMixedDerivReal_tilt, show -q - 1 = -(q + 1) by ring,
        bpz_exp_mul_rpow_neg (bpzRootedMixedReal_nonneg hd.ρ_nonneg hd.ρ_le_one hk₁0 hd.k₂_nonneg x _ _)]
      have hexp : Real.exp (-((q + 1) * (γ ^ 2 * bpzPin r x))) * Real.exp (γ ^ 2 * bpzPin r x) =
          Real.exp (-(q * (γ ^ 2 * bpzPin r x))) := by rw [← Real.exp_add]; congr 1; ring
      rw [← hexp]; ring, integral_const_mul]
  obtain ⟨hn, he⟩ := bpz_pin_cancel γ q r x
  rw [hφk]
  calc _ = φ x * kt x * (normPlus x ^ (-4 : ℝ) * normPlus x ^ (4 : ℝ)) *
        (Real.exp (γ ^ 2 * q * bpzPin r x) * Real.exp (-(q * (γ ^ 2 * bpzPin r x)))) *
        ∫ ω, bpzRootedMixedReal γ r ρ k₁ k₂ x (regularizedGMC P Xc γ r ω) (M ω) ^ (-q - 1) *
          bpzRootedMixedDerivApply γ r ρ k₁ k₂ x v (regularizedGMC P Xc γ r ω) (M ω) ∂P := by ring
    _ = _ := by rw [hn, he, mul_one, mul_one]

end DOZZ.Proofs
