/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.WardStar

@[expose] public noncomputable section

section

/-! # The rooted moment of the cutoff Ward data

For the cutoff Ward data, the rooted moment `Ψ(x) = E[J_x^{-q}]` has a line derivative at every
point of the support of the test function, given by `E[-q J_x^{-q-1} S_x]` with the scalar root
derivative `S_x`. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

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
  filter_upwards [regularizedGMC_finite_ae P X hp.hX Xc hp.hXc γ r] with ω hfin
  refine Integrable.of_bound ?_ B (Eventually.of_forall fun y => ?_)
  · exact ((hd.ρ_meas.mul (measurable_bpzWardCutWeight hd)).mul
      (Real.measurable_exp.comp ((continuous_bpzPin r).measurable.const_mul _))).aestronglyMeasurable
  · have hk := bpzWardCutWeight_nonneg hd y
    have hρ0 := hd.ρ_nonneg y
    have hρ1 := hd.ρ_le_one y
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    by_cases hy : ρ y = 0
    · simp [hy, hB0]
    · have h := hB y hy
      nlinarith

/-- The cutoff chaos has no atoms. -/
theorem regularizedGMC_singleton (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ) (γ r : ℝ) (ω : Ω)
    (x : ℂ) : regularizedGMC P Xc γ r ω {x} = 0 :=
  withDensity_absolutelyContinuous _ _ (measure_singleton x)

/-- The rooted moment has a line derivative on the support of the test function. -/
theorem bpzWard_hasLineDerivAt_Psi (hd : BPZWardData γ q r δ ρ kt k₂ φ D)
    (hp : BPZWardProb P X γ M Xc ρ k₂ D) {x₀ : ℂ} (hx₀ : x₀ ∈ tsupport φ) (v : ℂ) :
    HasLineDerivAt ℝ (fun x => ∫ ω, bpzRootedMixedReal γ r ρ (bpzWardCutWeight γ q r kt) k₂ x
        (regularizedGMC P Xc γ r ω) (M ω) ^ (-q) ∂P)
      (∫ ω, -q * bpzRootedMixedReal γ r ρ (bpzWardCutWeight γ q r kt) k₂ x₀
          (regularizedGMC P Xc γ r ω) (M ω) ^ (-q - 1) *
        bpzRootedMixedDerivApply γ r ρ (bpzWardCutWeight γ q r kt) k₂ x₀ v
          (regularizedGMC P Xc γ r ω) (M ω) ∂P) x₀ v := by
  set k₁ := bpzWardCutWeight γ q r kt with hk₁def
  have hk₁m := measurable_bpzWardCutWeight hd
  have hk₁0 := bpzWardCutWeight_nonneg hd
  have hsep := hd.sep x₀ hx₀
  have hq0 := le_trans zero_le_one hd.q_ge
  have hI₁ := bpzWard_cut_integrable hd hp
  have hI₂ := hp.k₂_int
  obtain ⟨c, hc, hlow⟩ := bpzWard_J_lower hd k₁ hk₁0 ‖x₀‖
  have hlowω : ∀ᵐ ω ∂P, c * (M ω D).toReal ≤
      bpzRootedMixedReal γ r ρ k₁ k₂ x₀ (regularizedGMC P Xc γ r ω) (M ω) := by
    filter_upwards [hI₂] with ω hω
    exact hlow _ _ x₀ le_rfl (integrable_bpz_lim_part hd.ρ_meas hd.k₂_meas hd.ρ_le_one
      hd.k₂_nonneg hω hd.δ_pos hd.δ_r hsep (Metric.mem_ball_self hd.δ_pos))
  have hmeas : ∀ t : ℝ, AEStronglyMeasurable (fun ω => bpzRootedMixedReal γ r ρ k₁ k₂
      (x₀ + t • v) (regularizedGMC P Xc γ r ω) (M ω)) P :=
    fun t => ((measurable_bpzWard_J (γ := γ) (r := r) P X hp.hX M hp.hMm hp.hM.1 Xc hp.hXc
      hd.ρ_meas hk₁m hd.k₂_meas).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hDeq : (fun ω => bpzRootedMixedDeriv γ r ρ k₁ k₂ x₀ (regularizedGMC P Xc γ r ω) (M ω) v)
      =ᵐ[P] fun ω => bpzRootedMixedDerivApply γ r ρ k₁ k₂ x₀ v (regularizedGMC P Xc γ r ω)
        (M ω) := by
    filter_upwards [hI₁, hI₂] with ω h1 h2
    exact bpzRootedMixedDeriv_apply hd.ρ_meas hk₁m hd.k₂_meas hd.ρ_nonneg hd.ρ_le_one hk₁0
      hd.k₂_nonneg h1 h2 hd.δ_pos hd.δ_r hsep v
  have hderiv := hasDerivAt_bpz_rooted_moment (P := P) (γ := γ) (r := r) (δ := δ) (q := q)
    (m₁ := fun ω => regularizedGMC P Xc γ r ω) (m₂ := M) (x₀ := x₀) (v := v)
    hd.ρ_meas hk₁m hd.k₂_meas hd.ρ_nonneg hd.ρ_le_one hk₁0 hd.k₂_nonneg hq0 hd.δ_pos hd.δ_r
    hsep hI₁ hI₂ (Eventually.of_forall fun ω => regularizedGMC_singleton P Xc γ r ω x₀)
    (by
      filter_upwards [hlowω, bpzWard_far_mass_pos hp hd.D_meas] with ω h1 h2
      exact lt_of_lt_of_le (mul_pos hc h2) h1) hmeas ((((measurable_bpzWard_S (γ := γ) (r := r) P X hp.hX M hp.hMm hp.hM.1 Xc hp.hXc
        hd.ρ_meas hk₁m hd.k₂_meas v).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).congr hDeq.symm) (bpzWard_integrable_rpow_neg hp hd.D_meas (hmeas 0 |>.congr (by simp)) hc
      hlowω hq0)
  rw [integral_congr_ae (by
    filter_upwards [hDeq] with ω hω
    rw [hω])] at hderiv
  exact hderiv

/-- A pointwise bound by a multiple of an integrable nonnegative weight bounds the lintegral. -/
theorem bpz_lintegral_ofReal_abs_le {m : Measure ℂ} {F w : ℂ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hw : Integrable w m) (hw0 : ∀ y, 0 ≤ w y) (hF : ∀ y, |F y| ≤ C * w y) :
    ∫⁻ y, ENNReal.ofReal |F y| ∂m ≤ ENNReal.ofReal (C * ∫ y, w y ∂m) := by
  rw [← integral_const_mul]
  exact le_of_le_of_eq (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hF y)) (ofReal_integral_eq_lintegral_ofReal (hw.const_mul C)
    (Eventually.of_forall fun y => mul_nonneg hC (hw0 y))).symm

/-- The left test weight vanishes off the support of the test function and is dominated by the
cutoff weight on it. -/
theorem bpzWard_left_weight_bound (hd : BPZWardData γ q r δ ρ kt k₂ φ D) (v : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |bpzWardLeftWeight γ q r kt φ v x| ≤
      C * (ρ x * bpzWardCutWeight γ q r kt x) := by
  set f : ℂ → ℝ := fun x => φ x * kt x with hf
  obtain ⟨Cf, hCf⟩ := ((hd.f_C1.continuous_fderiv one_ne_zero).clm_apply continuous_const).bounded_above_of_compact_support ((hd.φ_compact.mul_right.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] ℝ => L v) (by simp))
  obtain ⟨c, hc, hck⟩ := hd.kt_pos
  refine ⟨max Cf 0 / c, by positivity, fun x => ?_⟩
  by_cases hx : x ∈ tsupport φ
  · have hkx := hck x hx
    unfold bpzWardLeftWeight bpzWardCutWeight
    rw [show ρ x = 1 by
      by_contra hne
      have h := hd.sep x hx x (lt_of_le_of_ne (hd.ρ_le_one x) hne)
      rw [sub_self, norm_zero] at h
      linarith [hd.δ_pos],
      one_mul]
    have hn : 0 ≤ normPlus x ^ (4 : ℝ) * Real.exp (γ ^ 2 * q * bpzPin r x) :=
      mul_nonneg (Real.rpow_nonneg (bpz_normPlus_pos x).le _) (Real.exp_pos _).le
    rw [mul_assoc, abs_mul, abs_of_nonneg hn]
    have hfx : |fderiv ℝ f x v| ≤ max Cf 0 := by
      have := hCf x
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    refine le_trans (mul_le_mul_of_nonneg_right hfx hn) ?_
    refine le_of_le_of_eq (b := max Cf 0 / c * kt x * (normPlus x ^ (4 : ℝ) * Real.exp (γ ^ 2 * q * bpzPin r x))) ?_ ?_
    · apply mul_le_mul_of_nonneg_right _ hn
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      gcongr
    ring
  · unfold bpzWardLeftWeight
    rw [show fderiv ℝ f x = 0 by
      apply image_eq_zero_of_notMem_tsupport
      exact fun h => hx ((tsupport_fderiv_subset ℝ).trans
        (tsupport_mul_subset_left (f := φ)) h)]
    simpa using mul_nonneg (by positivity) (mul_nonneg (hd.ρ_nonneg x)
      (bpzWardCutWeight_nonneg hd x))

/-- The cutoff weight alone is almost surely integrable against the cutoff chaos. -/
theorem bpzWard_cut_integrable' (hd : BPZWardData γ q r δ ρ kt k₂ φ D)
    (hp : BPZWardProb P X γ M Xc ρ k₂ D) :
    ∀ᵐ ω ∂P, Integrable (fun y => ρ y * bpzWardCutWeight γ q r kt y)
      (regularizedGMC P Xc γ r ω) := by
  filter_upwards [bpzWard_cut_integrable hd hp] with ω hω
  refine hω.mono' (hd.ρ_meas.mul (measurable_bpzWardCutWeight hd)).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  have h0 := mul_nonneg (hd.ρ_nonneg y) (bpzWardCutWeight_nonneg hd y)
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact le_mul_of_one_le_right h0
    (Real.one_le_exp (mul_nonneg (sq_nonneg γ) (integral_nonneg fun a => Real.log_nonneg (bpz_one_le_normPlus a))))

theorem bpzMixedReal_nonneg {ρ k₁ k₂ : ℂ → ℝ} (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∀ y, ρ y ≤ 1)
    (hk₁0 : ∀ y, 0 ≤ k₁ y) (hk₂0 : ∀ y, 0 ≤ k₂ y) (m₁ m₂ : Measure ℂ) :
    0 ≤ bpzMixedReal ρ k₁ k₂ m₁ m₂ :=
  add_nonneg (integral_nonneg fun y => mul_nonneg (hρ0 y) (hk₁0 y))
    (integral_nonneg fun y => mul_nonneg (by linarith [hρ1 y]) (hk₂0 y))

theorem bpzRootedMixedReal_nonneg {γ r : ℝ} {ρ k₁ k₂ : ℂ → ℝ} (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∀ y, ρ y ≤ 1) (hk₁0 : ∀ y, 0 ≤ k₁ y) (hk₂0 : ∀ y, 0 ≤ k₂ y) (x : ℂ)
    (m₁ m₂ : Measure ℂ) : 0 ≤ bpzRootedMixedReal γ r ρ k₁ k₂ x m₁ m₂ :=
  add_nonneg (integral_nonneg fun y => mul_nonneg (mul_nonneg (hρ0 y) (hk₁0 y))
      (bpzCutRootKernel_pos γ r x y).le)
    (integral_nonneg fun y => mul_nonneg (mul_nonneg (by linarith [hρ1 y]) (hk₂0 y))
      (bpzLimRootKernel_pos γ r x y).le)

theorem bpz_exp_mul_rpow_neg {a J q : ℝ} (hJ : 0 ≤ J) :
    (Real.exp a * J) ^ (-q) = Real.exp (-(q * a)) * J ^ (-q) := by
  rw [Real.mul_rpow (Real.exp_pos _).le hJ, ← Real.exp_mul]
  congr 2
  ring

/-- The left side of the cutoff Ward identity, rooted at the integration point. -/
theorem bpzWard_left_deroot (hd : BPZWardData γ q r δ ρ kt k₂ φ D)
    (hp : BPZWardProb P X γ M Xc ρ k₂ D) (v : ℂ) :
    ∫ ω, bpzMixedReal ρ (bpzWardCutWeight γ q r kt) k₂ (regularizedGMC P Xc γ r ω) (M ω) ^ (-q) *
        ∫ x, bpzWardLeftWeight γ q r kt φ v x ∂regularizedGMC P Xc γ r ω ∂P =
      ∫ x, fderiv ℝ (fun x => φ x * kt x) x v *
        ∫ ω, bpzRootedMixedReal γ r ρ (bpzWardCutWeight γ q r kt) k₂ x
          (regularizedGMC P Xc γ r ω) (M ω) ^ (-q) ∂P := by
  set k₁ := bpzWardCutWeight γ q r kt with hk₁def
  have hk₁m : Measurable k₁ := measurable_bpzWardCutWeight hd
  have hk₁0 : ∀ y, 0 ≤ k₁ y := bpzWardCutWeight_nonneg hd
  have hq0 : 0 ≤ q := le_trans zero_le_one hd.q_ge
  set wL : ℂ → ℝ := bpzWardLeftWeight γ q r kt φ v with hwL
  have hwLc : Continuous wL := by
    have h1 : Continuous fun x => fderiv ℝ (fun x => φ x * kt x) x v :=
      (hd.f_C1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (h1.mul (bpz_continuous_normPlus.rpow_const fun x => Or.inl
      (bpz_normPlus_pos x).ne')).mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_bpzPin r)))
  have hMr : Measurable fun ω => regularizedGMC P Xc γ r ω :=
    regularizedGMC_measurable P X hp.hX Xc hp.hXc γ r
  have hImeas : Measurable fun ω => bpzMixedReal ρ k₁ k₂ (regularizedGMC P Xc γ r ω) (M ω) :=
    (measurable_bpzMixedReal hd.ρ_meas hk₁m hd.k₂_meas).comp (hMr.prodMk hp.hMm)
  set F : ℂ → Measure ℂ → Measure ℂ → ℝ := fun x m₁ m₂ =>
    wL x * bpzMixedReal ρ k₁ k₂ m₁ m₂ ^ (-q) with hF
  have hlhs : ∀ ω, bpzMixedReal ρ k₁ k₂ (regularizedGMC P Xc γ r ω) (M ω) ^ (-q) *
      ∫ x, wL x ∂regularizedGMC P Xc γ r ω =
        ∫ x, F x (regularizedGMC P Xc γ r ω) (M ω) ∂regularizedGMC P Xc γ r ω := by
    intro ω
    rw [hF, integral_mul_const, mul_comm]
  simp_rw [hlhs]
  obtain ⟨C, hC0, hC⟩ := bpzWard_left_weight_bound hd v
  obtain ⟨cI, hcI, hlowI⟩ := bpzWard_mixed_lower hd hp k₁ hk₁0
  have hInt1 := bpzWard_integrable_rpow_neg hp hd.D_meas hImeas.aestronglyMeasurable hcI hlowI
    (p := q - 1) (by linarith [hd.q_ge])
  have hcut := bpzWard_cut_integrable hd hp
  have hcut' := bpzWard_cut_integrable' hd hp
  have hint : ∫⁻ ω, ∫⁻ x, ENNReal.ofReal |F x (regularizedGMC P Xc γ r ω) (M ω)|
      ∂regularizedGMC P Xc γ r ω ∂P < ⊤ := by
    have hbound : ∀ᵐ ω ∂P, ∫⁻ x, ENNReal.ofReal |F x (regularizedGMC P Xc γ r ω) (M ω)|
        ∂regularizedGMC P Xc γ r ω ≤ ENNReal.ofReal (C *
          bpzMixedReal ρ k₁ k₂ (regularizedGMC P Xc γ r ω) (M ω) ^ (-(q - 1))) := by
      filter_upwards [hcut', hlowI, bpzWard_far_mass_pos hp hd.D_meas, hp.k₂_int] with
        ω hρk hlow hpos hk₂i
      set I := bpzMixedReal ρ k₁ k₂ (regularizedGMC P Xc γ r ω) (M ω) with hIdef
      have hIpos : 0 < I := lt_of_lt_of_le (mul_pos hcI hpos) hlow
      have hIq : 0 ≤ I ^ (-q) := Real.rpow_nonneg hIpos.le _
      have hle := bpz_lintegral_ofReal_abs_le
        (F := fun x => F x (regularizedGMC P Xc γ r ω) (M ω))
        (C := C * I ^ (-q)) (mul_nonneg hC0 hIq) hρk
        (fun y => mul_nonneg (hd.ρ_nonneg y) (hk₁0 y)) (fun x => by
          rw [abs_mul, abs_of_nonneg hIq]
          refine le_of_le_of_eq (mul_le_mul_of_nonneg_right (hC x) hIq) ?_
          ring)
      refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
      have hsub : ∫ y, ρ y * k₁ y ∂regularizedGMC P Xc γ r ω ≤ I := by
        have h2 := integral_nonneg (μ := M ω) (f := fun y => (1 - ρ y) * k₂ y)
          fun y => mul_nonneg (by linarith [hd.ρ_le_one y]) (hd.k₂_nonneg y)
        show ∫ y, ρ y * k₁ y ∂regularizedGMC P Xc γ r ω ≤
          ∫ y, ρ y * k₁ y ∂regularizedGMC P Xc γ r ω + ∫ y, (1 - ρ y) * k₂ y ∂M ω
        exact le_add_of_nonneg_right h2
      refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hsub (mul_nonneg hC0 hIq)) ?_
      rw [mul_assoc, ← Real.rpow_add_one hIpos.ne']
      congr 2
      ring
    refine lt_of_le_of_lt (lintegral_mono_ae hbound) ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt1.const_mul C)
      (Eventually.of_forall fun ω => mul_nonneg hC0 (Real.rpow_nonneg
        (bpzMixedReal_nonneg hd.ρ_nonneg hd.ρ_le_one hk₁0 hd.k₂_nonneg _ _) _))]
    exact ENNReal.ofReal_lt_top
  rw [bpz_cutoff_deroot_real P X hp.hX hd.γ_pos hp.γ2 M hp.hM hp.hMm Xc hp.hXc r F ((hwLc.measurable.comp measurable_snd).mul ((hImeas.comp measurable_fst).pow_const _)) (fun x => measurable_const.mul
    ((measurable_bpzMixedReal hd.ρ_meas hk₁m hd.k₂_meas).pow_const _)) hint]
  congr 1
  funext x
  have hstep : ∀ ω, F x ((regularizedGMC P Xc γ r ω).withDensity (bpzCutRootDensity γ r x))
      ((M ω).withDensity (bpzLimRootDensity γ r x)) =
        wL x * Real.exp (-(q * (γ ^ 2 * bpzPin r x))) *
          bpzRootedMixedReal γ r ρ k₁ k₂ x (regularizedGMC P Xc γ r ω) (M ω) ^ (-q) := by
    intro ω
    simp only [hF]
    rw [bpzMixedReal_tilt, bpz_exp_mul_rpow_neg (bpzRootedMixedReal_nonneg hd.ρ_nonneg
      hd.ρ_le_one hk₁0 hd.k₂_nonneg x _ _)]
    ring
  simp_rw [hstep]
  rw [integral_const_mul]
  have hn : normPlus x ^ (-4 : ℝ) * normPlus x ^ (4 : ℝ) = 1 := by
    rw [← Real.rpow_add (bpz_normPlus_pos x)]
    norm_num
  have he : Real.exp (γ ^ 2 * q * bpzPin r x) * Real.exp (-(q * (γ ^ 2 * bpzPin r x))) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  simp only [hwL, bpzWardLeftWeight]
  trans fderiv ℝ (fun x => φ x * kt x) x v *
    (normPlus x ^ (-4 : ℝ) * normPlus x ^ (4 : ℝ)) *
    (Real.exp (γ ^ 2 * q * bpzPin r x) * Real.exp (-(q * (γ ^ 2 * bpzPin r x)))) *
    ∫ ω, bpzRootedMixedReal γ r ρ k₁ k₂ x (regularizedGMC P Xc γ r ω) (M ω) ^ (-q) ∂P
  · ring
  grind

/-- The untilted root-derivative functional is bounded by the mixed mass. -/
theorem abs_bpzMixedDerivReal_le {γ r : ℝ} {ρ k₁ k₂ : ℂ → ℝ} (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∀ y, ρ y ≤ 1) (hk₁0 : ∀ y, 0 ≤ k₁ y) (hk₂0 : ∀ y, 0 ≤ k₂ y) {m₁ m₂ : Measure ℂ}
    (h₁ : Integrable (fun y => ρ y * k₁ y) m₁) (h₂ : Integrable (fun y => (1 - ρ y) * k₂ y) m₂)
    (x v : ℂ) :
    |bpzMixedDerivReal γ r ρ k₁ k₂ x v m₁ m₂| ≤
      γ ^ 2 * Real.exp r * ‖v‖ * bpzMixedReal ρ k₁ k₂ m₁ m₂ := by
  set K : ℝ := γ ^ 2 * Real.exp r * ‖v‖ with hK
  unfold bpzMixedDerivReal bpzMixedReal
  rw [mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun y => abs_nonneg _) (h₁.const_mul K)
      (Eventually.of_forall fun y => ?_))
    have hw := mul_nonneg (hρ0 y) (hk₁0 y)
    simp only [abs_mul, abs_of_nonneg hw, abs_of_nonneg (sq_nonneg γ)]
    have hL : |bpzLamDeriv r (x - y) v| ≤ Real.exp r * ‖v‖ := by
      exact ((bpzLamDeriv r (x - y)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (norm_bpzLamDeriv_le_exp r _) (norm_nonneg v))
    refine le_of_le_of_eq (b := ρ y * k₁ y * (γ ^ 2 * (Real.exp r * ‖v‖))) ?_ ?_
    · gcongr
    ring
  · rw [← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun y => abs_nonneg _) (h₂.const_mul K)
      (Eventually.of_forall fun y => ?_))
    have hw : 0 ≤ (1 - ρ y) * k₂ y := mul_nonneg (by linarith [hρ1 y]) (hk₂0 y)
    simp only [abs_mul, abs_of_nonneg hw, abs_of_nonneg (sq_nonneg γ)]
    have hT : |bpzTruncLogDeriv r (x - y) v| ≤ Real.exp r * ‖v‖ := by
      exact ((bpzTruncLogDeriv r (x - y)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (norm_bpzTruncLogDeriv_le r _).1 (norm_nonneg v))
    refine le_of_le_of_eq (b := (1 - ρ y) * k₂ y * (γ ^ 2 * (Real.exp r * ‖v‖))) ?_ ?_
    · gcongr
    ring

theorem bpz_mul_rpow_neg_mul_le {C I A q : ℝ} (hC : 0 ≤ C) (hI : 0 < I) (hA : A ≤ I) :
    C * I ^ (-q) * A ≤ C * I ^ (-(q - 1)) := by
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hA (mul_nonneg hC (Real.rpow_nonneg hI.le _))) ?_
  rw [mul_assoc, ← Real.rpow_add_one hI.ne']
  congr 2
  ring

/-- A bounded function vanishing off the support of the test function, times the pinned `|x|₊⁴`
factor, is dominated by the cutoff weight. -/
theorem bpzWard_weight_bound_of (hd : BPZWardData γ q r δ ρ kt k₂ φ D) {g : ℂ → ℝ} {B : ℝ}
    (hgB : ∀ x, |g x| ≤ B) (hg0 : ∀ x, x ∉ tsupport φ → g x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |g x * normPlus x ^ (4 : ℝ) * Real.exp (γ ^ 2 * q * bpzPin r x)| ≤
      C * (ρ x * bpzWardCutWeight γ q r kt x) := by
  obtain ⟨c, hc, hck⟩ := hd.kt_pos
  refine ⟨max B 0 / c, by positivity, fun x => ?_⟩
  have hn : 0 ≤ normPlus x ^ (4 : ℝ) * Real.exp (γ ^ 2 * q * bpzPin r x) :=
    mul_nonneg (Real.rpow_nonneg (bpz_normPlus_pos x).le _) (Real.exp_pos _).le
  by_cases hx : x ∈ tsupport φ
  · have hkx := hck x hx
    unfold bpzWardCutWeight
    rw [show ρ x = 1 by
      by_contra hne
      have h := hd.sep x hx x (lt_of_le_of_ne (hd.ρ_le_one x) hne)
      rw [sub_self, norm_zero] at h
      linarith [hd.δ_pos],
      one_mul, mul_assoc, abs_mul, abs_of_nonneg hn]
    trans max B 0 * (normPlus x ^ (4 : ℝ) * Real.exp (γ ^ 2 * q * bpzPin r x))
    · exact mul_le_mul_of_nonneg_right ((hgB x).trans (le_max_left _ _)) hn
    refine le_of_le_of_eq (b := max B 0 / c * kt x * (normPlus x ^ (4 : ℝ) * Real.exp (γ ^ 2 * q * bpzPin r x))) ?_ ?_
    · apply mul_le_mul_of_nonneg_right _ hn
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      gcongr
    ring
  · rw [hg0 x hx, zero_mul, zero_mul, abs_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (hd.ρ_nonneg x) (bpzWardCutWeight_nonneg hd x))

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
  set k₁ := bpzWardCutWeight γ q r kt with hk₁def
  have hk₁m : Measurable k₁ := measurable_bpzWardCutWeight hd
  have hk₁0 : ∀ y, 0 ≤ k₁ y := bpzWardCutWeight_nonneg hd
  have hk₁x : ∀ x, k₁ x = kt x * normPlus x ^ (4 : ℝ) * Real.exp (γ ^ 2 * q * bpzPin r x) :=
    fun x => rfl
  have hφk : ∀ x, φ x * k₁ x =
      φ x * kt x * normPlus x ^ (4 : ℝ) * Real.exp (γ ^ 2 * q * bpzPin r x) := by
    intro x; rw [hk₁x]; ring
  have hφkc : Continuous fun x => φ x * k₁ x := by
    simp_rw [hφk]
    exact (hd.f_C1.continuous.mul (bpz_continuous_normPlus.rpow_const fun x => Or.inl
      (bpz_normPlus_pos x).ne')).mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_bpzPin r)))
  have hMr : Measurable fun ω => regularizedGMC P Xc γ r ω :=
    regularizedGMC_measurable P X hp.hX Xc hp.hXc γ r
  have hImeas : Measurable fun ω => bpzMixedReal ρ k₁ k₂ (regularizedGMC P Xc γ r ω) (M ω) :=
    (measurable_bpzMixedReal hd.ρ_meas hk₁m hd.k₂_meas).comp (hMr.prodMk hp.hMm)
  have hYm := measurable_bpzWard_Yhat (γ := γ) (r := r) P X hp.hX M hp.hMm hp.hM.1 Xc hp.hXc
    hd.ρ_meas hk₁m hd.k₂_meas v
  set F : ℂ → Measure ℂ → Measure ℂ → ℝ := fun x m₁ m₂ =>
    φ x * k₁ x * (bpzMixedReal ρ k₁ k₂ m₁ m₂ ^ (-q - 1) *
      bpzMixedDerivReal γ r ρ k₁ k₂ x v m₁ m₂) with hF
  have hlhs : ∀ ω, bpzMixedReal ρ k₁ k₂ (regularizedGMC P Xc γ r ω) (M ω) ^ (-q - 1) *
      ∫ x, φ x * k₁ x * bpzMixedDerivReal γ r ρ k₁ k₂ x v (regularizedGMC P Xc γ r ω) (M ω)
        ∂regularizedGMC P Xc γ r ω =
        ∫ x, F x (regularizedGMC P Xc γ r ω) (M ω) ∂regularizedGMC P Xc γ r ω := by
    intro ω
    rw [← integral_const_mul]
    congr 1
    funext x
    ring
  simp_rw [hlhs]
  have hFx : ∀ x, Measurable (fun q' : Measure ℂ × Measure ℂ => F x q'.1 q'.2) :=
    fun x => measurable_const.mul
      (((measurable_bpzMixedReal hd.ρ_meas hk₁m hd.k₂_meas).pow_const _).mul
        (measurable_bpzMixedDerivReal hd.ρ_meas hk₁m hd.k₂_meas x v))
  -- the weight `φ k₁` is dominated by the cutoff weight
  have hgc : Continuous fun x => φ x * kt x := hd.f_C1.continuous
  obtain ⟨B, hB⟩ := hgc.bounded_above_of_compact_support hd.φ_compact.mul_right
  obtain ⟨C, hC0, hC⟩ := bpzWard_weight_bound_of hd (B := B)
    (fun x => by exact hB x)
    (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul])
  have hC' : ∀ x, |φ x * k₁ x| ≤ C * (ρ x * k₁ x) := fun x => by rw [hφk]; exact hC x
  set K : ℝ := γ ^ 2 * Real.exp r * ‖v‖ with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨cI, hcI, hlowI⟩ := bpzWard_mixed_lower hd hp k₁ hk₁0
  have hInt1 := bpzWard_integrable_rpow_neg hp hd.D_meas hImeas.aestronglyMeasurable hcI hlowI
    (p := q - 1) (by linarith [hd.q_ge])
  have hcut' := bpzWard_cut_integrable' hd hp
  have hint : ∫⁻ ω, ∫⁻ x, ENNReal.ofReal |F x (regularizedGMC P Xc γ r ω) (M ω)|
      ∂regularizedGMC P Xc γ r ω ∂P < ⊤ := by
    have hbound : ∀ᵐ ω ∂P, ∫⁻ x, ENNReal.ofReal |F x (regularizedGMC P Xc γ r ω) (M ω)|
        ∂regularizedGMC P Xc γ r ω ≤ ENNReal.ofReal (C * K *
          bpzMixedReal ρ k₁ k₂ (regularizedGMC P Xc γ r ω) (M ω) ^ (-(q - 1))) := by
      have bpzMixedReal_cut_le (m₁ m₂ : Measure ℂ) : ∫ y, ρ y * k₁ y ∂m₁ ≤ bpzMixedReal ρ k₁ k₂ m₁ m₂ := by
        show ∫ y, ρ y * k₁ y ∂m₁ ≤ ∫ y, ρ y * k₁ y ∂m₁ + ∫ y, (1 - ρ y) * k₂ y ∂m₂
        exact le_add_of_nonneg_right (integral_nonneg
          fun y => mul_nonneg (by linarith [hd.ρ_le_one y]) (hd.k₂_nonneg y))
      filter_upwards [hcut', hlowI, bpzWard_far_mass_pos hp hd.D_meas, hp.k₂_int] with
        ω hρk hlow hpos hk₂i
      set I := bpzMixedReal ρ k₁ k₂ (regularizedGMC P Xc γ r ω) (M ω) with hIdef
      have hIpos : 0 < I := lt_of_lt_of_le (mul_pos hcI hpos) hlow
      have hIq : 0 ≤ I ^ (-q) := Real.rpow_nonneg hIpos.le _
      have hIq1 : 0 ≤ I ^ (-q - 1) := Real.rpow_nonneg hIpos.le _
      have hY := abs_bpzMixedDerivReal_le (γ := γ) (r := r) hd.ρ_nonneg hd.ρ_le_one hk₁0
        hd.k₂_nonneg hρk hk₂i
      have hle := bpz_lintegral_ofReal_abs_le (m := regularizedGMC P Xc γ r ω)
        (F := fun x => F x (regularizedGMC P Xc γ r ω) (M ω)) (w := fun y => ρ y * k₁ y)
        (C := C * K * I ^ (-q)) (mul_nonneg (mul_nonneg hC0 hK0) hIq) hρk
        (fun y => mul_nonneg (hd.ρ_nonneg y) (hk₁0 y)) (fun x => by
          simp only [hF]
          have hIY : |I ^ (-q - 1) * bpzMixedDerivReal γ r ρ k₁ k₂ x v
              (regularizedGMC P Xc γ r ω) (M ω)| ≤ K * I ^ (-q) := by
            rw [abs_mul, abs_of_nonneg hIq1]
            refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (hY x v) hIq1) ?_
            trans K * I ^ (-q - 1 + 1)
            · rw [Real.rpow_add_one hIpos.ne']; ring
            ring
          rw [abs_mul]
          refine le_of_le_of_eq (mul_le_mul (hC' x) hIY (abs_nonneg _)
            (mul_nonneg hC0 (mul_nonneg (hd.ρ_nonneg x) (hk₁0 x)))) ?_
          ring)
      refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
      exact bpz_mul_rpow_neg_mul_le (mul_nonneg hC0 hK0) hIpos
        (bpzMixedReal_cut_le _ _)
    refine lt_of_le_of_lt (lintegral_mono_ae hbound) ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt1.const_mul (C * K))
      (Eventually.of_forall fun ω => mul_nonneg (mul_nonneg hC0 hK0) (Real.rpow_nonneg
        (bpzMixedReal_nonneg hd.ρ_nonneg hd.ρ_le_one hk₁0 hd.k₂_nonneg _ _) _))]
    exact ENNReal.ofReal_lt_top
  rw [bpz_cutoff_deroot_real P X hp.hX hd.γ_pos hp.γ2 M hp.hM hp.hMm Xc hp.hXc r F ((hφkc.measurable.comp measurable_snd).mul
    (((hImeas.comp measurable_fst).pow_const _).mul hYm)) hFx hint]
  congr 1
  funext x
  have hstep : ∀ ω, F x ((regularizedGMC P Xc γ r ω).withDensity (bpzCutRootDensity γ r x))
      ((M ω).withDensity (bpzLimRootDensity γ r x)) =
        φ x * k₁ x * Real.exp (-(q * (γ ^ 2 * bpzPin r x))) *
          (bpzRootedMixedReal γ r ρ k₁ k₂ x (regularizedGMC P Xc γ r ω) (M ω) ^ (-q - 1) *
            bpzRootedMixedDerivApply γ r ρ k₁ k₂ x v (regularizedGMC P Xc γ r ω) (M ω)) := by
    intro ω
    simp only [hF]
    rw [bpzMixedReal_tilt, bpzMixedDerivReal_tilt, show -q - 1 = -(q + 1) by ring,
      bpz_exp_mul_rpow_neg (bpzRootedMixedReal_nonneg hd.ρ_nonneg hd.ρ_le_one hk₁0
        hd.k₂_nonneg x _ _)]
    conv_rhs => lhs; rhs; equals Real.exp (-((q + 1) * (γ ^ 2 * bpzPin r x))) * Real.exp (γ ^ 2 * bpzPin r x) =>
      symm
      rw [← Real.exp_add]
      congr 1
      ring
    ring
  simp_rw [hstep]
  rw [integral_const_mul]
  have hn : normPlus x ^ (-4 : ℝ) * normPlus x ^ (4 : ℝ) = 1 := by
    rw [← Real.rpow_add (bpz_normPlus_pos x)]
    norm_num
  have he : Real.exp (γ ^ 2 * q * bpzPin r x) * Real.exp (-(q * (γ ^ 2 * bpzPin r x))) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  rw [hk₁x]
  trans φ x * kt x * (normPlus x ^ (-4 : ℝ) * normPlus x ^ (4 : ℝ)) *
    (Real.exp (γ ^ 2 * q * bpzPin r x) * Real.exp (-(q * (γ ^ 2 * bpzPin r x)))) *
    ∫ ω, bpzRootedMixedReal γ r ρ k₁ k₂ x (regularizedGMC P Xc γ r ω) (M ω) ^ (-q - 1) *
      bpzRootedMixedDerivApply γ r ρ k₁ k₂ x v (regularizedGMC P Xc γ r ω) (M ω) ∂P
  · ring
  grind

end DOZZ.Proofs

end

section

/-! # The cutoff Ward identity

Both sides of the cutoff Ward identity have been rooted at the integration point: the left side
becomes `∫ ∂_v(φ k̃) Ψ` and the right side `∫ φ k̃ E[J^{-q-1} S]` for the rooted moment
`Ψ = E[J^{-q}]`. Since `Ψ` has the line derivative `E[-q J^{-q-1} S]` on the support of `φ`, an
integration by parts closes the identity

  `E[Î^{-q} ∫ ∂_v(φ k̃) |x|₊⁴ e^{γ² q h_r} dM_r] = q E[Î^{-q-1} ∫ φ k₁ Ŷ_v dM_r]`. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]
variable {γ q r δ : ℝ} {ρ kt k₂ φ : ℂ → ℝ} {D : Set ℂ}
variable {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ} {Xc : Ω → ℂ → ℝ → ℝ}

/-- A continuous compactly supported function times a measurable function bounded on its
support is integrable. -/
theorem bpz_integrable_mul_of_bdd_on_tsupport {f g : ℂ → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hg : AEStronglyMeasurable g volume) {K : ℝ}
    (hK : ∀ x ∈ tsupport f, |g x| ≤ K) : Integrable (fun x => f x * g x) := by
  refine ((hf.integrable_of_hasCompactSupport hfc).norm.const_mul K).mono'
    (hf.aestronglyMeasurable.mul hg) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs (g x)]
  by_cases hx : x ∈ tsupport f
  · rw [mul_comm K]
    bound
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- The rooted moment and its line derivative are bounded on the support of the test
function. -/
theorem bpzWard_Psi_bounds (hd : BPZWardData γ q r δ ρ kt k₂ φ D)
    (hp : BPZWardProb P X γ M Xc ρ k₂ D) (v : ℂ) :
    ∃ K : ℝ, ∀ x ∈ tsupport φ,
      |∫ ω, bpzRootedMixedReal γ r ρ (bpzWardCutWeight γ q r kt) k₂ x
          (regularizedGMC P Xc γ r ω) (M ω) ^ (-q) ∂P| ≤ K ∧
      |∫ ω, -q * bpzRootedMixedReal γ r ρ (bpzWardCutWeight γ q r kt) k₂ x
          (regularizedGMC P Xc γ r ω) (M ω) ^ (-q - 1) *
        bpzRootedMixedDerivApply γ r ρ (bpzWardCutWeight γ q r kt) k₂ x v
          (regularizedGMC P Xc γ r ω) (M ω) ∂P| ≤ K := by
  set k₁ := bpzWardCutWeight γ q r kt with hk₁def
  have hk₁0 := bpzWardCutWeight_nonneg hd
  have hq0 := le_trans zero_le_one hd.q_ge
  obtain ⟨R, hR⟩ := hd.φ_compact.isCompact.isBounded.exists_norm_le
  obtain ⟨c, hc, hlow⟩ := bpzWard_J_lower hd k₁ hk₁0 R
  set G : Ω → ℝ := fun ω => (c * (M ω D).toReal) ^ (-q) with hG
  have hGi := bpzWard_integrable_rpow_neg hp hd.D_meas
    (((Measure.measurable_coe hd.D_meas).comp hp.hMm).ennreal_toReal.const_mul c).aestronglyMeasurable hc (Eventually.of_forall fun ω => le_rfl) hq0
  set L : ℝ := γ ^ 2 * Real.exp r * ‖v‖ with hL
  have hG0 : 0 ≤ ∫ ω, G ω ∂P :=
    integral_nonneg fun ω => Real.rpow_nonneg (mul_nonneg hc.le ENNReal.toReal_nonneg) _
  refine ⟨(1 + q * L) * ∫ ω, G ω ∂P, fun x hx => ?_⟩
  have hpath : ∀ᵐ ω ∂P,
      bpzRootedMixedReal γ r ρ k₁ k₂ x (regularizedGMC P Xc γ r ω) (M ω) ^ (-q) ≤ G ω ∧
      |-q * bpzRootedMixedReal γ r ρ k₁ k₂ x (regularizedGMC P Xc γ r ω) (M ω) ^ (-q - 1) *
        bpzRootedMixedDerivApply γ r ρ k₁ k₂ x v (regularizedGMC P Xc γ r ω) (M ω)| ≤
        q * L * G ω := by
    filter_upwards [bpzWard_cut_integrable hd hp, hp.k₂_int,
      bpzWard_far_mass_pos hp hd.D_meas] with ω h1 h2 hpos
    have hlim := integrable_bpz_lim_part (γ := γ) hd.ρ_meas hd.k₂_meas hd.ρ_le_one hd.k₂_nonneg
      h2 hd.δ_pos hd.δ_r (hd.sep x hx) (Metric.mem_ball_self hd.δ_pos)
    set J := bpzRootedMixedReal γ r ρ k₁ k₂ x (regularizedGMC P Xc γ r ω) (M ω) with hJdef
    have hJ := hlow (regularizedGMC P Xc γ r ω) _ x (hR x hx) hlim
    have hcpos := mul_pos hc hpos
    have hJpos := lt_of_lt_of_le hcpos hJ
    have hJq : J ^ (-q) ≤ G ω := Real.rpow_le_rpow_of_nonpos hcpos hJ (by linarith)
    /- The rooted root-derivative functional is bounded by the rooted mixed mass. -/
    have hS :
        |bpzRootedMixedDerivApply γ r ρ (bpzWardCutWeight γ q r kt) k₂ x v (regularizedGMC P Xc γ r ω) (M ω)| ≤
          γ ^ 2 * Real.exp r * ‖v‖ * bpzRootedMixedReal γ r ρ (bpzWardCutWeight γ q r kt) k₂ x (regularizedGMC P Xc γ r ω) (M ω) := by
      set K : ℝ := γ ^ 2 * Real.exp r * ‖v‖ with hK
      unfold bpzRootedMixedDerivApply bpzRootedMixedReal
      rw [mul_add]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [← integral_const_mul]
        refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
          (Eventually.of_forall fun y => abs_nonneg _) ((integrable_bpz_cut_part hd.ρ_meas (measurable_bpzWardCutWeight hd) hd.ρ_nonneg hk₁0 h1 x).const_mul K)
          (Eventually.of_forall fun y => ?_))
        have ha :=
          mul_nonneg (mul_nonneg (hd.ρ_nonneg y) (hk₁0 y))
            (mul_nonneg (bpzCutRootKernel_pos γ r x y).le (sq_nonneg γ))
        have hL : |bpzLamDeriv r (x - y) v| ≤ Real.exp r * ‖v‖ := by
          exact ((bpzLamDeriv r (x - y)).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (norm_bpzLamDeriv_le_exp r _) (norm_nonneg v))
        simp only [abs_mul, abs_of_nonneg ha]
        nlinarith
      · rw [← integral_const_mul]
        refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
          (Eventually.of_forall fun y => abs_nonneg _) (hlim.const_mul K)
          (Eventually.of_forall fun y => ?_))
        have ha : 0 ≤ (1 - ρ y) * k₂ y * (bpzLimRootKernel γ r x y * γ ^ 2) :=
          mul_nonneg (mul_nonneg (by linarith [hd.ρ_le_one y]) (hd.k₂_nonneg y))
            (mul_nonneg (bpzLimRootKernel_pos γ r x y).le (sq_nonneg γ))
        have hT : |bpzTruncLogDeriv r (x - y) v| ≤ Real.exp r * ‖v‖ := ((bpzTruncLogDeriv r (x - y)).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (norm_bpzTruncLogDeriv_le r _).1 (norm_nonneg v))
        simp only [abs_mul, abs_of_nonneg ha]
        nlinarith
    refine ⟨hJq, ?_⟩
    have hJq1 : 0 ≤ J ^ (-q - 1) := Real.rpow_nonneg hJpos.le _
    trans q * L * J ^ (-q - 1 + 1)
    · rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hq0, abs_of_nonneg hJq1]
      refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hS (mul_nonneg hq0 hJq1)) ?_
      rw [Real.rpow_add_one hJpos.ne']; ring
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hJq (mul_nonneg hq0 (by positivity)))
    ring
  constructor
  · rw [abs_of_nonneg (integral_nonneg fun ω => Real.rpow_nonneg
      (bpzRootedMixedReal_nonneg hd.ρ_nonneg hd.ρ_le_one hk₁0 hd.k₂_nonneg x _ _) _)]
    exact le_trans (integral_mono_of_nonneg (Eventually.of_forall fun ω =>
      Real.rpow_nonneg (bpzRootedMixedReal_nonneg hd.ρ_nonneg hd.ρ_le_one hk₁0
        hd.k₂_nonneg x _ _) _) hGi (hpath.mono fun ω h => h.1)) (le_mul_of_one_le_left hG0 (by bound))
  · trans ∫ ω, q * L * G ω ∂P
    · exact norm_integral_le_of_norm_le (hGi.const_mul _)
        (hpath.mono fun ω h => by rw [Real.norm_eq_abs]; exact h.2)
    exact le_of_eq_of_le (integral_const_mul _ _) (mul_le_mul_of_nonneg_right (by linarith) hG0)

/-- **The cutoff Ward identity.** For the mixed mass `Î` (the cutoff chaos with the pinned
weight `k₁` on `{ρ > 0}` and the limit chaos with the weight `k₂` elsewhere),
`E[Î^{-q} ∫ ∂_v(φ k̃) |x|₊⁴ e^{γ² q h_r} dM_r] = q E[Î^{-q-1} ∫ φ k₁ Ŷ_v dM_r]`. -/
theorem bpzWard_cutoff_identity (hd : BPZWardData γ q r δ ρ kt k₂ φ D)
    (hp : BPZWardProb P X γ M Xc ρ k₂ D) (v : ℂ) :
    ∫ ω, bpzMixedReal ρ (bpzWardCutWeight γ q r kt) k₂ (regularizedGMC P Xc γ r ω) (M ω) ^ (-q) *
        ∫ x, bpzWardLeftWeight γ q r kt φ v x ∂regularizedGMC P Xc γ r ω ∂P =
      q * ∫ ω, bpzMixedReal ρ (bpzWardCutWeight γ q r kt) k₂ (regularizedGMC P Xc γ r ω) (M ω) ^
        (-q - 1) * ∫ x, φ x * bpzWardCutWeight γ q r kt x * bpzMixedDerivReal γ r ρ
          (bpzWardCutWeight γ q r kt) k₂ x v (regularizedGMC P Xc γ r ω) (M ω)
          ∂regularizedGMC P Xc γ r ω ∂P := by
  rw [bpzWard_left_deroot hd hp v, bpzWard_right_deroot hd hp v]
  /- Integration by parts against the rooted moment. -/
  have : IsProbabilityMeasure P := hp.hX.1
  set k₁ := bpzWardCutWeight γ q r kt with hk₁def
  have hk₁m : Measurable k₁ := measurable_bpzWardCutWeight hd
  set f : ℂ → ℝ := fun x => φ x * kt x with hf
  set Ψ : ℂ → ℝ := fun x => ∫ ω, bpzRootedMixedReal γ r ρ k₁ k₂ x
    (regularizedGMC P Xc γ r ω) (M ω) ^ (-q) ∂P with hΨ
  set E : ℂ → ℝ := fun x => ∫ ω, bpzRootedMixedReal γ r ρ k₁ k₂ x
    (regularizedGMC P Xc γ r ω) (M ω) ^ (-q - 1) *
      bpzRootedMixedDerivApply γ r ρ k₁ k₂ x v (regularizedGMC P Xc γ r ω) (M ω) ∂P with hE
  set Ψ' : ℂ → ℝ := fun x => ∫ ω, -q * bpzRootedMixedReal γ r ρ k₁ k₂ x
    (regularizedGMC P Xc γ r ω) (M ω) ^ (-q - 1) *
      bpzRootedMixedDerivApply γ r ρ k₁ k₂ x v (regularizedGMC P Xc γ r ω) (M ω) ∂P with hΨ'
  have hΨ'E : ∀ x, Ψ' x = -q * E x := by
    intro x
    simp only [hΨ', hE, ← integral_const_mul]
    congr 1
    funext ω
    ring
  have hJm := measurable_bpzWard_J (γ := γ) (r := r) P X hp.hX M hp.hMm hp.hM.1 Xc hp.hXc
    hd.ρ_meas hk₁m hd.k₂_meas
  have hSm := measurable_bpzWard_S (γ := γ) (r := r) P X hp.hX M hp.hMm hp.hM.1 Xc hp.hXc
    hd.ρ_meas hk₁m hd.k₂_meas v
  have hΨm : AEStronglyMeasurable Ψ volume :=
    ((hJm.pow_const (-q)).stronglyMeasurable.integral_prod_left' (μ := P)).aestronglyMeasurable
  have hΨ'm : AEStronglyMeasurable Ψ' volume :=
    (((measurable_const.mul (hJm.pow_const (-q - 1))).mul hSm).stronglyMeasurable.integral_prod_left'
      (μ := P)).aestronglyMeasurable
  obtain ⟨K, hK⟩ := bpzWard_Psi_bounds hd hp v
  have hfc : Continuous f := hd.f_C1.continuous
  have hfcs : HasCompactSupport f := hd.φ_compact.mul_right
  have hf'c : Continuous (fderiv ℝ f · v) :=
    (hd.f_C1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hf'cs : HasCompactSupport (fderiv ℝ f · v) :=
    (hfcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] ℝ => L v) (by simp)
  have htsf : tsupport f ⊆ tsupport φ := tsupport_mul_subset_left
  have htsf' : tsupport (fun x => fderiv ℝ f x v) ⊆ tsupport φ :=
    ((tsupport_comp_subset (g := fun L : ℂ →L[ℝ] ℝ => L v) (by simp) _).trans
      (tsupport_fderiv_subset ℝ)).trans htsf
  have hfg : Integrable (fun x => ContinuousLinearMap.mul ℝ ℝ (f x) (Ψ x)) := by
    exact bpz_integrable_mul_of_bdd_on_tsupport hfc hfcs hΨm fun x hx => (hK x (htsf hx)).1
  have hfd : ∀ x ∈ tsupport Ψ, HasLineDerivAt ℝ f (fderiv ℝ f x v) x v := fun x _ =>
    ((hd.f_C1.differentiable one_ne_zero) x).hasFDerivAt.hasLineDerivAt v
  have hgd : ∀ x ∈ tsupport f, HasLineDerivAt ℝ Ψ (Ψ' x) x v := fun x hx =>
    bpzWard_hasLineDerivAt_Psi hd hp (htsf hx) v
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (by
    exact bpz_integrable_mul_of_bdd_on_tsupport hf'c hf'cs hΨm fun x hx => (hK x (htsf' hx)).1) (bpz_integrable_mul_of_bdd_on_tsupport hfc hfcs hΨ'm fun x hx => (hK x (htsf hx)).2) hfg
    hfd hgd
  simp only [ContinuousLinearMap.mul_apply'] at key
  have hfE : ∀ x, f x * Ψ' x = -q * (f x * E x) := fun x => by rw [hΨ'E]; ring
  simp_rw [hfE] at key
  rw [integral_const_mul] at key
  linarith

end DOZZ.Proofs

end

section

/-! # Kernels of the cutoff Ward identity in the limit

The cutoff root-derivative kernels `Λ_r'` and `T_r'` coincide with the limit kernel
`K_v(w) = ∂_v(-log|w|) = -⟨w, v⟩/|w|²` once `|w|` exceeds the cutoff scale, `Λ_r'` is odd, and
`|Λ_r'(w) v| ≤ 2|v|/|w|` uniformly in `r`. The pinned cutoff weight converges uniformly on the
cutoff region to `k̃ |x|₊^{4+γ²q}`. The deterministic data of the limit is recorded in
`BPZLimitData`, which yields the cutoff data for every large integer cutoff. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

/-- The limit root-derivative kernel `∂_v(-log|w|) = -⟨w, v⟩/|w|²`. -/
def bpzKern (v w : ℂ) : ℝ := -((w.re * v.re + w.im * v.im) / ‖w‖ ^ 2)

theorem bpzKern_neg (v w : ℂ) : bpzKern v (-w) = -bpzKern v w := by
  unfold bpzKern
  simp only [norm_neg, Complex.neg_re, Complex.neg_im]
  ring

theorem bpzKern_zero (v : ℂ) : bpzKern v 0 = 0 := by simp [bpzKern]

theorem measurable_bpzKern (v : ℂ) : Measurable (bpzKern v) := by
  unfold bpzKern
  fun_prop

theorem abs_bpzKern_le (v w : ℂ) : |bpzKern v w| ≤ ‖v‖ / ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [bpzKern]
  · have hw' := norm_pos_iff.mpr hw
    unfold bpzKern
    rw [abs_neg, abs_div, abs_of_pos (by positivity : 0 < ‖w‖ ^ 2),
      div_le_div_iff₀ (by positivity) hw']
    have hcs : |w.re * v.re + w.im * v.im| ≤ ‖w‖ * ‖v‖ := bpzSoft_abs_inner_le w v
    nlinarith

/-- The real-algebra core of the Lipschitz bound for the limit kernel. -/
theorem bpz_kern_alg {a b p p' d V η : ℝ} (hη : 0 < η) (ha : η ≤ a) (hb : η ≤ b)
    (hV : 0 ≤ V) (hd : 0 ≤ d) (hpp : |p - p'| ≤ d * V) (hp' : |p'| ≤ b * V)
    (hab : |a - b| ≤ d) : |-(p / a ^ 2) + p' / b ^ 2| ≤ 3 * V * d / η ^ 2 := by
  have ha0 := lt_of_lt_of_le hη ha
  have hb0 := lt_of_lt_of_le hη hb
  have hη2 : 0 < η ^ 2 := by positivity
  conv_lhs => rhs; equals -((p - p') / a ^ 2) + p' * (a - b) * (a + b) / (a ^ 2 * b ^ 2) =>
    field_simp
    ring
  have h1 := le_trans (div_le_div_of_nonneg_right hpp (by positivity)) (div_le_div_of_nonneg_left (by positivity) hη2
    (pow_le_pow_left₀ hη.le ha 2))
  rw [← abs_of_pos (by positivity : 0 < a ^ 2), ← abs_div] at h1
  have h2 : |p' * (a - b) * (a + b) / (a ^ 2 * b ^ 2)| ≤ 2 * V * d / η ^ 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < a + b),
      abs_of_pos (by positivity : 0 < a ^ 2 * b ^ 2)]
    have hden : b * V * d * (a + b) / (a ^ 2 * b ^ 2) = V * d * (1 / (a * b) + 1 / a ^ 2) := by
      field_simp
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul hp' hab (abs_nonneg _) (by positivity))
      (by positivity)) (by positivity)) ?_
    refine le_of_eq_of_le hden ?_
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (add_le_add (one_div_le_one_div_of_le hη2 (by nlinarith)) (one_div_le_one_div_of_le hη2 (pow_le_pow_left₀ hη.le ha 2))) (by positivity)) ?_
    ring
  refine le_of_le_of_eq (b := d * V / η ^ 2 + 2 * V * d / η ^ 2) ?_ ?_
  · refine le_trans ?_ (add_le_add h1 h2)
    rw [← abs_neg ((p - p') / a ^ 2)]
    exact abs_add_le _ _
  ring

/-- The limit kernel is Lipschitz away from the origin. -/
theorem abs_bpzKern_sub_le (v : ℂ) {η : ℝ} (hη : 0 < η) {w w' : ℂ} (hw : η ≤ ‖w‖)
    (hw' : η ≤ ‖w'‖) : |bpzKern v w - bpzKern v w'| ≤ 3 * ‖v‖ * ‖w - w'‖ / η ^ 2 := by
  have hpp : |(w.re * v.re + w.im * v.im) - (w'.re * v.re + w'.im * v.im)| ≤
      ‖w - w'‖ * ‖v‖ := by
    have := bpzSoft_abs_inner_le (w - w') v
    simp only [Complex.sub_re, Complex.sub_im] at this
    refine le_of_eq_of_le ?_ this
    ring_nf
  have hp' := bpz_kern_alg hη hw hw' (norm_nonneg v) (norm_nonneg _) hpp
    ((bpzSoft_abs_inner_le w' v).trans (le_of_eq (by ring)))
    (abs_norm_sub_norm_le w w')
  unfold bpzKern
  grind

theorem bpzLamDeriv_zero (r : ℝ) : bpzLamDeriv r 0 = 0 := by
  unfold bpzLamDeriv
  have h : ∀ θ : ℝ,
      bpzTruncLogDeriv r (0 + Real.exp (-r) * Complex.exp (θ * Complex.I)) = 0 := by
    intro θ
    unfold bpzTruncLogDeriv
    refine ite_eq_right (fun hlt => ?_)
    rw [zero_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hlt
    exact lt_irrefl _ hlt
  simp_rw [h]
  simp

/-- The cutoff kernel derivative is odd. -/
theorem bpzLamDeriv_neg (r : ℝ) (w : ℂ) : bpzLamDeriv r (-w) = -bpzLamDeriv r w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [bpzLamDeriv_zero]
  have h1 := hasFDerivAt_bpzLam r hw
  have h2 :=
    hasFDerivAt_bpzLam r (neg_ne_zero.mpr hw)
  have h3 : HasFDerivAt (fun x => bpzLam r (-x))
      ((bpzLamDeriv r (-w)).comp (-ContinuousLinearMap.id ℝ ℂ)) w :=
    h2.comp w (hasFDerivAt_id w).neg
  have heq : (fun x => bpzLam r (-x)) = bpzLam r := funext (bpzLam_neg r)
  rw [heq] at h3
  have huniq := h1.unique h3
  ext h
  simp_all

theorem bpzTruncLogDeriv_apply_eq_kern (r : ℝ) {w : ℂ} (hw : Real.exp (-r) < ‖w‖) (v : ℂ) :
    bpzTruncLogDeriv r w v = bpzKern v w := by
  unfold bpzTruncLogDeriv
  rw [ite_eq_left hw, smul_apply, bpzSoft_innerSL_apply, smul_eq_mul, bpzKern]
  ring

theorem abs_bpzLamDeriv_apply_le (r : ℝ) (w v : ℂ) :
    |bpzLamDeriv r w v| ≤ 2 * ‖v‖ / ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [bpzLamDeriv_zero]
  refine le_trans ((bpzLamDeriv r w).le_opNorm v) ?_
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_right (norm_bpzLamDeriv_le r hw) (norm_nonneg v)) ?_
  ring

theorem abs_bpzTruncLogDeriv_apply_le (r : ℝ) (w v : ℂ) :
    |bpzTruncLogDeriv r w v| ≤ ‖v‖ / ‖w‖ := by
  by_cases h : Real.exp (-r) < ‖w‖
  · rw [bpzTruncLogDeriv_apply_eq_kern r h]
    exact abs_bpzKern_le v w
  · unfold bpzTruncLogDeriv
    rw [ite_eq_right h, zero_apply, abs_zero]
    positivity

/-- The deterministic data of the limit of the cutoff Ward identity: the data of
`BPZWardData` without the cutoff, with a Lipschitz test function, a continuous cutoff weight on
the cutoff region, and the far weight equal to the limit of the pinned cutoff weight. -/
structure BPZLimitData (γ q δ : ℝ) (ρ kt k₂ φ : ℂ → ℝ) (D : Set ℂ) : Prop where
  γ_pos : 0 < γ
  q_ge : 1 ≤ q
  δ_pos : 0 < δ
  ρ_meas : Measurable ρ
  ρ_nonneg : ∀ y, 0 ≤ ρ y
  ρ_le_one : ∀ y, ρ y ≤ 1
  ρ_bdd : ∃ R : ℝ, ∀ y, R < ‖y‖ → ρ y = 0
  kt_meas : Measurable kt
  kt_nonneg : ∀ y, 0 ≤ kt y
  kt_bdd : ∃ B : ℝ, ∀ y, ρ y ≠ 0 → kt y ≤ B
  ρkt_cont : Continuous fun y => ρ y * kt y
  k₂_eq : ∀ y, k₂ y = kt y * normPlus y ^ (4 + γ ^ 2 * q)
  f_C1 : ContDiff ℝ 1 (fun x => φ x * kt x)
  φ_compact : HasCompactSupport φ
  φ_lip : ∃ L : ℝ≥0, LipschitzWith L φ
  kt_pos : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ tsupport φ, c ≤ kt x
  sep : ∀ x ∈ tsupport φ, ∀ y, ρ y < 1 → 2 * δ ≤ ‖x - y‖
  D_meas : MeasurableSet D
  D_rho : ∀ y ∈ D, ρ y = 0
  D_low : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ D, c ≤ k₂ y
  D_bdd : ∃ R : ℝ, ∀ y ∈ D, ‖y‖ ≤ R

namespace BPZLimitData

variable {γ q δ : ℝ} {ρ kt k₂ φ : ℂ → ℝ} {D : Set ℂ}

theorem k₂_meas (hd : BPZLimitData γ q δ ρ kt k₂ φ D) : Measurable k₂ := by
  have : k₂ = fun y => kt y * normPlus y ^ (4 + γ ^ 2 * q) := funext hd.k₂_eq
  exact this ▸ hd.kt_meas.mul (bpz_measurable_normPlus.pow_const _)

theorem k₂_nonneg (hd : BPZLimitData γ q δ ρ kt k₂ φ D) (y : ℂ) : 0 ≤ k₂ y := by
  rw [hd.k₂_eq]
  exact mul_nonneg (hd.kt_nonneg y) (Real.rpow_nonneg (bpz_normPlus_pos y).le _)

/-- The cutoff data at every cutoff below the separation scale. -/
theorem toWardData (hd : BPZLimitData γ q δ ρ kt k₂ φ D) {r : ℝ} (hr : 0 ≤ r)
    (hδr : Real.exp (-r) ≤ δ) : BPZWardData γ q r δ ρ kt k₂ φ D where
  γ_pos := hd.γ_pos
  q_ge := hd.q_ge
  r_nonneg := hr
  δ_pos := hd.δ_pos
  δ_r := hδr
  ρ_meas := hd.ρ_meas
  ρ_nonneg := hd.ρ_nonneg
  ρ_le_one := hd.ρ_le_one
  ρ_bdd := hd.ρ_bdd
  kt_meas := hd.kt_meas
  kt_nonneg := hd.kt_nonneg
  kt_bdd := hd.kt_bdd
  k₂_meas := hd.k₂_meas
  k₂_nonneg := hd.k₂_nonneg
  f_C1 := hd.f_C1
  φ_compact := hd.φ_compact
  kt_pos := hd.kt_pos
  sep := hd.sep
  D_meas := hd.D_meas
  D_rho := hd.D_rho
  D_low := hd.D_low
  D_bdd := hd.D_bdd

theorem eventually_wardData (hd : BPZLimitData γ q δ ρ kt k₂ φ D) :
    ∀ᶠ n : ℕ in atTop, BPZWardData γ q n δ ρ kt k₂ φ D := by
  filter_upwards [((Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).eventually
    (gt_mem_nhds hd.δ_pos))] with n hn
  exact hd.toWardData (Nat.cast_nonneg n) hn.le

theorem rho_eq_one (hd : BPZLimitData γ q δ ρ kt k₂ φ D) {x : ℂ} (hx : x ∈ tsupport φ) :
    ρ x = 1 := by
  by_contra hne
  have h := hd.sep x hx x (lt_of_le_of_ne (hd.ρ_le_one x) hne)
  rw [sub_self, norm_zero] at h
  linarith [hd.δ_pos]

/-- Near the diagonal the antisymmetrized cutoff combination is a difference of `φ`. -/
theorem near_diag (hd : BPZLimitData γ q δ ρ kt k₂ φ D) {x y : ℂ} (hxy : ‖x - y‖ < 2 * δ) :
    φ x * ρ y - φ y * ρ x = φ x - φ y := by
  by_cases hx : φ x = 0
  · by_cases hy : φ y = 0
    · rw [hx, hy]; ring
    · have hρx : ρ x = 1 := by
        by_contra hne
        have h := hd.sep y (subset_tsupport φ hy) x (lt_of_le_of_ne (hd.ρ_le_one x) hne)
        rw [norm_sub_rev] at h
        linarith
      grind
  · have hxt := subset_tsupport φ hx
    rw [show ρ y = 1 by
      by_contra hne
      have h := hd.sep x hxt y (lt_of_le_of_ne (hd.ρ_le_one y) hne)
      linarith,
      hd.rho_eq_one hxt]; ring

/-- Uniform bounds for the pinned cutoff weights and their limit on the cutoff region. -/
theorem cutWeight_bound (hd : BPZLimitData γ q δ ρ kt k₂ φ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 ≤ r → ∀ y, ρ y ≠ 0 →
      bpzWardCutWeight γ q r kt y ≤ K ∧ kt y * normPlus y ^ (4 + γ ^ 2 * q) ≤ K := by
  obtain ⟨R, hR⟩ := hd.ρ_bdd
  obtain ⟨B, hB⟩ := hd.kt_bdd
  have hq0 : 0 ≤ q := le_trans zero_le_one hd.q_ge
  set R₁ : ℝ := max R 0 + 1 with hR₁
  set K₁ : ℝ := max B 0 * R₁ ^ (4 : ℝ) * Real.exp (γ ^ 2 * q * (Real.log R₁ + 1))
  set K₂ : ℝ := max B 0 * R₁ ^ (4 + γ ^ 2 * q)
  refine ⟨max K₁ K₂, le_max_of_le_left (by positivity), fun r hr y hy => ?_⟩
  have hyR : ‖y‖ ≤ R := by
    by_contra h
    exact hy (hR y (lt_of_not_ge h))
  have hnp : normPlus y ≤ R₁ := by
    apply max_le (by have := le_max_right R 0; linarith)
    have := le_max_left R 0; linarith
  have hkt : kt y ≤ max B 0 := (hB y hy).trans (le_max_left _ _)
  have hkt0 := hd.kt_nonneg y
  have hnp0 := bpz_normPlus_pos y
  constructor
  · refine le_max_of_le_left ?_
    unfold bpzWardCutWeight
    have hpin : bpzPin r y ≤ Real.log R₁ + 1 := by
      have h1 := bpzPin_le_log_normPlus_add r y
      have h2 := Real.log_le_log hnp0 hnp
      have h3 : Real.exp (-r) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
      linarith
    have h6 : 0 ≤ normPlus y ^ (4 : ℝ) := Real.rpow_nonneg hnp0.le _
    bound
  · refine le_max_of_le_right ?_
    bound

/-- The pinned cutoff weight converges uniformly on the cutoff region. -/
theorem cutWeight_tendsto (hd : BPZLimitData γ q δ ρ kt k₂ φ D) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ y, ρ y ≠ 0 →
      |bpzWardCutWeight γ q n kt y - kt y * normPlus y ^ (4 + γ ^ 2 * q)| ≤ ε := by
  intro ε hε
  obtain ⟨K, hK0, hK⟩ := hd.cutWeight_bound
  have hq0 := le_trans zero_le_one hd.q_ge
  set c : ℝ := γ ^ 2 * q with hc
  have hc0 : 0 ≤ c := by positivity
  have hlim : Tendsto (fun n : ℕ => 2 * c * K * Real.exp (-n)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul
      (2 * c * K)
    simpa [Function.comp_def] using this
  have hlim1 : Tendsto (fun n : ℕ => c * Real.exp (-n)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul c
    simpa [Function.comp_def] using this
  filter_upwards [hlim.eventually (ge_mem_nhds hε), hlim1.eventually (ge_mem_nhds zero_lt_one)]
    with n hn hn1 y hy
  obtain ⟨h1, h2⟩ := hK n (Nat.cast_nonneg n) y hy
  have hnp0 := bpz_normPlus_pos y
  conv_lhs => rhs; equals kt y * normPlus y ^ (4 + c) * (Real.exp (c * (bpzPin n y - Real.log (normPlus y))) - 1) =>
    have e1 : Real.exp (c * Real.log (normPlus y)) *
        Real.exp (c * (bpzPin n y - Real.log (normPlus y))) =
          Real.exp (γ ^ 2 * q * bpzPin n y) := by
      rw [← Real.exp_add, hc]
      congr 1
      ring
    unfold bpzWardCutWeight
    rw [show normPlus y ^ (4 + c) = normPlus y ^ (4 : ℝ) * Real.exp (c * Real.log (normPlus y)) by
      rw [Real.rpow_add hnp0, Real.rpow_def_of_pos hnp0 c, mul_comm (Real.log _) c],
      ← e1]
    ring
  rw [abs_mul, abs_of_nonneg (mul_nonneg (hd.kt_nonneg y) (Real.rpow_nonneg hnp0.le _))]
  have habs : |c * (bpzPin n y - Real.log (normPlus y))| ≤ c * Real.exp (-n) := by
    rw [abs_mul, abs_of_nonneg hc0]
    exact mul_le_mul_of_nonneg_left (abs_bpzPin_sub_le n y) hc0
  trans K * (2 * (c * Real.exp (-n)))
  · exact mul_le_mul h2 ((Real.abs_exp_sub_one_le (habs.trans hn1)).trans (by linarith)) (abs_nonneg _) hK0
  refine le_of_eq_of_le ?_ hn
  ring

end BPZLimitData

end DOZZ.Proofs

end
